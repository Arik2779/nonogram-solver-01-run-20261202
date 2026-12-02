// Deterministic nonogram solver: exact line solving (DP over block placements),
// probing, and depth-first search with MRV branching. No clock, no randomness,
// no environment reads: every budget is counted in units of work (line solves
// and search nodes), so two runs on the same set write byte-identical output.
//
// Usage: node main.ts  (env overrides MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR)
// Reads /input/<id>/puzzle.txt for every id, writes /output/<id>/solution.txt.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Puzzle parsing
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.trim().split('\n');
  const parts = lines[0].trim().split(/\s+/);
  const width = Number(parts[0]);
  const height = Number(parts[1]);
  const clue = (line) => {
    const t = line.trim();
    if (t === '0' || t === '') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows = [];
  const cols = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function lineClue(cells) {
  const out = [];
  let run = 0;
  for (let i = 0; i < cells.length; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = new Int8Array(H);
    for (let y = 0; y < H; y++) col[y] = grid[y * W + x];
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

// ---------------------------------------------------------------------------
// Solver
// ---------------------------------------------------------------------------

class Solver {
  constructor(puzzle) {
    this.puzzle = puzzle;
    this.W = puzzle.width;
    this.H = puzzle.height;
    // Work budget, counted in line solves. Shared across line solving,
    // probing and search so the whole instance is bounded deterministically.
    this.work = 0;
    this.workLimit = 0;
    this.limit = 0; // active work limit (probe may lower it temporarily)
    this.nodes = 0;
    this.nodeLimit = 0;
    this.orderVariant = 0; // placement ordering for the current DFS attempt
    this.rowWeight = null; // log-odds of static fill marginals, rows
    this.colWeight = null; // log-odds of static fill marginals, columns
    // Scratch reused by solveLine (calls are sequential, never re-entrant).
    this.fwd = new Uint8Array(64 * 80);
    this.bwd = new Uint8Array(64 * 80);
    this.prefE = new Int32Array(80);
    this.prefF = new Int32Array(80);
    this.canEmpty = new Uint8Array(80);
    this.fillMark = new Int32Array(81);
    // Scratch reused by countPlacements and by lineSolve's buffers.
    this.cntFwd = new Float64Array(64 * 80);
    this.rowBuf = new Int8Array(80);
    this.rowOut = new Int8Array(80);
    this.colBuf = new Int8Array(80);
    this.colOut = new Int8Array(80);
  }

  // Solve one line exactly: write every cell all consistent placements agree
  // on into `out` (UNKNOWN where placements disagree). Returns false on
  // contradiction. `line` and `out` are Int8Array views of length L.
  solveLine(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const W1 = L + 1;
    const W2 = L + 1;
    const prefE = this.prefE;
    const prefF = this.prefF;
    prefE[0] = 0;
    prefF[0] = 0;
    for (let i = 0; i < L; i++) {
      prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
      prefF[i + 1] = prefF[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => prefE[b] - prefE[a] === 0;
    const noFilled = (a, b) => prefF[b] - prefF[a] === 0;

    // Scratch is reused across calls with different lengths, and the DP
    // reads boundary cells (fwd[j][0], bwd[j][L]) it never writes: clear the
    // region this call uses so no stale value leaks in.
    fwd.fill(0, 0, (k + 1) * W1);
    bwd.fill(0, 0, (k + 1) * W2);

    // fwd[j * W1 + i]: blocks 0..j-1 fit inside [0, i).
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = 0;
        if (fwd[base + i - 1] === 1 && line[i - 1] !== FILLED) ok = 1;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1 ? 1 : 0;
          else if (s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
        }
        fwd[base + i] = ok;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;

    // bwd[j * W2 + i]: blocks j..k-1 fit inside [i, L).
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = 0;
        if (line[i] !== FILLED && bwd[base + i + 1] === 1) ok = 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1 ? 1 : 0;
          else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
        }
        bwd[base + i] = ok;
      }
    }

    const canEmpty = this.canEmpty;
    const fillMark = this.fillMark;
    for (let c = 0; c < L; c++) canEmpty[c] = 0;
    for (let c = 0; c <= L; c++) fillMark[c] = 0;
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) { canEmpty[c] = 1; break; }
      }
    }
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      const base = j * W1;
      const next = (j + 1) * W2;
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        let left = 0;
        if (j === 0) left = fwd[s] === 1 ? 1 : 0;
        else if (s >= 1 && line[s - 1] !== FILLED && fwd[base + s - 1] === 1) left = 1;
        if (!left) continue;
        const e = s + len;
        let right = 0;
        if (j === k - 1) right = bwd[k * W2 + e] === 1 ? 1 : 0;
        else if (e < L && line[e] !== FILLED && bwd[next + e + 1] === 1) right = 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Line solving to a fixed point on `grid` (in place). Returns
  // 'solved' | 'stuck' | 'contradiction' | 'budget'.
  lineSolve(grid, dirtyRows, dirtyCols) {
    const { width: W, height: H, rows, cols } = this.puzzle;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    const rowBuf = this.rowBuf.subarray(0, W);
    const rowOut = this.rowOut.subarray(0, W);
    const colBuf = this.colBuf.subarray(0, H);
    const colOut = this.colOut.subarray(0, H);
    for (let more = true; more;) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          rowBuf[x] = grid[y * W + x];
          if (rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.limit) return 'budget';
        if (!this.solveLine(rowBuf, rows[y], rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (rowOut[x] !== rowBuf[x]) {
            grid[y * W + x] = rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          colBuf[y] = grid[y * W + x];
          if (colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (++this.work > this.limit) return 'budget';
        if (!this.solveLine(colBuf, cols[x], colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (colOut[y] !== colBuf[y]) {
            grid[y * W + x] = colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return verify(this.puzzle, grid) ? 'solved' : 'contradiction';
  }

  // One trial: set cell to value on a copy, line-solve from that cell's lines.
  trial(grid, cell, value) {
    const g = grid.slice();
    g[cell] = value;
    const { width: W, height: H } = this.puzzle;
    const dr = new Uint8Array(H);
    const dc = new Uint8Array(W);
    dr[(cell / W) | 0] = 1;
    dc[cell % W] = 1;
    const status = this.lineSolve(g, dr, dc);
    return { grid: g, status };
  }

  // Probing: for each unknown cell, try both values; a contradicting value is
  // ruled out, cells both trials agree on are fixed. Repeats until a full
  // pass moves nothing. Mutates grid in place.
  probe(grid) {
    let status = this.lineSolve(grid);
    if (status !== 'stuck') return status;
    for (let moved = true; moved;) {
      moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work > this.limit) return 'budget';
        const a = this.trial(grid, cell, FILLED);
        if (a.status === 'solved') { grid.set(a.grid); return 'solved'; }
        const b = this.trial(grid, cell, EMPTY);
        if (b.status === 'solved' && a.status === 'contradiction') { grid.set(b.grid); return 'solved'; }
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        let changed = false;
        if (a.status === 'contradiction') { grid.set(b.grid); changed = true; }
        else if (b.status === 'contradiction') { grid.set(a.grid); changed = true; }
        else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            const s = this.lineSolve(grid);
            if (s !== 'stuck') return s;
          }
        }
        if (changed) moved = true;
      }
    }
    return 'stuck';
  }

  // Count a line's placements consistent with its known cells, capped at
  // cap+1 (saturating arithmetic: counts above the cap are all "too many").
  // Same DP shape as solveLine's forward pass, but counting placements.
  countPlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const W1 = L + 1;
    const fwd = this.cntFwd;
    const lim = cap + 1;
    // fwd[0][i] = 1 iff no FILLED cell in [0, i).
    for (let i = 0; i <= L; i++) {
      let ok = 1;
      for (let t = 0; t < i; t++) if (line[t] === FILLED) { ok = 0; break; }
      fwd[i] = ok;
    }
    // Prefix counts of EMPTY cells, for O(1) "no empty in [a,b)" tests.
    const prefE = this.prefE;
    prefE[0] = 0;
    for (let i = 0; i < L; i++) prefE[i + 1] = prefE[i] + (line[i] === EMPTY ? 1 : 0);
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let v = 0;
        if (line[i - 1] !== FILLED) v += fwd[base + i - 1];
        const s = i - len;
        if (s >= 0 && prefE[i] - prefE[s] === 0) {
          if (j === 1) v += fwd[s];
          else if (s >= 1 && line[s - 1] !== FILLED) v += fwd[prev + s - 1];
        }
        fwd[base + i] = v > lim ? lim : v;
      }
    }
    return fwd[k * W1 + L];
  }

  // Per-cell fill marginals of a line from its clue alone (no known cells):
  // the fraction of the line's placements that fill each cell. Counting DP
  // in doubles; used only to order placements, never to fix a cell.
  clueMarginals(clue, L) {
    const k = clue.length;
    const W1 = L + 1;
    const fwd = new Float64Array((k + 1) * W1);
    const bwd = new Float64Array((k + 1) * W1);
    for (let i = 0; i <= L; i++) fwd[i] = 1;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let v = fwd[base + i - 1];
        const s = i - len;
        if (s >= 0) v += j === 1 ? fwd[s] : s >= 1 ? fwd[prev + s - 1] : 0;
        fwd[base + i] = v;
      }
    }
    const total = fwd[k * W1 + L];
    for (let i = 0; i <= L; i++) bwd[k * W1 + i] = 1;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W1;
      const next = (j + 1) * W1;
      for (let i = L - 1; i >= 0; i--) {
        let v = bwd[base + i + 1];
        const e = i + len;
        if (e <= L) v += j === k - 1 ? bwd[k * W1 + e] : e < L ? bwd[next + e + 1] : 0;
        bwd[base + i] = v;
      }
    }
    const p = new Float64Array(L);
    for (let c = 0; c < L; c++) {
      let fill = 0;
      for (let j = 0; j < k; j++) {
        const len = clue[j];
        for (let s = c - len + 1; s <= c; s++) {
          if (s < 0 || s + len > L) continue;
          const left = j === 0 ? fwd[s] : s >= 1 ? fwd[j * W1 + s - 1] : 0;
          const e = s + len;
          const right = j === k - 1 ? bwd[k * W1 + e] : e < L ? bwd[(j + 1) * W1 + e + 1] : 0;
          fill += left * right;
        }
      }
      let v = total > 0 ? fill / total : 0.5;
      if (v < 0.001) v = 0.001;
      if (v > 0.999) v = 0.999;
      p[c] = v;
    }
    return p;
  }

  // Enumerate all placements of a line's blocks consistent with its known
  // cells, in fixed left-to-right order, up to `cap` placements. Returns the
  // placements (each a full Int8Array line of FILLED/EMPTY), or null when
  // there are more than `cap` of them.
  linePlacements(line, clue, cap) {
    const L = line.length;
    const k = clue.length;
    const out = [];
    const cur = new Int8Array(L).fill(EMPTY);
    const place = (j, pos) => {
      if (out.length > cap) return;
      if (j === k) {
        // Remaining cells must not be FILLED.
        for (let i = pos; i < L; i++) if (line[i] === FILLED) return;
        out.push(cur.slice());
        return;
      }
      const len = clue[j];
      // Minimum space the remaining blocks need after this one.
      let rest = 0;
      for (let t = j + 1; t < k; t++) rest += clue[t] + 1;
      for (let s = pos; s + len + rest <= L; s++) {
        if (out.length > cap) return;
        // Cells before the block must not be FILLED.
        let ok = true;
        for (let i = pos; i < s; i++) if (line[i] === FILLED) { ok = false; break; }
        if (!ok) break; // a FILLED cell before s blocks every later start too
        for (let i = s; i < s + len; i++) if (line[i] === EMPTY) { ok = false; break; }
        if (!ok) continue;
        if (s + len < L && line[s + len] === FILLED) continue; // gap cell must be empty
        for (let i = s; i < s + len; i++) cur[i] = FILLED;
        place(j + 1, s + len + 1);
        for (let i = s; i < s + len; i++) cur[i] = EMPTY;
      }
    };
    place(0, 0);
    return out.length > cap ? null : out;
  }

  // Branch cell: first unknown cell of the row/column with the fewest unknowns.
  branchCell(grid) {
    const { width: W, height: H } = this.puzzle;
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) { n++; if (first < 0) first = y * W + x; }
      }
      if (n > 0 && n < bestCount) { bestCount = n; best = first; }
    }
    return best;
  }

  // Depth-first search, branching on a whole line's placements: pick the
  // line with the fewest unknowns whose placements number 2..PLACEMENT_CAP,
  // try each placement in fixed order, line-solve after each. Falls back to
  // single-cell branching when no line enumerates small enough.
  search(grid) {
    if (this.nodes >= this.nodeLimit || this.work > this.limit) return null;
    this.nodes++;
    const status = this.lineSolve(grid);
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    const { width: W, height: H, rows, cols } = this.puzzle;
    // Candidate lines, fewest unknowns first (rows before columns on ties).
    const cands = [];
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0) cands.push({ n, isRow: true, idx: y });
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0) cands.push({ n, isRow: false, idx: x });
    }
    cands.sort((a, b) => a.n - b.n || (a.isRow === b.isRow ? a.idx - b.idx : a.isRow ? -1 : 1));
    const CAP = 256;
    // Branch on the line with the fewest placements (counted exactly by the
    // counting DP, capped); ties go to fewer unknowns, rows first, lowest
    // index. Only the chosen line's placements are enumerated.
    let best = null;
    let bestCount = Infinity;
    for (const c of cands) {
      const L = c.isRow ? W : H;
      const line = new Int8Array(L);
      const clue = c.isRow ? rows[c.idx] : cols[c.idx];
      if (c.isRow) for (let x = 0; x < W; x++) line[x] = grid[c.idx * W + x];
      else for (let y = 0; y < H; y++) line[y] = grid[y * W + c.idx];
      const cnt = this.countPlacements(line, clue, CAP);
      if (cnt >= 2 && cnt <= CAP && cnt < bestCount) {
        best = c;
        bestCount = cnt;
        if (cnt === 2) break;
      }
    }
    if (best) {
      const L = best.isRow ? W : H;
      const line = new Int8Array(L);
      const clue = best.isRow ? rows[best.idx] : cols[best.idx];
      if (best.isRow) for (let x = 0; x < W; x++) line[x] = grid[best.idx * W + x];
      else for (let y = 0; y < H; y++) line[y] = grid[y * W + best.idx];
      const placements = this.linePlacements(line, clue, CAP);
      if (placements && placements.length >= 2) {
        // Order placements by maximum likelihood under the crossing lines'
        // static fill marginals (variant 0: most likely first; variant 1:
        // least likely first; variant 2: enumeration order). Score is the
        // sum of log-odds weights over filled cells; the empty-cell term is
        // constant for the line. Deterministic.
        const order = placements.map((p, i) => i);
        if (this.orderVariant !== 2) {
          const scored = placements.map((p, i) => {
            let s = 0;
            if (best.isRow) {
              for (let x = 0; x < W; x++) if (p[x] === FILLED) s += this.colWeight[x][best.idx];
            } else {
              for (let y = 0; y < H; y++) if (p[y] === FILLED) s += this.rowWeight[y][best.idx];
            }
            return { i, s };
          });
          scored.sort((a, b) => this.orderVariant === 1 ? a.s - b.s : b.s - a.s);
          for (let t = 0; t < order.length; t++) order[t] = scored[t].i;
        }
        for (const oi of order) {
          const p = placements[oi];
          const g = grid.slice();
          if (best.isRow) for (let x = 0; x < W; x++) g[best.idx * W + x] = p[x];
          else for (let y = 0; y < H; y++) g[y * W + best.idx] = p[y];
          const found = this.search(g);
          if (found) return found;
          if (this.nodes >= this.nodeLimit || this.work > this.limit) return null;
        }
        return null; // this line's placements exhausted: no solution down this path
      }
    }
    // No line enumerated small enough: branch on one cell.
    const cell = this.branchCell(grid);
    if (cell < 0) return null;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const found = this.search(g);
      if (found) return found;
      if (this.nodes >= this.nodeLimit || this.work > this.limit) return null;
    }
    return null;
  }

  solve() {
    const { width: W, height: H } = this.puzzle;
    const cells = W * H;
    // Deterministic budgets, counted in work units (line solves / nodes),
    // never the clock. Two tiers by size: puzzles up to 2500 cells get a
    // generous budget (probing collapses them, DFS finishes in a few
    // nodes); the 60-70-side puzzles get a small fixed budget, because
    // their search trees are astronomically wide and extra work there
    // cannot finish them inside the run's 60 s wall — the run must stay
    // well inside the wall even if none of them solves.
    const big = cells > 2500;
    this.workLimit = big ? 60000 : 200000 + cells * 200;
    this.nodeLimit = 50000;
    this.limit = this.workLimit;
    const grid = new Int8Array(cells);
    // Root probing first, under its own work allowance: on medium puzzles it
    // collapses thousands of unknowns to a handful, and the DFS below then
    // finishes in a few nodes. On the biggest puzzles it fixes almost
    // nothing, so the allowance bounds the waste.
    const probeAllowance = big ? 15000 : 120000 + cells * 20;
    this.limit = Math.min(this.workLimit, this.work + probeAllowance);
    const probed = this.probe(grid);
    this.limit = this.workLimit;
    if (probed === 'solved' && verify(this.puzzle, grid)) return grid;
    if (probed === 'contradiction') {
      for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) grid[i] = EMPTY;
      return grid; // cannot happen for a solvable puzzle; answer in format
    }
    // Static fill marginals, once per puzzle, as log-odds weights for
    // placement ordering.
    const logOdds = (p) => {
      const w = new Float64Array(p.length);
      for (let i = 0; i < p.length; i++) w[i] = Math.log(p[i] / (1 - p[i]));
      return w;
    };
    this.rowWeight = this.puzzle.rows.map((c) => logOdds(this.clueMarginals(c, W)));
    this.colWeight = this.puzzle.cols.map((c) => logOdds(this.clueMarginals(c, H)));
    // DFS with bounded restarts: each attempt restarts from the probed grid
    // with a different placement ordering (most likely first, least likely
    // first, enumeration order). Work is shared across attempts, so the
    // total effort stays inside the deterministic work budget.
    for (let attempt = 0; attempt < 3; attempt++) {
      if (this.work > this.workLimit) break;
      this.orderVariant = attempt;
      this.nodes = 0;
      this.nodeLimit = 20000;
      const found = this.search(grid.slice());
      if (found && verify(this.puzzle, found)) return found;
    }
    // Budget exhausted without a solution: return the best partial grid
    // (unknowns as empty) so the instance is still answered in format.
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) grid[i] = EMPTY;
    return grid;
  }
}

// ---------------------------------------------------------------------------
// Main: solve every instance in the input dir.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const grid = solver.solve();
  const lines = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    lines.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), lines.join('\n') + '\n');
}
