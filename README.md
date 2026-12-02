# nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Arik2779/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Arik2779/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver for make.fun's "Build the best nonogram solver" bounty ($150). One program answers all 10 instances in a set within the 60-second wall budget.

## How it works

`main.ts` (Node 22, no dependencies) reads `/input/<id>/puzzle.txt` for every instance and writes `/output/<id>/solution.txt`:

1. **Exact line solving** — a forward/backward DP over block placements computes, for every row and column, the cells all consistent placements agree on; iterated to a fixed point.
2. **Probing** — at the root, every unknown cell is tried both ways; a value that contradicts is ruled out, and cells both trials agree on are fixed. On medium puzzles this collapses thousands of unknowns to a handful.
3. **Depth-first search** — branches on a whole line's placements (the line with the fewest placements, counted exactly by a counting DP), ordered by maximum likelihood under static per-cell fill marginals, with bounded restarts under different orderings.

Every budget is counted in units of work (line solves and search nodes), never the wall clock, so two runs on the same set write byte-identical output. Every produced grid is verified against all row and column clues before it is written.

## Run it

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Practice set score: 600,000 (6 of 10 instances solved; the four 60–70-side instances are answered in format but unsolved).

---

<sub>Entered on [make.fun](https://make.fun/bounty/nonogram-solver-01-run-20261202) · bounty nonogram-solver-01-run-20261202 · entry program is `main.ts`</sub>
