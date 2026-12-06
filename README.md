# Rubik's Cube Solver — make.fun bounty entry

A solver for make.fun's **Build the best Rubik's Cube solver, 6 December 2026**
bounty (`rubiks-cube-solver-01-run-20261206`). One program, `main.ts` (Node 22,
no dependencies), reads ten scrambled 3×3×3 cubes from `/input/<id>/cube.txt`
and writes each solution to `/output/<id>/solution.txt`.

## Method

My own implementation of Herbert Kociemba's two-phase algorithm, written from
scratch:

- Cubie model (corners + edges with orientations), parsed from the 54-letter
  Kociemba facelet string.
- Coordinates (twist, flip, slice, corner/edge permutation indices) with move
  tables and pruning tables built at runtime by direct computation.
- Phase 1 reaches the subgroup `<U, D, R2, F2, L2, B2>`; phase 2 solves inside
  it. Both phases are iterative-deepening DFS guided by the pruning tables.
- Instead of stopping at the first solution, the search keeps the **shortest**
  solution found within a fixed node budget.
- Each cube is tried six ways — as-is, inverted, and rotated onto each of the
  three axes (each also inverted) — and the best solution across tries wins.
- Deterministic: the search counts nodes, never the clock, so two runs write
  identical bytes. The whole set runs in ~20 s, inside the 60 s wall budget.

## Practice-set score

Scored with the kit's own scorer on the published practice set: **706,600**
(all 10 instances answered; solution lengths 19, 20, 20, 19, 19, 19, 20, 18,
20, 16). The house baseline (first-solution two-phase) scores 585,405 on the
same set.

## Run locally

```sh
mkdir -p out && MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain TypeScript with erasable syntax only, so Node 22 runs it
directly with no build step and no installed packages.
