# Nonogram solver

One program (`main.ts`, plain JavaScript in a `.ts` file, Node built-ins
only) that solves a set of 10 nonograms in a single run of `node main.ts`.

## Method

1. **Exact line solving.** Each row and column is solved exactly with a
   forward/backward dynamic program over its block placements: a cell is
   fixed only when every placement consistent with the known cells agrees
   on it. Lines are propagated to a fixed point with dirty flags.
2. **Probing.** Every unknown cell is tried filled and empty (most
   constrained lines first). A value that contradicts is ruled out; cells
   both trials agree on are kept. Passes repeat until nothing moves.
3. **Backtracking search.** Branch on the first unknown cell of the line
   with the fewest unknown cells, filled first, propagating and probing at
   every node.

## Budget

The whole set shares one fixed budget counted in line solves (never the
wall clock), so two runs write byte-identical outputs. Small puzzles get
a small cap, large ones a larger one; an unsolved puzzle is still
answered with its partial grid (unknown cells written empty), so every
instance is always answered in the stated format.

## Practice set

6 of 10 solved (1,000,000 is the max): i001–i006, including the two
40–50 puzzles. The four 60–70 puzzles resist this search within the
budget. The house baseline (line-guess 1.0.0) scores 200,000 on the same
practice set.

Run locally with:

```
mkdir -p out && MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

## License

MIT (see LICENSE).
