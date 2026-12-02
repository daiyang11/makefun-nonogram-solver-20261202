# Nonogram solver

A from-scratch Nonogram solver for make.fun `nonogram-solver-01-run-20261202`,
written in a single `main.ts` (Node 22, erasable TypeScript only, no
dependencies). It reads `/input/<id>/puzzle.txt` for `i001`..`i010` and writes
`/output/<id>/solution.txt` for each, creating the output directories.

## Algorithm

1. **Line solving.** For each row/column, compute the cells that every
   placement of its clue blocks compatible with the known cells agrees on.
   The intersection is computed with a forward/backward dynamic program,
   which gives exactly the same deductions as enumerating every compatible
   placement and intersecting them, but in polynomial time: a fresh 65-cell
   line can have over 10^11 compatible placements, so enumerating them all
   is infeasible. Propagation runs over a queue of dirty lines, and only
   lines crossing a changed cell are re-solved.
2. **Probing** (puzzles up to 50 a side only). Every unknown cell is tried
   both ways with line solving; a value that contradicts is ruled out, and
   the cells both trials agree on are fixed. This is what cracks the
   mid-size puzzles that line solving alone cannot finish.
3. **Search.** When line solving (and probing) stall, branch on the line
   with the fewest unknown cells (ties: longest line, rows before columns).
   If that line has few compatible placements (counted by a capped DP),
   branch over its placements in lexicographic order; otherwise branch on
   one cell of the line (filled first when the line still needs at least
   half of its unknown cells filled, else empty first). Depth-first,
   deterministic.
4. **Budget.** A fixed number of search nodes and line solves per puzzle,
   set by puzzle area. The 60–70 puzzles leave about 99% of their cells
   unknown after line solving and probing (measured on the practice set),
   so exact search cannot finish them inside the wall budget; they get a
   small fixed budget so they cannot eat the time the smaller puzzles
   need, and an easy draw can still be caught. Puzzles are attempted
   smallest first.

No wall clock, no randomness, no environment-dependent decisions: two runs
write byte-identical output. A puzzle that is not solved within its budget
still gets a well-formed grid (the most-determined grid seen, unknowns
filled as `.`), so every instance is always answered in the stated format.

## Practice-set result (kit `grade-local`, process driver)

- Score **600,000**: i001–i006 solved (1,000 points each), i007–i010
  unsolved (0 each); all 10 instances answered, `passed: 1`.
- Two executions: 8.0 s and 7.8 s of the 60 s wall budget; the slowest is
  13% of it. L1 regrade reproduced the output byte for byte.
- Entry size 25,825 bytes (one file; the LICENSE is byte-for-byte the
  kit starter's, so it counts 0).
