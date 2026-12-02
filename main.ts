// Nonogram solver, written from scratch for make.fun nonogram-solver-01-run-20261202.
//
// Approach (see README.md for the full description):
//   1. Line solving: for each row/column, compute the cells every placement of
//      its clue blocks compatible with the known cells agrees on. The
//      intersection is computed with a forward/backward dynamic program, which
//      gives exactly the same deductions as enumerating every compatible
//      placement and intersecting them, but in polynomial time (a fresh
//      65-cell line can have > 1e11 compatible placements, so enumerating
//      them all is infeasible). Propagation runs over a queue of dirty lines,
//      and only lines crossing a changed cell are re-solved, so a search node
//      costs a handful of line solves instead of a full re-solve.
//   2. Probing (puzzles up to 50 a side only): at every search node, every
//      unknown cell is tried both ways with line solving; a value that
//      contradicts is ruled out, cells both trials agree on are fixed. This
//      cracks puzzles line solving alone cannot finish. On the 60-70
//      puzzles probing barely dents the unknowns, so it is switched off
//      there and the small fixed budget below applies instead.
//   3. Search: when line solving (and probing) stall, branch on the line with
//      the fewest unknown cells (ties: longest line, rows before columns).
//      If that line has few compatible placements (counted by a capped DP),
//      branch over its placements in lexicographic order; otherwise branch
//      on one cell of the line (filled first when the line still needs at
//      least half of its unknown cells filled, else empty first).
//      Depth-first, deterministic.
//   4. Budget: a fixed number of search nodes and line solves per puzzle, set
//      by puzzle area. The 60-70 puzzles leave about 99% of their cells
//      unknown after line solving and probing (measured on the practice set),
//      so exact search cannot finish them inside the wall budget; they get a
//      small fixed budget so they cannot eat the time the smaller puzzles
//      need, and an easy draw can still be caught. Puzzles are attempted
//      smallest first; an unsolved puzzle still gets a well-formed grid
//      (known cells plus '.' for the rest).
//
// Runs as: node /bot/main.ts  (Node 22, erasable TypeScript only, no deps)
// Reads  /input/<id>/puzzle.txt, writes /output/<id>/solution.txt.
// Locally, MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR may override the paths.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Branch over a line's placements only when it has at most this many.
const PATTERN_LIMIT = 32;
const COUNT_CAP = PATTERN_LIMIT + 1;
// Probe (try every unknown cell both ways) at search depth <= this.
const PROBE_MAX_DEPTH = 1000000;
// Line solves a single probe call may spend; probing stops (returning
// 'stuck', not exhausted) when it runs out, so branching still gets a turn.
const PROBE_WORK_PER_CALL = 30000;
// Safety valve against pathological recursion depth (deterministic).
const MAX_DEPTH = 1500;

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l: string): number[] =>
    l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number);
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

/** Number of placements of `clue` compatible with `line`, capped at `cap`. */
function countLine(line: Int8Array, clue: number[], cap: number): number {
  const L = line.length;
  const k = clue.length;
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean =>
    emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a: number, b: number): boolean =>
    filledBefore[b] - filledBefore[a] === 0;
  const W1 = L + 1;
  let prev = new Float64Array(W1);
  for (let i = 0; i <= L; i++) prev[i] = noFilled(0, i) ? 1 : 0;
  let cur = new Float64Array(W1);
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    cur[0] = 0;
    for (let i = 1; i <= L; i++) {
      let v = 0;
      if (line[i - 1] !== FILLED) v += cur[i - 1];
      const s = i - len;
      if (s >= 0 && noEmpty(s, i)) {
        if (j === 1) v += prev[s];
        else if (s >= 1 && line[s - 1] !== FILLED) v += prev[s - 1];
      }
      cur[i] = Math.min(cap, v);
    }
    const tmp = prev;
    prev = cur;
    cur = tmp;
  }
  return Math.min(cap, prev[L]);
}

/**
 * Enumerate every placement of `clue` compatible with `line`, as full lines
 * of FILLED/EMPTY, sorted lexicographically (FILLED before EMPTY). Returns
 * null when there are more than `limit` placements.
 */
function enumPatterns(
  line: Int8Array,
  clue: number[],
  limit: number,
): Int8Array[] | null {
  const L = line.length;
  const k = clue.length;
  const emptyBefore = new Int32Array(L + 1);
  const filledBefore = new Int32Array(L + 1);
  for (let i = 0; i < L; i++) {
    emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
    filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a: number, b: number): boolean =>
    emptyBefore[b] - emptyBefore[a] === 0;
  const noFilled = (a: number, b: number): boolean =>
    filledBefore[b] - filledBefore[a] === 0;
  const starts: number[] = [];
  const out: Int8Array[] = [];
  let over = false;
  const rec = (j: number, pos: number): void => {
    if (over) return;
    if (j === k) {
      if (!noFilled(pos, L)) return;
      const pat = new Int8Array(L).fill(EMPTY);
      for (let t = 0; t < k; t++) {
        const s = starts[t];
        const len = clue[t];
        for (let i = s; i < s + len; i++) pat[i] = FILLED;
      }
      out.push(pat);
      if (out.length > limit) over = true;
      return;
    }
    const len = clue[j];
    const s0 = j === 0 ? pos : pos + 1;
    for (let s = s0; s + len <= L; s++) {
      // The gap [pos, s) must hold no known filled cell; it only grows.
      if (!noFilled(pos, s)) break;
      if (!noEmpty(s, s + len)) continue;
      starts.push(s);
      rec(j + 1, s + len);
      starts.pop();
      if (over) return;
    }
  };
  rec(0, 0);
  if (over) return null;
  out.sort((a, b) => {
    for (let i = 0; i < L; i++) if (a[i] !== b[i]) return a[i] - b[i];
    return 0;
  });
  return out;
}

function lineClueOf(cells: Int8Array, n: number): number[] {
  const out: number[] = [];
  let run = 0;
  for (let i = 0; i < n; i++) {
    if (cells[i] === FILLED) run++;
    else if (run > 0) {
      out.push(run);
      run = 0;
    }
  }
  if (run > 0) out.push(run);
  return out;
}

function sameClue(a: number[], b: number[]): boolean {
  return a.length === b.length && a.every((v, i) => v === b[i]);
}

class Solver {
  puzzle: Puzzle;
  width: number;
  height: number;
  nodeLimit: number;
  workLimit: number;
  probeEnabled: boolean;
  nodes = 0;
  work = 0;
  depth = 0;
  exhausted = false;
  best: Int8Array | null = null;
  bestUnknown = Infinity;
  // Scratch buffers reused by solveLine (sized for the longest line / clue).
  emptyBefore: Int32Array;
  filledBefore: Int32Array;
  fwd: Uint8Array;
  bwd: Uint8Array;
  fillMark: Int32Array;
  rowBuf: Int8Array;
  rowOut: Int8Array;
  colBuf: Int8Array;
  colOut: Int8Array;
  lineBuf: Int8Array;

  constructor(
    puzzle: Puzzle,
    nodeLimit: number,
    workLimit: number,
    probeEnabled: boolean,
  ) {
    this.puzzle = puzzle;
    this.width = puzzle.width;
    this.height = puzzle.height;
    this.nodeLimit = nodeLimit;
    this.workLimit = workLimit;
    this.probeEnabled = probeEnabled;
    const maxL = Math.max(puzzle.width, puzzle.height);
    let maxK = 0;
    for (const c of [...puzzle.rows, ...puzzle.cols])
      if (c.length > maxK) maxK = c.length;
    this.emptyBefore = new Int32Array(maxL + 1);
    this.filledBefore = new Int32Array(maxL + 1);
    this.fwd = new Uint8Array((maxK + 1) * (maxL + 1));
    this.bwd = new Uint8Array((maxK + 1) * (maxL + 2));
    this.fillMark = new Int32Array(maxL + 1);
    this.rowBuf = new Int8Array(puzzle.width);
    this.rowOut = new Int8Array(puzzle.width);
    this.colBuf = new Int8Array(puzzle.height);
    this.colOut = new Int8Array(puzzle.height);
    this.lineBuf = new Int8Array(maxL);
  }

  verify(grid: Int8Array): boolean {
    const { width: W, height: H, rows, cols } = this.puzzle;
    const buf = new Int8Array(Math.max(W, H));
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) buf[x] = grid[y * W + x];
      if (!sameClue(lineClueOf(buf, W), rows[y])) return false;
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) buf[y] = grid[y * W + x];
      if (!sameClue(lineClueOf(buf, H), cols[x])) return false;
    }
    return true;
  }

  /**
   * Solve one line exactly. `line` holds UNKNOWN/FILLED/EMPTY per cell,
   * `clue` the block lengths. Writes into `out` the value every placement
   * compatible with `line` and `clue` agrees on (FILLED / EMPTY / UNKNOWN
   * for cells that differ between placements). Returns false when no
   * compatible placement exists (contradiction).
   *
   * fwd[j][i]: the first j blocks fit in [0, i).
   * bwd[j][i]: blocks j..k-1 fit in [i, L).
   * A cell can be empty iff some split (j blocks before it, the rest after
   * it) works; it can be filled iff some block placement covering it works
   * with a fitting prefix and suffix. Both tables together give the
   * intersection of all compatible placements.
   */
  solveLine(line: Int8Array, clue: number[], out: Int8Array): boolean {
    this.work++;
    const L = line.length;
    const k = clue.length;
    // Zero the tables: the recurrences read boundary entries (fwd[j][0] and
    // bwd[j][L]) that they never write, and those must be 0.
    this.fwd.fill(0);
    this.bwd.fill(0);
    const emptyBefore = this.emptyBefore;
    const filledBefore = this.filledBefore;
    for (let i = 0; i < L; i++) {
      emptyBefore[i + 1] = emptyBefore[i] + (line[i] === EMPTY ? 1 : 0);
      filledBefore[i + 1] = filledBefore[i] + (line[i] === FILLED ? 1 : 0);
    }
    // noEmpty(a, b) <=> emptyBefore[b] - emptyBefore[a] === 0, inlined below;
    // noFilled(a, b) <=> filledBefore[b] - filledBefore[a] === 0.

    const W1 = L + 1;
    const fwd = this.fwd;
    for (let i = 0; i <= L; i++) fwd[i] = filledBefore[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        // Cell i-1 empty: the first j blocks already fit in [0, i-1).
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        if (!ok) {
          // Block j-1 ends at i, occupying [s, i).
          const s = i - len;
          if (s >= 0 && emptyBefore[i] - emptyBefore[s] === 0) {
            if (j === 1) ok = fwd[s] === 1;
            else
              ok =
                s >= 1 &&
                line[s - 1] !== FILLED &&
                fwd[prev + s - 1] === 1;
          }
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;

    const W2 = L + 2;
    const bwd = this.bwd;
    for (let i = 0; i <= L; i++)
      bwd[k * W2 + i] = filledBefore[L] - filledBefore[i] === 0 ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        // Cell i empty: blocks j.. fit in [i+1, L).
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        if (!ok) {
          // Block j starts at i, occupying [i, e).
          const e = i + len;
          if (e <= L && emptyBefore[e] - emptyBefore[i] === 0) {
            if (j === k - 1) ok = bwd[k * W2 + e] === 1;
            else
              ok =
                e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
          }
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }

    // Every placement of block j starting at s that is compatible on its own.
    const fillMark = this.fillMark;
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (emptyBefore[s + len] - emptyBefore[s] !== 0) continue;
        const left =
          j === 0
            ? fwd[s] === 1
            : s >= 1 &&
              line[s - 1] !== FILLED &&
              fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1
            ? bwd[k * W2 + e] === 1
            : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }

    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const canFill = run > 0;
      if (line[c] === FILLED) {
        // fwd[k][L] === 1 already guarantees some placement covers it.
        out[c] = FILLED;
        continue;
      }
      if (line[c] === EMPTY) {
        out[c] = EMPTY;
        continue;
      }
      let canEmpty = false;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty = true;
          break;
        }
      }
      if (!canFill && !canEmpty) return false;
      out[c] = canFill && !canEmpty ? FILLED : !canFill ? EMPTY : UNKNOWN;
    }
    return true;
  }

  /**
   * Line solving to a fixed point. `dirtyRows` / `dirtyCols` mark the lines
   * that may have new deductions (all of them at the root; only lines
   * crossing a changed cell deeper in the search, since the grid passed in
   * is already at a fixed point apart from those cells). Mutates grid and
   * the dirty sets. Returns 'solved' | 'stuck' | 'contradiction'.
   */
  propagate(
    grid: Int8Array,
    dirtyRows: Uint8Array,
    dirtyCols: Uint8Array,
  ): string {
    const { width: W, height: H, rows, cols } = this.puzzle;
    const queue: number[] = [];
    for (let y = 0; y < H; y++) if (dirtyRows[y]) queue.push(y);
    for (let x = 0; x < W; x++) if (dirtyCols[x]) queue.push(H + x);
    const rowBuf = this.rowBuf;
    const rowOut = this.rowOut;
    const colBuf = this.colBuf;
    const colOut = this.colOut;
    let head = 0;
    while (head < queue.length) {
      const id = queue[head++];
      if (id < H) {
        const y = id;
        if (!dirtyRows[y]) continue;
        dirtyRows[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          rowBuf[x] = grid[y * W + x];
          if (rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (!this.solveLine(rowBuf, rows[y], rowOut))
          return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (rowOut[x] !== rowBuf[x]) {
            grid[y * W + x] = rowOut[x];
            if (!dirtyCols[x]) {
              dirtyCols[x] = 1;
              queue.push(H + x);
            }
          }
        }
      } else {
        const x = id - H;
        if (!dirtyCols[x]) continue;
        dirtyCols[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          colBuf[y] = grid[y * W + x];
          if (colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) continue;
        if (!this.solveLine(colBuf, cols[x], colOut))
          return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (colOut[y] !== colBuf[y]) {
            grid[y * W + x] = colOut[y];
            if (!dirtyRows[y]) {
              dirtyRows[y] = 1;
              queue.push(y);
            }
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++)
      if (grid[i] === UNKNOWN) return 'stuck';
    return this.verify(grid) ? 'solved' : 'contradiction';
  }

  /** Dirty sets holding exactly the row and column of one cell. */
  singleDirty(
    y: number,
    x: number,
  ): { rows: Uint8Array; cols: Uint8Array } {
    const rows = new Uint8Array(this.height);
    const cols = new Uint8Array(this.width);
    rows[y] = 1;
    cols[x] = 1;
    return { rows, cols };
  }

  /**
   * Probing on `grid`, which must already be at a fixed point: try every
   * unknown cell both ways with line solving. A value that contradicts is
   * ruled out (the other value is fixed, with its trial grid adopted); the
   * cells both trials agree on are fixed. Repeats until a full pass moves
   * nothing. Returns 'solved' | 'stuck' | 'contradiction'. Bounded by the
   * work budget: stops probing (returning 'stuck') when it runs out.
   */
  probe(grid: Int8Array): string {
    const { width: W, height: H } = this.puzzle;
    const workEnd = Math.min(
      this.workLimit,
      this.work + PROBE_WORK_PER_CALL,
    );
    for (let pass = 0; pass < 10; pass++) {
      let moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work >= workEnd) return 'stuck';
        const y = (cell / W) | 0;
        const x = cell % W;
        const g1 = grid.slice();
        g1[cell] = FILLED;
        const d1 = this.singleDirty(y, x);
        const s1 = this.propagate(g1, d1.rows, d1.cols);
        if (s1 === 'solved') {
          grid.set(g1);
          return 'solved';
        }
        const g2 = grid.slice();
        g2[cell] = EMPTY;
        const d2 = this.singleDirty(y, x);
        const s2 = this.propagate(g2, d2.rows, d2.cols);
        if (s2 === 'solved') {
          grid.set(g2);
          return 'solved';
        }
        if (s1 === 'contradiction' && s2 === 'contradiction')
          return 'contradiction';
        if (s1 === 'contradiction') {
          grid.set(g2);
          moved = true;
          continue;
        }
        if (s2 === 'contradiction') {
          grid.set(g1);
          moved = true;
          continue;
        }
        // Both trials stuck: fix the cells they agree on, then propagate.
        const rows = new Uint8Array(H);
        const cols = new Uint8Array(W);
        let any = false;
        for (let i = 0; i < grid.length; i++) {
          if (
            grid[i] === UNKNOWN &&
            g1[i] !== UNKNOWN &&
            g1[i] === g2[i]
          ) {
            grid[i] = g1[i];
            rows[(i / W) | 0] = 1;
            cols[i % W] = 1;
            any = true;
          }
        }
        if (any) {
          moved = true;
          const s = this.propagate(grid, rows, cols);
          if (s === 'solved') return 'solved';
          if (s === 'contradiction') return 'contradiction';
        }
      }
      if (!moved) return 'stuck';
    }
    return 'stuck';
  }

  dfs(
    grid: Int8Array,
    dirtyRows: Uint8Array,
    dirtyCols: Uint8Array,
  ): Int8Array | null {
    if (this.exhausted) return null;
    if (this.nodes >= this.nodeLimit || this.work >= this.workLimit) {
      this.exhausted = true;
      return null;
    }
    this.nodes++;
    if (this.depth >= MAX_DEPTH) return null;
    let status = this.propagate(grid, dirtyRows, dirtyCols);
    if (
      status === 'stuck' &&
      this.probeEnabled &&
      this.depth <= PROBE_MAX_DEPTH
    ) {
      status = this.probe(grid);
    }
    if (status === 'contradiction') return null;
    if (status === 'solved') return grid;
    // Remember the most-determined grid seen, for the fallback answer.
    let unk = 0;
    for (let i = 0; i < grid.length; i++)
      if (grid[i] === UNKNOWN) unk++;
    if (unk < this.bestUnknown) {
      this.bestUnknown = unk;
      this.best = grid.slice();
    }
    if (this.nodes >= this.nodeLimit || this.work >= this.workLimit) {
      this.exhausted = true;
      return null;
    }

    const { width: W, height: H, rows, cols } = this.puzzle;
    // Branch line: fewest unknown cells, ties broken by longest line,
    // rows before columns, lowest index first.
    let bestY = -1;
    let bestX = -1;
    let bestUnk = Infinity;
    let bestLen = -1;
    for (let y = 0; y < H; y++) {
      let n = 0;
      for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && (n < bestUnk || (n === bestUnk && W > bestLen))) {
        bestUnk = n;
        bestLen = W;
        bestY = y;
        bestX = -1;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
      if (n > 0 && (n < bestUnk || (n === bestUnk && H > bestLen))) {
        bestUnk = n;
        bestLen = H;
        bestY = -1;
        bestX = x;
      }
    }

    const isRow = bestY >= 0;
    const L = isRow ? W : H;
    const clue = isRow ? rows[bestY] : cols[bestX];
    const line = this.lineBuf.subarray(0, L);
    if (isRow) {
      for (let x = 0; x < W; x++) line[x] = grid[bestY * W + x];
    } else {
      for (let y = 0; y < H; y++) line[y] = grid[y * W + bestX];
    }

    this.depth++;
    try {
      // Branch over the line's placements when there are few of them.
      if (countLine(line, clue, COUNT_CAP) <= PATTERN_LIMIT) {
        const patterns = enumPatterns(line, clue, PATTERN_LIMIT);
        if (patterns !== null) {
          for (const pat of patterns) {
            const g = grid.slice();
            const rows = new Uint8Array(H);
            const cols = new Uint8Array(W);
            if (isRow) {
              rows[bestY] = 1;
              for (let x = 0; x < W; x++) {
                if (g[bestY * W + x] !== pat[x]) {
                  g[bestY * W + x] = pat[x];
                  cols[x] = 1;
                }
              }
            } else {
              cols[bestX] = 1;
              for (let y = 0; y < H; y++) {
                if (g[y * W + bestX] !== pat[y]) {
                  g[y * W + bestX] = pat[y];
                  rows[y] = 1;
                }
              }
            }
            const r = this.dfs(g, rows, cols);
            if (r) return r;
            if (this.exhausted) return null;
          }
          return null;
        }
      }
      // Otherwise branch on one cell of the line: filled first when the
      // line still needs at least half of its unknown cells filled.
      let cell = -1;
      if (isRow) {
        for (let x = 0; x < W; x++)
          if (grid[bestY * W + x] === UNKNOWN) {
            cell = bestY * W + x;
            break;
          }
      } else {
        for (let y = 0; y < H; y++)
          if (grid[y * W + bestX] === UNKNOWN) {
            cell = y * W + bestX;
            break;
          }
      }
      let need = 0;
      for (const b of clue) need += b;
      let known = 0;
      for (let i = 0; i < L; i++) if (line[i] === FILLED) known++;
      const order =
        (need - known) * 2 >= bestUnk ? [FILLED, EMPTY] : [EMPTY, FILLED];
      for (const v of order) {
        const g = grid.slice();
        g[cell] = v;
        const d = this.singleDirty((cell / W) | 0, cell % W);
        const r = this.dfs(g, d.rows, d.cols);
        if (r) return r;
        if (this.exhausted) return null;
      }
      return null;
    } finally {
      this.depth--;
    }
  }
}

function budgetsFor(area: number): {
  nodes: number;
  work: number;
  probe: boolean;
} {
  // The 60-70 puzzles leave ~99% of cells unknown after line solving and
  // probing (measured on the practice set), so exact search cannot finish
  // them in the wall budget; they get a small fixed budget so they cannot
  // eat the time the smaller puzzles need, and an easy draw can still
  // be caught. The smaller tiers get the work instead.
  if (area <= 600) return { nodes: 5000, work: 200000, probe: true };
  if (area <= 1200) return { nodes: 8000, work: 300000, probe: true };
  if (area <= 2500) return { nodes: 15000, work: 800000, probe: true };
  return { nodes: 2000, work: 100000, probe: false };
}

function solvePuzzle(puzzle: Puzzle): {
  grid: Int8Array;
  nodes: number;
  work: number;
  solved: boolean;
} {
  const { nodes, work, probe } = budgetsFor(puzzle.width * puzzle.height);
  const solver = new Solver(puzzle, nodes, work, probe);
  const grid = new Int8Array(puzzle.width * puzzle.height);
  const solved = solver.dfs(
    grid,
    new Uint8Array(puzzle.height).fill(1),
    new Uint8Array(puzzle.width).fill(1),
  );
  const out = solved ?? solver.best ?? grid;
  const res = out.slice();
  for (let i = 0; i < res.length; i++)
    if (res[i] === UNKNOWN) res[i] = EMPTY;
  return {
    grid: res,
    nodes: solver.nodes,
    work: solver.work,
    solved: solved !== null,
  };
}

function main(): void {
  const ids = readdirSync(INPUT_DIR).sort();
  const jobs = ids.map((id) => ({
    id,
    puzzle: parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8')),
  }));
  // Smallest first; output still goes to each instance's own directory.
  jobs.sort(
    (a, b) =>
      a.puzzle.width * a.puzzle.height - b.puzzle.width * b.puzzle.height,
  );
  for (const { id, puzzle } of jobs) {
    const { grid, nodes, work, solved } = solvePuzzle(puzzle);
    const lines: string[] = [];
    for (let y = 0; y < puzzle.height; y++) {
      let s = '';
      for (let x = 0; x < puzzle.width; x++)
        s += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
      lines.push(s);
    }
    mkdirSync(join(OUTPUT_DIR, id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, id, 'solution.txt'), lines.join('\n') + '\n');
    console.error(
      `${id} ${puzzle.width}x${puzzle.height} nodes=${nodes} work=${work} ${solved ? 'solved' : 'unsolved'}`,
    );
  }
}

main();
