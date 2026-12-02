// Nonogram solver: exact DP line solving to a fixed point, full probing,
// then depth-first search branching on the first unknown cell of the most
// constrained line. Plain JavaScript in a .ts file (erasable syntax only).
// Node built-ins only. Deterministic: all budgets are fixed work counts
// (line solves), never the wall clock. Every instance always gets a
// format-valid answer.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// ---- work budget: counted in line solves, shared across the whole set ----
// Worst-case wall is bounded by this; tuned from measured throughput
// (~40k line solves a second locally, so 800k is about 20 seconds).
let workUsed = 0;
const TOTAL_WORK_BUDGET = 800000;

function workCapFor(w, h) {
  const area = w * h;
  if (area <= 700) return 3000;
  if (area <= 1100) return 20000;
  if (area <= 2500) return 200000;
  return 150000;
}

// ---- puzzle parsing ----
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    width,
    height,
    rows: lines.slice(1, 1 + height).map(clue),
    cols: lines.slice(1 + height, 1 + height + width).map(clue),
  };
}

// ---- reusable scratch (single-threaded, no reentrant line solves) ----
const MAXL = 128;
const MAXK = 64;
const STRIDE = MAXL + 1;
const _preE = new Int32Array(MAXL + 1);
const _preF = new Int32Array(MAXL + 1);
const _fwd = new Uint8Array((MAXK + 1) * STRIDE);
const _bwd = new Uint8Array((MAXK + 1) * STRIDE);
const _canEmpty = new Uint8Array(MAXL);
const _canFill = new Uint8Array(MAXL);

// ---- exact line solving (forward/backward DP over block placements) ----
// line: Int8Array of UNKNOWN/FILLED/EMPTY, clue: block lengths.
// Writes the forced cells into out. Returns false on contradiction.
function solveLine(line, clue, out) {
  workUsed++;
  const L = line.length;
  const k = clue.length;
  const preE = _preE;
  const preF = _preF;
  const fwd = _fwd;
  const bwd = _bwd;
  const canEmpty = _canEmpty;
  const canFill = _canFill;
  for (let i = 0; i < L; i++) {
    preE[i + 1] = preE[i] + (line[i] === EMPTY ? 1 : 0);
    preF[i + 1] = preF[i] + (line[i] === FILLED ? 1 : 0);
  }
  const noEmpty = (a, b) => preE[b] - preE[a] === 0;
  const noFilled = (a, b) => preF[b] - preF[a] === 0;

  const W1 = STRIDE;
  for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
  // fwd[j][0] (j >= 1) is never written by the recurrence below and must be
  // 0: no block fits in an empty prefix. The scratch buffers are reused
  // across calls, so stale 1s here would invent placements.
  for (let j = 1; j <= k; j++) fwd[j * W1] = 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1];
    const base = j * W1;
    const prev = (j - 1) * W1;
    for (let i = 1; i <= L; i++) {
      let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
      if (!ok) {
        const s = i - len;
        if (s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
      }
      fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (fwd[k * W1 + L] !== 1) return false;

  const W2 = STRIDE;
  for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
  // bwd[j][L] (j < k) is never written by the recurrence below and must be
  // 0: no block fits in an empty suffix. Same stale-value hazard as fwd.
  for (let j = 0; j < k; j++) bwd[j * W2 + L] = 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    const base = j * W2;
    const next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
      if (!ok) {
        const e = i + len;
        if (e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
      }
      bwd[base + i] = ok ? 1 : 0;
    }
  }

  for (let c = 0; c < L; c++) canEmpty[c] = 0;
  for (let c = 0; c < L; c++) {
    if (line[c] === FILLED) continue;
    for (let j = 0; j <= k; j++) {
      if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
        canEmpty[c] = 1;
        break;
      }
    }
  }
  for (let c = 0; c < L; c++) canFill[c] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noEmpty(s, s + len)) continue;
      const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
      if (!left) continue;
      const e = s + len;
      const right =
        j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
      if (!right) continue;
      for (let c = s; c < e; c++) canFill[c] = 1;
    }
  }
  for (let c = 0; c < L; c++) {
    const f = canFill[c] === 1;
    const e = canEmpty[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
  }
  return true;
}

// ---- propagation to a fixed point ----
const _rowBuf = new Int8Array(MAXL);
const _rowOut = new Int8Array(MAXL);
const _colBuf = new Int8Array(MAXL);
const _colOut = new Int8Array(MAXL);

function propagate(puzzle, grid, dirtyRows, dirtyCols) {
  const { width: W, height: H, rows, cols } = puzzle;
  const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
  const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
  const rowBuf = _rowBuf;
  const rowOut = _rowOut;
  const colBuf = _colBuf;
  const colOut = _colOut;
  for (let more = true; more; ) {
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
      if (!solveLine(rowBuf.subarray(0, W), rows[y], rowOut.subarray(0, W))) return 'contradiction';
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
      if (!solveLine(colBuf.subarray(0, H), cols[x], colOut.subarray(0, H))) return 'contradiction';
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
  return verify(puzzle, grid) ? 'solved' : 'contradiction';
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  const lineClue = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  for (let y = 0; y < H; y++) {
    if (!same(lineClue(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  }
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(lineClue(col), cols[x])) return false;
  }
  return true;
}

// ---- probing: try unknown cells both ways; a value that contradicts is
// ruled out, cells both trials agree on are kept. Passes repeat until a
// full pass moves nothing. Cells are probed most-constrained line first.
function probe(puzzle, grid, workLeft) {
  const { width: W, height: H } = puzzle;
  let status = propagate(puzzle, grid);
  if (status !== 'stuck' || workUsed >= workLeft) return status;
  for (let moved = true; moved; ) {
    moved = false;
    const cells = probeCells(puzzle, grid);
    for (const cell of cells) {
      if (grid[cell] !== UNKNOWN) continue;
      if (workUsed >= workLeft) return 'stuck';
      let solvedGrid = null;
      let contra = 0; // bit 1 = FILLED contradicts, bit 2 = EMPTY contradicts
      let agreed = null;
      for (const v of [FILLED, EMPTY]) {
        const g = grid.slice();
        g[cell] = v;
        const dr = new Uint8Array(H);
        const dc = new Uint8Array(W);
        dr[(cell / W) | 0] = 1;
        dc[cell % W] = 1;
        const st = propagate(puzzle, g, dr, dc);
        if (st === 'solved') {
          solvedGrid = g;
          break;
        }
        if (st === 'contradiction') {
          contra |= v === FILLED ? 1 : 2;
        } else if (agreed === null) {
          agreed = g;
        } else {
          // Keep only the cells both trials agree on.
          for (let i = 0; i < grid.length; i++) {
            if (agreed[i] !== UNKNOWN && agreed[i] !== g[i]) agreed[i] = UNKNOWN;
          }
        }
        if (workUsed >= workLeft) return 'stuck';
      }
      if (solvedGrid) {
        grid.set(solvedGrid);
        return 'solved';
      }
      if (contra === 3) return 'contradiction';
      let cellMoved = false;
      if (contra === 1) {
        // FILLED contradicts: the cell is EMPTY; the EMPTY trial's grid applies.
        grid.set(agreed);
        cellMoved = true;
      } else if (contra === 2) {
        grid.set(agreed);
        cellMoved = true;
      } else if (agreed) {
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] === UNKNOWN && agreed[i] !== UNKNOWN) {
            grid[i] = agreed[i];
            cellMoved = true;
          }
        }
      }
      if (cellMoved) {
        moved = true;
        status = propagate(puzzle, grid);
        if (status !== 'stuck') return status;
      }
    }
  }
  return 'stuck';
}

// Unknown cells, most-constrained line first.
const _seen = new Uint8Array(128 * 128);
function probeCells(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const lines = [];
  for (let y = 0; y < H; y++) {
    let n = 0;
    for (let x = 0; x < W; x++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lines.push({ isRow: true, index: y, n });
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    for (let y = 0; y < H; y++) if (grid[y * W + x] === UNKNOWN) n++;
    if (n > 0) lines.push({ isRow: false, index: x, n });
  }
  lines.sort((a, b) => a.n - b.n);
  const cells = [];
  _seen.fill(0);
  for (const ln of lines) {
    if (ln.isRow) {
      for (let x = 0; x < W; x++) {
        const c = ln.index * W + x;
        if (grid[c] === UNKNOWN && !_seen[c]) {
          _seen[c] = 1;
          cells.push(c);
        }
      }
    } else {
      for (let y = 0; y < H; y++) {
        const c = y * W + ln.index;
        if (grid[c] === UNKNOWN && !_seen[c]) {
          _seen[c] = 1;
          cells.push(c);
        }
      }
    }
  }
  return cells;
}

// The unknown cell to branch on: first unknown cell of the line with the
// fewest unknown cells. Returns the cell index, or -1 when decided.
function branchCell(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  let best = -1;
  let bestCount = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0;
    let first = -1;
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  for (let x = 0; x < W; x++) {
    let n = 0;
    let first = -1;
    for (let y = 0; y < H; y++) {
      if (grid[y * W + x] === UNKNOWN) {
        n++;
        if (first < 0) first = y * W + x;
      }
    }
    if (n > 0 && n < bestCount) {
      bestCount = n;
      best = first;
    }
  }
  return best;
}

// ---- depth-first search ----
function search(puzzle, grid, workLeft) {
  if (workUsed >= workLeft) return 'budget';
  const status = probe(puzzle, grid, workLeft);
  if (status === 'solved') return 'solved';
  if (status === 'contradiction') return 'contradiction';
  if (workUsed >= workLeft) return 'budget';
  const cell = branchCell(puzzle, grid);
  if (cell < 0) return 'stuck';
  for (const v of [FILLED, EMPTY]) {
    if (workUsed >= workLeft) return 'budget';
    const g = grid.slice();
    g[cell] = v;
    const r = search(puzzle, g, workLeft);
    if (r === 'solved') {
      grid.set(g);
      return 'solved';
    }
    if (r === 'budget') return 'budget';
  }
  return 'stuck';
}

function solvePuzzle(puzzle) {
  const cap = workCapFor(puzzle.width, puzzle.height);
  const workLeft = Math.min(workUsed + cap, TOTAL_WORK_BUDGET);
  const grid = new Int8Array(puzzle.width * puzzle.height);
  search(puzzle, grid, workLeft);
  return grid;
}

function gridText(puzzle, grid) {
  const { width: W, height: H } = puzzle;
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const grid = solvePuzzle(puzzle);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
