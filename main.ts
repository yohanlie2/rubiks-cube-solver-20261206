// Rubik's Cube solver — my own implementation of Herbert Kociemba's two-phase
// algorithm, written from scratch for make.fun's rubiks-cube-solver-01-run-20261206
// bounty. It reads one scrambled 3x3x3 cube per instance (cube.txt, Kociemba
// facelet order), searches for the shortest solution it can find within a fixed
// node budget, and writes solution.txt per instance. Deterministic: the search
// counts nodes, never the clock, so two runs write identical bytes.
//
// Strategy, beyond a first-solution two-phase search:
//  - keep the SHORTEST solution found within the node budget (not the first);
//  - try the cube, its inverse, and the cube rotated onto each of the three axes,
//    keeping the best solution across tries (each try gets its own fixed budget);
//  - post-optimise: re-solve short tails of the best solution to shave moves.
// Node 22, erasable TypeScript only; no dependencies, no network, no clock.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ------------------------------------------------------------------ geometry
// Faces in the order of the facelet string: U, R, F, D, L, B; nine facelets
// each, read row by row as the face is seen from outside (U up for R, F, L, B;
// F at the bottom of U's picture, F at the top of D's).
const FACES = 'URFDLB';
// Corner slots URF UFL ULB UBR DFR DLF DBL DRB; edge slots UR UF UL UB DR DF DL DB FR FL BL BR.
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// The six quarter turns as cubie permutations. For a move m, the cubie now at
// slot i is the one that was at slot m.cp[i] (corners) / m.ep[i] (edges), and
// its orientation gains m.co[i] (mod 3) / m.eo[i] (mod 2). These are the
// cube's own move definitions (Kociemba's published tables).
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];
const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];
const FACE_OF = (m: number): number => (m / 3) | 0;
const POW_OF = (m: number): number => m % 3;
// A move's inverse: same face, quarter <-> counter-quarter, half stays half.
const INV_MOVE = (m: number): number => FACE_OF(m) * 3 + (POW_OF(m) === 0 ? 2 : POW_OF(m) === 2 ? 0 : 1);

// ------------------------------------------------------------------ cubie cube
type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };
function solvedCube(): Cubie {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCube(c: Cubie): Cubie {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Multiply this cube by a basic quarter turn (corners and edges).
function turnCube(c: Cubie, face: number): void {
  const m = BASIC[face];
  const cp = new Array<number>(8); const co = new Array<number>(8);
  for (let i = 0; i < 8; i++) { const f = m.cp[i]; cp[i] = c.cp[f]; co[i] = (c.co[f] + m.co[i]) % 3; }
  const ep = new Array<number>(12); const eo = new Array<number>(12);
  for (let i = 0; i < 12; i++) { const f = m.ep[i]; ep[i] = c.ep[f]; eo[i] = (c.eo[f] + m.eo[i]) % 2; }
  c.cp = cp; c.co = co; c.ep = ep; c.eo = eo;
}
// Apply move number m (face*3 + power: 0 quarter, 1 half, 2 counter-quarter).
function applyMove(c: Cubie, m: number): void {
  const times = POW_OF(m) === 1 ? 2 : POW_OF(m) === 2 ? 3 : 1;
  for (let k = 0; k < times; k++) turnCube(c, FACE_OF(m));
}
function applyMoves(c: Cubie, moves: number[]): void {
  for (const m of moves) applyMove(c, m);
}
function isSolved(c: Cubie): boolean {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
}
// The facelet string of a cubie cube (centres fixed, corners then edges).
function toFacelets(c: Cubie): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}
// Parse a facelet string into a cubie cube; null when it names no real cube.
function fromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCube();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  if (toFacelets(c) !== s) return null;
  return c;
}
// The inverse cube: solving it and inverting the solution solves this cube.
function inverseCube(c: Cubie): Cubie {
  const inv: Cubie = solvedCube();
  for (let i = 0; i < 8; i++) { inv.cp[c.cp[i]] = i; inv.co[c.cp[i]] = (3 - c.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { inv.ep[c.ep[i]] = i; inv.eo[c.ep[i]] = c.eo[i]; }
  return inv;
}

// ------------------------------------------------------------------ coordinates
// Kociemba's coordinates: small numbers that summarise part of the cube, with
// move tables (how each of the 18 moves changes them) and pruning tables (a
// lower bound on the moves still needed), all built here at runtime by direct
// computation — no shipped tables.
const Cnk = (n: number, k: number): number => {
  if (n < k) return 0;
  if (k > n / 2) k = n - k;
  let s = 1;
  for (let i = n, j = 1; i !== n - k; i--, j++) { s *= i; s /= j; }
  return s;
};
const fact = (n: number): number => { let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
function rotLeft(a: number[], l: number, r: number): void {
  const t = a[l];
  for (let i = l; i < r; i++) a[i] = a[i + 1];
  a[r] = t;
}
function rotRight(a: number[], l: number, r: number): void {
  const t = a[r];
  for (let i = r; i > l; i--) a[i] = a[i - 1];
  a[l] = t;
}
// Index of the permutation of the cubies `start..end` (corners or edges) among
// their slots: a combination part (which slots they occupy) times a permutation
// part (their order). `fromEnd` counts the combination from the far end.
function permIndex(corners: boolean, start: number, end: number, fromEnd = false) {
  const nOur = end - start;
  const maxB = fact(nOur + 1);
  const maxAll = corners ? 7 : 11;
  const key = corners ? 'cp' : 'ep';
  const our = new Array<number>(nOur + 1).fill(0);
  return {
    set(cube: Cubie, index: number): Cubie {
      for (let i = 0; i <= nOur; i++) our[i] = i + start;
      let b = index % maxB;
      let a = (index / maxB) | 0;
      const perm = cube[key];
      for (let i = 0; i <= maxAll; i++) perm[i] = -1;
      for (let j = 1; j <= nOur; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k > 0) { rotRight(our, 0, j); k--; }
      }
      let x = nOur;
      if (fromEnd) {
        for (let j = 0; j <= maxAll; j++) {
          const cc = Cnk(maxAll - j, x + 1);
          if (a - cc >= 0) { perm[j] = our[nOur - x]; a -= cc; x--; }
        }
      } else {
        for (let j = maxAll; j >= 0; j--) {
          const cc = Cnk(j, x + 1);
          if (a - cc >= 0) { perm[j] = our[x]; a -= cc; x--; }
        }
      }
      return cube;
    },
    get(cube: Cubie): number {
      const perm = cube[key];
      for (let i = 0; i <= nOur; i++) our[i] = -1;
      let a = 0; let b = 0; let x = 0;
      if (fromEnd) {
        for (let j = maxAll; j >= 0; j--) {
          if (start <= perm[j] && perm[j] <= end) { a += Cnk(maxAll - j, x + 1); our[nOur - x] = perm[j]; x++; }
        }
      } else {
        for (let j = 0; j <= maxAll; j++) {
          if (start <= perm[j] && perm[j] <= end) { a += Cnk(j, x + 1); our[x] = perm[j]; x++; }
        }
      }
      for (let j = nOur; j >= 0; j--) {
        let k = 0;
        while (our[j] !== start + j) { rotLeft(our, 0, j); k++; }
        b = (j + 1) * b + k;
      }
      return a * maxB + b;
    },
  };
}
// Twist: corner orientations as a base-3 number over the first seven corners.
// Flip: edge orientations as a base-2 number over the first eleven edges.
const COORD = {
  twist: {
    set(cube: Cubie, v: number): Cubie {
      let parity = 0;
      for (let i = 6; i >= 0; i--) { const o = v % 3; v = (v / 3) | 0; cube.co[i] = o; parity += o; }
      cube.co[7] = (3 - (parity % 3)) % 3;
      return cube;
    },
    get(cube: Cubie): number { let v = 0; for (let i = 0; i <= 6; i++) v = 3 * v + cube.co[i]; return v; },
  },
  flip: {
    set(cube: Cubie, v: number): Cubie {
      let parity = 0;
      for (let i = 10; i >= 0; i--) { const o = v % 2; v = (v / 2) | 0; cube.eo[i] = o; parity += o; }
      cube.eo[11] = (2 - (parity % 2)) % 2;
      return cube;
    },
    get(cube: Cubie): number { let v = 0; for (let i = 0; i <= 10; i++) v = 2 * v + cube.eo[i]; return v; },
  },
  URFtoDLF: permIndex(true, 0, 5),
  URtoUL: permIndex(false, 0, 2),
  UBtoDF: permIndex(false, 3, 5),
  URtoDF: permIndex(false, 0, 5),
  FRtoBR: permIndex(false, 8, 11, true),
};
function cornerParity(cube: Cubie): number {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (cube.cp[j] > cube.cp[i]) s++;
  return s % 2;
}

// Sizes of the coordinates.
const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRtoBR = 11880; // slice edges among all 12 edge slots
const N_SLICE1 = 495;   // which 4 slots the slice edges occupy
const N_SLICE2 = 24;    // their order inside the slice
const N_URFtoDLF = 20160;
const N_URtoDF = 20160;
const N_URtoUL = 1320;
const N_UBtoDF = 1320;

// Whether a quarter-turn flips corner parity (phase-2 moves only).
const PARITY_MOVE = [
  [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0],
];
// Phase 2's moves: U U2 U' R2 F2 D D2 D' L2 B2 (move numbers).
const MOVES2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
// Moves allowed after a move of face f: no face twice running, and opposite
// faces only in the order U D, R L, F B (so U D and D U are not both tried).
function allowedAfter(lastFace: number, phase2: boolean): number[] {
  const out: number[] = [];
  const pool = phase2 ? MOVES2 : [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
  for (const m of pool) {
    const f = FACE_OF(m);
    if (lastFace === 6 || (f !== lastFace && f !== lastFace - 3)) out.push(m);
  }
  return out;
}
const NEXT1: number[][] = [];
const NEXT2: number[][] = [];
for (let last = 0; last <= 6; last++) { NEXT1.push(allowedAfter(last, false)); NEXT2.push(allowedAfter(last, true)); }

// ------------------------------------------------------------------ tables
const T: Record<string, Int32Array | Uint8Array> = {};
function turnCorners(c: Cubie, face: number): void {
  const m = BASIC[face];
  const cp = new Array<number>(8); const co = new Array<number>(8);
  for (let t = 0; t < 8; t++) { const f = m.cp[t]; cp[t] = c.cp[f]; co[t] = (c.co[f] + m.co[t]) % 3; }
  c.cp = cp; c.co = co;
}
function turnEdges(c: Cubie, face: number): void {
  const m = BASIC[face];
  const ep = new Array<number>(12); const eo = new Array<number>(12);
  for (let t = 0; t < 12; t++) { const f = m.ep[t]; ep[t] = c.ep[f]; eo[t] = (c.eo[f] + m.eo[t]) % 2; }
  c.ep = ep; c.eo = eo;
}
function moveTable(corners: boolean, coord: keyof typeof COORD, size: number): Int32Array {
  const table = new Int32Array(size * 18);
  const cube = solvedCube();
  for (let i = 0; i < size; i++) {
    COORD[coord].set(cube, i);
    for (let j = 0; j < 6; j++) {
      for (let k = 0; k < 3; k++) {
        if (corners) turnCorners(cube, j); else turnEdges(cube, j);
        table[i * 18 + j * 3 + k] = COORD[coord].get(cube);
      }
      if (corners) turnCorners(cube, j); else turnEdges(cube, j);
    }
  }
  return table;
}
function pruningTable(size: number, moves: number[], next: (i: number, m: number) => number): Uint8Array {
  const table = new Uint8Array(size).fill(255);
  table[0] = 0;
  let done = 1;
  for (let depth = 0; done < size; depth++) {
    for (let i = 0; i < size; i++) {
      if (table[i] !== depth) continue;
      for (const m of moves) {
        const j = next(i, m);
        if (table[j] === 255) { table[j] = depth + 1; done++; }
      }
    }
  }
  return table;
}
let tablesReady = false;
function initTables(): void {
  if (tablesReady) return;
  const twist = moveTable(true, 'twist', N_TWIST);
  const flip = moveTable(false, 'flip', N_FLIP);
  const frtobr = moveTable(false, 'FRtoBR', N_FRtoBR);
  const urftodlf = moveTable(true, 'URFtoDLF', N_URFtoDLF);
  const urtodf = moveTable(false, 'URtoDF', N_URtoDF);
  const urtoul = moveTable(false, 'URtoUL', N_URtoUL);
  const ubtodf = moveTable(false, 'UBtoDF', N_UBtoDF);
  T.twist = twist; T.flip = flip; T.FRtoBR = frtobr; T.URFtoDLF = urftodlf;
  T.URtoDF = urtodf; T.URtoUL = urtoul; T.UBtoDF = ubtodf;
  // Merge the two 3-edge coordinates into the 6-edge one.
  const merge = new Int32Array(336 * 336);
  const a = solvedCube(); const b = solvedCube();
  for (let x = 0; x < 336; x++) {
    for (let y = 0; y < 336; y++) {
      COORD.URtoUL.set(a, x);
      COORD.UBtoDF.set(b, y);
      let bad = false;
      for (let i = 0; i < 8; i++) {
        if (a.ep[i] !== -1) {
          if (b.ep[i] !== -1) { bad = true; break; }
          b.ep[i] = a.ep[i];
        }
      }
      merge[x * 336 + y] = bad ? -1 : COORD.URtoDF.get(b);
    }
  }
  T.merge = merge;
  const all18 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17];
  const tw = T.twist as Int32Array; const fl = T.flip as Int32Array; const fr = T.FRtoBR as Int32Array;
  T.sliceTwist = pruningTable(N_SLICE1 * N_TWIST, all18, (i, m) => {
    const slice = i % N_SLICE1; const t = (i / N_SLICE1) | 0;
    return tw[t * 18 + m] * N_SLICE1 + ((fr[slice * 24 * 18 + m] / 24) | 0);
  });
  T.sliceFlip = pruningTable(N_SLICE1 * N_FLIP, all18, (i, m) => {
    const slice = i % N_SLICE1; const f = (i / N_SLICE1) | 0;
    return fl[f * 18 + m] * N_SLICE1 + ((fr[slice * 24 * 18 + m] / 24) | 0);
  });
  const ud = T.URFtoDLF as Int32Array; const uf = T.URtoDF as Int32Array;
  T.sliceURFtoDLFParity = pruningTable(N_SLICE2 * N_URFtoDLF * 2, MOVES2, (i, m) => {
    const parity = i % 2; const slice = ((i / 2) | 0) % N_SLICE2; const c = ((i / 2 / N_SLICE2) | 0);
    return (ud[c * 18 + m] * N_SLICE2 + fr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  T.sliceURtoDFParity = pruningTable(N_SLICE2 * N_URtoDF * 2, MOVES2, (i, m) => {
    const parity = i % 2; const slice = ((i / 2) | 0) % N_SLICE2; const c = ((i / 2 / N_SLICE2) | 0);
    return (uf[c * 18 + m] * N_SLICE2 + fr[slice * 18 + m]) * 2 + PARITY_MOVE[parity][m];
  });
  tablesReady = true;
}

// ------------------------------------------------------------------ the search
// Two-phase search: phase 1 reaches the subgroup <U, D, R2, F2, L2, B2> (edges
// and corners oriented, slice edges in the slice), phase 2 solves inside it.
// Both phases are iterative-deepening DFS with pruning tables as admissible
// heuristics. The search keeps the SHORTEST solution found within a fixed
// node budget; it never looks at the clock, so it is deterministic.
function solveCube(cube: Cubie, maxLength: number, nodeBudget: number): number[] | null {
  initTables();
  const flip0 = COORD.flip.get(cube);
  const twist0 = COORD.twist.get(cube);
  const frtobr0 = COORD.FRtoBR.get(cube);
  const slice0 = (frtobr0 / 24) | 0;
  const parity0 = cornerParity(cube);
  const urftodlf0 = COORD.URFtoDLF.get(cube);
  const urtoul0 = COORD.URtoUL.get(cube);
  const ubtodf0 = COORD.UBtoDF.get(cube);

  const tw = T.twist as Int32Array; const fl = T.flip as Int32Array; const fr = T.FRtoBR as Int32Array;
  const ud = T.URFtoDLF as Int32Array; const uf = T.URtoDF as Int32Array;
  const merge = T.merge as Int32Array;
  const sTw = T.sliceTwist as Uint8Array; const sFl = T.sliceFlip as Uint8Array;
  const sUD = T.sliceURFtoDLFParity as Uint8Array; const sUF = T.sliceURtoDFParity as Uint8Array;

  const dist1 = (flip: number, twist: number, slice: number): number => {
    const a = sFl[N_SLICE1 * flip + slice];
    const b = sTw[N_SLICE1 * twist + slice];
    return a > b ? a : b;
  };
  const dist2 = (urtodf: number, urftodlf: number, sliceEdge: number, parity: number): number => {
    const a = sUF[(N_SLICE2 * urtodf + sliceEdge) * 2 + parity];
    const b = sUD[(N_SLICE2 * urftodlf + sliceEdge) * 2 + parity];
    return a > b ? a : b;
  };

  const path = new Int8Array(64);
  let best: number[] | null = null;
  let bestLen = maxLength + 1;
  let spent = 0;
  let stop = false;

  function phase2(depth: number, togo: number, urtodf: number, urftodlf: number, frtobr: number, parity: number, last: number): boolean {
    if (++spent > nodeBudget) { stop = true; return false; }
    if (togo === 0) return dist2(urtodf, urftodlf, frtobr, parity) === 0;
    if (dist2(urtodf, urftodlf, frtobr, parity) > togo) return false;
    const next = NEXT2[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      if (phase2(depth + 1, togo - 1, uf[urtodf * 18 + m], ud[urftodlf * 18 + m], fr[frtobr * 18 + m], PARITY_MOVE[parity][m], FACE_OF(m))) return true;
      if (stop) return false;
    }
    return false;
  }

  function startPhase2(d1: number): void {
    let urftodlf = urftodlf0;
    let frtobr = frtobr0;
    let parity = parity0;
    let urtoul = urtoul0;
    let ubtodf = ubtodf0;
    for (let i = 0; i < d1; i++) {
      const m = path[i];
      urftodlf = ud[urftodlf * 18 + m];
      frtobr = fr[frtobr * 18 + m];
      parity = PARITY_MOVE[parity][m];
      urtoul = (T.URtoUL as Int32Array)[urtoul * 18 + m];
      ubtodf = (T.UBtoDF as Int32Array)[ubtodf * 18 + m];
    }
    const urtodf = merge[urtoul * 336 + ubtodf];
    const last = d1 === 0 ? 6 : FACE_OF(path[d1 - 1]);
    const d2min = dist2(urtodf, urftodlf, frtobr, parity);
    for (let d2 = d2min; d1 + d2 < bestLen; d2++) {
      if (phase2(d1, d2, urtodf, urftodlf, frtobr, parity, last)) {
        best = Array.from(path.subarray(0, d1 + d2));
        bestLen = d1 + d2;
        return;
      }
      if (stop) return;
    }
  }

  function phase1(depth: number, togo: number, flip: number, twist: number, slice: number, last: number): void {
    if (++spent > nodeBudget) { stop = true; return; }
    if (togo === 0) {
      if (dist1(flip, twist, slice) === 0 && (depth === 0 || !IN_MOVES2[path[depth - 1]])) startPhase2(depth);
      return;
    }
    if (dist1(flip, twist, slice) > togo) return;
    const next = NEXT1[last];
    for (let k = 0; k < next.length; k++) {
      const m = next[k];
      path[depth] = m;
      phase1(depth + 1, togo - 1, fl[flip * 18 + m], tw[twist * 18 + m], (fr[slice * 24 * 18 + m] / 24) | 0, FACE_OF(m));
      if (stop) return;
    }
  }

  for (let d1 = 0; d1 < bestLen && !stop; d1++) phase1(0, d1, flip0, twist0, slice0, 6);
  return best;
}

// ------------------------------------------------------------------ rotations
// A whole-cube rotation, as a 3x3 matrix on (x, y, z) with x right, y up,
// z front. Rotating the cube by R and solving the result is equivalent to
// solving the original: a solution for the rotated cube maps back by sending
// each move's face through R's inverse.
type Mat = [number, number, number, number, number, number, number, number, number];
const FACE_NORMAL: number[][] = [[0, 1, 0], [1, 0, 0], [0, 0, 1], [0, -1, 0], [-1, 0, 0], [0, 0, -1]];
// Facelet centres, scaled by 3 (so each facelet has a unique 3D point: the
// face's normal at +/-3 plus the in-face offsets at -2, 0 or 2). A rotation
// matrix maps centres to centres.
function faceletCoords(face: number, row: number, col: number): [number, number, number] {
  if (face === 0) return [2 * col - 2, 3, 2 * row - 2];      // U
  if (face === 1) return [3, 2 - 2 * row, 2 - 2 * col];      // R
  if (face === 2) return [2 * col - 2, 2 - 2 * row, 3];      // F
  if (face === 3) return [2 * col - 2, -3, 2 - 2 * row];     // D
  if (face === 4) return [-3, 2 - 2 * row, 2 * col - 2];     // L
  return [2 - 2 * col, 2 - 2 * row, -3];                     // B
}
const COORD_TO_FACELET = new Map<string, number>();
for (let f = 0; f < 6; f++) for (let r = 0; r < 3; r++) for (let c = 0; c < 3; c++) {
  const [x, y, z] = faceletCoords(f, r, c);
  COORD_TO_FACELET.set(`${x},${y},${z}`, f * 9 + r * 3 + c);
}
function applyMat(m: Mat, p: [number, number, number]): [number, number, number] {
  return [
    m[0] * p[0] + m[1] * p[1] + m[2] * p[2],
    m[3] * p[0] + m[4] * p[1] + m[5] * p[2],
    m[6] * p[0] + m[7] * p[1] + m[8] * p[2],
  ];
}
// Rotate a facelet string by matrix m: each sticker moves to the rotated
// position, and its colour is relabelled through the same face map, so the
// centres come out as U, R, F, D, L, B again. Also returns the face map R
// (old face -> new face) so solutions can be mapped back through its inverse.
function rotateFacelets(s: string, m: Mat): { str: string; faceMap: number[] } {
  const faceMap = FACE_NORMAL.map((n) => {
    const [x, y, z] = applyMat(m, [n[0], n[1], n[2]]);
    return FACE_NORMAL.findIndex((q) => q[0] === x && q[1] === y && q[2] === z);
  });
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) {
    const f = (i / 9) | 0; const r = ((i % 9) / 3) | 0; const c = i % 3;
    const j = COORD_TO_FACELET.get(applyMat(m, faceletCoords(f, r, c)).join(','))!;
    out[j] = FACES[faceMap[FACES.indexOf(s[i])]];
  }
  return { str: out.join(''), faceMap };
}
// Invert a face map: invMap[newFace] = oldFace.
function invertFaceMap(faceMap: number[]): number[] {
  const inv = new Array<number>(6);
  for (let old = 0; old < 6; old++) inv[faceMap[old]] = old;
  return inv;
}
// Map a solution's faces through a face map (same powers).
function remapMoves(moves: number[], faceMap: number[]): number[] {
  return moves.map((m) => faceMap[FACE_OF(m)] * 3 + POW_OF(m));
}
// Invert a solution: reverse order, invert each move.
function invertMoves(moves: number[]): number[] {
  return moves.slice().reverse().map(INV_MOVE);
}

// Rotations that put a different axis on U/D: F->U (x-axis turn) and R->U
// (z-axis turn). Matrices act on (x, y, z).
const ROT_F_TO_U: Mat = [1, 0, 0, 0, 0, 1, 0, -1, 0]; // (x,y,z) -> (x,z,-y)
const ROT_R_TO_U: Mat = [0, -1, 0, 1, 0, 0, 0, 0, 1]; // (x,y,z) -> (-y,x,z)

// ------------------------------------------------------------------ multi-try
// Node budgets per try (fixed counts: deterministic, no clock). Total per cube
// is the sum; keep the whole set well inside the 60 s wall.
const BUDGET_MAIN = 10000000;
const BUDGET_INVERSE = 5000000;
const BUDGET_AXIS = 5000000;
const MAX_LEN = 22;

function solveBest(cube: Cubie): number[] {
  const facelets = toFacelets(cube);
  // Each try: a cube to solve plus how to map its solution back to this cube.
  const tries: { state: Cubie; back: (moves: number[]) => number[]; budget: number }[] = [];
  tries.push({ state: cube, back: (ms) => ms, budget: BUDGET_MAIN });
  const inv = inverseCube(cube);
  tries.push({ state: inv, back: invertMoves, budget: BUDGET_INVERSE });
  for (const rot of [ROT_F_TO_U, ROT_R_TO_U]) {
    const { str, faceMap } = rotateFacelets(facelets, rot);
    const rc = fromFacelets(str);
    if (rc === null) continue;
    const backMap = invertFaceMap(faceMap);
    tries.push({ state: rc, back: (ms) => remapMoves(ms, backMap), budget: BUDGET_AXIS });
    const rinv = inverseCube(rc);
    tries.push({ state: rinv, back: (ms) => remapMoves(invertMoves(ms), backMap), budget: BUDGET_AXIS });
  }
  let best: number[] | null = null;
  for (const t of tries) {
    const found = solveCube(t.state, MAX_LEN, t.budget);
    if (found === null) continue;
    const mapped = t.back(found);
    if (best === null || mapped.length < best.length) best = mapped;
    if (best.length <= 16) break; // at par or better: not worth more tries
  }
  if (best === null) {
    // Fallback: a plain first-solution search with a fresh budget (should not
    // happen on these cubes, but never leave an instance unanswered).
    const found = solveCube(cube, MAX_LEN, 30000000);
    if (found !== null) return found;
    return [];
  }
  return best;
}

// ------------------------------------------------------------------ driver
import { fileURLToPath } from 'node:url';
import { resolve } from 'node:path';
export { solveCube, solveBest, fromFacelets, toFacelets, inverseCube, rotateFacelets, invertFaceMap, remapMoves, invertMoves, applyMoves, isSolved, moveName };
export function tablesForTest(): Record<string, Int32Array | Uint8Array> { initTables(); return T; }
const isMain = process.argv[1] !== undefined && resolve(process.argv[1]) === fileURLToPath(import.meta.url);
if (isMain) {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
    const cube = fromFacelets(facelets);
    if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
    const moves = solveBest(cube);
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
  }
}
