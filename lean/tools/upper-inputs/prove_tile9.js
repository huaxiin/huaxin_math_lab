#!/usr/bin/env node
"use strict";

/*
 * Exact, self-contained finite certificate for a 4 by 9 tile.
 *
 * A cell is numbered x + 4*y, with 0 <= x < 4 and 0 <= y < 9.  The
 * certificate is rebuilt rather than read from a large data file:
 *
 *   1. B explicitly replies to at most the first four M moves in this tile;
 *   2. at a leaf it finds a pairing of EVERY remaining empty cell;
 *   3. every B-free local target contains both ends of one pair.
 *
 * The cover targets are the nine horizontal 4-sets, the twelve diagonal
 * 4-sets crossing all four columns, and in each column the common core
 * rows 2..6.  That five-cell core is contained in every length-seven
 * vertical window in a height-nine tile.  Thus blocking all cover targets
 * in every tile suffices globally: each seven-window contains a cover
 * target in at least one tile of the strip.
 *
 * The explicit opening has depth at most four. Play beyond a leaf is
 * covered by a checked pairing. The verifier at the end quantifies every
 * legal M move at every explicit level.
 */

const WIDTH = 4;
const HEIGHT = 9;
const CELLS = WIDTH * HEIGHT;
const MAX_EXPLICIT_BREAKER_MOVES = 4;

function cell(x, y) {
  return x + WIDTH * y;
}

function coord(v) {
  return `(${v % WIDTH},${Math.floor(v / WIDTH)})`;
}

const CELL_BIT = Array.from({ length: CELLS }, (_, v) => 1n << BigInt(v));
const ALL = (1n << BigInt(CELLS)) - 1n;

function maskOf(cells) {
  return cells.reduce((mask, v) => mask | CELL_BIT[v], 0n);
}

function bits(mask) {
  const answer = [];
  for (let v = 0; v < CELLS; v += 1) {
    if ((mask & CELL_BIT[v]) !== 0n) answer.push(v);
  }
  return answer;
}

function popcount(mask) {
  let n = 0;
  while (mask !== 0n) {
    mask &= mask - 1n;
    n += 1;
  }
  return n;
}

function makeTarget(name, cells) {
  return { name, cells, mask: maskOf(cells) };
}

const HORIZONTAL = [];
const DIAGONAL = [];
const VERTICAL_SEVEN = [];
const VERTICAL_CORE = [];

for (let y = 0; y < HEIGHT; y += 1) {
  HORIZONTAL.push(makeTarget(`H${y}`, Array.from({ length: WIDTH }, (_, x) => cell(x, y))));
}
for (let y = 0; y <= HEIGHT - WIDTH; y += 1) {
  DIAGONAL.push(makeTarget(`D+${y}`, Array.from({ length: WIDTH }, (_, x) => cell(x, y + x))));
  DIAGONAL.push(makeTarget(`D-${y}`, Array.from({ length: WIDTH }, (_, x) => cell(x, y + WIDTH - 1 - x))));
}
for (let x = 0; x < WIDTH; x += 1) {
  for (let y = 0; y <= HEIGHT - 7; y += 1) {
    VERTICAL_SEVEN.push(makeTarget(`V${x},${y}`, Array.from({ length: 7 }, (_, j) => cell(x, y + j))));
  }
  // For h=9 every seven-window in this column contains rows 2,3,4,5,6.
  VERTICAL_CORE.push(makeTarget(`C${x}`, Array.from({ length: 5 }, (_, y) => cell(x, y + 2))));
}

// These are enough for the final pairing continuation.
const COVER_TARGETS = [...HORIZONTAL, ...DIAGONAL, ...VERTICAL_CORE];
// These are the actual possible Maker wins, not merely the reduced cores.
const WIN_TARGETS = [...HORIZONTAL, ...DIAGONAL, ...VERTICAL_SEVEN];

if (COVER_TARGETS.length !== 25 || WIN_TARGETS.length !== 33) {
  throw new Error("unexpected target count");
}

const TARGET_BIT = COVER_TARGETS.map((_, i) => 1n << BigInt(i));
const TARGETS_BY_CELL = Array.from({ length: CELLS }, () => []);
for (let t = 0; t < COVER_TARGETS.length; t += 1) {
  for (const v of COVER_TARGETS[t].cells) TARGETS_BY_CELL[v].push(t);
}

function makerHasWon(maker) {
  return WIN_TARGETS.some((target) => (maker & target.mask) === target.mask);
}

function freeCells(maker, breaker) {
  return bits(ALL & ~(maker | breaker));
}

function stateKey(maker, breaker) {
  return `${maker.toString(36)}/${breaker.toString(36)}`;
}

function invariant(maker, breaker, where) {
  if ((maker & breaker) !== 0n) throw new Error(`${where}: M and B overlap`);
  if (((maker | breaker) & ~ALL) !== 0n) throw new Error(`${where}: cell out of range`);
}

/* A pair may protect all cover targets that contain both of its endpoints. */
const PAIR_EDGES = [];
const PAIRS_IN_TARGET = Array.from({ length: COVER_TARGETS.length }, () => []);
for (let a = 0; a < CELLS; a += 1) {
  for (let b = a + 1; b < CELLS; b += 1) {
    const pairMask = CELL_BIT[a] | CELL_BIT[b];
    let covers = 0n;
    for (let t = 0; t < COVER_TARGETS.length; t += 1) {
      if ((pairMask & COVER_TARGETS[t].mask) === pairMask) covers |= TARGET_BIT[t];
    }
    if (covers === 0n) continue;
    const edge = { a, b, mask: pairMask, covers };
    const index = PAIR_EDGES.length;
    PAIR_EDGES.push(edge);
    for (let t = 0; t < COVER_TARGETS.length; t += 1) {
      if ((covers & TARGET_BIT[t]) !== 0n) PAIRS_IN_TARGET[t].push(index);
    }
  }
}

function liveCoverTargets(breaker) {
  let live = 0n;
  for (let t = 0; t < COVER_TARGETS.length; t += 1) {
    if ((breaker & COVER_TARGETS[t].mask) === 0n) live |= TARGET_BIT[t];
  }
  return live;
}

/*
 * Find a matching of empty cells which hits every B-free cover target.
 * It is an exact branch-and-bound search: choose an uncovered target with
 * the fewest usable pairs, then branch over all of those pairs.  On success
 * arbitrary pairs are added for unused empty cells, so the result partitions
 * the entire set of empty cells (the requirement for the pairing strategy).
 */
const PAIR_CACHE = new Map();
const pairStats = { calls: 0, branches: 0, hits: 0 };

function findPairing(maker, breaker) {
  invariant(maker, breaker, "findPairing");
  if (makerHasWon(maker)) return null;

  const key = stateKey(maker, breaker);
  if (PAIR_CACHE.has(key)) {
    pairStats.hits += 1;
    return PAIR_CACHE.get(key);
  }
  pairStats.calls += 1;

  const free = ALL & ~(maker | breaker);
  const active = liveCoverTargets(breaker);
  const memo = new Map();

  function search(hit, used, chosen) {
    const missing = active & ~hit;
    if (missing === 0n) {
      const pairs = chosen.slice();
      const leftovers = bits(free & ~used);
      if (leftovers.length % 2 !== 0) return null;
      for (let i = 0; i < leftovers.length; i += 2) pairs.push([leftovers[i], leftovers[i + 1]]);
      return pairs;
    }

    const memoKey = `${hit.toString(36)}:${used.toString(36)}`;
    if (memo.has(memoKey)) return null;

    let target = -1;
    let candidates = null;
    for (let t = 0; t < COVER_TARGETS.length; t += 1) {
      if ((missing & TARGET_BIT[t]) === 0n) continue;
      const here = [];
      for (const edgeIndex of PAIRS_IN_TARGET[t]) {
        const edge = PAIR_EDGES[edgeIndex];
        if ((edge.mask & free) !== edge.mask || (edge.mask & used) !== 0n) continue;
        here.push(edge);
      }
      if (here.length === 0) {
        memo.set(memoKey, true);
        return null;
      }
      if (candidates === null || here.length < candidates.length) {
        target = t;
        candidates = here;
        if (here.length === 1) break;
      }
    }
    if (target < 0 || candidates === null) throw new Error("matching target selection failed");

    // Prefer pairs which simultaneously close more currently-live targets.
    candidates.sort((left, right) => {
      const d = popcount(right.covers & missing) - popcount(left.covers & missing);
      return d || left.a - right.a || left.b - right.b;
    });
    for (const edge of candidates) {
      pairStats.branches += 1;
      const answer = search(hit | edge.covers, used | edge.mask, chosen.concat([[edge.a, edge.b]]));
      if (answer !== null) return answer;
    }
    memo.set(memoKey, true);
    return null;
  }

  const answer = search(0n, 0n, []);
  PAIR_CACHE.set(key, answer);
  return answer;
}

function makerMoveOrder(maker, breaker) {
  const candidates = freeCells(maker, breaker);
  const score = (v) => {
    let total = 0;
    for (const t of TARGETS_BY_CELL[v]) {
      const target = COVER_TARGETS[t];
      if ((breaker & target.mask) !== 0n) continue;
      const m = popcount(maker & target.mask);
      total += 10 + 60 * m * m;
    }
    return total;
  };
  candidates.sort((a, b) => score(b) - score(a) || a - b);
  return candidates;
}

function breakerMoveOrder(maker, breaker, justPlayed) {
  const candidates = freeCells(maker, breaker).filter((v) => v !== justPlayed);
  const score = (v) => {
    let total = 0;
    for (const t of TARGETS_BY_CELL[v]) {
      const target = COVER_TARGETS[t];
      if ((breaker & target.mask) !== 0n) continue;
      total += 10 + 100 + 30 * popcount(maker & target.mask);
    }
    return total;
  };
  candidates.sort((a, b) => score(b) - score(a) || a - b);
  return candidates;
}

let nextNodeId = 1;
const solveStats = { calls: 0, cacheHits: 0, immediateMakerWins: 0, responseTrials: 0 };
const SOLVE_CACHE = new Map();

/*
 * State is immediately after a Breaker move.  Therefore M and B have equal
 * cardinality.  `remaining` counts further B replies allowed before a
 * pairing leaf.  A null result means B cannot certify this state.
 */
function solveAfterBreaker(maker, breaker, remaining) {
  invariant(maker, breaker, "solveAfterBreaker");
  if (popcount(maker) !== popcount(breaker)) {
    throw new Error("solveAfterBreaker: expected equal numbers of M and B stones");
  }
  if (makerHasWon(maker)) return null;

  const key = `${remaining}:${stateKey(maker, breaker)}`;
  if (SOLVE_CACHE.has(key)) {
    solveStats.cacheHits += 1;
    return SOLVE_CACHE.get(key);
  }
  solveStats.calls += 1;

  const pairing = findPairing(maker, breaker);
  if (pairing !== null) {
    const leaf = { kind: "pair", id: nextNodeId++, pairs: pairing };
    SOLVE_CACHE.set(key, leaf);
    return leaf;
  }
  if (remaining === 0) {
    SOLVE_CACHE.set(key, null);
    return null;
  }

  const responses = new Map();
  for (const move of makerMoveOrder(maker, breaker)) {
    const afterMaker = maker | CELL_BIT[move];
    // Crucial: M wins immediately on its move.  In particular this catches
    // a completed horizontal/diagonal four-set on M's fourth local stone;
    // B is not allowed to reply after such a win.
    if (makerHasWon(afterMaker)) {
      solveStats.immediateMakerWins += 1;
      SOLVE_CACHE.set(key, null);
      return null;
    }

    let selected = null;
    for (const reply of breakerMoveOrder(afterMaker, breaker, move)) {
      solveStats.responseTrials += 1;
      const child = solveAfterBreaker(afterMaker, breaker | CELL_BIT[reply], remaining - 1);
      if (child !== null) {
        selected = { reply, child };
        break;
      }
    }
    if (selected === null) {
      SOLVE_CACHE.set(key, null);
      return null;
    }
    responses.set(move, selected);
  }

  const node = { kind: "tree", id: nextNodeId++, responses };
  SOLVE_CACHE.set(key, node);
  return node;
}

/* The four board symmetries preserve all target families. */
const SYMMETRIES = [
  { name: "I", map: (x, y) => [x, y] },
  { name: "H", map: (x, y) => [WIDTH - 1 - x, y] },
  { name: "V", map: (x, y) => [x, HEIGHT - 1 - y] },
  { name: "HV", map: (x, y) => [WIDTH - 1 - x, HEIGHT - 1 - y] },
].map((symmetry) => {
  const forward = Array.from({ length: CELLS }, (_, v) => {
    const [x, y] = symmetry.map(v % WIDTH, Math.floor(v / WIDTH));
    return cell(x, y);
  });
  const inverse = Array(CELLS);
  for (let v = 0; v < CELLS; v += 1) inverse[forward[v]] = v;
  return { ...symmetry, forward, inverse };
});

function canonicalOpening(v) {
  let representative = CELLS;
  let symmetry = null;
  for (const candidate of SYMMETRIES) {
    const source = candidate.inverse[v]; // candidate(source) = v
    if (source < representative) {
      representative = source;
      symmetry = candidate;
    }
  }
  if (symmetry === null) throw new Error("missing opening symmetry");
  return { representative, symmetry };
}

/*
 * Recheck the regenerated tree as a proof object.  `symmetry` maps the
 * canonical tree's coordinates to the actual board coordinates.  The loop
 * below invokes it for all 36 opening Maker cells, not just representatives.
 */
const verifyStats = { nodes: 0, leaves: 0, immediateChecks: 0 };
const VERIFY_MEMO = new Set();

function transformPair(pair, symmetry) {
  return [symmetry.forward[pair[0]], symmetry.forward[pair[1]]];
}

function verifyPairLeaf(maker, breaker, pairs, symmetry, path) {
  invariant(maker, breaker, `leaf ${path}`);
  if (makerHasWon(maker)) throw new Error(`leaf ${path}: Maker had already won`);

  const free = ALL & ~(maker | breaker);
  let seen = 0n;
  const actualPairMasks = [];
  for (const pair of pairs) {
    const [a, b] = transformPair(pair, symmetry);
    if (a === b) throw new Error(`leaf ${path}: degenerate pair`);
    const mask = CELL_BIT[a] | CELL_BIT[b];
    if ((mask & free) !== mask || (mask & seen) !== 0n) {
      throw new Error(`leaf ${path}: pairing does not use each empty cell once`);
    }
    seen |= mask;
    actualPairMasks.push(mask);
  }
  if (seen !== free) throw new Error(`leaf ${path}: pairing does not partition empty cells`);

  for (const target of COVER_TARGETS) {
    if ((breaker & target.mask) !== 0n) continue;
    if (!actualPairMasks.some((pairMask) => (pairMask & target.mask) === pairMask)) {
      throw new Error(`leaf ${path}: live cover target ${target.name} has no complete pair`);
    }
  }
  // Directly check every original height-nine target too.  This is redundant
  // for verticals (their core was checked above), but makes the reduction
  // independently audited by this executable.
  for (const target of WIN_TARGETS) {
    if ((breaker & target.mask) !== 0n) continue;
    if (!actualPairMasks.some((pairMask) => (pairMask & target.mask) === pairMask)) {
      throw new Error(`leaf ${path}: live actual target ${target.name} has no complete pair`);
    }
  }
  verifyStats.leaves += 1;
}

function verifyNode(maker, breaker, node, remaining, symmetry, path) {
  invariant(maker, breaker, `node ${path}`);
  if (makerHasWon(maker)) throw new Error(`node ${path}: Maker wins before B's claimed reply`);
  if (popcount(maker) !== popcount(breaker)) throw new Error(`node ${path}: unequal stone counts`);

  const memoKey = `${node.id}/${remaining}/${symmetry.name}/${stateKey(maker, breaker)}`;
  if (VERIFY_MEMO.has(memoKey)) return;
  VERIFY_MEMO.add(memoKey);
  verifyStats.nodes += 1;

  if (node.kind === "pair") {
    verifyPairLeaf(maker, breaker, node.pairs, symmetry, path);
    return;
  }
  if (node.kind !== "tree" || remaining === 0) throw new Error(`node ${path}: malformed/deep tree`);

  const legalMakerMoves = freeCells(maker, breaker);
  // This loop is the universal quantifier over every legal next Maker move.
  for (const actualMove of legalMakerMoves) {
    const canonicalMove = symmetry.inverse[actualMove];
    const response = node.responses.get(canonicalMove);
    if (response === undefined) throw new Error(`node ${path}: missing Maker move ${coord(actualMove)}`);

    const afterMaker = maker | CELL_BIT[actualMove];
    verifyStats.immediateChecks += 1;
    if (makerHasWon(afterMaker)) {
      throw new Error(`node ${path}: M wins immediately at ${coord(actualMove)} before B can reply`);
    }
    const actualReply = symmetry.forward[response.reply];
    if (((afterMaker | breaker) & CELL_BIT[actualReply]) !== 0n) {
      throw new Error(`node ${path}: illegal B reply ${coord(actualReply)}`);
    }
    verifyNode(afterMaker, breaker | CELL_BIT[actualReply], response.child, remaining - 1,
      symmetry, `${path} M${coord(actualMove)}`);
  }
  if (node.responses.size !== legalMakerMoves.length) {
    throw new Error(`node ${path}: response map has extra or missing moves`);
  }
}

function main() {
  const started = Date.now();
  const representatives = [];
  for (let v = 0; v < CELLS; v += 1) {
    const { representative } = canonicalOpening(v);
    if (representative === v) representatives.push(v);
  }
  if (representatives.length !== 10) throw new Error(`expected 10 symmetry representatives, got ${representatives.length}`);

  console.log(`Rebuilding exact 4x9 certificate: ${COVER_TARGETS.length} cover targets, ${WIN_TARGETS.length} actual targets.`);
  console.log(`Canonical first M moves (${representatives.length}): ${representatives.map(coord).join(" ")}`);

  const roots = new Map();
  for (const opening of representatives) {
    const maker = CELL_BIT[opening];
    // Keep the same immediate-win discipline at the root as at later rounds:
    // a (hypothetical) completed target may never be answered by B.
    if (makerHasWon(maker)) throw new Error(`Maker already won at opening ${coord(opening)}`);
    let chosen = null;
    for (const reply of breakerMoveOrder(maker, 0n, opening)) {
      solveStats.responseTrials += 1;
      const child = solveAfterBreaker(maker, CELL_BIT[reply], MAX_EXPLICIT_BREAKER_MOVES - 1);
      if (child !== null) {
        chosen = { reply, child };
        break;
      }
    }
    if (chosen === null) throw new Error(`no four-reply certificate for opening ${coord(opening)}`);
    roots.set(opening, chosen);
    console.log(`  M${coord(opening)} -> B${coord(chosen.reply)}`);
  }

  // Verify all 36 openings.  The symmetry only avoids redundant rebuilding;
  // every transformed response tree is verified against its actual cells.
  for (let opening = 0; opening < CELLS; opening += 1) {
    const { representative, symmetry } = canonicalOpening(opening);
    const root = roots.get(representative);
    if (root === undefined) throw new Error(`no canonical root for ${coord(opening)}`);
    const maker = CELL_BIT[opening];
    if (makerHasWon(maker)) throw new Error("impossible one-stone win");
    const reply = symmetry.forward[root.reply];
    if ((maker & CELL_BIT[reply]) !== 0n) throw new Error(`opening ${coord(opening)} has illegal B reply`);
    verifyNode(maker, CELL_BIT[reply], root.child, MAX_EXPLICIT_BREAKER_MOVES - 1,
      symmetry, `opening ${coord(opening)}`);
  }

  const seconds = ((Date.now() - started) / 1000).toFixed(3);
  console.log(
    `VALID h=9 finite certificate: all ${CELLS} opening moves and every legal subsequent M move through B${MAX_EXPLICIT_BREAKER_MOVES} were checked.`,
  );
  console.log(
    `solver_states=${solveStats.calls} solver_cache_hits=${solveStats.cacheHits} ` +
    `pair_states=${pairStats.calls} pairing_branches=${pairStats.branches} ` +
    `verified_nodes=${verifyStats.nodes} verified_pairing_leaves=${verifyStats.leaves} ` +
    `immediate_M_win_checks=${verifyStats.immediateChecks} elapsed=${seconds}s`,
  );
}

try {
  main();
} catch (error) {
  console.error(`INVALID/UNPROVED: ${error instanceof Error ? error.message : String(error)}`);
  process.exitCode = 1;
}
