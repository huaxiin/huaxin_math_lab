// Build checkable Hall certificates for the height-eight and height-nine countertrees.
// Input is a gzip-compressed JSON list with height, depth and base64 preorder moves.
// Run: node make_hall.mjs MOVES.json.gz OUTPUT_DIRECTORY
import fs from "node:fs";
import path from "node:path";
import zlib from "node:zlib";
import assert from "node:assert/strict";

const [source, destination] = process.argv.slice(2);
fs.mkdirSync(destination, {recursive: true});
const records = JSON.parse(zlib.gunzipSync(fs.readFileSync(source)));
const bit = i => 1n << BigInt(i);
const seq = (n, fn) => Array.from({length:n}, (_,i) => fn(i));
const pop = a => { let k=0; for (; a; a &= a-1n) ++k; return k; };

function generate(rec) {
  const h = rec.height, n = h*4, full = bit(n)-1n;
  const line = cells => ({cells, mask: cells.reduce((s,p) => s | bit(p), 0n)});
  const lines = seq(h,y => line(seq(4,x => 4*y+x)));
  for (let y=0; y+3<h; ++y) {
    lines.push(line(seq(4,x => 4*(y+x)+x)));
    lines.push(line(seq(4,x => 4*(y+3-x)+x)));
  }
  const cols = seq(4,x => seq(h-6,y => line(seq(7,t => 4*(y+t)+x))));
  const all = [...lines,...cols.flat()];
  const stream = Buffer.from(rec.moves, "base64");
  const out = [], leaves = new Map();
  let cursor=0, states=0;

  // The cells visited by a failed augmenting path constitute a witness:
  // all neighbors of its reachable slots lie in that set, and the starting
  // slot is unmatched. Lean checks the resulting inequality directly.
  function deficient(demands, vacant) {
    const owner = new Int16Array(n).fill(-1);
    const mark = new Int16Array(n);
    let tick=0, visited;
    function augment(j) {
      for (const p of demands[j>>1].cells) {
        if (!(vacant & bit(p)) || mark[p]===tick) continue;
        mark[p]=tick; visited |= bit(p);
        if (owner[p]===-1 || augment(owner[p])) { owner[p]=j; return true; }
      }
      return false;
    }
    for (let j=0; j<2*demands.length; ++j) {
      ++tick; visited=0n;
      if (!augment(j)) return visited;
    }
    return null;
  }

  function witness(m,b) {
    const vacant = full ^ (m|b);
    const needs = lines.filter(e => !(e.mask & b));
    const vertical = cols.map(c => c.filter(e => !(e.mask & b))).filter(c => c.length);
    if (2*(needs.length+vertical.length) > pop(vacant)) return vacant;
    for (const e of [...needs,...vertical.flat()]) {
      const s = e.mask & vacant;
      if (pop(s)<2) return s;
    }
    function choose(i) {
      if (i===vertical.length) return deficient(needs,vacant);
      for (const g of vertical[i]) {
        needs.push(g); const s=choose(i+1); needs.pop();
        if (s!==null) return s;
      }
      return null;
    }
    const s = choose(0);
    assert(s!==null, "no deficient Hall family");
    return s;
  }

  function write(pos, digits, num) {
    for (let i=0; i<digits; ++i) {
      out[pos+i] = 33+Number(num%90n);
      num /= 90n;
    }
    assert.equal(num,0n);
  }
  function node(m,b,k) {
    ++states;
    const s = witness(m,b);
    if (!k && leaves.has(s)) return leaves.get(s);
    const start = out.length, offset=start+6;
    write(start,6,s);
    if (!k) { leaves.set(s,offset); return offset; }
    const move=stream[cursor++];
    assert(move<n && !((m|b)&bit(move)));
    out.push(33+move);
    const after=m|bit(move);
    if (all.some(e => (e.mask & after)===e.mask)) return offset;
    out.push(...Array(3*n).fill(33));
    for(let q=0;q<n;++q) {
      if ((after|b)&bit(q)) continue;
      const i=node(after,b|bit(q),k-1);
      write(offset+1+3*q,3,BigInt(i));
    }
    return offset;
  }
  assert.equal(node(0n,0n,rec.depth),6);
  assert.equal(cursor,stream.length);
  fs.writeFileSync(path.join(destination, "hall"+h+".txt"), Buffer.from(out));
  console.log({height:h,makerNodes:cursor,states,bytes:out.length,distinctLeafMasks:leaves.size});
}
for (const h of [8,9]) generate(records.find(r=>r.height===h));

