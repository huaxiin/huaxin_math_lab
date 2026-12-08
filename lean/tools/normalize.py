"""Extract canonical upper trees from the paper, in the same format as h=11."""
from pathlib import Path
import gzip
import json
import shutil
import subprocess
import sys


paper = Path(sys.argv[1]).resolve()
dest = Path(sys.argv[2]).resolve()
dest.mkdir(exist_ok=True, parents=True)
for h in range(7, 12):
    (dest / f"h{h}").mkdir(exist_ok=True)
for h in (7, 8):
    with gzip.open(paper / f"tile_4x{h}.json.gz", "rt") as file:
        book = json.load(file)

    def continuation(node):
        if isinstance(node, list):
            return b"\xff"
        result = bytearray([254])
        for move, (reply, child) in node.items():
            result.extend((int(move), reply))
            result.extend(continuation(child))
        return result

    for y in range((h+1)//2):
        for x in range(2):
            m = 4*y+x
            b, node = book[str(m)]
            (dest / f"h{h}/root{m:02}.bin").write_bytes(bytes((m,b))+continuation(node))
for h in (10,11):
    for p in (paper/f"certs/h{h}").glob("*.bin"):
        shutil.copyfile(p,dest/f"h{h}"/p.name)

src=(paper/"prove_tile9.js").read_text(encoding="utf8")
insert=r"""
  const fs = require("node:fs");
  const path = require("node:path");
  function appendNode(out, node) {
    if (node.kind === "pair") { out.push(255); return; }
    out.push(254);
    for (const [move, record] of node.responses) {
      out.push(move, record.reply);
      appendNode(out, record.child);
    }
  }
  for (const [move, record] of roots) {
    const output = [move, record.reply];
    appendNode(output, record.child);
    fs.writeFileSync(path.join(process.argv[2], 'root'+String(move).padStart(2,'0')+'.bin'),
        Buffer.from(output));
  }
"""
marker="  const seconds = ((Date.now() - started)"
assert src.count(marker)==1
module=dest.parent/"export9.cjs"
module.write_text(src.replace(marker,insert+marker),encoding="utf8")
subprocess.run(["node",str(module),str(dest/"h9")],check=True)
