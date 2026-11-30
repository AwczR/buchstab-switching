"""Verify the twin Section-4 certificate table (standard library only).

python3 -I -B verify_cells.py FILE.jsonl [FILE2.jsonl ...] [--left 4747/100] [--right 158]

Checks, with exact rational arithmetic:
  * every cell has a < b and a strictly positive directed lower margin net_lo > 0
    (net_lo is an integer on the 10^-28 grid, rounded down by the verifier);
  * cells sorted by a are contiguous: b_i == a_{i+1} exactly (closed cells, no gaps);
  * the cover starts at or below LEFT and ends at or above RIGHT;
  * converts each net into the constant c_cell = (2/3) * net * Vlo * a
    (directed: net and Vlo are lower endpoints), a lower bound for T(x) log^2 x / x
    on the cell; prints the minimum and the per-range table.
"""
import json, sys
from fractions import Fraction as Q

args = sys.argv[1:]
paths = []
for i, x in enumerate(args):
    if x.startswith("--"):
        break
    paths.append(x)
left = Q(args[args.index("--left") + 1]) if "--left" in args else Q(4747, 100)
right = Q(args[args.index("--right") + 1]) if "--right" in args else Q(158)
SCALE = 10**28
cells = [json.loads(l) for path in paths for l in open(path) if l.strip()]
cells.sort(key=lambda r: Q(r["a"]))
bad = []
for r in cells:
    a, b = Q(r["a"]), Q(r["b"])
    assert r["scale"] == SCALE
    if not (a < b):
        bad.append(("empty", r["a"], r["b"]))
    if not (int(r["net_lo"]) > 0):
        bad.append(("nonpositive", r["a"], r["b"], r["net_lo"]))
for r, s in zip(cells, cells[1:]):
    if Q(r["b"]) != Q(s["a"]):
        bad.append(("gap/overlap", r["b"], s["a"]))
if Q(cells[0]["a"]) > left:
    bad.append(("left end not covered", cells[0]["a"]))
if Q(cells[-1]["b"]) < right:
    bad.append(("right end not covered", cells[-1]["b"]))

def c_cell(r):
    return Q(2, 3) * Q(int(r["net_lo"]), SCALE) * Q(int(r["vlo_lo"]), SCALE) * Q(r["a"])

cs = [(c_cell(r), r) for r in cells]
cmin, rmin = min(cs, key=lambda t: t[0])
nmin = min(cells, key=lambda r: int(r["net_lo"]))
print(f"cells: {len(cells)}  cover [{cells[0]['a']}, {cells[-1]['b']}] = "
      f"[{float(Q(cells[0]['a'])):.6f}, {float(Q(cells[-1]['b'])):.6f}]")
print(f"min net_lo = {int(nmin['net_lo'])/SCALE:.9f} on [{nmin['a']}, {nmin['b']}]")
print(f"min c_cell = (2/3) net Vlo a = {float(cmin):.6f} on [{rmin['a']}, {rmin['b']}]")
for c0 in (Q(44, 10000), Q(4374, 1000000)):
    below = [r for c, r in cs if c < c0]
    print(f"cells with c_cell < {float(c0)}: {len(below)}"
          + (f"  (L in [{float(Q(below[0]['a'])):.4f}, {float(Q(below[-1]['b'])):.4f}])" if below else ""))
edges = [47, 50, 55, 60, 65, 70, 80, 90, 100, 106, 120, 140, 158, 200, 300, 500, 1000, 2000, 3000, 4600]
print("range      cells  cells/unitL  min net      min c_cell")
for lo, hi in zip(edges, edges[1:]):
    sub = [(c, r) for c, r in cs if lo <= Q(r["a"]) < hi]
    if sub:
        span = min(Q(hi), Q(cells[-1]["b"])) - max(Q(lo), Q(cells[0]["a"]))
        print(f"[{lo},{hi})  {len(sub):5d}  {len(sub)/float(span):10.2f}  "
              f"{min(int(r['net_lo']) for _, r in sub)/SCALE:.6f}  {float(min(c for c, _ in sub)):.6f}")
if bad:
    print("FAIL:", len(bad), bad[:20]); sys.exit(1)
print("PASS: contiguous closed cover with positive lower margin on every cell")
