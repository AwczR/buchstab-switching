"""Generator of the switched-mass certificates `SegMass/S<NN>.lean` (see `MassCheck.lean`).

  python3 gen_segmass.py data            # exact segment data from the two DP chains -> segs.json
  python3 gen_segmass.py sweep 4096,8192,16384,32768,65536   # writes Sweep.lean (run `lean Sweep.lean > sweep.out`)
  python3 gen_segmass.py certs PYMASS sweep.out [vals.out]   # picks hg, MN = ceil(segSum/12), writes S<NN>.lean
  python3 gen_segmass.py vals table.txt                      # writes Vals.lean (per-specification values)

One kernel evaluation of a whole sum needs up to 14 GB, so every certificate checks blocks of at most
KCH x KCH lattice cells (`chunkSpecs`) in separate declarations (`v<j>`, combined by `sumOK_of_chunks`);
the block values come from Vals.lean (`lean Vals.lean > vals.out`, then rerun `certs` with vals.out).

Sweep.lean evaluates `segSum` with the kernel's own definitions (`#eval`), so MN is exact. PYMASS is a jsonl
of switched.py's mass_tot (mass + extras + rep, at L = a, raynet's F2=0 mode, i.e. the chain's) per
segment. hg is the smallest step whose change of main_sw, sw * (massTot/mass_tot - 1), is at most 8% of
the segment net."""
import sys, json, math, re
from fractions import Fraction as Fr
F = 2 ** 64
K0 = 1512
CH = '/mnt/project-files/ray-analysis/code/'
CHAINS = ('dponly_chain_200_357.jsonl', 'dponly_chain_357_up.jsonl')
FR = (0.15, 0.3, 0.45, 0.6, 0.75, 0.9)

def even_ceil(x): return 2 * math.ceil(x / 2)
def even_round(x): return 2 * round(x / 2)
def even_floor(x): return 2 * math.floor(x / 2)
def chain(): return [json.loads(l) for fn in CHAINS for l in open(CH + fn)]

def segs():
    out = []
    for x in chain():
        a = Fr(repr(x['L1'])); b = a * Fr(repr(x['Lam']))
        Z = int(math.floor(x['zf'] * K0)); Y = int(math.floor(x['yf'] * K0))
        # y just below Y/1512 (yU/10^5 < Y L/1512 strictly: the ordinary side's `Y < exp(Yc log N/1512)`)
        # z just below Z/1512 too: zU/10^5 <= log(ceil(exp(3Z log N/4536)) - 1), the ordinary sieve level (`ordCheck`)
        ez = even_floor(Fr(Z, K0) * F) - 2 ** 42; ey = even_floor(Fr(Y, K0) * F) - 2 ** 41
        pcs = sorted(set(even_round(Fr(round(Z + (Y - Z) * t), K0) * F) for t in FR))
        es = [ez] + [p for p in pcs if ez < p < ey] + [ey]
        out.append(dict(a=str(a), b=str(b), af=float(a), bf=float(b), Z=Z, Y=Y,
                        L0=math.floor(a * F), L1=math.ceil(b * F), y=ey, es=es))
    return out

HDR = ('import ChenRay.Switched.MassChunk\nopen ChenRay.Switched ChenRay.Switched.Fx\n'
       'def segSum (d : SegData) : Nat :=\n'
       '  ((segSpecs d.hg d.y d.es).map fun s => (12 / s.f) * specValX d.L0 d.L1 d.hg s).sum\n')

KCH = 1024   # blocks of at most KCH x KCH cells, one declaration each: keeps every kernel run under ~6.5 GB

def cdiv(a, b): return (a + b - 1) // b

def specs_of(s, hg):
    """`segSpecs hg y es` as tuples (f, iq0, nq, ir0, nr, sp, sh), with Lean's natural arithmetic."""
    y = s['y']; es = s['es']; out = []
    def AB(f, l, r, sp, sh):
        iq0 = l // hg; ir0 = y // hg
        return (f, iq0, max(0, cdiv(r, hg) - iq0), ir0, max(0, cdiv((F - l) // 2, hg) - ir0), sp, sh)
    for l, r in zip(es, es[1:]):
        out.append(AB(4, l, r, y, (F - l) // 2))
        out.append(AB(2, l, r, (F - l) // 2, F - l - y))
    c = max(0, cdiv((F - y) // 2, hg) - y // hg)
    out.append((6, y // hg, c, y // hg, c, y, (F - y) // 2))
    out.append((2, y // hg, c, y // hg, c, (F - y) // 2, F - y - y))
    return out

def chunkR(K, f, sp):
    out = []
    while True:
        if f == 0 or sp[4] <= K: return out + [sp]
        out.append(sp[:4] + (K,) + sp[5:]); sp = sp[:3] + (sp[3] + K, sp[4] - K) + sp[5:]; f -= 1

def chunkQ(K, f, sp):
    out = []
    while True:
        if f == 0 or sp[2] <= K: return out + chunkR(K, sp[4], sp)
        out += chunkR(K, sp[4], sp[:2] + (K,) + sp[3:]); sp = (sp[0], sp[1] + K, sp[2] - K) + sp[3:]; f -= 1

def seg_chunks(s, hg): return [c for sp in specs_of(s, hg) for c in chunkQ(KCH, sp[2], sp)]

def lit(c): return '⟨' + ', '.join(map(str, c)) + '⟩'

def certs(pyf, outs):
    S = json.load(open('segs.json')); D = chain(); P = [json.loads(l) for l in open(pyf)]
    V = {}
    for fn in outs:
        for m in re.finditer(r'\("v (\d+) (\d+)", (\d+)\)', open(fn).read()):
            V[(int(m.group(1)), int(m.group(2)))] = int(m.group(3))
    R = {}
    for fn in outs:
        for m in re.finditer(r'\("(\d+) (\d+)", (\d+)\)', open(fn).read()):
            R[(int(m.group(1)), int(m.group(2)))] = int(m.group(3))
    for i, s in enumerate(S):
        cands = sorted(h for (j, h) in R if j == i)
        pick = None
        for h in cands:
            MN = R[(i, h)] // 12 + 1
            dsw = D[i]['sw'] * (MN / F ** 3 / P[i]['mt'] - 1)
            pick = (h, MN, dsw)
            if dsw <= 0.08 * D[i]['net']: break
        h, MN, dsw = pick
        print(f"{i:2d} [{s['af']:.3f},{s['bf']:.3f}] hg=F/{h} massTot={MN / F**3:.6f} py={P[i]['mt']:.6f} "
              f"dsw={dsw:+.2e} net={D[i]['net']:.2e} frac={dsw / D[i]['net']:+.3f}")
        es = s['es']
        cs = seg_chunks(s, F // h)
        if not all((i, j) in V for j in range(len(cs))):
            print(f'  S{i:02d}: block values missing, not written'); continue
        vs = [V[(i, j)] for j in range(len(cs))]
        vdecl = ''.join(f"theorem v{j} : specValX d.L0 d.L1 d.hg {lit(c)} ≤ {vs[j]} := by decide +kernel\n\n"
                        for j, c in enumerate(cs))
        chain_ = ''.join(f'.cons v{j} (' for j in range(len(cs))) + '.nil' + ')' * len(cs)
        csl = '[' + ',\n  '.join(lit(c) for c in cs) + ']'
        sumdecl = (f"def vs : List ℕ := {vs}\n\n"
                   f"def cs : List WSpec :=\n  {csl}\n\n"
                   f"theorem cs_eq : segChunks d {KCH} = cs := by decide +kernel\n\n{vdecl}"
                   f"theorem sum_ok : SumOK d := by\n  have h := sumOK_of_chunks (d := d) {KCH} vs\n  rw [cs_eq] at h\n"
                   f"  exact h ({chain_}) (by decide +kernel)")
        with open(f'S{i:02d}.lean', 'w') as f:
            f.write(f"""import ChenRay.Switched.MassChunk

/-! Switched mass certificate of ray segment {i} (`log N ∈ [{s['a']}, {s['b']}]`, hg = F/{h}).
Generated by `SegMass/gen_segmass.py`. -/

namespace ChenRay.Switched.SegMass.S{i:02d}

open ChenRay.Switched ChenRay.Switched.Fx

def d : SegData := ⟨{s['L0']}, {s['L1']}, {F // h}, {s['y']},
  {es}, {MN}⟩

theorem side_ok : segSide d = true := by decide +kernel

{sumdecl}

theorem win_ok : winCheck d {es[0]} {es[1:]} = true := by decide +kernel

/-- The ordinary side's levels `Zo = {3 * s['Z']}`, `Yc = {s['Y']}` (`zU_le_log_ordZ`, `yU_lt_ord`). -/
theorem ord_ok : ordCheck d {es[0]} {3 * s['Z']} {s['Y']} = true := by decide +kernel

end ChenRay.Switched.SegMass.S{i:02d}
""")

if __name__ == '__main__':
    if sys.argv[1] == 'data':
        json.dump(segs(), open('segs.json', 'w'))
    elif sys.argv[1] == 'sweep':
        S = json.load(open('segs.json'))
        # either a list of steps, or a previous `certs` table (`hg=F/<h>` per segment) to re-evaluate
        if ',' in sys.argv[2] or sys.argv[2].isdigit():
            hgl = [[int(x) for x in sys.argv[2].split(',')]] * len(S)
        else:
            hgl = [[int(re.search(r'hg=F/(\d+)', l).group(1))] for l in open(sys.argv[2])]
        with open('Sweep.lean', 'w') as f:
            f.write(HDR)
            for i, s in enumerate(S):
                for h in hgl[i]:
                    f.write(f"#eval (\"{i} {h}\", segSum ⟨{s['L0']}, {s['L1']}, {F // h}, {s['y']}, {s['es']}, 0⟩)\n")
    elif sys.argv[1] == 'vals':
        S = json.load(open('segs.json'))
        hgl = [int(re.search(r'hg=F/(\d+)', l).group(1)) for l in open(sys.argv[2])]
        with open('Vals.lean', 'w') as f:
            f.write(HDR)
            for i, s in enumerate(S):
                h = F // hgl[i]
                for j, c in enumerate(seg_chunks(s, h)):
                    f.write(f"#eval (\"v {i} {j}\", specValX {s['L0']} {s['L1']} {h} {lit(c)})\n")
    elif sys.argv[1] == 'certs':
        certs(sys.argv[2], sys.argv[3:])
