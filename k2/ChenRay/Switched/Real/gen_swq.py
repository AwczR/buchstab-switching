"""Generate the rational switched certificate of a segment: `Switched/SwQ/Q<NN>.lean` (data, `hi`) and
`Switched/SwQ/Q<NN>_<k>.lean` (ten pieces each, kernel-checked).

  python3 gen_swq.py JSONDIR W SCRATCH NN [NN ...]      # run from k2/ChenRay/Switched/Real

`t3` and the piece values are evaluated by Lean (`#eval`, a probe file in SCRATCH) before emitting.

The data `C : SwCertQ` (segment constants, moments scaled as in SegmentN.SwSegN.Valid) and the pieces
`P<i> : SwPieceQ` of [L1, Λ L1] (equal rational widths ≤ W), each with its edge intervals, box log
witnesses and the kernel check `P<i>.chk C = true`. The bottom scaled moments come from the gen_mom.py
runs JSONDIR/W<NN>b0.json, W<NN>bh.json (rounded up by 1e-9 relative); m0, mh are the max of bottom and
top. Prints the float model (swhi.swHi_box) of each piece."""
import sys, json, math, re
from fractions import Fraction as Fr
import mpmath
import swhi

mpmath.mp.dps = 50
F = 2 ** 64
ETA = Fr(1, 2000)
D18 = 10 ** 18
CHUNK = 10


def cdiv(x):
    """⌈x⌉ for a Fraction."""
    return -((-x.numerator) // x.denominator)


def logup(x):
    """A rational ≥ log x (x a Fraction > 0), with margin ~1e-15."""
    v = mpmath.log(mpmath.mpf(x.numerator) / x.denominator) + mpmath.mpf('1e-15')
    return Fr(int(mpmath.ceil(v * D18)), D18)


def qlit(q):
    q = Fr(q)
    return f'{q.numerator}' if q.denominator == 1 else f'{q.numerator} / {q.denominator}'


def up40(x):
    """A dyadic ≥ x (1e-9 relative margin), denominator 2^40."""
    return Fr(math.ceil(x * (1 + 1e-9) * 2 ** 40), 2 ** 40)


def segdata(nn, jd):
    D = swhi.seg(nn)
    S = D['S']; K = D['K']
    ms = {}
    for s, b in (('s0', 'b0'), ('sh', 'bh'), ('s1', None)):
        src = swhi.rd(f'Ray/Mom/W{nn}{s}.lean')
        W = int(re.search(r'slot (\d+) \(if ε', src).group(1))
        Ym = swhi.yfin(f'Ray/Mom/W{nn}{s}.lean', f'Ray/Mom/W{nn}{s}')
        st = Fr(swhi.slot(W, Ym[0], K), 2 ** 40)
        al = swhi.qdef(src, 'alpha')
        if b is None:
            assert al == 0
            ms[s] = st
            continue
        j = json.load(open(f'{jd}/W{nn}{b}.json'))
        assert j['K'] == K
        ab = j['alpha'][0] / j['alpha'][1]
        sb = up40(math.exp(j['logMt'] - ab * j['K']))
        ms[s] = max(sb, st)
    d = D['d']
    C = dict(SZ=S['Z'], v=S['v'], Zw=D['Zw'], K=K, Tg=D['Tg'], m0=ms['s0'], mh=ms['sh'], m1=ms['s1'],
             MN=d['MN'], y=d['y'], es=d['es'], e0=d['es'][0])
    return D, C


def box_list(eI, yI, bI):
    hb = lambda l: ((bI[0] - l[1]) // 2, (bI[1] - l[0]) // 2)
    out = []
    for l, r in zip(eI, eI[1:]):
        h = hb(l)
        out.append((4, l, r, yI, h, yI, h))
        out.append((2, l, r, yI, h, h, (bI[0] - l[1] - yI[1], bI[1] - l[0] - yI[0])))
    hD = hb(yI)
    out.append((6, yI, hD, yI, hD, yI, hD))
    out.append((2, yI, hD, yI, hD, hD, (bI[0] - 2 * yI[1], bI[1] - 2 * yI[0])))
    return out


def piece(C, aq, bq):
    def edge(e):
        return (cdiv(Fr(e, F) * aq * 100000), cdiv(Fr(e, F) * bq * 100000))
    eI = [edge(e) for e in C['es']]
    yI = edge(C['y'])
    bI = (cdiv(aq * 100000) + 1, cdiv(bq * 100000) + 1)
    e0lo = edge(C['e0'])[0]
    wts = []
    for (fd, qL, qH, rL, rH, sL, sH) in box_list(eI, yI, bI):
        Lq = logup(Fr(qH[1], qL[0]))
        Lr = logup(Fr(rH[1], rL[0]))
        W0 = logup(Fr(sH[1] + 1000, sL[0] - 1000))
        wts.append((Lq, Lr, W0))
    return dict(aq=aq, bq=bq, eI=eI, e0lo=e0lo, yI=yI, bI=bI, wts=wts)


def pair(p): return f'({p[0]}, {p[1]})'


def cdef(nn, C, hi=None):
    o = ['def C : SwCertQ where',
         f'  SZ := {C["SZ"]}', f'  v := {qlit(C["v"])}', f'  Zw := {C["Zw"]}', f'  K := {C["K"]}',
         f'  Tg := {qlit(C["Tg"])}', f'  m0 := {qlit(C["m0"])}', f'  mh := {qlit(C["mh"])}',
         f'  m1 := {qlit(C["m1"])}', f'  MN := {C["MN"]}', f'  y := {C["y"]}',
         f'  es := [{", ".join(str(e) for e in C["es"])}]', f'  e0 := {C["e0"]}', '']
    if hi is not None:
        o += ['/-- The switched constant of the segment: every piece value is at most `hi`. -/',
              f'def hi : ℚ := {qlit(hi)}', '']
    return o


def pdef(i, P):
    return [f'def P{i} : SwPieceQ where',
            f'  aq := {qlit(P["aq"])}', f'  bq := {qlit(P["bq"])}',
            f'  eI := [{", ".join(pair(x) for x in P["eI"])}]',
            f'  e0lo := {P["e0lo"]}', f'  yI := {pair(P["yI"])}', f'  bI := {pair(P["bI"])}',
            '  wts := [' + ',\n    '.join(f'({qlit(a)}, {qlit(b)}, {qlit(c)})' for a, b, c in P['wts']) + ']',
            f'  t3 := {qlit(P.get("t3", 0))}', '']


HDR = 'import ChenRay.Switched.SwDefs\n'


def prs(P):
    """Binary scale of the probe of `pre` (≈ e^{-aq/2}): 160 significant bits."""
    return int(float(P['aq']) / 2 / math.log(2)) + 160


def probe(nn, C, Ps, scratch):
    """Evaluate T3 and the value of each piece with Lean (`#eval`)."""
    import subprocess, os
    o = [HDR, f'namespace ChenRay.Switched.SwQProbe{nn}', 'open ChenRay.Switched', ''] + cdef(nn, C)
    for i, P in enumerate(Ps):
        o += pdef(i, P)
        o += [f'#eval IO.println s!"T3 {i} {{(P{i}.T3 C * 2 ^ 64).ceil}}"',
              f'#eval IO.println s!"V0 {i} {{((P{i}.T1 C + P{i}.T2 C) * 2 ^ 64).ceil}}"',
              f'#eval IO.println s!"PR {i} {{(P{i}.pre C * 2 ^ {prs(P)}).ceil}}"', '']
    path = f'{scratch}/probe{nn}.lean'
    open(path, 'w').write('\n'.join(o))
    env = dict(os.environ)
    env['PATH'] = '/home/claude/scratch/lean-4.36.0-linux/bin:' + env['PATH']
    env['LEAN_PATH'] = '/tmp/claude-0/cr-sw:/tmp/claude-0/cr-up:/tmp/claude-0/cr:' + \
        open('/tmp/claude-0/k2_lp').read().strip()
    out = subprocess.run(['nice', 'lean', path], capture_output=True, text=True, env=env).stdout
    res = {}
    for line in out.splitlines():
        t, i, v = line.split()
        res[(t, int(i))] = int(v)
    vals = []
    for i, P in enumerate(Ps):
        P['t3'] = Fr(res[('T3', i)], 2 ** 64)
        # val = T1 + T2 + pre * t3 ≤ (V0 + PR * t3) (both rounded up)
        vals.append(Fr(res[('V0', i)], 2 ** 64) + Fr(res[('PR', i)], 2 ** prs(P)) * P['t3'])
    return vals


def emit_files(nn, C, Ps, vals, chunk):
    hi = Fr(math.ceil(max(vals) * 10 ** 8), 10 ** 8)
    files = {}
    files[f'Q{nn}'] = '\n'.join([HDR,
        f'/-! The data of the rational switched certificate of ray segment {nn} and its constant `hi`.',
        f'Generated by `Switched/Real/gen_swq.py`. -/', '', f'namespace ChenRay.Switched.SwQ.Q{nn}', '',
        'open ChenRay.Switched', ''] + cdef(nn, C, hi) + [f'end ChenRay.Switched.SwQ.Q{nn}', ''])
    for k in range(0, len(Ps), chunk):
        o = [f'import ChenRay.Switched.SwQ.Q{nn}\n',
             f'/-! Pieces {k}..{min(k + chunk, len(Ps)) - 1} of the rational switched certificate of ray segment '
             f'{nn}, each checked by the kernel. Generated by `Switched/Real/gen_swq.py`. -/', '',
             f'namespace ChenRay.Switched.SwQ.Q{nn}', '', 'open ChenRay.Switched', '']
        for i in range(k, min(k + chunk, len(Ps))):
            o += pdef(i, Ps[i])
            o += [f'theorem P{i}_T : P{i}.chkT C = true := by decide +kernel', '',
                  f'theorem P{i}_ok : P{i}.chk C = true := by',
                  f'  rw [SwPieceQ.chk, P{i}_T, Bool.and_true]', '  decide +kernel', '',
                  f'theorem P{i}_val : P{i}.val C ≤ hi := by decide +kernel', '']
        o += [f'end ChenRay.Switched.SwQ.Q{nn}', '']
        files[f'Q{nn}_{k // chunk}'] = '\n'.join(o)
    return hi, files


def run(jd, width, nn, only=None):
    D, C = segdata(nn, jd)
    S = D['S']
    a = S['L1']; b = S['Lam'] * S['L1']
    npc = max(1, math.ceil(float((b - a) / width) - 1e-9))
    Ps = []
    model = []
    for i in range(npc):
        aq = a + (b - a) * i / npc; bq = a + (b - a) * (i + 1) / npc
        Ps.append(piece(C, aq, bq))
        al = float(bq) / (4536 * (1 - 1 / 2000))
        E = dict(D)
        E['M0'] = mpmath.exp(al * D['K']) * float(C['m0'])
        E['MH'] = mpmath.exp(al / 2 * D['K']) * float(C['mh'])
        E['M1'] = float(C['m1'])
        E['INFL'] = al * D['K']
        r = swhi.swHi_box(E, float(aq), float(bq), nbf=lambda l: 256,
                          params=[(0.5, 1.0)] * len(Ps[-1]['wts']))
        model.append(float(r['swHi']))
    if only is not None:
        Ps = Ps[:only]
    return C, Ps, model


if __name__ == '__main__':
    jd = sys.argv[1]; width = Fr(sys.argv[2]); scratch = sys.argv[3]
    only = None
    args = sys.argv[4:]
    if args and args[0].startswith('--only='):
        only = int(args[0][7:]); args = args[1:]
    for nn in args:
        C, Ps, model = run(jd, width, nn, only)
        vals = probe(nn, C, Ps, scratch)
        hi, files = emit_files(nn, C, Ps, vals, CHUNK)
        for name, txt in files.items():
            open(f'../SwQ/{name}.lean', 'w').write(txt)
        print(json.dumps(dict(seg=nn, pieces=len(Ps), files=len(files), hi=float(hi),
                              vals=[float(v) for v in vals], model=model)), flush=True)
