"""Ordinary certificate of a ray segment: writes ChenRay/Ray/OrdCert/OC<NN>.lean.

    python3 gen_ordcert.py NN [--data K2DIR] [--out OUTDIR] [--chain JSONL] [--base B] [--dry]

Segments 00–33 come from `dponly_chain_200_357.jsonl`, 34–44 from `dponly_chain_357_up.jsonl`
(`--chain .../dponly_chain_357_up.jsonl`, base 34). Floats used only to choose capacities are
evaluated overflow-safely (large `L1`); the certificate values are exact Fractions.

Reads the segment's packed mass data (Ray/Packed/Seg<NN>, Real<NN>) and σ = 0 moment data
(Ray/Mom/S<NN>s0) from the Lean files under K2DIR, chooses the capacities (`Klo`, one `K` per q-bin
`j L/1512 ≤ log q < (j+1) L/1512`, `Z/3 ≤ j < ⌊1512 yf⌋`) maximising the Lean bound, and evaluates
`OSegQ.netVal` exactly (Fractions), mirroring `ChenRay/Errors/OrdCertNet.lean` term by term.
`ordLo` is `netVal` rounded down to `2^-40`. Prints a JSON summary line.
"""
import re, os, sys, glob, json, math, argparse
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
K2DEF = os.path.dirname(os.path.dirname(HERE))
CHAIN = '/mnt/project-files/ray-analysis/code/dponly_chain_200_357.jsonl'

# ---------------------------------------------------------------- Lean data
def _rat(txt, name):
    m = re.search(r'def %s : ℚ := (\d+) / (\d+)' % name, txt)
    if m: return Q(int(m.group(1)), int(m.group(2)))
    return Q(int(re.search(r'def %s : ℚ := (\d+)\s*$' % name, txt, re.M).group(1)))

def _nat(txt, name):
    return int(re.search(r'def %s : ℕ := (\d+)' % name, txt).group(1))

def _ofchunks(s):
    v = 0
    for h in reversed(re.findall(r'0x([0-9a-f]+)', s)): v = (v << 8192) + int(h, 16)
    return v

def _pair(txt, name):
    i = txt.index('def %s : ℕ × ℕ :=' % name)
    j = txt.find('\ntheorem', i); j = len(txt) if j < 0 else j
    k = txt.find('\ndef ', i + 5)
    if 0 <= k < j: j = k
    body = txt[i:j]
    a = body.index('ofChunks'); b = body.index('ofChunks', a + 1)
    return _ofchunks(body[a:b]), _ofchunks(body[b:])

def _find(files, name):
    for f in files:
        t = open(f).read()
        if ('def %s ' % name) in t: return t
    raise KeyError(name)

def slot(W, x, k): return (x >> (W * k)) & ((1 << W) - 1)

def mass(k2, nn):
    real = open(f'{k2}/ChenRay/Ray/Packed/Real{nn}.lean').read()
    seg = open(f'{k2}/ChenRay/Ray/Packed/Seg{nn}.lean').read()
    yname = re.search(r'def Yfin : ℕ × ℕ := (\w+)', seg).group(1)
    chunks = sorted(glob.glob(f'{k2}/ChenRay/Ray/Packed/Seg{nn}/C*.lean'))
    m = re.search(r'seg_mass_bound n 40 (\d+) .*? js _ _ _ _ (\d+)', real, re.S)
    take = int(re.search(r'steps\.take (\d+)', real).group(1))
    return dict(t0=_rat(real, 't0'), Z=_nat(real, 'Z'), zl=_rat(real, 'zl'),
                n=_nat(_find(chunks, 'n'), 'n'), Y=_pair(_find(chunks, yname), yname),
                b=int(m.group(1)), a=int(m.group(2)), take=take)

def mom(k2, nn, suf='s0'):
    base = f'{k2}/ChenRay/Ray/Mom/S{nn}{suf}'
    if not os.path.exists(base + '.lean'): return None
    top = open(base + '.lean').read()
    if 'real_mom_bound' not in top and 'mom_bound_z' not in top: return None
    yname = re.search(r'def Yfin : ℕ × ℕ := (\w+)', top).group(1)
    files = sorted(glob.glob(base + '/*.lean'))
    js = [tuple(map(int, x)) for x in re.findall(r'\((\d+), (\d+)\)',
          re.search(r'def js : List \(ℕ × ℕ\) := \[(.*)\]', top).group(1))]
    return dict(alpha=_rat(top, 'alpha'), rr=_rat(top, 'rr'), t0=_rat(top, 't0'), Z=_nat(top, 'Z'),
                zl=_rat(top, 'zl'), n=_nat(_find(files, 'n'), 'n'), Y=_pair(_find(files, yname), yname),
                W=int(re.search(r'runMS (\d+) n', top).group(1)), js=js,
                real='real_mom_bound' in top and 'Real.exp 54' not in top)

# ---------------------------------------------------------------- exact helpers
def ceil_q(q): return -((-q.numerator) // q.denominator)
def floor_q(q): return q.numerator // q.denominator
def rd_up(q, b=80): return Q(ceil_q(q * 2 ** b), 2 ** b)
def rd_dn(q, b): return Q(floor_q(q * 2 ** b), 2 ** b)

def tay(x, N):
    s = Q(0); t = Q(1)
    for k in range(N):
        if k: t = t * x / k
        s += t
    return s

def xp(x):
    """overflow-safe exp for the capacity search (`inf` above e^700)"""
    return math.exp(x) if x < 700 else math.inf

def fl(q):
    """overflow-safe float of a Fraction"""
    try: return float(q)
    except OverflowError: return math.inf if q > 0 else -math.inf

def ln_up(j): return Q(1, j) - Q(1, 2 * j * j) + Q(1, 3 * j ** 3)

ODDP = [p for p in range(3, 3001) if all(p % d for d in range(2, int(p ** .5) + 1))]

# ---------------------------------------------------------------- the certificate
def build(k2, nn, row):
    m = mass(k2, nn); o = mom(k2, nn)
    if o is None: raise SystemExit(f'no σ=0 moment data with real_mom_bound for segment {nn}')
    assert o['t0'] == m['t0'] and o['zl'] == m['zl'] and o['Z'] == m['Z'], 'mass/moment mismatch'
    assert [p for _, p in o['js']] == ODDP
    L1 = Q(repr(row['L1'])); Lam = Q(repr(row['Lam']))
    Z = m['Z']; assert Z % 3 == 0; jlo = Z // 3
    Yc = int(math.floor(row['yf'] * 1512 + 1e-9))
    zl, t0 = m['zl'], m['t0']
    assert Z * Lam * L1 / 4536 <= zl and 20 <= Z * L1 / 4536 and L1 >= Q(4283, 100)
    prod = Q(1)
    for p in ODDP: prod *= Q(p - 2, p - 1)
    vs = rd_dn(prod, 64)
    vQ = t0 * vs
    aQ = zl / (Z * (1 - Q(1, 2000)))
    aLo = rd_dn(aQ, 40)
    E = rd_dn(tay(aLo, 30), 64)
    for j, p in o['js']:
        assert p <= E ** j, ('slack', j, p)
        assert Q(j - 1) <= 2 * t0 * Z and j <= Z + 1
    nM, nO, W = m['n'], o['n'], o['W']
    rr = o['rr']; lrr = math.log(rr)
    Kmax = min(nM, nO) - 1
    lv = math.log(float(vQ)); L = float(L1)
    def Tlo(K): return slot(96, m['Y'][1], K) / 2 ** 40
    def Tup(K): return slot(96, m['Y'][0], K) / 2 ** 40
    def lM(eps, K):
        s = slot(W, o['Y'][0 if eps else 1], K)
        return -1e300 if s == 0 else K * lrr + math.log(s) - 40 * math.log(2)
    def R_of(K): return rd_up(aQ * K, 30)
    # lower capacity
    best = None
    for K in range(Z + 1, Kmax + 1):
        R = R_of(K)
        if R > L1: break
        e = 2 * xp(lM(False, K) - lv - L / 2) * (max(6.254, 43 / 80 * float(R)) + L / 800)
        val = 1 - Tlo(K) - e
        if best is None or val > best[0]: best = (val, K)
    Klo = best[1]
    # bins
    def sb(j):
        A = j * L / 1512; B = (j + 1) * L / 1512
        return math.log((j + 1) / j) + (A * math.exp(-A / 2) + B * math.exp(-B / 2) + L / 1512 * (A + 1) * math.exp(-A / 2)) / 25
    binK = []
    for j in range(jlo, Yc):
        s = sb(j); hb = s / (1 - math.exp(-j * L / 1512)); cap = L1 * (1 - Q(j + 1, 1512))
        bb = None
        for K in range(Z + 1, Kmax + 1):
            R = R_of(K)
            if R > cap: break
            r = 0.5 - (j + 1) / 1512
            e = 2 * s * xp(lM(True, K) - lv - r * L) * (max(6.254, 43 / 80 * float(R)) + (43 / 80 * (j + 1) / 1512 + 1 / 800) * L)
            val = hb * (1 + Tup(K)) + e
            if bb is None or val < bb[0]: bb = (val, K)
        binK.append((j, bb[1]))
    def Mval(eps, K):
        return ceil_q(rr ** K * slot(W, o['Y'][0 if eps else 1], K) / 2 ** 40)
    Tm = Q(slot(96, m['Y'][1], Klo), 2 ** 40); Rlo = R_of(Klo); Mlo = Mval(False, Klo)
    bins = [dict(j=j, K=K, R=R_of(K), Tp=Q(slot(96, m['Y'][0], K), 2 ** 40), Mp=Mval(True, K))
            for j, K in binK]
    # u = exp(-L1/3024) ≤ ub; powers
    x = L1 / 3024
    ub = Q(ceil_q(Q(2 ** 64) / tay(x, 16)), 2 ** 64)
    assert 1 / ub <= tay(x, 16)
    # pw[m] = n_m / 2^e_m ≥ ub · pw[m-1], with about 80 significant bits
    pwE = [(1, 0)]; pw = [Q(1)]
    for _ in range(1512):
        t = ub * pw[-1]
        e = 80 + max(0, -math.floor(math.log2(t.numerator) - math.log2(t.denominator)))
        n = ceil_q(t * 2 ** e)
        pwE.append((n, e)); pw.append(Q(n, 2 ** e))
    P = lambda k: pw[k] if k < len(pw) else Q(0)
    def sbin_up(j):
        return ln_up(j) + Q(1, 25) * ((j * L1 / 1512) * P(j) + ((j + 1) * L1 / 1512) * P(j + 1) +
                                      (L1 / 1512) * ((j * L1 / 1512) + 1) * P(j))
    hT = []; eT = []
    for b in bins:
        j = b['j']
        assert j >= 1 and b['Tp'] >= 0 and b['Mp'] >= 0 and P(2 * j) < 1 and ln_up(j) >= 0
        assert Q(j + 1, j) <= tay(ln_up(j), 6) and 2 * (j + 1) <= 1512
        assert Z + 1 <= b['K'] and aQ * b['K'] <= b['R'] <= L1 * (1 - Q(j + 1, 1512)) and 3 * (j + 1) <= 1512
        su = sbin_up(j)
        hT.append(rd_up(su / (1 - P(2 * j)) * (1 + b['Tp'])))
        eT.append(rd_up(2 * su * b['Mp'] / vQ * (P(1512 - 2 * (j + 1)) *
                  (max(Q(3127, 500), Q(43, 80) * b['R']) + (Q(43, 80) * (Q(j + 1) / 1512) + Q(1, 800)) * L1))))
    elo = 2 * Mlo / vQ * (P(1512) * (max(Q(3127, 500), Q(43, 80) * Rlo) + Q(1, 800) * L1))
    assert P(2 * jlo) < Q(1, 2)
    sq = L1 / (2 * vQ * (1 / P(2 * jlo) - 2))
    end = 6 * L1 / vQ * P(1512)
    net = (1 - Tm) - Q(1, 2) * sum(hT) - sq - end - (elo + Q(1, 2) * sum(eT))
    ordLo = rd_dn(net, 40)
    assert Z + 1 <= Klo and aQ * Klo <= Rlo <= L1
    info = dict(seg=nn, L1=row['L1'], Lam=row['Lam'], Klo=Klo, ordLo=fl(ordLo),
                lowerMain=fl(1 - Tm), halfMain=fl(sum(hT) / 2), errOrd=fl(elo + sum(eT) / 2),
                sqT=fl(sq), endT=fl(end),
                py_lower=row['lower'], py_half=row['half'], py_err=row['err'], py_rem=row['rem'],
                py_ord=row['lower'] - row['half'] - (row['err'] - row['rem']), py_net=row['net'])
    return dict(real=o['real'], L1=L1, Lam=Lam, Z=Z, jlo=jlo, Yc=Yc, vs=vs, Klo=Klo, Rlo=Rlo, Tm=Tm, Mlo=Mlo,
                bins=bins, ub=ub, pwE=pwE, ordLo=ordLo, aLo=aLo, E=E, W=W, m=m, info=info)

def q(v):
    v = Q(v)
    return str(v.numerator) if v.denominator == 1 else f'{v.numerator} / {v.denominator}'

def lean(nn, c):
    Sg = f'ChenRay.Ray.Packed.Seg{nn}'; Mm = f'ChenRay.Ray.Mom.S{nn}s0'
    bins = ',\n  '.join(f'⟨{b["j"]}, {b["K"]}, {q(b["R"])}, {q(b["Tp"])}, {q(b["Mp"])}⟩' for b in c['bins'])
    pwE = ', '.join(f'({n}, {e})' for n, e in c['pwE'])
    m = c['m']; take = m['take']
    if c['real']:
        rmb = f'{Mm}.real_mom_bound hP hL hz1 hz2'
        extra = ''
    else:
        rmb = 'mom_real hP hL hz1 hz2'
        extra = f'''
/-- The real moments (`real_mom_le` composed with the segment's `mom_bound_z`). -/
theorem mom_real (hP : T0Premise) (hL : LabelPremise) {{z : ℝ}} (hz1 : Real.exp 20 ≤ z)
    (hz2 : Real.log z ≤ {Mm}.zl) :
    ∀ ε (kk : ℤ), kk.toNat < {Mm}.n →
      M ε kk ((realPItems z {Mm}.Z {Mm}.js).map (scale (uw 0))) ≤
        Real.exp (({Mm}.alpha : ℝ) * kk.toNat) *
          ((slot {c['W']} (if ε then {Mm}.Yfin.1 else {Mm}.Yfin.2) kk.toNat : ℝ) / 2 ^ 40) :=
  fun ε kk hk => (real_mom_le hL hz1 (by unfold {Mm}.Z; norm_num) (by unfold {Mm}.Z; norm_num) hz2
    (by norm_num) (by unfold {Mm}.alpha {Mm}.zl {Mm}.Z; push_cast; norm_num)
    (by unfold {Mm}.alpha; norm_num) {Mm}.js ε kk).trans ({Mm}.mom_bound_z hP hz1 hz2 ε kk hk)
'''
    return f'''import ChenRay.Errors.OrdCertNet
import ChenRay.Ray.Packed.Real{nn}
import ChenRay.Ray.Mom.S{nn}s0
import ChenRay.Support.RealMoments

/-! Ordinary certificate of ray segment {nn} (`L1 = {c['info']['L1']}`, `Λ = {c['info']['Lam']}`):
`ordLo ≈ {c['info']['ordLo']:.9f}`. Generated by `scripts/gen_ordcert.py`. -/

namespace ChenRay.Ray.OrdCert.OC{nn}

open ChenRay.Errors ChenRay.Errors.OSegQ ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support
  ChenRay.Labels ChenRay.Pack BuchstabSwitchingK2.FiniteSlabs Real

set_option maxRecDepth 100000

def bins : List OBinQ := [
  {bins}]

def D : OSegQ where
  L1 := {q(c['L1'])}
  Λ := {q(c['Lam'])}
  Z := {c['Z']}
  jlo := {c['jlo']}
  Yc := {c['Yc']}
  js := {Mm}.js
  zl := {Sg}.zl
  t0 := {Sg}.t0
  vs := {q(c['vs'])}
  Klo := {c['Klo']}
  Rlo := {q(c['Rlo'])}
  Tm := {q(c['Tm'])}
  Mlo := {q(c['Mlo'])}
  bins := bins

def pwE : List (ℕ × ℕ) := [{pwE}]

def pw : List ℚ := pwE.map fun ne => (ne.1 : ℚ) / 2 ^ ne.2

def ub : ℚ := {q(c['ub'])}

def aLo : ℚ := {q(c['aLo'])}

def E : ℚ := {q(c['E'])}

/-- The certified lower bound of `lowerMain - halfMain - sqT - endT - errOrd`. -/
def ordLo : ℚ := {q(c['ordLo'])}

theorem basic_ok : D.basicChk aLo E = true := by decide +kernel

theorem sorted_ok : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) D.js := by decide +kernel

theorem js_ok : D.js.map Prod.snd = oddP3000 := by decide +kernel

theorem js_mass : {Sg}.js = {Mm}.js := by decide +kernel

theorem tab_ok : D.tabChk {Sg}.n {Sg}.Yfin = true := by decide +kernel

theorem mom_ok : D.momChk {Mm}.n {c['W']} {Mm}.Yfin {Mm}.rr = true := by decide +kernel

theorem net_ok : D.netChk pw ub ordLo = true := by decide +kernel

theorem tab_z (hP : T0Premise) : ∀ z, exp 20 ≤ z → Real.log z ≤ (D.zl : ℝ) → ∀ k < {Sg}.n,
    D.toSeg.Tab z true k ≤ (slot 96 {Sg}.Yfin.1 k : ℝ) / 2 ^ 40 ∧
    D.toSeg.Tab z false k ≤ (slot 96 {Sg}.Yfin.2 k : ℝ) / 2 ^ 40 := by
  intro z hz1 hz2
  have h := seg_tab_bound {Sg}.n 40 {m['b']} (by decide) (by norm_num) (by norm_num)
    (winHyp_primes (primesDesc z) (Z := {Sg}.Z) (by decide) fun p hp => by
      have := primesDesc_ge z p hp; unfold {Sg}.Z; omega)
    {Sg}.t0 (t0_ge_chk hP {Sg}.t0_ok hz1 hz2) {Sg}.js _ _ _ _ {m['a']}
    {Sg}.smalls_ok {Sg}.cells_ok (by unfold {Sg}.t0 {Sg}.Z; norm_num)
    (by rw [List.take_append_drop, List.take_append_drop]; exact {Sg}.metas_ok) {Sg}.Yfin
    (by rw [List.take_append_drop]; exact {Sg}.run_all)
  have e : D.toSeg.Tab z = (segItems (endpoint (gOf (primesDesc z))) {Sg}.Z
      (primesDesc z).length {Sg}.js).foldr Step (fun _ _ => 0) := by
    rw [js_mass]; rfl
  rw [e]; exact h

{extra}
theorem valid (hP : T0Premise) (hL : LabelPremise) : D.toSeg.Valid :=
  valid_of_chk D basic_ok sorted_ok js_ok {Sg}.t0_ok (tab_z hP) tab_ok
    (fun _ hz1 hz2 => {rmb})
    (exp_le_of_chk {Mm}.r_ok) mom_ok

theorem net : (ordLo : ℝ) ≤ D.toSeg.lowerMain - D.toSeg.halfMain - D.toSeg.sqT - D.toSeg.endT -
    D.toSeg.errOrd :=
  net_of_chk (by decide) net_ok

/-- The ordinary side of segment {nn}: `X · V_N · ordLo ≤ ordinaryScore .linear N Zs Y` for every even
`N` with `log N ∈ [L1, Λ L1]`, `Zs = ⌈exp(Z log N / 4536)⌉₊ - 1`, `Y ≤ exp(Yc log N / 1512)`. -/
theorem ordinary (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hP : T0Premise) {{N : ℕ}} (heven : Even N)
    (hN1 : (D.L1 : ℝ) ≤ Real.log N) (hN2 : Real.log N ≤ (D.Λ : ℝ) * D.L1) {{Y : ℝ}}
    (hY : Y ≤ exp (D.Yc * Real.log N / 1512)) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N) * ordLo ≤
      ordinaryScore .linear N (D.toSeg.Zs N) Y :=
  ordinary_of_cert hGRH hL hP D (valid hP hL) net heven hN1 hN2 hY

end ChenRay.Ray.OrdCert.OC{nn}
'''

if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('seg', nargs='+')
    ap.add_argument('--data', default=K2DEF)
    ap.add_argument('--out', default=os.path.join(K2DEF, 'ChenRay/Ray/OrdCert'))
    ap.add_argument('--chain', default=CHAIN)
    ap.add_argument('--dry', action='store_true')
    ap.add_argument('--base', type=int, default=None,
                    help='segment number of the chain\'s first line (default 0; 34 for the up chain)')
    a = ap.parse_args()
    rows = [json.loads(l) for l in open(a.chain)]
    base = a.base if a.base is not None else (34 if a.chain.endswith('_357_up.jsonl') else 0)
    os.makedirs(a.out, exist_ok=True)
    for s in a.seg:
        nn = '%02d' % int(s)
        c = build(a.data, nn, rows[int(s) - base])
        if not a.dry:
            open(os.path.join(a.out, f'OC{nn}.lean'), 'w').write(lean(nn, c))
        print(json.dumps(c['info']), flush=True)
