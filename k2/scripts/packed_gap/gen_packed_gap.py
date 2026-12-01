#!/usr/bin/env python3
"""Generate the packed gap-DP trajectory modules `OrdAuditChunks/PG<T>*.lean` and rewrite the
sweeps in `OrdAuditChunks/OrdCh*.lean` to use them.

Usage (from k2/):  python3 scripts/packed_gap/gen_packed_gap.py <dumpdir>
where <dumpdir> holds the output of dump_bins.lean. Integer arithmetic only.
"""
import os, re, sys
sys.set_int_max_str_digits(0)

W, S, B = 216, 96, 108          # slot width, scale 2^S, slot bound 2^B
STEP_BUDGET = 15_000_000        # kernel work per S module (units: coefficient terms x slots)
CUT_BUDGET = 5_000_000          # kernel work per run theorem
DATA_BYTES = 3_000_000          # target size of a data module
S28 = 10**28
ONE = 1 << S
ROOT = 'BuchstabSwitchingK2/FiniteSlabs/OrdAuditChunks'
MOD = 'BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks'
TRAJ = {'T1Hi': (1, 1962), 'T1Lo': (1, 919), 'T2': (2, 961), 'T4': (4, 745),
        'T8L': (8, 982), 'T8LF': (8, 561), 'T8Q': (8, 457), 'T16': (16, 461)}
HDR = """set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000
"""

def cdiv(n, d): return -((-n) // d)
def minCap(side, r, cost):
    if side == 0: return (2 * ((r - 1) // 2) + 3) * cost + 1
    if r == 1: return cost
    return (2 * ((r - 2) // 2) + 4) * cost + 1

def load(fn):
    bins = {}
    for l in open(fn):
        if l[0] in 'HG': continue
        j, skip, surv, rest = l.split(' ', 3)
        cs = [int(x) for x in rest.strip('[] \n').split(',') if x.strip()]
        bins[int(j)] = (int(skip), int(surv), cs)
    return bins

class Packed:
    def __init__(self, n):
        self.n = n
        self.ones = sum(1 << (W * i) for i in range(n))
        self.MN = (1 << (W * n)) - 1
        self.L = (ONE - 1) * self.ones
        self.H = ((1 << W) - (1 << B)) * self.ones
    def low(self, x, a): return x & ((1 << (W * a)) - 1)
    def mg(self, a, x): return x - self.low(x, a)
    def sh(self, t, x): return (x << (W * t)) & self.MN
    def ind(self, a, b): return self.mg(a, self.low(self.ones, b))
    def ceil(self, x):
        M = x + self.L
        return (M - (M & self.L)) >> S
    def step(self, j, bp, Y):
        E, IP = bp
        out = []
        for side in (0, 1):
            acc = Y[side] * ONE
            for i, e in enumerate(E):
                src = Y[1 - side] if i % 2 == 0 else Y[side]
                acc += e * self.mg(minCap(side, i + 1, j), self.sh((i + 1) * j, src))
                if i % 2 == side:
                    acc += (e * ONE) * self.ind(0 if i == 0 else minCap(side, i, j), (i + 3) * j + 1)
            out.append(self.ceil(IP * self.ceil(acc)))
        Es = sum(E); M = (1 << B) * ONE + Es * (1 << B) + Es * ONE
        assert M + ONE <= 1 << W and IP * (M // ONE + 1) + ONE <= 1 << W, 'okG'
        assert out[0] & self.H == 0 and out[1] & self.H == 0, 'fitsB'
        return tuple(out)

def binP(bin_):
    skip, surv, cs = bin_
    if skip: return None
    return ([cdiv(c * ONE, S28) if c > 0 else 0 for c in cs], cdiv(S28 * ONE, surv))

def lit(v):
    ch = []
    while v:
        ch.append(v & ((1 << 8192) - 1)); v >>= 8192
    return '0' if not ch else 'PackedGap.ofChunks [%s]' % ', '.join('0x%x' % c for c in ch)

def binLit(bp):
    if bp is None: return 'none'
    return 'some ⟨[%s], %d⟩' % (', '.join(map(str, bp[0])), bp[1])

def needed_checkpoints():
    need = {t: set() for t in TRAJ}
    for f in sorted(os.listdir(ROOT)):
        if re.fullmatch(r'OrdCh\d\d\.lean', f):
            for t, z in re.findall(r'Traj(T\w+?)\.g_(\d+)\b', open(os.path.join(ROOT, f)).read()):
                need[t].add(int(z))
    return need

def gen_traj(t, dumpdir, zs):
    si, cap = TRAJ[t]; n = cap + 1; P = Packed(n)
    bins = load(os.path.join(dumpdir, t + '.txt'))
    zmax = max(zs)
    assert 2 * zmax <= cap
    bl = [binP(bins[j]) for j in range(1, zmax + 1)]
    wt = [0] + [0 if bp is None else (len(bp[0]) + 4) * n for bp in bl]
    # cut points: needed checkpoints, plus extra cuts keeping each step under the budget
    cuts = [0]; acc = 0
    for j in range(1, zmax + 1):
        acc += wt[j]
        if j in zs or acc > CUT_BUDGET or j == zmax:
            cuts.append(j); acc = 0
    # states at cuts
    st = {0: (0, 0)}; Y = (0, 0)
    for j in range(1, zmax + 1):
        if bl[j - 1] is not None: Y = P.step(j, bl[j - 1], Y)
        if j in cuts: st[j] = Y
    ns = 'PG' + t
    files = []
    # bins module
    L = ['import BuchstabSwitchingK2.FiniteSlabs.PackedGap.Sound', 'import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data', '', HDR,
         'namespace BuchstabSwitchingK2.FiniteSlabs', 'namespace %s' % ns, '',
         '/-- Packed gap-DP bin data of bins `1 .. %d` (`stepInv = %d`, `cap = %d`). -/' % (zmax, si, cap),
         'def bins : List (Option PackedGap.BinP) := [\n  %s]' % ',\n  '.join(binLit(x) for x in bl), '',
         'theorem bins_ok : PackedGap.binsOK (bins18For %d) %d %d 1 bins = true := by decide +kernel' % (si, S, cap), '',
         'end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
    files.append((ns + '_Bins', '\n'.join(L)))
    # data modules
    dmod = {}; groups = []; cur = []; size = 0
    for z in cuts:
        txt = 'def P_%d : Nat × Nat :=\n  (%s,\n   %s)\n' % (z, lit(st[z][0]), lit(st[z][1]))
        if cur and size + len(txt) > DATA_BYTES:
            groups.append(cur); cur = []; size = 0
        cur.append((z, txt)); size += len(txt)
    groups.append(cur)
    for k, g in enumerate(groups):
        name = '%s_D%d' % (ns, k)
        for z, _ in g: dmod[z] = name
        L = ['import BuchstabSwitchingK2.FiniteSlabs.PackedGap.Step', '', HDR, 'namespace BuchstabSwitchingK2.FiniteSlabs',
             'namespace %s' % ns, ''] + [txt for _, txt in g] + ['end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
        files.append((name, '\n'.join(L)))
    # step modules
    steps = [(cuts[i], cuts[i + 1], sum(wt[cuts[i] + 1:cuts[i + 1] + 1])) for i in range(len(cuts) - 1)]
    sgroups = []; cur = []; acc = 0
    for a, b, w in steps:
        if cur and acc + w > STEP_BUDGET:
            sgroups.append(cur); cur = []; acc = 0
        cur.append((a, b)); acc += w
    sgroups.append(cur)
    smods = []
    for k, g in enumerate(sgroups):
        name = '%s_S%d' % (ns, k); smods.append(name)
        imps = sorted({dmod[a] for a, _ in g} | {dmod[b] for _, b in g})
        L = ['import %s.%s_Bins' % (MOD, ns)] + ['import %s.%s' % (MOD, d) for d in imps] + ['', HDR,
             'namespace BuchstabSwitchingK2.FiniteSlabs', 'namespace %s' % ns, '']
        for a, b in g:
            L.append('theorem run_%d : PackedGap.runG %d %d %d %d (%d + 1) ((bins.drop %d).take (%d - %d)) P_%d = some P_%d := by\n  decide +kernel' % (b, W, n, S, B, a, a, b, a, a, b))
        L += ['', 'end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
        files.append((name, '\n'.join(L)))
    # aggregator
    L = ['import %s.%s' % (MOD, m) for m in smods] + ['', HDR, 'namespace BuchstabSwitchingK2.FiniteSlabs', 'namespace %s' % ns, '',
         '/-- The packed gap states at the checkpoints dominate the Rosser gap function. -/',
         'theorem ok_0 : PackedGap.PackedGapOK (bins18For %d) %d %d %d %d %d 0 P_0 :=\n  PackedGap.packedGapOK_zero _ _ _ _ _ _' % (si, W, n, S, B, si)]
    for a, b, _ in steps:
        L.append('theorem ok_%d : PackedGap.PackedGapOK (bins18For %d) %d %d %d %d %d %d P_%d :=\n  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok\n    (by decide) (by decide) (by decide) run_%d ok_%d' % (b, si, W, n, S, B, si, b, b, b, a))
    L += ['', 'end %s' % ns, 'end BuchstabSwitchingK2.FiniteSlabs', '']
    files.append((ns, '\n'.join(L)))
    return files, n

def rewrite_ordch(ns_n):
    for f in sorted(os.listdir(ROOT)):
        if not re.fullmatch(r'OrdCh\d\d\.lean', f): continue
        p = os.path.join(ROOT, f); s = open(p).read()
        # imports
        def imp(m):
            return 'import %s.PG%s' % (MOD, m.group(1))
        s = re.sub(r'import %s\.Traj(T\w+?)_G_Ch\d+' % re.escape(MOD), imp, s)
        lines = s.split('\n'); seen = set(); out = []
        for l in lines:
            if l.startswith('import '):
                if l in seen: continue
                seen.add(l)
            out.append(l)
        s = '\n'.join(out)
        # sweep statements: insert packed parameters after the dpTab (and tml) argument
        s = re.sub(r'theorem sw_\d+ : (checkPlainSweepCerts|checkLinFoldSweepCerts)( sharedGridsExt \S+ \S+)( .*)',
                   lambda m: m.group(0).replace(m.group(1) + m.group(2), m.group(1) + m.group(2) + ' %d %d %d %d PG%s.bins' % (W, ns_n[re.search(r'Traj(T\w+?)\.g_', m.group(3)).group(1)], S, B, re.search(r'Traj(T\w+?)\.g_', m.group(3)).group(1)), 1), s)
        s = re.sub(r'theorem sw_\d+ : (checkQuadFoldSweepCerts)( sharedGridsExt \S+ \S+ \S+)( .*)',
                   lambda m: m.group(0).replace(m.group(1) + m.group(2), m.group(1) + m.group(2) + ' %d %d %d %d PG%s.bins' % (W, ns_n[re.search(r'Traj(T\w+?)\.g_', m.group(3)).group(1)], S, B, re.search(r'Traj(T\w+?)\.g_', m.group(3)).group(1)), 1), s)
        # soundness calls
        def snd(m):
            t = re.search(r'Traj(T\w+?)\.g_\d+', m.group(0)).group(1)
            return m.group(1) + ' (by decide) (by decide) (by decide) (by decide) PG%s.bins_ok' % t + m.group(2)
        s = re.sub(r'(check(?:Plain|QuadFold|LinFold)SweepCerts_sound)( \(by decide\).*)', snd, s)
        s = re.sub(r'Traj(T\w+?)\.g_(\d+)_eq\b', r'PG\1.ok_\2', s)
        s = re.sub(r'Traj(T\w+?)\.g_(\d+)\b', r'PG\1.P_\2', s)
        open(p, 'w').write(s)

def main():
    dumpdir = sys.argv[1]
    need = needed_checkpoints()
    ns_n = {}
    for t in TRAJ:
        if not need[t]: continue
        files, n = gen_traj(t, dumpdir, need[t]); ns_n[t] = n
        for name, txt in files:
            open(os.path.join(ROOT, name + '.lean'), 'w').write(txt)
        print(t, 'checkpoints', len(need[t]), 'modules', len(files), flush=True)
    rewrite_ordch(ns_n)

if __name__ == '__main__':
    main()
