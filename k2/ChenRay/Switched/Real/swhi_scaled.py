"""Float model of the N-scaled switched constant (pieces of width ~W in log N).

  python3 swhi_scaled.py JSONDIR W NN [NN ...]      # run from k2/ChenRay/Switched/Real

On a piece [a', b'] of [L1, Λ L1]: log z_s = Z_w log N/4536 - 1/1000 (T1, T2 as in swhi_box), and the
switched moments at α_N = (1 - σ) log N/(4536 (1 - η)) bounded by the convex interpolation
(Support/MomInterpC.segM_interp_max) of the bottom (JSONDIR/W<NN>b0.json, W<NN>bh.json, gen_mom.py with
ALAM = 1) and top (Ray/Mom/W<NN>s0, sh) runs: M_σ(N) <= e^{α_N K} max(s_bottom, s_top), s = e^{-α K} M.
The support factor is a_N K, a_N = log N/(4536 (1 - η)). Prints one row per segment (worst piece)."""
import sys, json, math, re
import mpmath
import swhi

ETA = 1 / 2000


def scaled_slots(nn, D, jd):
    """(s0b, s0t, shb, sht): the scaled moments e^{-α K} M at bottom and top, natural units."""
    out = []
    for s, b in (('s0', 'b0'), ('sh', 'bh')):
        ms = swhi.rd(f'Ray/Mom/W{nn}{s}.lean')
        W = int(re.search(r'slot (\d+) \(if ε', ms).group(1))
        Ym = swhi.yfin(f'Ray/Mom/W{nn}{s}.lean', f'Ray/Mom/W{nn}{s}')
        st = swhi.slot(W, Ym[0], D['K']) / 2 ** 40
        j = json.load(open(f'{jd}/W{nn}{b}.json'))
        assert j['K'] == D['K'], (j['K'], D['K'])
        ab = j['alpha'][0] / j['alpha'][1]
        sb = math.exp(j['logMt'] - ab * j['K'])
        out += [sb, st]
    return out


def run(jd, width, nn):
    D = swhi.seg(nn)
    S = D['S']; K = D['K']
    a = float(S['L1']); b = float(S['Lam'] * S['L1'])
    s0b, s0t, shb, sht = scaled_slots(nn, D, jd)
    npc = max(1, math.ceil((b - a) / width - 1e-9))
    worst = None
    params = None
    for i in range(npc):
        a1 = a + (b - a) * i / npc; b1 = a + (b - a) * (i + 1) / npc
        al = b1 / (4536 * (1 - ETA))
        E = dict(D)
        E['M0'] = mpmath.exp(al * K) * max(s0b, s0t)
        E['MH'] = mpmath.exp(al / 2 * K) * max(shb, sht)
        E['INFL'] = al * K
        r = swhi.swHi_box(E, a1, b1)
        if params is None:
            params = r['params']
        r['piece'] = (a1, b1)
        if worst is None or r['swHi'] > worst['swHi']:
            worst = r
    ordLo = float(S['ordLo'])
    return dict(seg=nn, ordLo=ordLo, T1=float(worst['T1']), T2=float(worst['T2']), T3=float(worst['T3']),
                swHi=float(worst['swHi']), net=float(ordLo - worst['swHi']), piece=worst['piece'], pieces=npc,
                bot_over_top0=s0b / s0t, bot_over_toph=shb / sht)


if __name__ == '__main__':
    jd = sys.argv[1]; width = float(sys.argv[2])
    for nn in sys.argv[3:]:
        print(json.dumps(run(jd, width, nn)), flush=True)
