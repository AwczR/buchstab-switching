"""Per-segment net with the box majorant of swHi (pieces of width W): python3 swhi_box.py W NN ..."""
import sys, json, math
sys.path.insert(0, '.')
import swhi as M
CH = '/mnt/project-files/ray-analysis/code/'
C = [json.loads(l) for fn in ('dponly_chain_200_357.jsonl', 'dponly_chain_357_up.jsonl') for l in open(CH + fn)]
for nn in sys.argv[2:]:
    D = M.seg(nn); S = D['S']; x = C[int(nn)]
    a = float(S['L1']); b = float(S['Lam'] * S['L1']); k = max(1, math.ceil((b - a) / float(sys.argv[1])))
    rows = [M.swHi_box(D, a + (b - a) * j / k, a + (b - a) * (j + 1) / k) for j in range(k)]
    w = max(rows, key=lambda r: r['swHi'])
    ordpy = x['lower'] - x['half'] - (x['err'] - x['rem'])
    print('%s k=%3d ordLo=%.6f (py %.6f, d=%+.1e) T2=%.6f (py sw %.6f) T3=%.2e (py %.2e) net=%+.2e pynet=%+.2e' % (
        nn, k, float(S['ordLo']), ordpy, float(S['ordLo']) - ordpy, w['T2'], x['sw'], w['T3'], x['rem'],
        float(S['ordLo']) - w['swHi'], x['net']), flush=True)
