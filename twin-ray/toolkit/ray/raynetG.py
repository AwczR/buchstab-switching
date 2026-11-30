"""raynet with the pure label majorant G (scale covariant) in place of the hybrid H."""
import sys, json
sys.path.insert(0, '/home/claude/indep/ray')
import raynet, gmom, cont as CT
def Hsub(lD, X, sig, hg=0.025, P1=1e5):
    L = gmom.G_raw(lD, X, sig, hg)
    if getattr(gmom.H_moments, 'raw', False): return L
    return {s: (L(s, 0, lD), L(s, 1, lD)) for s in sig}
Hsub.raw = True
gmom.H_moments = Hsub
if __name__ == '__main__':
    a = float(sys.argv[1])
    for th in [float(x) for x in sys.argv[2:]]:
        r = CT.net_at(a, th)
        print(json.dumps({k: (round(v, 6) if isinstance(v, float) else v) for k, v in r.items()}), flush=True)
