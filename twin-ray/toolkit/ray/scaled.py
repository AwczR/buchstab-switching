"""Experiment: fixed L-fraction parameters (h = L/K0, z, y, theta, pieces as fractions of L).
If the bound is monotone in L under this scaling, one evaluation at L0 covers [L0, inf)."""
import sys, json, math
sys.path.insert(0, '/home/claude/indep')
import cover as C, ordinary as O, switched as S

K0 = 1512

def scaled_cell(a, thetas):
    h = a / K0
    b = a + h
    Z = int(math.floor(0.096 * K0)); Y = int(math.floor(0.33 * K0))
    while Z * h + 3 * Y * h <= b + 1e-9:
        Y += 1
    w = max(0.025, a / 6000.0)
    zl, yl = Z * h, Y * h
    pcs = sorted(set(round((zl + (yl - zl) * f) / h) * h for f in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9)))
    C._ITEMS.clear()
    ordsnap, swsnap = C.one_pass(a, h, Z, thetas)
    od = O.ordinary_budget(a, b, h, Z, Y, snap=ordsnap)
    out = []
    for th in thetas:
        sw = S.switched(a, b, h, Z, Y, th, pieces=pcs, w=w, snap=swsnap[th])
        out.append(dict(th=th, budget=float(od['budget']), lower=float(od['lower']), half=float(od['half_upper']),
                        Tps=sw['Tps'], mass=float(sw['mass']), main=float(sw['main']), rem=float(sw['rem']),
                        end=float(sw['endpoint']), net=float(od['budget'] - sw['main'] - sw['rem'] - sw['endpoint'])))
    return out

if __name__ == '__main__':
    a = float(sys.argv[1])
    for r in scaled_cell(a, (0.44, 0.46, 0.48)):
        print(json.dumps(dict(a=a, **r)), flush=True)
