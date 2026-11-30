"""Wide cell: the ordinary budget once on [a,b] (no width loss), the switched term on sub-cells of
width <= sw_w with the switched sieve level k_s fixed from the left end a (valid for all L >= a)."""
import sys, math, json, time
sys.path.insert(0, '/home/claude/indep')
import cover as CV, ordinary as O, switched as S

def wide_cell(a, b, sw_w=0.5, thetas=(0.44, 0.45, 0.46, 0.47, 0.48)):
    t0 = time.time()
    h, Z, Y, w, pcs = CV.params(a, b)
    ordsnap, swsnap = CV.one_pass(a, h, Z, thetas)
    od = O.ordinary_budget(a, b, h, Z, Y, snap=ordsnap)
    t_ord = time.time() - t0
    n = max(1, math.ceil((b - a) / sw_w - 1e-9))
    edges = [a + (b - a) * i / n for i in range(n + 1)]
    zs_orig = S.zs_of
    best = None
    for th in thetas:
        fixed = zs_orig(th, a, h)
        S.zs_of = lambda theta, aa, hh, _f=fixed: _f
        worst = None
        for lo, hi in zip(edges, edges[1:]):
            sw = S.switched(lo, hi, h, Z, Y, th, pieces=pcs, w=w, snap=swsnap[th])
            cost = sw['main'] + sw['rem'] + sw['endpoint']
            if worst is None or cost > worst[0]:
                worst = (float(cost), lo, hi, float(sw['main']), float(sw['rem']))
        S.zs_of = zs_orig
        net = float(od['budget']) - worst[0]
        if best is None or net > best['net']:
            best = dict(a=a, b=b, theta=th, net=net, budget=float(od['budget']), worst_sub=worst[1:3],
                        main=worst[3], rem=worst[4], nsub=n)
    best['secs_total'] = round(time.time() - t0, 1); best['secs_ordinary'] = round(t_ord, 1)
    return best

if __name__ == '__main__':
    a, b = float(sys.argv[1]), float(sys.argv[2]); sw_w = float(sys.argv[3]) if len(sys.argv) > 3 else 0.5
    print(json.dumps(wide_cell(a, b, sw_w)))
