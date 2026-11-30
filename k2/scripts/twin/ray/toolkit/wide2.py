"""Wide cell v2: ordinary once on [a,b] for every needed y-cutoff (prefix of the q-bins);
switched per sub-cell [lo,hi] with Y and k_s rescaled to lo (y/L and k_s/L do not drift)."""
import sys, math, json, time
sys.path.insert(0, '/home/claude/indep')
import cover as CV, ordinary as O, switched as S

def ysub(lo, hi, h, Z, yf=0.33):
    Y = int(math.floor(yf * lo / h))
    while Z * h + 3 * Y * h <= hi + 1e-9:
        Y += 1
    return Y

def wide_cell(a, b, sw_w=0.5, thetas=(0.44, 0.45, 0.46, 0.47, 0.48)):
    t0 = time.time()
    h, Z, Y, w, pcs0 = CV.params(a, b)
    ordsnap, swsnap = CV.one_pass(a, h, Z, thetas)
    n = max(1, math.ceil((b - a) / sw_w - 1e-9))
    edges = [a + (b - a) * i / n for i in range(n + 1)]
    subs = [(lo, hi, ysub(lo, hi, h, Z)) for lo, hi in zip(edges, edges[1:])]
    bud = {}
    for _, _, Ys in subs:
        if Ys not in bud:
            bud[Ys] = float(O.ordinary_budget(a, b, h, Z, Ys, snap=ordsnap)['budget'])
    t_ord = time.time() - t0
    worst = None
    for lo, hi, Ys in subs:
        zl, yl = Z * h, Ys * h
        pcs = sorted(set(round((zl + (yl - zl) * f) / h) * h for f in (0.15, 0.3, 0.45, 0.6, 0.75, 0.9)))
        best = None
        _, swsub = CV.one_pass(lo, h, Z, thetas)
        for th in thetas:
            sw = S.switched(lo, hi, h, Z, Ys, th, pieces=pcs, w=w, snap=swsub[th])
            net = bud[Ys] - float(sw['main'] + sw['rem'] + sw['endpoint'])
            if best is None or net > best[0]:
                best = (net, th, float(sw['main']), float(sw['rem']), bud[Ys])
        if worst is None or best[0] < worst[0]:
            worst = best + (lo, hi, Ys * h)
    return dict(a=a, b=b, net=worst[0], theta=worst[1], main=worst[2], rem=worst[3], budget=worst[4],
                worst_sub=worst[5:7], ylog=worst[7], nsub=n,
                secs_total=round(time.time() - t0, 1), secs_ordinary=round(t_ord, 1))

if __name__ == '__main__':
    a, b = float(sys.argv[1]), float(sys.argv[2]); sw_w = float(sys.argv[3]) if len(sys.argv) > 3 else 0.5
    print(json.dumps(wide_cell(a, b, sw_w)), flush=True)
