import sys, json, itertools
sys.path.insert(0, '/home/claude/indep/ray')
import cont as CT
a = float(sys.argv[1])
for zf, yf in itertools.product((0.088, 0.096, 0.105, 0.115, 0.125), (0.33, 0.345, 0.36)):
    best = None
    for th in (0.43, 0.44, 0.45, 0.46):
        try:
            r = CT.net_at(a, th, zf=zf, yf=yf)
        except (AssertionError, ValueError):
            continue
        if best is None or r['net'] > best['net']:
            best = r
    if best:
        print(json.dumps(dict(zf=zf, yf=yf, th=best['th'], net=best['net'], half=best['half'], lower=best['lower'], main=best['main'], rem=best['rem'])), flush=True)
