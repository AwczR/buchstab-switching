"""Chain of twin hybrid range segments [L, Lam L] from L0 until Lend (mirrors indep/ray/hyb_chain2.py).
Usage: python3 twin_chain.py L0 Lend > chain.jsonl     (env P1=3000 HK0=4536 TLO=0.485 LOGW=1)"""
import sys, subprocess, json, os, math
HERE = os.path.dirname(os.path.abspath(__file__))
L = float(sys.argv[1]); Lend = float(sys.argv[2])
lams = [1.08, 1.06, 1.04, 1.03, 1.02, 1.01, 1.005, 1.0025, 1.00125]
combos = [(0.45, 0.31), (0.45, 0.30), (0.4475, 0.31), (0.455, 0.31), (0.46, 0.31), (0.45, 0.32), (0.44, 0.32)]
env = dict(os.environ); env.setdefault('P1', '3000'); env.setdefault('HK0', '4536')
def run(L, th, yf, lam):
    zf = max(0.096, 20.3 / L)
    try:
        out = subprocess.run(['nice', 'python3', os.path.join(HERE, 'twin_rc.py'), repr(L), str(th), str(yf), '3000', repr(zf), str(lam)],
                             capture_output=True, text=True, env=env, timeout=2400).stdout
    except subprocess.TimeoutExpired:
        return None
    for l in out.splitlines():
        if l.startswith('{'): return json.loads(l)
    return None
prev = combos[0]; lam_i = len(lams) - 3; first = True
while L < Lend:
    got = None
    for li in range(lam_i, len(lams)):
        lam = lams[li]
        order = [prev] + [c for c in combos if c != prev]
        ntry = 1 if (li == lam_i and not first) else 4      # the optimistic (larger) step: one try
        for th, yf in order[:ntry]:
            r = run(L, th, yf, lam)
            if r and r['net'] > 0 and r['nbad'] == 0:
                got = r; prev = (th, yf); break
        if got: break
    if not got:
        print(json.dumps(dict(L1=L, stuck=1)), flush=True); break
    print(json.dumps(got), flush=True)
    first = False
    lam_i = max(0, lams.index(got['Lam']) - 1)
    L = math.floor(L * got['Lam'] * (1 - 1e-9) * 1e6) / 1e6     # round DOWN: no gaps
print(json.dumps(dict(done=L)), flush=True)
