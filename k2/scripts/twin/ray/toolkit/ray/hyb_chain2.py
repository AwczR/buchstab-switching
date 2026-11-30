"""Chain of hybrid range segments (rigorous mode F2=0, SWJ=0; HK0=4536, P1=3000)."""
import sys, subprocess, json, os
L = float(sys.argv[1]); Lend = float(sys.argv[2])
lams = [1.01, 1.005, 1.0025, 1.00125]
combos = [(0.44, 0.32), (0.445, 0.32), (0.45, 0.32), (0.44, 0.33), (0.45, 0.33), (0.435, 0.32)]
env = dict(os.environ, F2='0', SWJ='0', HK0='4536', P1='3000')
def run(L, th, yf, lam):
    zf = max(0.096, 20.3 / L)
    try:
        out = subprocess.run(['python3', 'hyb_rc.py', str(L), str(th), str(yf), '3000', str(zf), str(lam)],
                             capture_output=True, text=True, env=env, timeout=2400).stdout
    except subprocess.TimeoutExpired:
        return None
    for l in out.splitlines():
        if l.startswith('{'): return json.loads(l)
    return None
prev = combos[0]; lam_i = 0
while L < Lend:
    got = None
    for lam in lams[lam_i:]:
        order = [prev] + [c for c in combos if c != prev]
        for th, yf in order[:3]:
            r = run(L, th, yf, lam)
            if r and r['net'] > 0 and r['nbad'] == 0:
                got = r; prev = (th, yf); break
        if got: break
    if not got:
        print(json.dumps(dict(L1=L, stuck=1)), flush=True); break
    print(json.dumps(got), flush=True)
    lam_i = max(0, lams.index(got['Lam']) - 1)    # next segment: try one step larger first
    L = round(L * got['Lam'] * (1 - 1e-9), 6)
print(json.dumps(dict(done=L)), flush=True)
