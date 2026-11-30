"""Chain of hybrid range segments [L, Lam L] from L0 up to L_end (rigorous mode F2=0, SWJ=0)."""
import sys, subprocess, json, os
L = float(sys.argv[1]); Lend = float(sys.argv[2])
lams = [1.01, 1.005, 1.0025, 1.00125]; ths = [0.44, 0.45, 0.435]
env = dict(os.environ, F2='0', SWJ='0')
def run(L, th, lam):
    zf = max(0.096, 20.3 / L)
    out = subprocess.run(['python3', 'hyb_rc.py', str(L), str(th), '0.33', '1000', str(zf), str(lam)],
                         capture_output=True, text=True, env=env, timeout=1500).stdout
    for l in out.splitlines():
        if l.startswith('{'): return json.loads(l)
    return None
while L < Lend:
    got = None
    for lam in lams:
        for th in ths:
            r = run(L, th, lam)
            if r and r['net'] > 0 and r['nbad'] == 0:
                got = r; break
        if got: break
    if not got:
        print(json.dumps(dict(L1=L, stuck=1)), flush=True); break
    print(json.dumps(got), flush=True)
    L = round(L * got['Lam'] * (1 - 1e-9), 6)
print(json.dumps(dict(done=L)), flush=True)
