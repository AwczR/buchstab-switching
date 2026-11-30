"""Twin ray segment [L1, Lam*L1] (Lam=0: G ray valid for all L >= L1), hybrid masses.
Usage: python3 twin_rc.py L1 theta yf P1 zf Lam      env: HK0 (4536), TLO (0.485), LOGW (1), ETA (1/128)
Mirrors /home/claude/indep/ray/hyb_rc.py in its rigorous mode (F2=0, SWJ=0) with twin_patch applied."""
import sys, os, json, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import twin_patch as TP
a = float(sys.argv[1]); th = float(sys.argv[2]); yf = float(sys.argv[3]); P1 = float(sys.argv[4])
zf = float(sys.argv[5]); Lam = float(sys.argv[6])
TP.apply(a, logw=os.environ.get('LOGW', '1') == '1')
import switched as S
S.ETA = 1.0 / float(os.environ.get('ETAINV', '128'))
import ray_check as RC, raynet, hybmass as HB      # raynet: Plow -> 0, J = 0
TP.apply(a, logw=os.environ.get('LOGW', '1') == '1')   # re-apply after raynet's own patch
K0 = int(os.environ.get('HK0', '4536')); tlo = float(os.environ.get('TLO', '0.485'))
if Lam <= 0:
    r = RC.certify(a, th, zf=zf, yf=yf, tlo=tlo, Lam=None)
else:
    K = int(0.62 * K0)
    F, f, info = HB.mass_fns(a, Lam, zf, P1, K, K0, RC.FFUN['F'], RC.FFUN['f'])
    h = a / RC.K0; ks, Zs = S.zs_of(th, a, h)
    Fs, _, _ = HB.mass_fns(a, Lam, (Zs + 0.5) / RC.K0, P1, int((ks + 2) * K0 / RC.K0), K0, RC.FFUN['F'], RC.FFUN['f'])
    r = RC.certify(a, th, zf=zf, yf=yf, tlo=tlo, Lam=Lam, F=F, f=f, Fs=Fs)
print(json.dumps(dict(L1=a, Lam=Lam, th=th, yf=yf, zf=zf, P1=P1, tlo=tlo, logw=TP.STATE['logw'],
                      net=float(r['net']), lower=float(r['lower_main']), half=float(r['half_main']),
                      sw=float(r['main_sw']), err=float(r['err_tot']), rem=float(r['rem']),
                      margin=float(r['min_margin']), nbad=len(r['bad']))), flush=True)
