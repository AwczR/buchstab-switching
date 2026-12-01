"""Generate integer F/f grid tables for ChenRay L1 (exact integer arithmetic, outward rounding).
Usage (from k2/):  python3 ChenRay/scripts/gen_fftab.py 200 1050 40 0.5767 0.5777 > t.json;
       python3 ChenRay/scripts/gen_lean.py t.json ChenRay/SieveFunctions/Data/Table200.lean
Arguments: M K SBITS gamma_lo gamma_hi; prints JSON with tables and Ahi/Alo."""
import sys, json
from fractions import Fraction as Fr
from decimal import Decimal, getcontext, ROUND_CEILING, ROUND_FLOOR
getcontext().prec = 60
M, K, SB = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
glo, ghi = Decimal(sys.argv[4]), Decimal(sys.argv[5])
S = 2 ** SB
def cdiv(a, b): return -((-a) // b)
# 2 e^g scaled; Decimal exp is correctly rounded to 60 digits, then outward integer rounding
Ahi = int((2 * ghi.exp() * S).to_integral_value(ROUND_CEILING)) + 1
Alo = int((2 * glo.exp() * S).to_integral_value(ROUND_FLOOR)) - 1
n = K + 1
Fh=[0]*n; IFh=[0]*n; fh=[0]*n; Ifh=[0]*n
Fl=[0]*n; IFl=[0]*n; fl=[0]*n; Ifl=[0]*n
for k in range(M, n):
    if k <= 3*M:
        Fh[k] = cdiv(Ahi*M, k); Fl[k] = (Alo*M)//k
    else:
        Fh[k] = cdiv(M*(Ahi+Ifh[k-M]), k); Fl[k] = (M*(Alo+Ifl[k-M]))//k
    if k > M:
        IFh[k] = cdiv(IFh[k-1]*M + Fh[k-1], M); IFl[k] = (IFl[k-1]*M + Fl[k])//M
    if k >= 2*M:
        fh[k] = cdiv(M*IFh[k-M], k); fl[k] = (M*IFl[k-M])//k
    if k > 2*M:
        Ifh[k] = cdiv(Ifh[k-1]*M + fh[k], M); Ifl[k] = (Ifl[k-1]*M + fl[k-1])//M
json.dump(dict(M=M,K=K,SB=SB,Ahi=Ahi,Alo=Alo,Fh=Fh,IFh=IFh,fh=fh,Ifh=Ifh,Fl=Fl,IFl=IFl,fl=fl,Ifl=Ifl), sys.stdout)
