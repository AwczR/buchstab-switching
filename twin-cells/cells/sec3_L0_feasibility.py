"""Float feasibility model (not rigorous): how the Section-3 (log N >= 4600) budget
depends on L.  Formulas transcribed from the Our-Proof tail (as recomputed in
review/indep_checks.py); linear-sieve F,f by the same delay-equation scheme."""
import math
EG = math.exp(0.5772156649015329)
H = 1e-4; n = int(8.0 / H) + 1
A = [0.0] * n; B = [0.0] * n
for i in range(n):
    s = i * H
    if s <= 3: A[i] = 1.0
for i in range(1, n):
    s = i * H
    j = int(round((s - 1) / H)); jp = int(round((s - H - 1) / H))
    if s > 2: B[i] = B[i-1] + 0.5*H*(A[j]/(s-1) + A[jp]/(s-H-1))
    if s > 3: A[i] = A[i-1] + 0.5*H*(B[j]/(s-1) + B[jp]/(s-H-1))
def interp(arr, s):
    x = s / H; i = int(x); t = x - i
    return arr[i]*(1-t) + arr[i+1]*t
F = lambda s: 2*EG*interp(A, s)/s
f = lambda s: 2*EG*interp(B, s)/s
def k(s):
    return 1.0 if s <= 2 else (math.exp(2-s) if s <= 3 else 3*math.exp(2-s)/s)
a, b = 0.089, 1/3
eta, eps, vstar, delta = 0.000392, 1/41219, 1e-10, 1e-4
ell = math.log(1+delta)
def masses(t, t3, L, m=20000):
    s0 = t/a
    M0 = (1-vstar)/a*((1+eta)*(f(s0)-108*eps*k(s0)) - 2*eta*(F(s0)+106*eps*k(s0)))
    I1 = sum(F((t-(a+(b-a)*(i+.5)/m))/a)/(a+(b-a)*(i+.5)/m) for i in range(m))*(b-a)/m
    M1 = (1+eta)*(1+2/L)*(1+vstar)/(2*a)*(I1+106*eps*math.log(b/a)+2*(F((t-b)/a)+106*eps)/L**2)
    c = sum(math.log(2-3*u)/(u*(1-u)) for u in (a+(b-a)*(i+.5)/m for i in range(m)))*(b-a)/m
    M2 = (1+eta)*(1+vstar)/2*(2*EG/t3+106*eps/b)*(1+delta)*(1+4/L)*(c+2/L**2+(math.log(b/a)+2/L**2)*(6*ell/L+8/L**2))
    return M0, M1, M2
def Esw(L):
    return 36*math.sqrt(1+delta)/(0.74*ell*L**3) + 13*(1+delta)*L**5/(0.74*ell)*math.exp(-a*L/6)
EAP_paper = lambda L: 0.2925/(0.74*math.sqrt(L))
EAP_lean = lambda L: 1.5*0.305*4.4/(0.74*math.sqrt(L))      # = 0.0402 at L = 4600 (hnum)
T = 5e6
def tmax(L, beta):   # support: N^t (165/169) T^(71/16) < sqrt(N)/L^beta
    return 0.5 - (beta*math.log(L) + math.log(165/169) + 71/16*math.log(T))/L
base = masses(0.4786, 0.474, 4600.0)
print("paper masses at 4600:", [round(x, 5) for x in base])
print("support slack zero: t=0.4786 needs L>=", next(L for L in range(4000, 5000) if tmax(L, 3.5) >= 0.4786),
      "; t3=0.474 needs L>=", next(L for L in range(4000, 5000) if tmax(L, 6.0) >= 0.474))
print("Lean E_AP slack 0.00179 exhausted at L =", next(L for L in range(4600, 1000, -1) if EAP_lean(L) - EAP_lean(4600) > 0.00179))
for L in (4600, 4400, 4200, 4000, 3800, 3600, 3400):
    print(f"E_sw({L}) = {Esw(L):.3g}")
print("L     t      t3     dMain(vs 4600)  netLean(model)  netPaper(model)")
lean_main = 11.2273 - 9.0704 - 2.1090
for L in (4600, 4500, 4400, 4300, 4200, 4100, 4000, 3800, 3600, 3000, 2000, 1000):
    t, t3 = min(0.4786, tmax(L, 3.5)), min(0.474, tmax(L, 6.0))
    M = masses(t, t3, float(L))
    d = (M[0]-M[1]-M[2]) - (base[0]-base[1]-base[2])
    nl = lean_main + d - EAP_lean(L) - 0.000007 - Esw(L) + Esw(4600) - 3e-7
    npap = M[0]-M[1]-M[2] - EAP_paper(L) - Esw(L) - 3e-7
    print(f"{L:5d} {t:.4f} {t3:.4f} {d:+.5f}       {nl:+.5f}        {npap:+.5f}")
print("fine scan (Lean model, need net >= 0.0059):")
for L in range(4600, 4530, -5):
    t, t3 = min(0.4786, tmax(L, 3.5)), min(0.474, tmax(L, 6.0))
    M = masses(t, t3, float(L), m=4000)
    d = (M[0]-M[1]-M[2]) - (base[0]-base[1]-base[2])
    nl = lean_main + d - EAP_lean(L) - 0.000007 - Esw(L) + Esw(4600) - 3e-7
    print(L, round(t, 5), round(t3, 5), round(nl, 5), "OK" if nl >= 0.0059 else "no")
