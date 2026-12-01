"""T0Premise / LabelPremise for 54 <= log z <= ZMAX from the exact prime table (odd primes <= e^20) plus
Schoenfeld's RH bound |theta(x)-x| <= sqrt(x) log^2 x/(8 pi) (x >= 599) by partial summation.
usage: python3 premise_rh.py ZMAX"""
import sys, math, numpy as np
sys.path.insert(0, '/home/claude/indep')
import primes as PR
ZMAX = float(sys.argv[1]) if len(sys.argv) > 1 else 400.0
c = 1.0 / (8 * math.pi)
ETAP = -math.log1p(-1.0 / 2000)            # -log(1-eta)
def R(lx, ly):
    """|sum_{x<p<=y} 1/p - log(log y/log x)| <= c[(log x)/sqrt x + (log y)/sqrt y + (2 log x + 6)/sqrt x]."""
    return c * (lx * math.exp(-lx / 2) + ly * math.exp(-ly / 2) + (2 * lx + 6) * math.exp(-lx / 2))
def W(lx):
    """sum_{q>x} [-log(1-1/(q-1)) - 1/q] <= sum_{q>x} 2/(q(q-2)) <= 2.0001/x  (x >= e^20)."""
    return 2.0001 * math.exp(-lx)
# upper bound for sum_{e^20 < q < z} -log(1-1/(q-1)), any z >= e^20
def Up(l1, l2): return math.log(l2 / l1) + R(l1, l2) + W(l1)
P, G = PR.table()
m = P > 3000
p = P[m]; w = -np.log1p(-G[m])             # -log(1-g)
assert p[-1] <= math.exp(20) and p[-1] > math.exp(20) - 2000
# suffix sums  T_ex(p_i) = sum_{q >= p_i, q <= e^20} w_q   (longdouble, relative slack 1e-12)
suf = np.cumsum(w[::-1].astype(np.longdouble))[::-1]
tot_ex = float(suf[0]); slack = 1e-12 * tot_ex + 1e-15
U2054 = Up(20.0, 54.0)
lp = np.log(p)
# --- at z = e^54 (the base point; the premise itself was checked on [e^20, e^54])
T0_54 = math.log(54 / math.log(3000)) - 1 / 500 - (tot_ex + slack + U2054)
lab_54_tab = (np.log(54.0 / lp) + ETAP - (suf.astype(np.float64) + slack + U2054)).min()
ia = int(np.argmin(np.log(54.0 / lp) + ETAP - (suf.astype(np.float64) + U2054)))
# primes e^20 < p < e^54: T(p,e^54) <= log(54/log p) + R(log p,54) + W(log p) + 1/(p-2); worst at log p = 20
lab_54_an = ETAP - (R(20.0, 54.0) + W(20.0) + math.exp(-20))
# --- extension 54 < log z <= ZMAX: T(e^54, z) <= log(log z/54) + delta, delta = R(54, log z) + W(54)
delta = max(R(54.0, l) for l in np.linspace(54, ZMAX, 2001)) + W(54.0)
# primes p >= e^54: T(p,z) <= log(log z/log p) + R(log p, log z) + W(log p) + 1/(p-2)
lab_hi = ETAP - (R(54.0, 54.0) + W(54.0) + 2 * math.exp(-54))
print(f"ZMAX={ZMAX}  c=1/(8pi)={c:.6f}  -log(1-eta)={ETAP:.9f}")
print(f"sum_(3000<p<=e^20) -log(1-g) = {tot_ex:.12f};  analytic e^20..e^54 upper = {U2054:.9f} (R={R(20,54):.3e})")
print(f"T0   margin at z=e^54: {T0_54:.6e};  for z in (e^54, e^ZMAX]: >= {T0_54 - delta:.6e}  (delta={delta:.3e})")
print(f"Label margin (log scale) at z=e^54: table primes {lab_54_tab:.6e} (worst p={p[ia]:.0f}), e^20<p<e^54 >= {lab_54_an:.6e}")
print(f"Label for z in (e^54, e^ZMAX]: p<e^54: >= {min(lab_54_tab, lab_54_an) - delta:.6e};  p>=e^54: >= {lab_hi:.6e}")
print(f"WORST margin over 54<=log z<=ZMAX: T0 {T0_54 - delta:.6e}, Label {min(lab_54_tab, lab_54_an, lab_hi) - delta:.6e}")
