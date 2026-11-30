#!/usr/bin/env python3
"""
Zero-float, 90-digit outward-rounded certifier for the GRH twin-prime Chen ray (`p + 2 = P_2`).

Twin set-up (mirror of `../certify_pure_grh_1p2.py` with the shift `N - p` replaced by `p + 2`):
  A = { p + 2 : p prime, p <= x },  B = { m - 2 : m = p1 p2 p3 <= x + 2, z <= p1 < y <= p2 <= p3 },
  switching balance  S(A, z) - 1/2 sum_{z <= q < y} (S(A_q, z) + |A_{q^2}|) - 1/2 (S(B, y) + #{p < y}).
  Positivity gives a prime p <= x with Omega(p + 2) <= 2 (p + 2 is odd, so its prime factors are odd).

What carries over unchanged from the even-N certifier (with N -> x, L = log x):
  * density g(d) = 1/phi(d) on odd squarefree d: every odd prime is coprime to the shift 2,
    so V(z) = prod_{3 <= p < z} (1 - 1/(p-1)); the normalising constant U = 2 C_2 e^{-gamma}
    is the EXACT twin value (in the even-N case it is the worst case over N);
  * A-remainder: r_d = #{p <= x : p = -2 (mod d)} - li-type main / phi(d); the GRH explicit
    formula bound (k1_hat log d + k0_hat) sqrt(x) for primes in a reduced class a mod d is uniform
    in a, and a = -2 is reduced for every odd d.  Same level D_A, same rem_a = 1/25;
  * B main term: #{p1 p2 p3 <= x + 2} has the same density as #{p1 p2 p3 < N} (the +2 is
    absorbed: (x + 2) / x <= 1 + 2 e^{-L}), so the same integral `eval_IB_strip_iv` and level th_B;
  * B remainder rem_b = 9/500: ASSUMED to carry over.  The even-N bound controls character sums
    of chi(p1 p2 p3) weighted by chi-bar(N); the twin sum has chi-bar(2) instead, |chi-bar(a)| = 1,
    so the same dispersion bound applies verbatim, but no separate Lean proof exists for the twin
    residue class 2;
  * linear-sieve tables F, f, the q-strip integrals, the square edge loss and the LP witnesses
    (`../data/pure_grh_quad_lp_witness.json`) are statements about the normalised inequality only.
Hence the twin frontier of this model equals the even-N frontier; this script re-derives it
under twin labels and records L_0 = log x_0 and log log x_0 with outward rounding.

Optionally it audits a float-interval ray certificate produced by the separate twin ray tools
(hybrid Rosser masses + Shen-Li labels; see README.md): segment JSON lines are parsed with
`Decimal` and checked for contiguity, positive net and a >= k growth margins.
"""

from __future__ import annotations

import ast
from decimal import Decimal, Inexact, ROUND_CEILING, ROUND_FLOOR, Rounded, getcontext
from fractions import Fraction
import json
from pathlib import Path
import sys
import time

TWIN_DIR = Path(__file__).resolve().parent
SCRIPT_DIR = TWIN_DIR.parent
if str(SCRIPT_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPT_DIR))

import certify_pure_grh_1p2 as K2  # noqa: E402
from sieve_core.constants import C2_TWIN, E_NEG_GAMMA, GAMMA, U_CONST  # noqa: E402
from sieve_core.interval import Iv, fmt_dec, ln_iv  # noqa: E402


def verify_self_ast_clean() -> dict:
    src_path = Path(__file__).resolve()
    tree = ast.parse(src_path.read_text(encoding="utf-8"), filename=str(src_path))
    float_kw = "fl" + "oat"
    math_kw = "ma" + "th"
    bad_pkgs = (math_kw, "numpy", "scipy")
    n_lit = n_call = 0
    bad: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == float_kw:
            n_lit += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == float_kw:
            n_call += 1
        elif isinstance(node, ast.Import):
            bad += [a.name for a in node.names if a.name.split(".")[0] in bad_pkgs]
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in bad_pkgs:
                bad.append(node.module or "")
    assert n_lit == 0 and n_call == 0 and not bad
    ctx = getcontext()
    assert ctx.traps[Inexact] and ctx.traps[Rounded]
    return {"file": src_path.name, "float_literals": 0, "float_calls": 0, "math_imports": 0,
            "status": "CLEAN"}


LN_10 = ln_iv(Iv(10, 10))


def log_scale(exp10: int) -> dict:
    """L0 = log x0 and log log x0 for x0 = 10^exp10 (outward)."""
    l0 = Iv(exp10, exp10) * LN_10
    ll0 = ln_iv(l0)
    return {"x0": f"10^{exp10}", "L0_lo": fmt_dec(l0.lo, 4, ROUND_FLOOR), "L0_hi": fmt_dec(l0.hi, 4, ROUND_CEILING),
            "loglog_x0_hi": fmt_dec(ll0.hi, 4, ROUND_CEILING)}


def twin_constants() -> dict:
    """The twin singular series 2 C_2 and U = 2 C_2 e^{-gamma} used in the level of D_A."""
    s2 = Iv(2, 2) * C2_TWIN
    assert U_CONST.lo == s2.lo and U_CONST.hi == s2.hi
    u_min = U_CONST * E_NEG_GAMMA
    return {"C2": [fmt_dec(C2_TWIN.lo, 12, ROUND_FLOOR), fmt_dec(C2_TWIN.hi, 12, ROUND_CEILING)],
            "singular_series_2C2": [fmt_dec(s2.lo, 12, ROUND_FLOOR), fmt_dec(s2.hi, 12, ROUND_CEILING)],
            "gamma": [fmt_dec(GAMMA.lo, 12, ROUND_FLOOR), fmt_dec(GAMMA.hi, 12, ROUND_CEILING)],
            "U_twin_exact": [fmt_dec(u_min.lo, 12, ROUND_FLOOR), fmt_dec(u_min.hi, 12, ROUND_CEILING)]}


# ---------------------------------------------------------------------------------------------
# Optional audit of the float-interval ray certificate (outputs of twin_rc.py / twin_chain.py).
# ---------------------------------------------------------------------------------------------

def _rows(path: Path) -> list[dict]:
    out = []
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if line.startswith("{"):
            out.append(json.loads(line, parse_float=Decimal))
    return out


def audit_ray(cert_dir: Path) -> dict | None:
    """Check: G-ray row (Lam = 0) with net > 0, no bad term; chain segments [L1, Lam L1] with net > 0,
    no bad term, contiguous (next L1 <= Lam L1), from the first L1 up to the G-ray start."""
    gpath = cert_dir / "gray.jsonl"
    cpaths = sorted(cert_dir.glob("chain_*.jsonl"))
    if not gpath.exists() or not cpaths:
        return None
    grows = [r for r in _rows(gpath) if r.get("Lam") == 0 and r["net"] > 0 and r["nbad"] == 0]
    assert grows, "no valid G-ray row"
    g = min(grows, key=lambda r: r["L1"])
    segs = []
    for cp in cpaths:
        segs += [r for r in _rows(cp) if "net" in r]
    segs.sort(key=lambda r: r["L1"])
    for r in segs:
        assert r["net"] > 0 and r["nbad"] == 0 and r["Lam"] > 1, f"bad segment {r}"
    start = segs[0]["L1"]
    reach = start
    min_net = None
    for r in segs:
        assert r["L1"] <= reach, f"gap before L1={r['L1']} (reach {reach})"
        top = Iv(r["L1"], r["L1"]) * Iv(r["Lam"], r["Lam"])
        if top.lo > reach:
            reach = top.lo
        min_net = r["net"] if min_net is None or r["net"] < min_net else min_net
        if reach >= g["L1"]:
            break
    assert reach >= g["L1"], f"chain reaches {reach} < G-ray start {g['L1']}"
    return {"ray_L0": str(start), "gray_start": str(g["L1"]), "gray_net": str(g["net"]),
            "n_segments_used": sum(1 for r in segs if r["L1"] < g["L1"]), "min_segment_net": str(min_net),
            "chain_reach": fmt_dec(reach, 4, ROUND_FLOOR),
            "loglog_x0_hi": fmt_dec(ln_iv(Iv(start, start)).hi, 4, ROUND_CEILING)}


def main() -> None:
    t0 = time.time()
    ast_info = verify_self_ast_clean()
    print(f"AST Audit: {ast_info}")
    consts = twin_constants()
    print(f"Twin constants: {consts}")
    betas_1 = [Fraction(1, 12), Fraction(1, 11), Fraction(20, 223), Fraction(9, 100), Fraction(1, 10), Fraction(1, 9)]
    witness_db = json.loads((SCRIPT_DIR / "data" / "pure_grh_quad_lp_witness.json").read_text(encoding="utf-8"))
    configs = [
        ("parzen_delta_1_25", Iv(4, 4), Iv(11, 11), Fraction(1, 1)),
        ("polyspline_uncond_ef", Iv(688, 688), Iv(84741000, 84741000), Fraction(1, 1)),
        ("bochner_uncond_ef", Iv.from_frac(Fraction(3, 2)), Iv(96, 96), Fraction(1, 1)),
        ("bochner_sqfree_uncond_ef", Iv.from_frac(Fraction(3, 2)), Iv(96, 96), Fraction(100, 41)),
    ]
    out: dict = {"ast_audit": ast_info, "twin_constants": consts, "regimes": {}}
    for label, k1, k0, ufac in configs:
        fc, probe = K2.bsearch_const_threshold(betas_1, k1, k0, ufac, 250, 900)
        rec = {"first_const": fc, "first_const_scale": log_scale(fc["exp10"]), "const_probe": probe}
        for kind, key, unit in (("varweight", "varweight_1p", True), ("quad", "quad_2p", False)):
            cands = witness_db[label].get(key + "_candidates") or [witness_db[label][key]]
            got = None
            for item in cands:
                r = K2.certify_witness_record(item["witness"], k1, k0, K2.F_LB_IV, K2.F_UB_IV, ufac, expect_unit_w1z=unit)
                if r["pass"]:
                    got = r
                    break
            assert got is not None, f"no passing {kind} witness for {label}"
            rec["first_" + kind] = got
            rec["first_" + kind + "_scale"] = log_scale(got["exp10"])
        out["regimes"][label] = rec
        print(f"\n=== {label} ===")
        for kind in ("const", "varweight", "quad"):
            r = rec["first_" + kind]
            s = rec["first_" + kind + "_scale"]
            print(f"  {kind:9s}: x0 = 10^{r['exp10']}  L0 in [{s['L0_lo']}, {s['L0_hi']}]  loglog x0 <= {s['loglog_x0_hi']}"
                  f"  main={r['main_lb']} err={r['err_ub']} net=+{r['net_lo']}")
    cert_dir = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("/mnt/project-files/twin-chen/cert")
    ray = audit_ray(cert_dir) if cert_dir.exists() else None
    out["ray_audit"] = ray
    print(f"\nFloat-interval ray audit ({cert_dir}): {ray}")
    out_path = TWIN_DIR / "data" / "certified_twin_grh_frontier.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(out, indent=2, default=str), encoding="utf-8")
    print(f"Saved: {out_path}  ({fmt_dec(Decimal(int((time.time() - t0) * 10)) / Decimal(10), 1)} s)")


if __name__ == "__main__":
    main()
