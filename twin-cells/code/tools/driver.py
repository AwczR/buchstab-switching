"""Twin Section-4 cell driver (ours, not upstream).

Usage: python3 -I -B driver.py CODE_DIR MODE ...
  sweep  OUT.jsonl L1 L2 ...           one cell [L, L+w0] per point
  greedy OUT.jsonl LEFT RIGHT [W0]     adaptive cover of [LEFT, RIGHT]
It reproduces spectral.main() for a single closed cell, with the parameter
set chosen by params_for(a) (the upstream commands.txt settings for the even-N
run whose range contains a; for a >= 106 a quadratic-weight set of our own).
"""
import json, shlex, sys, time
from argparse import Namespace
from dataclasses import replace
from fractions import Fraction as Q

CODE = sys.argv[1]
sys.path.insert(0, CODE)
import spectral as S  # noqa: E402
from bounds import SCALE  # noqa: E402

C_TARGET = Q(44, 10000)  # accept a cell only if (2/3) net Vlo a >= 0.0044
CMDS = "/home/user/ourproof/section-4/commands.txt"

DEFAULTS = dict(z=".093", y=".313", theta=None, ordinary_level=".54", ordinary_pruned=False,
                ordinary_pruned_min_log="8", ordinary_primitive=False, ordinary_fold=None,
                grid_step=None, exact_log=19, split=(), prime_log_steps=0, beta_weight=False,
                double_smooth=False, hybrid_spacings=False, full_conductors=False,
                average_conductors=False, primitive_moments=False, middle_ramp="1/100",
                long_ramp="1/100", long_upper_ramp=None, complementary_ramp="0",
                separate_levels=False, fold_small=None, switch_ratio="3", mass_refine=1,
                prime_spacings=False)


def parse(argstr):
    toks = shlex.split(argstr)
    d = dict(DEFAULTS); cover = None; i = 0
    while i < len(toks):
        t = toks[i]
        if not t.startswith("--"):
            i += 1; continue
        key = t[2:].replace("-", "_"); vals = []
        i += 1
        while i < len(toks) and not toks[i].startswith("--"):
            vals.append(toks[i]); i += 1
        if key == "cover":
            cover = (Q(vals[0]), Q(vals[1]))
        elif key in ("theta", "split"):
            d[key] = tuple(vals)
        elif key == "width":
            pass
        elif not vals:
            d[key] = True
        else:
            d[key] = vals[0]
    return cover, d


UPSTREAM = []
ALL_UPSTREAM = []
for line in open(CMDS):
    cover, d = parse(line.split("spectral.py", 1)[1])
    ALL_UPSTREAM.append((cover, d))
    if d["beta_weight"]:
        UPSTREAM.append((cover, d))

HIGH = parse("--z .094 --y .339 --theta .40 .41 .42 .43 .44 .45 .46 .47 .48 --mass-refine 2 --beta-weight "
             "--ordinary-fold 19 --split .54 .8 --prime-log-steps 4 --double-smooth --fold-small 19 "
             "--prime-spacings --exact-log 19")[1]


def params_for(a):
    if a >= 228:
        # TWIN high range: the upstream linear-weight run covering a (z, y, grid step, split),
        # switched to the quadratic weight, with the theta grid widened by +-0.02.
        for idx, (cover, d) in enumerate(ALL_UPSTREAM):
            if cover[0] <= a < cover[1] or (a == cover[1] == Q(4600)):
                th = sorted({Q(t) for t in d["theta"]} | {Q(t) + k * Q(1, 100) for t in d["theta"][:1] + d["theta"][-1:] for k in (-2, -1, 1, 2)})
                d = dict(d, beta_weight=True, prime_log_steps="0",
                         theta=tuple(str(float(t)) for t in th if t <= Q(1, 2)))
                return f"upstream#{idx + 1}quad", d
        raise ValueError(a)
    if a >= 106:
        return "high", HIGH
    for idx, (cover, d) in enumerate(UPSTREAM):
        if cover[0] <= a < cover[1]:
            if a >= Q(137, 2):
                # TWIN tuning: from L = 68.5 the upstream best level sat at the top of its
                # theta grid, so extend the grid upward (any admissible level is valid).
                d = dict(d, theta=tuple(d["theta"]) + (".40", ".41", ".42", ".43", ".44", ".45"))
                return f"upstream#{idx + 1}+theta", d
            return f"upstream#{idx + 1}", d
    raise ValueError(a)


PRIMES = S.odd_primes(S.floor_exp(Q(19)))
GRIDS = {}


def run_cell(a, b, d):
    a, b = Q(a), Q(b)
    h = Q(d["grid_step"]) if d["grid_step"] else (Q(1, 16) if a < 60 else Q(1, 8))
    grid = GRIDS.setdefault(h, S.PrimeGrid(PRIMES, h, 19))
    double_smooth = d["double_smooth"] or d["hybrid_spacings"]
    full_conductors = d["full_conductors"] or d["average_conductors"]
    fold = lambda k: None if d[k] is None else int(d[k])
    ordinary = next(S.budgets(PRIMES, a, b, h, (Q(d["z"]),), (Q(d["y"]),), Q(d["ordinary_level"]), grid,
                              selberg=False, fold_small=fold("ordinary_fold"), beta_weight=d["beta_weight"],
                              signed_squares=False, pruned=d["ordinary_pruned"],
                              pruned_min_log=Q(d["ordinary_pruned_min_log"]), primitive=d["ordinary_primitive"]))
    refine = int(d["mass_refine"])
    fine_step = h / refine
    fine_cell = replace(ordinary.cell, h=fine_step, z=ordinary.cell.z * refine, y=ordinary.cell.y * refine)
    fine_grid = GRIDS.setdefault(fine_step, S.PrimeGrid(PRIMES, fine_step, 19))
    steps = int(d["prime_log_steps"])
    profiles = tuple(S.product_profiles(PRIMES, fine_cell, fine_grid, steps, d["beta_weight"]))
    ratio = Q(d["switch_ratio"])
    capacities = sorted((int(Q(t) * a / h), Q(t)) for t in d["theta"])
    largest = capacities[-1][0]
    sieve = S.Sieve(PRIMES, h, largest, S.conversion_cutoff(largest, ratio), grid)
    split = tuple(map(Q, d["split"]))
    lur = None if d["long_upper_ramp"] is None else Q(d["long_upper_ramp"])
    rows, group_options = [], []
    for cap, theta in capacities:
        res = S.certificate(ordinary, sieve, cap, profiles, split, double_smooth=double_smooth,
                            fold_small=fold("fold_small"), ratio=ratio, middle_ramp=Q(d["middle_ramp"]),
                            refinement=refine, use_spacings=d["prime_spacings"],
                            beta_log_terms=steps if d["beta_weight"] else None,
                            hybrid_spacings=d["hybrid_spacings"], full_conductors=full_conductors,
                            primitive_moments=d["primitive_moments"], long_ramp=Q(d["long_ramp"]),
                            average_conductors=d["average_conductors"], long_upper_ramp=lur,
                            complementary_ramp=Q(d["complementary_ramp"]), separate_levels=d["separate_levels"])
        if d["separate_levels"]:
            group_options.append(res)
            res = S.combine_certificates(res, ordinary.clearance.lo)
        rows.append((str(theta), res))
    if d["separate_levels"]:
        sel = [min(enumerate(opts), key=lambda o: o[1].cost) for opts in zip(*group_options, strict=True)]
        mixed = S.combine_certificates(tuple(r for _, r in sel), ordinary.clearance.lo)
        rows.append(("mixed:" + ",".join(str(capacities[i][1]) for i, _ in sel), mixed))
    best_theta, best = max(rows, key=lambda r: r[1].net)
    c = ordinary.cell
    return dict(a=str(a), b=str(b), a_float=float(a), b_float=float(b), h=str(h), logz=float(c.z * h),
                logy=float(c.y * h), vlo_lo=ordinary.volume_lower.lo, budget_lo=ordinary.clearance.lo,
                theta=best_theta, main_hi=best.main, remainder_hi=best.remainder, endpoint_hi=best.endpoint,
                net_lo=best.net, net=best.net / SCALE, scale=SCALE,
                all_nets={t: r.net / SCALE for t, r in rows})


def emit(out, rec):
    with open(out, "a") as f:
        f.write(json.dumps(rec) + "\n")


def main():
    mode, out = sys.argv[2], sys.argv[3]
    if mode == "sweep":
        for L in sys.argv[4:]:
            L, _, wtxt = L.partition(":")
            a = Q(L); name, d = params_for(a)
            w = Q(wtxt) if wtxt else Q(1, 8)
            t0 = time.time(); rec = run_cell(a, a + w, d)
            rec.update(params=name, args=d, sec=round(time.time() - t0, 1))
            emit(out, rec); print(L, rec["net"], flush=True)
    elif mode == "greedy":
        left, right = Q(sys.argv[4]), Q(sys.argv[5])
        w = Q(sys.argv[6]) if len(sys.argv) > 6 else Q(1, 8)
        wmax = Q(sys.argv[7]) if len(sys.argv) > 7 else Q(4)
        wmin = Q(1, 1024)
        a = left
        streak = 3
        while a < right:
            name, d = params_for(a)
            b = min(a + w, right)
            # parameters are chosen by the left endpoint; any admissible choice is valid on the cell
            t0 = time.time(); rec = run_cell(a, b, d)
            rec.update(params=name, args=d, sec=round(time.time() - t0, 1), width=str(b - a))
            c_cell = Q(2, 3) * Q(rec["net_lo"], SCALE) * Q(rec["vlo_lo"], SCALE) * a
            rec["c_cell"] = float(c_cell)
            ok = rec["net_lo"] > 0 and c_cell >= C_TARGET
            rec["accepted"] = ok
            emit(out + (".ok" if ok else ".rej"), rec)
            print(f"[{float(a)},{float(b)}] w={b-a} net={rec['net']:.3e} {'OK' if ok else 'reject'} {rec['sec']}s",
                  flush=True)
            if ok:
                a = b
                streak += 1
                if streak >= 3:
                    w = min(2 * w, wmax); streak = 0
            elif b - a <= wmin:
                print("FAILED at minimum width", flush=True)
                emit(out + ".fail", rec)
                a = b
                w = Q(1, 8)
            else:
                w = (b - a) / 2
                streak = 0
        print("DONE", flush=True)
    elif mode == "widest":
        # Widest-cell search: from each left endpoint, double the width until a cell fails,
        # then bisect between the last accepted and the first failed width (resolution
        # REL of the accepted width, dyadic).  No width cap.
        left, right = Q(sys.argv[4]), Q(sys.argv[5])
        w = Q(sys.argv[6]) if len(sys.argv) > 6 else Q(1)
        REL = Q(1, 16)
        a = left
        cache = {}

        def attempt(a, b):
            if (a, b) in cache:
                return cache[(a, b)]
            name, d = params_for(a)
            t0 = time.time(); rec = run_cell(a, b, d)
            c_cell = Q(2, 3) * Q(rec["net_lo"], SCALE) * Q(rec["vlo_lo"], SCALE) * a
            rec.update(params=name, args=d, sec=round(time.time() - t0, 1), width=str(b - a),
                       c_cell=float(c_cell))
            ok = rec["net_lo"] > 0 and c_cell >= C_TARGET
            rec["accepted"] = ok
            if not ok:
                emit(out + ".rej", rec)
            print(f"  try [{float(a)},{float(b)}] w={b-a} net={rec['net']:.3e} c={float(c_cell):.4f} "
                  f"{'ok' if ok else 'no'} {rec['sec']}s", flush=True)
            cache[(a, b)] = (ok, rec)
            return ok, rec

        while a < right:
            good = bad = None
            trial = w
            while True:
                b = min(a + trial, right)
                ok, rec = attempt(a, b)
                if ok:
                    good = (b - a, rec)
                    if b == right:
                        break
                    trial = 2 * trial
                else:
                    bad = b - a
                    if good is not None:
                        break
                    trial = trial / 2
                    assert trial >= Q(1, 1024), "cell fails at minimum width"
            if bad is not None and good is not None:
                lo, hi = good[0], bad
                while hi - lo > REL * lo:
                    mid = (lo + hi) / 2
                    mid = Q(int(mid * 64), 64) if mid >= 1 else mid
                    if mid <= lo:
                        break
                    ok, rec = attempt(a, a + mid)
                    if ok:
                        lo, good = mid, (mid, rec)
                    else:
                        hi = mid
            width, rec = good
            emit(out + ".ok", rec)
            print(f"[{float(a)},{float(a + width)}] w={width} net={rec['net']:.3e} ACCEPT", flush=True)
            a = a + width
            w = width
        print("DONE", flush=True)


if __name__ == "__main__":
    main()
