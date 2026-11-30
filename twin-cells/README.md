# Twin-prime Chen, full range x ≥ 3 under GRH: numerical certificates

Result (GRH): for every real x ≥ 3,
T(x) = #{2 < p ≤ x : p prime, p+2 squarefree, Ω(p+2) ≤ 2} > c·x/log²x, c = 0.0059·𝔖(2) ≈ 0.004374.

| range (L = log x) | method | pieces | min c |
|---|---|---|---|
| 3 ≤ x ≤ 10^18 | OEIS A007508 π₂(10^k) table (`anchor/`) | 1 table | 0.0044 |
| [47.4375, 158] | twin port of the Our-Proof Section-4 cell verifier | 256 cells | 0.00465 |
| [158, 4600] | same | 226 cells | 0.00475 |
| L ≥ 4600 | Lean, `twin-ourproof/` (`twin_section_three_under_grh`) | 1 | 0.0059·𝔖(2) |

Assembly in Lean: `TwinSections.twin_full_range_of_premises` (twin-ourproof/TwinSections/FullRange.lean); the small and
middle ranges enter as the Prop premises discharged numerically here.

## Anchor
`python3 anchor/anchor.py` (mpmath interval arithmetic). For x in (10^k, 10^{k+1}] with k ≥ 1, T(x) ≥ π₂(10^k) since every
twin pair is counted and x/log²x is increasing for x ≥ e². For 3 ≤ x ≤ 10, T(x) ≥ 1 (p = 3) while
c·x/log²x ≤ 0.0044·3/log²3 < 0.011.

## Cells
`python3 verify_cells.py cells/cells_47.4375_158.jsonl cells/cells_158_4600.jsonl` checks with exact rationals that the
cells form a contiguous closed cover of [47.4375, 4600] and that every cell has net > 0 and c_cell ≥ 0.0044
(`cells/verify_union_47.4375_4600.txt`). Each cell gives T(x)·L²/x ≥ c_cell = (2/3)·net·V_lo·a.

`code/verifier/` is the Section-4 verifier of Shen and Li (github.com/Our-Proof/The-global-1-plus-2-Goldbach-conjecture),
copied with the authors' permission; every twin change is marked `TWIN` and collected in `code/twin.patch`. Derivations and
the list of assumptions are in `NOTES.md`. `code/tools/driver.py` reads the upstream `section-4/commands.txt`
(edit `CMDS` to point at your clone). Run Python as `python3 -I -B`.

`cells/sec3_L0_feasibility.py`: float model showing the Section-3 analytic tail cannot start much below L ≈ 4565.

## Rigor and assumptions
Outward-rounded integer interval arithmetic (upstream), exact-rational cover check. Assumed: GRH; correctness of the
upstream Section-4 notes and code for even N; Grenié–Molteni, Lee–Nosal, Montgomery–Vaughan; the reduction that every
Section-4 bound depends on N only through the shift (NOTES.md §5). Not yet independently reviewed; not in Lean below 4600.
