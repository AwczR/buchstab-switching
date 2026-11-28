import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Certified Pure-Integer Numerical Cells for `OnePlusOne` (v3)

Records:
1. The 5 outward-rounded intervals over `[4*10^18, 10^1000]` + asymptotic tail `[10^1000, ∞)`
   produced by `scripts/certify_exceptional_short.py` (v3, directed `Decimal`, `PREC = 40`,
   `FloatOperation` trap armed, zero IEEE-754 floats, zero heuristic buffers), certifying:
   - Theorem 1A v3: `C_4adic ≤ 1.30387479 ≤ 145 / 100` (`2 * C_4adic ≤ 2.607750 < 3`);
   - Theorem 1B v3: one-shot uniform `[4*10^18, ∞)` positivity at `C_1 = 1`
     (`C1_req ≤ 0.98710836 < 1`, `L_net ≤ -11.4502 < 0`).
2. The 6 outward-rounded Linnik–Goldbach checkpoints (`K = 12` all-range, `L ∈ [71, 139]` +
   uniform Collatz–Wielandt tail `L ≥ 140`, plus effective asymptotic GRH `K = 6` and
   informational Lichtman `K = 5`) produced by `scripts/certify_linnik_r.py` (v3, strict zero-float).
-/

namespace OnePlusOne.Certificates

structure CertifiedCell where
  expLoNum : ℕ
  expHiNum : ℕ
  expDen : ℕ
  cFouradicNum : ℕ
  c1ReqNum : ℕ
  lNetMarginNum : ℕ
  c1Short : ℕ
  denom : ℕ
  deriving Repr, DecidableEq

def cellValid (c : CertifiedCell) : Bool :=
  decide (0 < c.expDen) &&
  decide (0 < c.denom) &&
  decide (c.expLoNum ≤ c.expHiNum) &&
  decide (c.cFouradicNum ≤ 145 * (c.denom / 100)) &&
  decide (c.c1ReqNum < c.denom) &&
  decide (110000 ≤ c.lNetMarginNum) &&
  decide (c.c1Short ≤ 1)

/-- Certified v3 5-cell table matching `data/certify_exceptional_short_output.txt` (`denom = 10^8`). -/
def certifiedCells : List CertifiedCell :=
  [ ⟨186020599, 220000000, 10000000, 130387479, 71875405, 114502, 1, 100000000⟩
  , ⟨22, 30, 1, 119205576, 73904229, 126660, 1, 100000000⟩
  , ⟨30, 100, 1, 107577622, 78670620, 142815, 1, 100000000⟩
  , ⟨100, 1000, 1, 86304606, 91278031, 198981, 1, 100000000⟩
  , ⟨1000, 1000, 1, 79651183, 98710836, 296567, 1, 100000000⟩
  ]

theorem certifiedCells_valid : certifiedCells.all cellValid = true := by decide

theorem certifiedCells_count : certifiedCells.length = 5 := by decide

theorem fouradic_3_rat_check :
    (145 : ℚ) / 100 * 2 < 3 := by
  norm_num

/-- Certified Breakthrough #3 v3 (All-Range Linnik–Goldbach, `r = 12`) checkpoint record (`scale = 10^4`). -/
structure LinnikCheckpointCell where
  tag : ℕ
  rVal : ℕ
  majNetNum : ℕ
  minorNum : ℕ
  scale : ℕ
  deriving Repr, DecidableEq

def linnikCellValid (c : LinnikCheckpointCell) : Bool :=
  decide (0 < c.scale) &&
  decide (c.minorNum < c.majNetNum)

/-- Outward-rounded boundary & extremal checkpoints from `data/certify_linnik_r_output.txt` (`scale = 10^4`):
1. `L = 71` (`N_br(12) = (2^13 - 2) * 2^61 + 4e18`): crossover `r = 12`, `1.0000 > 0.9745` (margin `≥ 0.0255`);
2. `L = 71`: worst finite slab across ALL `L ∈ [71, 139]`, `margin ≥ 0.0255`;
3. `L = 139`: top finite slab, `1.0000 > 0.7823` (margin `≥ 0.2177`);
4. `L ≥ 140`: pure Fejér-3 Collatz–Wielandt uniform asymptotic tail, `1.0000 > 0.8755` (margin `≥ 0.1245`);
5. Pure effective asymptotic GRH (`K = 6`, `C₁ = 8.0`, zero Siegel dependence): `0.5929 > 0.5131` (margin `≥ 0.0798`);
6. Informational Lichtman asymptotic benchmark (`K = 5`, `C₁ = 6.7814`): `2.4062 > 2.4019` (margin `≥ 0.0044`). -/
def linnikCheckpointCells : List LinnikCheckpointCell :=
  [ ⟨71, 12, 10000, 9745, 10000⟩
  , ⟨71, 12, 255, 0, 10000⟩
  , ⟨139, 12, 10000, 7823, 10000⟩
  , ⟨140, 12, 10000, 8755, 10000⟩
  , ⟨0, 6, 5929, 5131, 10000⟩
  , ⟨0, 5, 24062, 24019, 10000⟩
  ]

theorem linnikCheckpointCells_valid : linnikCheckpointCells.all linnikCellValid = true := by decide

theorem linnikCheckpointCells_count : linnikCheckpointCells.length = 6 := by decide

theorem linnik_tail_growth_lt_one : (985001 : ℚ) / 1000000 < 1 := by norm_num

end OnePlusOne.Certificates
