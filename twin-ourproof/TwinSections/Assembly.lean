import TwinSections.Support
import TwinSections.Statement
import ChenSections.UpperDecay
import ChenSections.UpperErrors
import ChenSections.UpperSupportProofInputs
import ChenSections.UpperBranchSmallConductor

/-!
# Twin upper-range assembly

Twin versions of the upper part of `ChenSections.Assembly` (`upperScale`,
`upperOrdinaryDifference`, `upperSwitchedHalfCharge`, `upperResidual`,
`upperResidual_lt`), the combination of the two branch estimates with the twin
Chen sieve inequality at natural length `X`, and the passage to real `x`
via `X = ⌊x⌋₊ + 3`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections

open Real ChenSections

/-- `𝔖(2) X / log² X`. -/
noncomputable def upperScale (X : ℕ) : ℝ :=
  Manuscript.singularSeries 2 * X / (Real.log X)^2

/-- The sieve cutoff `z = X^{0.089}` (written as an exponential). -/
noncomputable def cutZ (X : ℕ) : ℝ := Real.exp (0.089 * Real.log X)
/-- The switching cutoff `y = X^{1/3}` (written as an exponential). -/
noncomputable def cutY (X : ℕ) : ℝ := Real.exp (Real.log X / 3)

noncomputable def upperOrdinaryDifference (X : ℕ) : ℝ :=
  ((twinSurvivors X (cutZ X)).card : ℝ) -
    (∑ q ∈ UpperSupport.mediumPrimes X (cutZ X) (cutY X),
      (↑((twinSurvivors X (cutZ X)).filter (fun m => q ∣ m)).card : ℝ))/2

noncomputable def upperSwitchedHalfCharge (X : ℕ) : ℝ :=
  ((twinSwitchedTriples X (cutZ X) (cutY X)).card : ℝ)/2

noncomputable def upperResidual (X : ℕ) : ℝ :=
  2*X / cutZ X + cutY X + 1

/-- Statement delivered by the ordinary branch (`TwinSections.ordinary_branch`). -/
def OrdinaryBranchBound : Prop :=
  ∀ X : ℕ, 4600 ≤ Real.log X →
    (11.2273-9.0704-0.0402) * upperScale X < upperOrdinaryDifference X

/-- Statement delivered by the switched branch (`TwinSections.switched_branch`). -/
def SwitchedBranchBound : Prop :=
  ∀ X : ℕ, 4600 ≤ Real.log X →
    upperSwitchedHalfCharge X ≤ (2.109+0.000007) * upperScale X

theorem pos_of_log {X : ℕ} (hL : 4600 ≤ Real.log X) : 0 < (X : ℝ) := by
  by_contra! hn
  have hz : (X : ℝ) = 0 := le_antisymm hn (by positivity)
  rw [hz, Real.log_zero] at hL
  linarith

theorem twin_cutoffs (X : ℕ) (hL : 4600 ≤ Real.log X) :
    2 ≤ cutZ X ∧ 1 ≤ cutY X ∧ (X : ℝ) ≤ cutY X ^ 3 := by
  have hX := pos_of_log hL
  refine ⟨?_, ?_, ?_⟩
  · unfold cutZ; linarith [Real.add_one_le_exp (0.089 * Real.log X)]
  · unfold cutY; linarith [Real.add_one_le_exp (Real.log X / 3)]
  · unfold cutY
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (Real.log X / 3) = Real.log X by
      push_cast; ring, Real.exp_log hX]

theorem upperScale_nonneg (X : ℕ) : 0 ≤ upperScale X := by
  unfold upperScale
  exact div_nonneg (mul_nonneg (Manuscript.singularSeries_pos 2).le (by positivity))
    (sq_nonneg _)

theorem upperResidual_lt (X : ℕ) (hL : 4600 ≤ Real.log X) :
    upperResidual X < 0.0000003 * upperScale X := by
  have hN := pos_of_log hL
  have hlog : 0 < Real.log X := by linarith
  have ha : Real.exp (-0.089*Real.log X) = (cutZ X)⁻¹ := by
    rw [cutZ, ← Real.exp_neg]; ring_nf
  have hb : Real.exp (-(1-1/3)*Real.log X) = cutY X / X := by
    rw [cutY, show -(1-1/3)*Real.log X = Real.log X / 3 - Real.log X by ring,
      Real.exp_sub, Real.exp_log hN]
  have hc : Real.exp (-Real.log X) = (X : ℝ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hN]
  have herr := (div_lt_iff₀ (by norm_num : (0:ℝ) < 0.74)).mp
    (UpperDecay.residual (Real.log X) hL)
  have hmajor := lt_trans herr (mul_lt_mul_of_pos_left (UpperErrors.singularSeries_gt 2)
    (by norm_num : (0:ℝ) < 0.0000003))
  rw [mul_comm ((Real.log X)^2)] at hmajor
  have he := (lt_div_iff₀ (sq_pos_of_pos hlog)).mpr hmajor
  have htimes := mul_lt_mul_of_pos_left he hN
  rw [ha,hb,hc] at htimes
  have hz : 0 < cutZ X := Real.exp_pos _
  unfold upperResidual upperScale
  convert htimes using 1 <;> field_simp

/-- Twin upper proposition at natural length `X`. -/
theorem upper_proposition_nat (ordinary : OrdinaryBranchBound)
    (switched : SwitchedBranchBound) (X : ℕ) (hL : 4600 ≤ Real.log X) :
    0.0059 * upperScale X < (twinCountedNat X).card := by
  obtain ⟨hz, hy, hcube⟩ := twin_cutoffs X hL
  have hc := tail_twin X _ _ hz hy hcube
  have hr := upperResidual_lt X hL
  unfold upperResidual at hr
  change upperOrdinaryDifference X - upperSwitchedHalfCharge X -
    2*X/cutZ X - cutY X - 1 ≤ ((twinCountedNat X).card : ℝ) at hc
  linarith only [hc, hr, ordinary X hL, switched X hL, upperScale_nonneg X]

theorem twinCountedNat_eq (x : ℝ) : twinCountedNat (⌊x⌋₊ + 3) = twinCounted x := by
  classical
  ext p
  rw [mem_twinCounted]
  unfold twinCountedNat
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hp, h2, hlt, hs, hl⟩; exact ⟨by omega, hp, h2, hs, hl⟩
  · rintro ⟨hle, hp, h2, hs, hl⟩; exact ⟨by omega, hp, h2, by omega, hs, hl⟩

/-- `t / log² t` does not decrease from `x` to `X = ⌊x⌋₊ + 3` when `log x ≥ 4600`. -/
theorem scale_mono (x : ℝ) (hx : 0 < x) (hL : 4600 ≤ Real.log x) :
    x / (Real.log x)^2 ≤ ((⌊x⌋₊ + 3 : ℕ) : ℝ) / (Real.log ((⌊x⌋₊ + 3 : ℕ) : ℝ))^2 := by
  set X : ℝ := ((⌊x⌋₊ + 3 : ℕ) : ℝ) with hXdef
  have hfl := Nat.floor_le hx.le
  have hfl2 := Nat.lt_floor_add_one x
  have hXlo : x + 2 ≤ X := by rw [hXdef]; push_cast; linarith
  have hXhi : X ≤ x + 3 := by rw [hXdef]; push_cast; linarith
  have hXpos : 0 < X := by linarith
  set a := Real.log x
  set b := Real.log X
  have hab : a ≤ b := Real.log_le_log hx (by linarith)
  have he : b - a ≤ X / x - 1 := by
    have := Real.log_le_sub_one_of_pos (div_pos hXpos hx)
    rwa [Real.log_div hXpos.ne' hx.ne'] at this
  have hxe : x * (b - a) ≤ 3 := by
    have h1 : x * (X / x - 1) = X - x := by field_simp
    nlinarith
  have hx1 : 1 ≤ x := by
    have := Real.add_one_le_exp a
    rw [Real.exp_log hx] at this
    linarith
  have he3 : b - a ≤ 3 := by nlinarith
  have ha : 0 < a := by linarith
  have hb : 0 < b := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : x * b^2 = x * a^2 + 2*a*(x*(b-a)) + (b-a)*(x*(b-a)) := by ring
  have h0 : 0 ≤ b - a := by linarith
  have h1 : 2*a*(x*(b-a)) ≤ 6*a := by nlinarith
  have h2 : (b-a)*(x*(b-a)) ≤ 9 := by nlinarith [mul_nonneg h0 (mul_nonneg hx.le h0)]
  nlinarith

/-- Passage from natural length to real `x`, with the same threshold. -/
theorem twin_upper_of_nat
    (hnat : ∀ X : ℕ, 4600 ≤ Real.log X → 0.0059 * upperScale X < (twinCountedNat X).card) :
    TwinUpperProposition 4600 := by
  intro x hL
  have hS := Manuscript.singularSeries_pos 2
  rcases lt_or_ge 0 x with hx | hx
  · set X : ℕ := ⌊x⌋₊ + 3
    have hXx : x ≤ (X : ℝ) := by
      have := Nat.lt_floor_add_one x; simp only [X]; push_cast; linarith
    have hLX : 4600 ≤ Real.log X := hL.trans (Real.log_le_log hx hXx)
    have h := hnat X hLX
    rw [twinCountedNat_eq] at h
    have hm := scale_mono x hx hL
    unfold upperScale at h
    calc 0.0059 * Manuscript.singularSeries 2 * x / (Real.log x)^2
        = 0.0059 * Manuscript.singularSeries 2 * (x / (Real.log x)^2) := by ring
      _ ≤ 0.0059 * Manuscript.singularSeries 2 * ((X : ℝ) / (Real.log X)^2) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 0.0059 * (Manuscript.singularSeries 2 * X / (Real.log X)^2) := by ring
      _ < _ := h
  · have hx0 : x ≠ 0 := by rintro rfl; rw [Real.log_zero] at hL; linarith
    have hneg : x < 0 := lt_of_le_of_ne hx hx0
    have : 0.0059 * Manuscript.singularSeries 2 * x / (Real.log x)^2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg)
        (by have : 0 < Real.log x := by linarith
            positivity)
    exact this.trans_le (Nat.cast_nonneg _)

/-- The twin Section 3 statement from the two branch estimates. -/
theorem twin_upper_of_branches (ordinary : OrdinaryBranchBound)
    (switched : SwitchedBranchBound) : TwinUpperProposition 4600 :=
  twin_upper_of_nat (upper_proposition_nat ordinary switched)

end TwinSections
