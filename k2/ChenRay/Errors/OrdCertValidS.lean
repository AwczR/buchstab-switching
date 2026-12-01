import ChenRay.Errors.SegmentS
import ChenRay.Errors.OrdCertValid
import ChenRay.Support.MomInterp

/-!
# `OrdSeg.ValidS` from kernel checks

The rational data `OSegQ` read in the scale-covariant way: `Rlo` and the bins' `R` are the
multipliers `ρ` (`R_N = ρ log N`), `Mlo`, `Mp` bound `(slot_b + slot_t)/2^40` of two packed moment
runs, at `αb ≤ L1/c0` (bottom of the segment) and `αt ≥ zl/(Z (1 - η))` (top). For
`α_N = log z_N/(Z (1-η)) ∈ [αb, αt]`, `real_mom_le` (at the exact level `log z_N`) and
`segM_interp` give `Mom ≤ e^{α_N K} (slot_b + slot_t)/2^40` (`mom_interp_le`).
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

namespace OSegQ

variable (D : OSegQ)

def binChkS (b : OBinQ) : Bool :=
  decide (D.Z + 1 ≤ b.K) && decide ((b.K : ℚ) ≤ 4536 * (1 - 1 / 2000) * b.R) &&
    decide (1 ≤ (1 / 2 - ((b.j : ℚ) + 1) / 1512 - b.R) * D.L1) && decide (3 * (b.j + 1) ≤ 1512)

/-- The arithmetic conditions of `ValidS`. -/
def basicChkS (aLo E : ℚ) : Bool :=
  decide (D.Z = 3 * D.jlo) && decide (0 < D.Z) && decide (D.Z + 2 ≤ 3001) &&
  D.js.all (fun jp => decide (((jp.1 - 1 : ℕ) : ℚ) ≤ 2 * (D.t0 * D.Z)) && decide (jp.1 ≤ D.Z + 1)) &&
  decide (0 < D.t0) && decide (0 < D.vs) &&
  decide (D.vs ≤ (D.js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod) &&
  decide (4283 / 100 ≤ D.L1) && decide (20 ≤ D.Z * D.L1 / 4536) &&
  decide (D.Z * (D.Λ * D.L1) / 4536 ≤ D.zl) &&
  decide (D.Z + 1 ≤ D.Klo) && decide ((D.Klo : ℚ) ≤ 4536 * (1 - 1 / 2000) * D.Rlo) &&
  decide (1 ≤ (1 / 2 - D.Rlo) * D.L1) &&
  decide (D.bins.map OBinQ.j = List.range' D.jlo (D.Yc - D.jlo)) &&
  D.bins.all D.binChkS &&
  decide (0 ≤ aLo) && decide (aLo * (4536 * (1 - 1 / 2000)) ≤ D.L1) && slackChk aLo E D.js

/-- The two moment runs cover the capacities. -/
def momChkS (nb Wb : ℕ) (Yb : ℕ × ℕ) (nt Wt : ℕ) (Yt : ℕ × ℕ) (αb αt : ℚ) : Bool :=
  decide (0 ≤ αb) && decide (αb * (4536 * (1 - 1 / 2000)) ≤ D.L1) && decide (D.aQ ≤ αt) &&
  decide (D.Klo < nb) && decide (D.Klo < nt) &&
  decide (((slot Wb Yb.2 D.Klo : ℚ) + slot Wt Yt.2 D.Klo) / 2 ^ 40 ≤ D.Mlo) &&
  D.bins.all fun b => decide (b.K < nb) && decide (b.K < nt) &&
    decide (((slot Wb Yb.1 b.K : ℚ) + slot Wt Yt.1 b.K) / 2 ^ 40 ≤ b.Mp)

/-- The moment run of one scaling, in the form of a segment file's `mom_bound_z`. -/
def MomRun (Z0 : ℕ) (js0 : List (ℕ × ℕ)) (zl0 α : ℚ) (n W : ℕ) (Y : ℕ × ℕ) : Prop :=
  ∀ z : ℝ, exp 20 ≤ z → Real.log z ≤ zl0 → ∀ (ε : Bool) (kk : ℤ), kk.toNat < n →
    M ε kk (segMItems (endpoint (gOf (primesDesc z))) Z0 (primesDesc z).length (α : ℝ) 0 js0) ≤
      exp ((α : ℝ) * kk.toNat) * ((slot W (if ε then Y.1 else Y.2) kk.toNat : ℝ) / 2 ^ 40)

variable {D}

/-- Interpolated moments at the exact level of `z`. -/
lemma mom_interp_le (hL : LabelPremise) (hZ : 0 < D.Z) (hZp : D.Z + 2 ≤ 3001) {z : ℝ}
    (hz1 : exp 20 ≤ z) (hzlo : (D.Z : ℝ) * D.L1 / 4536 ≤ Real.log z) (hzhi : Real.log z ≤ D.zl)
    {αb αt : ℚ} (hαb0 : 0 ≤ αb) (hαb : (αb : ℝ) * (4536 * (1 - 1 / 2000)) ≤ D.L1)
    (hαt : D.aQ ≤ αt)
    {zlb zlt : ℚ} (hzlb : D.zl ≤ zlb) (hzlt : D.zl ≤ zlt) {nb Wb nt Wt : ℕ} {Yb Yt : ℕ × ℕ}
    (hMb : MomRun D.Z D.js zlb αb nb Wb Yb) (hMt : MomRun D.Z D.js zlt αt nt Wt Yt)
    (ε : Bool) (K : ℕ) (hKb : K < nb) (hKt : K < nt) :
    D.toSeg.Mom z ε K ≤ exp (Real.log z / (D.toSeg.Z * (1 - 1 / 2000)) * K) *
      (((slot Wb (if ε then Yb.1 else Yb.2) K : ℝ) + slot Wt (if ε then Yt.1 else Yt.2) K) / 2 ^ 40) := by
  have hZR : (0 : ℝ) < D.Z := by exact_mod_cast hZ
  have hzlR : (D.zl : ℝ) ≤ zlb := by exact_mod_cast hzlb
  have hzltR : (D.zl : ℝ) ≤ zlt := by exact_mod_cast hzlt
  set a := Real.log z / (D.Z * (1 - 1 / 2000)) with ha
  have hc : (0 : ℝ) < D.Z * (1 - 1 / 2000) := by positivity
  have hlz : (20 : ℝ) ≤ Real.log z := by
    rw [← log_exp 20]; exact Real.log_le_log (exp_pos _) hz1
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hc.le
  have hab : (αb : ℝ) ≤ a := by
    rw [ha, le_div_iff₀ hc]
    have : (αb : ℝ) * (D.Z * (1 - 1 / 2000)) = (D.Z : ℝ) / 4536 * ((αb : ℝ) * (4536 * (1 - 1 / 2000))) := by
      ring
    rw [this]
    calc (D.Z : ℝ) / 4536 * ((αb : ℝ) * (4536 * (1 - 1 / 2000))) ≤ (D.Z : ℝ) / 4536 * D.L1 :=
          mul_le_mul_of_nonneg_left hαb (by positivity)
      _ = (D.Z : ℝ) * D.L1 / 4536 := by ring
      _ ≤ _ := hzlo
  have hat : a ≤ (αt : ℝ) := by
    have h1 : ((D.aQ : ℚ) : ℝ) ≤ αt := by exact_mod_cast hαt
    have h2 : ((D.aQ : ℚ) : ℝ) = (D.zl : ℝ) / (D.Z * (1 - 1 / 2000)) := by
      simp only [aQ]; push_cast; ring
    rw [h2] at h1
    exact (div_le_div_of_nonneg_right hzhi hc.le).trans h1
  have hr := real_mom_le hL hz1 hZ hZp (zl := Real.log z) le_rfl (k := 0) (by norm_num)
    (α := a) (by rw [ha]; push_cast; ring) ha0 D.js ε K
  have H := winHyp_primes (primesDesc z) hZ fun p hp => by have := primesDesc_ge z p hp; omega
  have hi := segM_interp H hab hat 0 D.js ε (K : ℤ)
  have hb := hMb z hz1 (hzhi.trans hzlR) ε K (by simpa using hKb)
  have ht := hMt z hz1 (hzhi.trans hzltR) ε K (by simpa using hKt)
  simp only [Int.toNat_natCast, Int.cast_natCast] at hb ht hi
  have kb : exp (-(αb : ℝ) * K) * M ε K (segMItems (endpoint (gOf (primesDesc z))) D.Z
      (primesDesc z).length (αb : ℝ) 0 D.js) ≤ (slot Wb (if ε then Yb.1 else Yb.2) K : ℝ) / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_left hb (exp_pos (-(αb : ℝ) * K)).le
    rwa [← mul_assoc, ← exp_add, show -(αb : ℝ) * K + αb * K = 0 by ring, exp_zero, one_mul] at this
  have kt : exp (-(αt : ℝ) * K) * M ε K (segMItems (endpoint (gOf (primesDesc z))) D.Z
      (primesDesc z).length (αt : ℝ) 0 D.js) ≤ (slot Wt (if ε then Yt.1 else Yt.2) K : ℝ) / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_left ht (exp_pos (-(αt : ℝ) * K)).le
    rwa [← mul_assoc, ← exp_add, show -(αt : ℝ) * K + αt * K = 0 by ring, exp_zero, one_mul] at this
  have hsum : exp (-a * K) * M ε K (segMItems (endpoint (gOf (primesDesc z))) D.Z
      (primesDesc z).length a 0 D.js) ≤
      ((slot Wb (if ε then Yb.1 else Yb.2) K : ℝ) + slot Wt (if ε then Yt.1 else Yt.2) K) / 2 ^ 40 := by
    rw [add_div]; linarith
  have hmom : D.toSeg.Mom z ε K = M ε K ((realPItems z D.Z D.js).map (scale (uw 0))) := rfl
  rw [hmom, show (D.toSeg.Z : ℝ) = D.Z from rfl, ← ha]
  refine hr.trans ?_
  have e : M ε K (segMItems (endpoint (gOf (primesDesc z))) D.Z (primesDesc z).length a 0 D.js) =
      exp (a * K) * (exp (-a * K) * M ε K (segMItems (endpoint (gOf (primesDesc z))) D.Z
        (primesDesc z).length a 0 D.js)) := by
    rw [← mul_assoc, ← exp_add, show a * K + -a * K = 0 by ring, exp_zero, one_mul]
  rw [e]
  exact mul_le_mul_of_nonneg_left hsum (exp_pos _).le

end OSegQ

end ChenRay.Errors
