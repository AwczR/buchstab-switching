import ChenRay.Switched.MassEnv
import ChenRay.Switched.FixPt

/-!
# Kernel-evaluable upper bounds for `gEnv` and `winH`

`gN L0 L1 sp sh k1 k2` is a natural with `gEnv (L0/F) … ≤ gN … / F` (`gN_sound`). The arguments are
the fixed-point values of `L₀, L₁, σp, σh, κ₁, κ₂`; the offsets `ap bp ah bh e₂` are the constants
`apN …` below, which bound the window rounding (`1/100 ± 10⁻⁵`, `±2·10⁻⁵`, cell slack `2·10⁻⁵`).

`hN i L0 L1 hg` bounds `F · winH(i·hg·L, (i+1)·hg·L + 2·10⁻⁵)` for `L ∈ [L₀, L₁]` (`hN_sound`).
-/

namespace ChenRay.Switched.Fx

open ChenRay.Switched

def apN : ℕ := F / 100 + F / 100000 + 2
def bpN : ℕ := F / 100 - F / 100000 - 2
def ahN : ℕ := F / 100 - F / 100000 - 2
def bhN : ℕ := F / 100 + 2 * F / 100000 + 3
def e2N : ℕ := 4 * F / 100000 + 2
def epsN : ℕ := 2 * F / 100000 + 1
def tauN : ℕ := F / 10 ^ 12 + 1
def EGc : ℕ := expUp (F / 500 + 1)

lemma F_eq : (F : ℝ) = 18446744073709551616 := by unfold F; norm_num

lemma apN_ge : (1 / 100 + 1 / 100000 : ℝ) ≤ (apN : ℝ) / F := by
  rw [F_eq]; unfold apN F; norm_num
lemma bpN_le : (bpN : ℝ) / F ≤ 1 / 100 - 1 / 100000 := by
  rw [F_eq]; unfold bpN F; norm_num
lemma ahN_le : (ahN : ℝ) / F ≤ 1 / 100 - 1 / 100000 := by
  rw [F_eq]; unfold ahN F; norm_num
lemma bhN_ge : (1 / 100 + 2 / 100000 : ℝ) ≤ (bhN : ℝ) / F := by
  rw [F_eq]; unfold bhN F; norm_num
lemma e2N_ge : (4 / 100000 : ℝ) ≤ (e2N : ℝ) / F := by
  rw [F_eq]; unfold e2N F; norm_num
lemma epsN_ge : (2 / 100000 : ℝ) ≤ (epsN : ℝ) / F := by
  rw [F_eq]; unfold epsN F; norm_num
lemma tau_le : tau0 ≤ (tauN : ℝ) / F := by
  unfold tau0; rw [F_eq]; unfold tauN F; norm_num
lemma bpN_le_apN : bpN ≤ apN := by unfold bpN apN; omega
lemma ahN_pos : 0 < ahN := by unfold ahN F; norm_num
lemma e2N_small : 1000 * e2N < F := by unfold e2N F; norm_num

lemma EGc_pos : 0 < sqD Mx (F - (F / 500 + 1 + 2 ^ Mx - 1) / 2 ^ Mx) := by decide +kernel

lemma EGc_ge : Real.exp (2 * (1 / 1000)) ≤ (EGc : ℝ) / F := by
  refine expUp_ge (by norm_num) ?_ EGc_pos
  rw [F_eq]; unfold F; norm_num

/-- `⌊a/F⌋ > a/F - 1`. -/
lemma floorF_gt (a : ℕ) : (a : ℝ) / F - 1 < ((a / F : ℕ) : ℝ) := by
  have hF := F_pos
  have h := Nat.lt_div_mul_add (a := a) (b := F) (by unfold F; positivity)
  have h' : (a : ℝ) < ((a / F : ℕ) : ℝ) * F + F := by exact_mod_cast h
  rw [div_sub_one hF.ne', div_lt_iff₀ hF]; linarith

lemma floorF_le (a : ℕ) : ((a / F : ℕ) : ℝ) ≤ (a : ℝ) / F := Nat.cast_div_le

lemma ifT {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : c) : (if c then a else b) = a := by
  simp [h]

lemma ifF {c : Prop} [Decidable c] {α : Sort*} {a b : α} (h : ¬ c) : (if c then a else b) = b := by
  simp [h]

/-! ### The exponential factor of `G` -/

/-- Upper bound of `exp (2 min(Δ, xs))`. -/
def gEG (L0 L1 sh k2 : ℕ) : ℕ :=
  let Ls := if F ≤ sh + k2 then L1 else L0
  let P := (sh + k2) * Ls + (bhN + e2N) * F
  let Q := F * Ls
  if Q ≤ P then EGc else expNegUp (2 * (Q - P) / F)

lemma gEG_sound (L0 L1 sh k2 : ℕ) :
    Real.exp (2 * min (1 / 1000) (gXs ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sh : ℝ) / F)
      ((bhN : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F))) ≤ (gEG L0 L1 sh k2 : ℝ) / F := by
  have hF := F_pos
  set Ls := if F ≤ sh + k2 then L1 else L0 with hLs
  have hxs : gXs ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sh : ℝ) / F) ((bhN : ℝ) / F) ((k2 : ℝ) / F)
      ((e2N : ℝ) / F) = (((sh + k2) * Ls + (bhN + e2N) * F : ℕ) - (F * Ls : ℕ) : ℝ) / (F * F) := by
    unfold gXs
    have hc : (1 ≤ ((sh : ℝ) / F + (k2 : ℝ) / F - 1) + 1) ↔ F ≤ sh + k2 := by
      rw [show ((sh : ℝ) / F + (k2 : ℝ) / F - 1) + 1 = ((sh + k2 : ℕ) : ℝ) / F by push_cast; ring,
        one_le_div hF]; exact_mod_cast Iff.rfl
    have hL : (if 1 ≤ ((sh : ℝ) / F + (k2 : ℝ) / F - 1) + 1 then (L1 : ℝ) / F else (L0 : ℝ) / F) =
        (Ls : ℝ) / F := by
      rw [hLs]; by_cases h : F ≤ sh + k2
      · simp only [hc.mpr h, h, ↓reduceIte]
      · have h' : ¬ (1 ≤ ((sh : ℝ) / F + (k2 : ℝ) / F - 1) + 1) := fun h' => h (hc.mp h')
        simp only [h', h, ↓reduceIte]
    rw [hL]; push_cast; field_simp; ring
  unfold gEG
  simp only [← hLs]
  split_ifs with hQP
  · refine le_trans (Real.exp_le_exp.mpr ?_) EGc_ge
    have := min_le_left (1 / 1000 : ℝ) (gXs ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sh : ℝ) / F)
      ((bhN : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F))
    linarith
  · push Not at hQP
    set P := (sh + k2) * Ls + (bhN + e2N) * F
    set Q := F * Ls
    have hneg : gXs ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sh : ℝ) / F) ((bhN : ℝ) / F) ((k2 : ℝ) / F)
        ((e2N : ℝ) / F) = -(((Q - P : ℕ) : ℝ) / (F * F)) := by
      rw [hxs, Nat.cast_sub hQP.le]; ring
    have hmin : min (1 / 1000 : ℝ) (gXs ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sh : ℝ) / F)
        ((bhN : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F)) = -(((Q - P : ℕ) : ℝ) / (F * F)) := by
      have h0 : (0 : ℝ) ≤ ((Q - P : ℕ) : ℝ) / (F * F) := by positivity
      rw [hneg]; exact min_eq_right (by linarith)
    rw [hmin, show 2 * -(((Q - P : ℕ) : ℝ) / (F * F)) = -(2 * (((Q - P : ℕ) : ℝ) / (F * F))) by ring]
    refine expNegUp_ge ?_
    calc (((2 * (Q - P) / F : ℕ)) : ℝ) / F ≤ (((2 * (Q - P) : ℕ) : ℝ) / F) / F :=
          div_le_div_of_nonneg_right (floorF_le _) hF.le
      _ = 2 * (((Q - P : ℕ) : ℝ) / (F * F)) := by push_cast; ring

/-! ### `L/t'` and `brU` -/

def gF2okN (k2 : ℕ) : Prop := k2 ≤ F ∧ 1000 * e2N < F

instance (k2 : ℕ) : Decidable (gF2okN k2) := by unfold gF2okN; infer_instance

lemma gF2ok_iff (k2 : ℕ) : gF2ok ((k2 : ℝ) / F) ((e2N : ℝ) / F) ↔ gF2okN k2 := by
  have hF := F_pos
  unfold gF2ok gF2okN
  rw [div_le_one hF, div_lt_iff₀ hF]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by exact_mod_cast h1, ?_⟩
    have : (1000 * e2N : ℝ) < F := by linarith
    exact_mod_cast this
  · rintro ⟨h1, h2⟩
    refine ⟨by exact_mod_cast h1, ?_⟩
    have : (1000 * e2N : ℝ) < F := by exact_mod_cast h2
    linarith

def gLTN (L0 L1 sp sh k2 : ℕ) : ℕ :=
  let q1 := divU L1 (sh * L1 / F + ahN)
  let q3 := divU L0 (sp * L0 / F - apN)
  let den2 := (F - k2) * L1 / F + (F / 1000 - e2N)
  let q2 := divU L1 den2
  max q1 (if gF2okN k2 ∧ 0 < den2 then min q2 q3 else q3)

/-- Real form of the hypothesis `60 ≤ σp L₀ - ap`. -/
def H60 (L0 sp : ℕ) : Prop := 60 ≤ ((sp : ℝ) / F) * ((L0 : ℝ) / F) - (apN : ℝ) / F

lemma den3_pos {L0 sp : ℕ} (h : H60 L0 sp) :
    0 < sp * L0 / F - apN ∧ (((sp * L0 / F - apN : ℕ)) : ℝ) / F ≤
      ((sp : ℝ) / F) * ((L0 : ℝ) / F) - (apN : ℝ) / F := by
  have hF := F_pos
  unfold H60 at h
  have h1 := floorF_gt (sp * L0)
  have e : ((sp : ℝ) / F) * ((L0 : ℝ) / F) = ((sp * L0 : ℕ) : ℝ) / F / F := by push_cast; ring
  rw [e] at h
  have hgt : (apN : ℝ) < ((sp * L0 / F : ℕ) : ℝ) := by
    have : (apN : ℝ) + 60 * F ≤ ((sp * L0 : ℕ) : ℝ) / F := by
      have := (le_div_iff₀ hF).mp (show (60 : ℝ) + (apN : ℝ) / F ≤ ((sp * L0 : ℕ) : ℝ) / F / F by
        linarith)
      rw [add_mul, div_mul_cancel₀ _ hF.ne'] at this; linarith
    have hF1 : (1 : ℝ) ≤ 60 * F := by rw [F_eq]; norm_num
    linarith
  have hlt : apN < sp * L0 / F := by exact_mod_cast hgt
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub hlt.le, sub_div, e]
  exact sub_le_sub_right (div_le_div_of_nonneg_right (floorF_le _) hF.le) _

lemma gLTN_sound {L0 L1 sp sh k2 : ℕ} (h60 : H60 L0 sp) :
    gLT ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((sh : ℝ) / F) ((apN : ℝ) / F)
      ((ahN : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F) ≤ (gLTN L0 L1 sp sh k2 : ℝ) / F := by
  have hF := F_pos
  have hL1 : (0 : ℝ) ≤ (L1 : ℝ) / F := by positivity
  have hL0' : (0 : ℝ) ≤ (L0 : ℝ) / F := by positivity
  -- q1
  have hden1 : (0 : ℕ) < sh * L1 / F + ahN := lt_of_lt_of_le ahN_pos (Nat.le_add_left _ _)
  have hq1 : (L1 : ℝ) / F / ((sh : ℝ) / F * ((L1 : ℝ) / F) + (ahN : ℝ) / F) ≤
      (divU L1 (sh * L1 / F + ahN) : ℝ) / F := by
    refine div_le_divU hL1 le_rfl hden1 ?_
    push_cast
    rw [add_div]
    have : ((sh * L1 / F : ℕ) : ℝ) / F ≤ (sh : ℝ) / F * ((L1 : ℝ) / F) := by
      calc ((sh * L1 / F : ℕ) : ℝ) / F ≤ ((sh * L1 : ℕ) : ℝ) / F / F :=
            div_le_div_of_nonneg_right (floorF_le _) hF.le
        _ = _ := by push_cast; ring
    linarith
  -- q3
  obtain ⟨hd3, hd3le⟩ := den3_pos h60
  have hq3 : (L0 : ℝ) / F / ((sp : ℝ) / F * ((L0 : ℝ) / F) - (apN : ℝ) / F) ≤
      (divU L0 (sp * L0 / F - apN) : ℝ) / F := div_le_divU hL0' le_rfl hd3 hd3le
  unfold gLT gLTN
  simp only
  rw [Nat.cast_max, ← max_div_div_right hF.le]
  refine max_le_max hq1 ?_
  by_cases hf : gF2okN k2
  · rw [@ifT _ (Classical.propDecidable _) _ _ _ ((gF2ok_iff k2).mpr hf)]
    set den2 := (F - k2) * L1 / F + (F / 1000 - e2N)
    by_cases hd2 : 0 < den2
    · rw [ifT (show gF2okN k2 ∧ 0 < den2 from ⟨hf, hd2⟩), Nat.cast_min, ← min_div_div_right hF.le]
      refine min_le_min ?_ hq3
      refine div_le_divU hL1 le_rfl hd2 ?_
      have he : e2N ≤ F / 1000 := by have := hf.2; omega
      simp only [den2]
      push_cast [Nat.cast_sub hf.1, Nat.cast_sub he]
      rw [add_div]
      have h1 : ((((F - k2) * L1 / F : ℕ)) : ℝ) / F ≤ (1 - (k2 : ℝ) / F) * ((L1 : ℝ) / F) := by
        calc ((((F - k2) * L1 / F : ℕ)) : ℝ) / F ≤ ((((F - k2) * L1 : ℕ)) : ℝ) / F / F :=
              div_le_div_of_nonneg_right (floorF_le _) hF.le
          _ = _ := by push_cast [Nat.cast_sub hf.1]; field_simp
      have h2 : (((F / 1000 : ℕ) : ℝ) - (e2N : ℝ)) / F ≤ 1 / 1000 - (e2N : ℝ) / F := by
        have h3 : ((F / 1000 : ℕ) : ℝ) ≤ (F : ℝ) / 1000 := by
          have := Nat.cast_div_le (α := ℝ) (m := F) (n := 1000); simpa using this
        rw [sub_div]
        have : ((F / 1000 : ℕ) : ℝ) / F ≤ 1 / 1000 := by
          rw [div_le_iff₀ hF]; linarith
        linarith
      linarith
    · rw [ifF (fun h => hd2 h.2)]
      exact (min_le_right _ _).trans hq3
  · rw [@ifF _ (Classical.propDecidable _) _ _ _ (fun h => hf ((gF2ok_iff k2).mp h)),
      ifF (fun h => hf h.1)]
    exact hq3

/-- Lower bound of `t'` (natural). -/
def gTN (L0 sp sh k2 : ℕ) : ℕ :=
  max (60 * F) (if gF2okN k2 then min (sh * L0 / F + ahN)
      (max ((F - k2) * L0 / F + (F / 1000 - e2N)) (sp * L0 / F - apN))
    else min (sh * L0 / F + ahN) (sp * L0 / F - apN))

lemma floor_mul_le (a b : ℕ) : (((a * b / F : ℕ)) : ℝ) / F ≤ ((a : ℝ) / F) * ((b : ℝ) / F) := by
  have hF := F_pos
  calc (((a * b / F : ℕ)) : ℝ) / F ≤ ((a * b : ℕ) : ℝ) / F / F :=
        div_le_div_of_nonneg_right (floorF_le _) hF.le
    _ = _ := by push_cast; ring

lemma gTN_sound {L0 sp sh k2 : ℕ} (h60 : H60 L0 sp) (hsp : sp ≤ sh) :
    (gTN L0 sp sh k2 : ℝ) / F ≤ gTmin ((L0 : ℝ) / F) ((sp : ℝ) / F) ((sh : ℝ) / F) ((apN : ℝ) / F)
      ((ahN : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F) := by
  have hF := F_pos
  have h60' := h60
  unfold H60 at h60'
  obtain ⟨_, hd3le⟩ := den3_pos h60
  have hah : (0 : ℝ) ≤ (ahN : ℝ) / F := by positivity
  have hap : (0 : ℝ) ≤ (apN : ℝ) / F := by positivity
  have hsh : ((sp : ℝ) / F) * ((L0 : ℝ) / F) ≤ ((sh : ℝ) / F) * ((L0 : ℝ) / F) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hsp) hF.le)
      (by positivity)
  have ha1 : ((sh * L0 / F + ahN : ℕ) : ℝ) / F ≤ ((sh : ℝ) / F) * ((L0 : ℝ) / F) + (ahN : ℝ) / F := by
    push_cast; rw [add_div]; linarith [floor_mul_le sh L0]
  have hreal60 : 60 ≤ gTmin ((L0 : ℝ) / F) ((sp : ℝ) / F) ((sh : ℝ) / F) ((apN : ℝ) / F)
      ((ahN : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F) := by
    unfold gTmin; split_ifs
    · exact le_min (by linarith) (le_trans h60' (le_max_right _ _))
    · exact le_min (by linarith) h60'
  unfold gTN
  rw [Nat.cast_max, ← max_div_div_right hF.le]
  refine max_le ?_ ?_
  · have : ((60 * F : ℕ) : ℝ) / F = 60 := by push_cast; field_simp
    rw [this]; exact hreal60
  unfold gTmin
  by_cases hf : gF2okN k2
  · rw [ifT hf, @ifT _ (Classical.propDecidable _) _ _ _ ((gF2ok_iff k2).mpr hf), Nat.cast_min,
      ← min_div_div_right hF.le, Nat.cast_max, ← max_div_div_right hF.le]
    refine min_le_min ha1 (max_le_max ?_ hd3le)
    have he : e2N ≤ F / 1000 := by have := hf.2; omega
    push_cast [Nat.cast_sub hf.1, Nat.cast_sub he]
    rw [add_div]
    have h1 : ((((F - k2) * L0 / F : ℕ)) : ℝ) / F ≤ (1 - (k2 : ℝ) / F) * ((L0 : ℝ) / F) := by
      calc ((((F - k2) * L0 / F : ℕ)) : ℝ) / F ≤ ((((F - k2) * L0 : ℕ)) : ℝ) / F / F :=
            div_le_div_of_nonneg_right (floorF_le _) hF.le
        _ = _ := by push_cast [Nat.cast_sub hf.1]; field_simp
    have h3 : ((F / 1000 : ℕ) : ℝ) ≤ (F : ℝ) / 1000 := by
      have := Nat.cast_div_le (α := ℝ) (m := F) (n := 1000); simpa using this
    have h2 : (((F / 1000 : ℕ) : ℝ) - (e2N : ℝ)) / F ≤ 1 / 1000 - (e2N : ℝ) / F := by
      rw [sub_div]
      have : ((F / 1000 : ℕ) : ℝ) / F ≤ 1 / 1000 := by rw [div_le_iff₀ hF]; linarith
      linarith
    linarith
  · rw [ifF hf, @ifF _ (Classical.propDecidable _) _ _ _ (fun h => hf ((gF2ok_iff k2).mp h)),
      Nat.cast_min, ← min_div_div_right hF.le]
    exact min_le_min ha1 hd3le

/-- Upper bound of `brU` at a lower bound `T/F ≥ 60`. -/
def gBrN (T : ℕ) : ℕ := F + divU F (2 * T) + divU (13 * F / 20 + 1) (mulD T T)

lemma gBrN_sound {T : ℕ} {t : ℝ} (hT : 60 * F ≤ T) (ht : (T : ℝ) / F ≤ t) :
    brU t ≤ (gBrN T : ℝ) / F := by
  have hF := F_pos
  have hT60 : (60 : ℝ) ≤ (T : ℝ) / F := by
    rw [le_div_iff₀ hF]; exact_mod_cast hT
  have hFp : 0 < F := by unfold F; positivity
  have hTpos : 0 < T := by omega
  refine (brU_anti (by linarith) ht).trans ?_
  unfold brU gBrN
  push_cast
  rw [add_div, add_div, div_self hF.ne']
  have h1 : 1 / (2 * ((T : ℝ) / F)) ≤ (divU F (2 * T) : ℝ) / F := by
    have := divU_ge F (2 * T) (by omega)
    calc 1 / (2 * ((T : ℝ) / F)) = ((F : ℝ) / F) / (((2 * T : ℕ) : ℝ) / F) := by
          rw [div_self hF.ne']; push_cast; ring
      _ ≤ _ := this
  have hmpos : 0 < mulD T T := by
    unfold mulD
    have : F ≤ T * T := le_trans (le_trans (Nat.le_mul_of_pos_left F (by norm_num : 0 < 60)) hT)
      (Nat.le_mul_of_pos_left T hTpos)
    exact Nat.div_pos this (by unfold F; positivity)
  have h2 : (13 / 20 : ℝ) / ((T : ℝ) / F) ^ 2 ≤ (divU (13 * F / 20 + 1) (mulD T T) : ℝ) / F := by
    refine div_le_divU (by norm_num) ?_ hmpos ?_
    · rw [le_div_iff₀ hF]
      have h := Nat.lt_div_mul_add (a := 13 * F) (b := 20) (by norm_num)
      have h' : (13 * F : ℝ) < ((13 * F / 20 : ℕ) : ℝ) * 20 + 20 := by exact_mod_cast h
      push_cast; linarith
    · rw [sq]; exact mulD_le T T
  linarith

/-! ### The subtracted part -/

/-- Lower bound of `exp (2 min(0, zinf))`. -/
def gESN (L0 L1 sp k1 : ℕ) : ℕ :=
  let Lz := if F ≤ sp + k1 then L0 else L1
  let Pz := (sp + k1) * Lz
  let Qz := F * Lz + apN * F
  if Qz ≤ Pz then F else expNegLo ((2 * (Qz - Pz) + F - 1) / F)

lemma gESN_sound (L0 L1 sp k1 : ℕ) :
    (gESN L0 L1 sp k1 : ℝ) / F ≤ Real.exp (2 * min 0 (gZinf ((L0 : ℝ) / F) ((L1 : ℝ) / F)
      ((sp : ℝ) / F) ((apN : ℝ) / F) ((k1 : ℝ) / F))) := by
  have hF := F_pos
  set Lz := if F ≤ sp + k1 then L0 else L1 with hLz
  have hz : gZinf ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((apN : ℝ) / F) ((k1 : ℝ) / F) =
      (((sp + k1) * Lz : ℕ) - (F * Lz + apN * F : ℕ) : ℝ) / (F * F) := by
    unfold gZinf
    have hc : (1 ≤ ((sp : ℝ) / F + (k1 : ℝ) / F - 1) + 1) ↔ F ≤ sp + k1 := by
      rw [show ((sp : ℝ) / F + (k1 : ℝ) / F - 1) + 1 = ((sp + k1 : ℕ) : ℝ) / F by push_cast; ring,
        one_le_div hF]; exact_mod_cast Iff.rfl
    have hL : (if 1 ≤ ((sp : ℝ) / F + (k1 : ℝ) / F - 1) + 1 then (L0 : ℝ) / F else (L1 : ℝ) / F) =
        (Lz : ℝ) / F := by
      rw [hLz]; by_cases h : F ≤ sp + k1
      · simp only [hc.mpr h, h, ↓reduceIte]
      · have h' : ¬ (1 ≤ ((sp : ℝ) / F + (k1 : ℝ) / F - 1) + 1) := fun h' => h (hc.mp h')
        simp only [h', h, ↓reduceIte]
    rw [hL]; push_cast; field_simp; ring
  unfold gESN
  simp only [← hLz]
  split_ifs with hQP
  · rw [div_self hF.ne']
    have h0 : 0 ≤ gZinf ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((apN : ℝ) / F)
        ((k1 : ℝ) / F) := by
      rw [hz]; apply div_nonneg _ (by positivity)
      have : ((F * Lz + apN * F : ℕ) : ℝ) ≤ (((sp + k1) * Lz : ℕ) : ℝ) := by exact_mod_cast hQP
      linarith
    rw [min_eq_left h0, mul_zero, Real.exp_zero]
  · push Not at hQP
    set Pz := (sp + k1) * Lz
    set Qz := F * Lz + apN * F
    have hneg : gZinf ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((apN : ℝ) / F) ((k1 : ℝ) / F) =
        -(((Qz - Pz : ℕ) : ℝ) / (F * F)) := by
      rw [hz, Nat.cast_sub hQP.le]; ring
    have h0 : (0 : ℝ) ≤ ((Qz - Pz : ℕ) : ℝ) / (F * F) := by positivity
    rw [hneg, min_eq_right (by linarith),
      show 2 * -(((Qz - Pz : ℕ) : ℝ) / (F * F)) = -(2 * (((Qz - Pz : ℕ) : ℝ) / (F * F))) by ring]
    refine expNegLo_le ?_
    have := cast_div_ceil (2 * (Qz - Pz)) F (by unfold F; positivity)
    calc 2 * (((Qz - Pz : ℕ) : ℝ) / (F * F)) = (((2 * (Qz - Pz) : ℕ) : ℝ) / F) / F := by
          push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right this hF.le

/-- Lower bound of `gPL (σp L₁ - bp)`. -/
def gPLN (L1 sp : ℕ) : ℕ :=
  let tH := (sp * L1 + F - 1) / F - bpN
  divD (F + divD F (2 * tH)) (2 * tH) - tauN

lemma gPLN_sound {L1 sp : ℕ}
    (h60 : 60 ≤ ((sp : ℝ) / F) * ((L1 : ℝ) / F) - (bpN : ℝ) / F) :
    (gPLN L1 sp : ℝ) / F ≤ gPL (((sp : ℝ) / F) * ((L1 : ℝ) / F) - (bpN : ℝ) / F) := by
  have hF := F_pos
  set tH := ((sp : ℝ) / F) * ((L1 : ℝ) / F) - (bpN : ℝ) / F
  set c := (sp * L1 + F - 1) / F
  have hc : ((sp * L1 : ℕ) : ℝ) / F ≤ (c : ℝ) := cast_div_ceil _ F (by unfold F; positivity)
  have hcF : ((sp : ℝ) / F) * ((L1 : ℝ) / F) ≤ (c : ℝ) / F := by
    calc ((sp : ℝ) / F) * ((L1 : ℝ) / F) = ((sp * L1 : ℕ) : ℝ) / F / F := by push_cast; ring
      _ ≤ _ := div_le_div_of_nonneg_right hc hF.le
  have hb : bpN ≤ c := by
    have : (bpN : ℝ) / F ≤ (c : ℝ) / F := by linarith
    exact_mod_cast (div_le_div_iff_of_pos_right hF).mp this
  set tN := c - bpN
  have htN : tH ≤ (tN : ℝ) / F := by
    simp only [tN]; rw [Nat.cast_sub hb, sub_div]; linarith
  have htpos : 0 < tH := by linarith
  have h2t : 0 < 2 * tN := by
    have : (0 : ℝ) < (tN : ℝ) := by
      have := (div_le_div_iff_of_pos_right hF).mp (show tH * F / F ≤ (tN : ℝ) / F by
        rw [mul_div_assoc, div_self hF.ne', mul_one]; exact htN)
      nlinarith
    have : 0 < tN := by exact_mod_cast this
    omega
  have h2tR : 2 * tH ≤ ((2 * tN : ℕ) : ℝ) / F := by push_cast; rw [mul_div_assoc]; linarith
  have hd1 : (divD F (2 * tN) : ℝ) / F ≤ 1 / (2 * tH) := by
    have := divD_le_div (x := 1) (y := 2 * tH) (a := F) (by rw [div_self hF.ne']) h2t h2tR
      (by linarith)
    exact this
  have hd2 : (divD (F + divD F (2 * tN)) (2 * tN) : ℝ) / F ≤ (1 + 1 / (2 * tH)) / (2 * tH) := by
    refine divD_le_div ?_ h2t h2tR (by linarith)
    push_cast; rw [add_div, div_self hF.ne']; linarith
  unfold gPLN gPL
  simp only
  rw [show (sp * L1 + F - 1) / F - bpN = tN from rfl]
  by_cases ht : tauN ≤ divD (F + divD F (2 * tN)) (2 * tN)
  · refine le_trans ?_ (le_max_right _ _)
    rw [Nat.cast_sub ht, sub_div]; linarith [tau_le]
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simp

/-- Lower bound of `2 L₀ · exp(2 min(0, zinf)) · gPL tH`. -/
def gSN (L0 L1 sp k1 : ℕ) : ℕ := mulD (mulD (2 * L0) (gESN L0 L1 sp k1)) (gPLN L1 sp)

/-! ### The cell bound -/

/-- Natural upper bound of `gEnv` (`gN_sound`). -/
def gN (L0 L1 sp sh k1 k2 : ℕ) : ℕ :=
  if F ≤ k1 + sp ∧ 1000 * apN * F + F * F ≤ 1000 * ((k1 + sp - F) * L0) then 0 else
  mulU (gEG L0 L1 sh k2) (mulU (gLTN L0 L1 sp sh k2) (gBrN (gTN L0 sp sh k2)) + 2 * mulU L1 tauN) -
    gSN L0 L1 sp k1

theorem gN_sound {L0 L1 sp sh k1 k2 : ℕ} (hL01 : L0 ≤ L1) (hsp : sp ≤ sh) (h60 : H60 L0 sp) :
    gEnv ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((sh : ℝ) / F) ((apN : ℝ) / F) ((bpN : ℝ) / F)
      ((ahN : ℝ) / F) ((bhN : ℝ) / F) ((k1 : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F) ≤
      (gN L0 L1 sp sh k1 k2 : ℝ) / F := by
  have hF := F_pos
  have h60' := h60
  unfold H60 at h60'
  unfold gN
  split_ifs with hS
  · obtain ⟨hS1, hS2⟩ := hS
    have hskip : 1 ≤ (k1 : ℝ) / F + (sp : ℝ) / F ∧
        (apN : ℝ) / F + 1 / 1000 ≤ ((k1 : ℝ) / F + (sp : ℝ) / F - 1) * ((L0 : ℝ) / F) := by
      constructor
      · rw [← add_div, one_le_div hF]; exact_mod_cast hS1
      · have key : (1000 * apN * F + F * F : ℝ) ≤ 1000 * ((k1 + sp - F) * L0) := by
          have := (Nat.cast_le (α := ℝ)).mpr hS2
          push_cast [Nat.cast_sub hS1] at this; linarith
        have e1 : (apN : ℝ) / F + 1 / 1000 = (1000 * apN * F + F * F) / (1000 * F * F) := by
          field_simp
        have e2 : ((k1 : ℝ) / F + (sp : ℝ) / F - 1) * ((L0 : ℝ) / F) =
            (1000 * ((k1 + sp - F) * L0)) / (1000 * F * F) := by field_simp
        rw [e1, e2]; exact div_le_div_of_nonneg_right key (by positivity)
    unfold gEnv; rw [ifT hskip]; simp
  · have hap : (bpN : ℝ) / F ≤ (apN : ℝ) / F :=
      div_le_div_of_nonneg_right (by exact_mod_cast bpN_le_apN) hF.le
    have hL01R : (L0 : ℝ) / F ≤ (L1 : ℝ) / F := div_le_div_of_nonneg_right (by exact_mod_cast hL01) hF.le
    have hspR : (0 : ℝ) ≤ (sp : ℝ) / F := by positivity
    have h60b : 60 ≤ ((sp : ℝ) / F) * ((L1 : ℝ) / F) - (bpN : ℝ) / F := by
      have := mul_le_mul_of_nonneg_left hL01R hspR; linarith
    set xs := gXs ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sh : ℝ) / F) ((bhN : ℝ) / F) ((k2 : ℝ) / F)
      ((e2N : ℝ) / F)
    set LT := gLT ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((sh : ℝ) / F) ((apN : ℝ) / F)
      ((ahN : ℝ) / F) ((k2 : ℝ) / F) ((e2N : ℝ) / F)
    set Tm := gTmin ((L0 : ℝ) / F) ((sp : ℝ) / F) ((sh : ℝ) / F) ((apN : ℝ) / F) ((ahN : ℝ) / F)
      ((k2 : ℝ) / F) ((e2N : ℝ) / F)
    set zi := gZinf ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((apN : ℝ) / F) ((k1 : ℝ) / F)
    set G := mulU (gEG L0 L1 sh k2) (mulU (gLTN L0 L1 sp sh k2) (gBrN (gTN L0 sp sh k2)) +
      2 * mulU L1 tauN)
    set S := gSN L0 L1 sp k1
    -- `G` part
    have hT := gTN_sound (k2 := k2) h60 hsp
    have hT60 : 60 * F ≤ gTN L0 sp sh k2 := le_max_left _ _
    have hTm60 : (60 : ℝ) ≤ Tm := by
      have : (60 : ℝ) ≤ (gTN L0 sp sh k2 : ℝ) / F := by
        rw [le_div_iff₀ hF]; exact_mod_cast hT60
      linarith
    have hbr := gBrN_sound hT60 hT
    have hbr0 : 0 ≤ brU Tm := by unfold brU; have : 0 < Tm := by linarith
                                 positivity
    have hLT := gLTN_sound (L1 := L1) (sh := sh) (k2 := k2) h60
    have hLT0 : 0 ≤ LT := by
      refine le_trans ?_ (le_max_left _ _)
      apply div_nonneg (by positivity)
      have : (0 : ℝ) ≤ (ahN : ℝ) / F := by positivity
      have : (0 : ℝ) ≤ (sh : ℝ) / F * ((L1 : ℝ) / F) := by positivity
      linarith
    have hprod := mul_le_mulU hLT0 hbr0 hLT hbr
    have htau : 2 * ((L1 : ℝ) / F) * tau0 ≤ ((2 * mulU L1 tauN : ℕ) : ℝ) / F := by
      have := mul_le_mulU (x := (L1 : ℝ) / F) (y := tau0) (by positivity)
        (by unfold tau0; norm_num) le_rfl tau_le
      push_cast; rw [mul_div_assoc]; linarith
    have hsum0 : 0 ≤ LT * brU Tm + 2 * ((L1 : ℝ) / F) * tau0 := by
      have : 0 ≤ tau0 := by unfold tau0; norm_num
      positivity
    have hG : Real.exp (2 * min (1 / 1000) xs) * (LT * brU Tm + 2 * ((L1 : ℝ) / F) * tau0) ≤
        (G : ℝ) / F := by
      refine mul_le_mulU (Real.exp_pos _).le hsum0 (gEG_sound L0 L1 sh k2) ?_
      have e : ((mulU (gLTN L0 L1 sp sh k2) (gBrN (gTN L0 sp sh k2)) + 2 * mulU L1 tauN : ℕ) : ℝ) / F
          = (mulU (gLTN L0 L1 sp sh k2) (gBrN (gTN L0 sp sh k2)) : ℝ) / F +
            ((2 * mulU L1 tauN : ℕ) : ℝ) / F := by push_cast; ring
      rw [e]; linarith
    -- `S` part
    have hS' : (S : ℝ) / F ≤ 2 * ((L0 : ℝ) / F) * Real.exp (2 * min 0 zi) *
        gPL (((sp : ℝ) / F) * ((L1 : ℝ) / F) - (bpN : ℝ) / F) := by
      refine mulD_le_mul ?_ (gPLN_sound h60b)
      refine mulD_le_mul ?_ (gESN_sound L0 L1 sp k1)
      push_cast; rw [mul_div_assoc]
    -- combine
    have hreal : gEnv ((L0 : ℝ) / F) ((L1 : ℝ) / F) ((sp : ℝ) / F) ((sh : ℝ) / F) ((apN : ℝ) / F)
        ((bpN : ℝ) / F) ((ahN : ℝ) / F) ((bhN : ℝ) / F) ((k1 : ℝ) / F) ((k2 : ℝ) / F)
        ((e2N : ℝ) / F) ≤ max 0 ((G : ℝ) / F - (S : ℝ) / F) := by
      unfold gEnv
      split_ifs
      · exact le_max_left _ _
      · refine max_le_max le_rfl ?_
        linarith
    refine hreal.trans ?_
    by_cases hGS : S ≤ G
    · rw [Nat.cast_sub hGS, sub_div]
      exact max_le (sub_nonneg.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hGS) hF.le)) le_rfl
    · rw [Nat.sub_eq_zero_of_le (by omega)]
      have : (G : ℝ) / F - (S : ℝ) / F ≤ 0 := by
        rw [← sub_div]; apply div_nonpos_of_nonpos_of_nonneg _ hF.le
        have : (G : ℝ) ≤ S := by exact_mod_cast (le_of_lt (not_le.mp hGS))
        linarith
      simp [this]

/-! ### The harmonic table -/

/-- `F · winH(i·hg·L, (i+1)·hg·L + 2·10⁻⁵)` for `L ∈ [L₀, L₁]` is at most `hN i L0 L1 hg`. -/
def hN (i L0 L1 hg : ℕ) : ℕ :=
  let u0N := i * hg * L0 / F
  let E := expNegUp (u0N / 2)
  let wN := (hg * L1 + F - 1) / F + epsN
  (F + i) / (i + 1) + (F + 2 * (i + 1) ^ 2 - 1) / (2 * (i + 1) ^ 2) +
    (F + i * (i + 1) ^ 2 - 1) / (i * (i + 1) ^ 2) + divU epsN ((i + 1) * hg * L0 / F) +
    divU (mulU E (2 * u0N + mulU wN (u0N + F))) (25 * F)

lemma log_succ_div_le (i : ℕ) (hi : 1 ≤ i) :
    Real.log (((i : ℝ) + 1) / i) ≤ 1 / ((i : ℝ) + 1) + 1 / (2 * ((i : ℝ) + 1) ^ 2) +
      1 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) := by
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  set y : ℝ := 1 / ((i : ℝ) + 1)
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [div_lt_one (by positivity)]; linarith
  have habs : |y| < 1 := by rw [abs_of_pos hy0]; exact hy1
  have hi0 : (i : ℝ) ≠ 0 := by linarith
  have h2 : |y + y ^ 2 / 2 + Real.log (1 - y)| ≤ y ^ 3 / (1 - y) := by
    have := Real.abs_log_sub_add_sum_range_le habs 2
    rw [abs_of_pos hy0] at this
    convert this using 3
    simp [Finset.sum_range_succ]; ring
  have hle := (abs_le.mp h2).1
  have hi1 : (i : ℝ) + 1 ≠ 0 := by linarith
  have hy' : 1 - y = (i : ℝ) / ((i : ℝ) + 1) := by
    simp only [y]; field_simp; ring
  have e1 : ((i : ℝ) + 1) / i = 1 / (1 - y) := by
    rw [hy', one_div_div]
  have e2 : Real.log (1 / (1 - y)) = -Real.log (1 - y) := by
    rw [one_div, Real.log_inv]
  have eR : 1 / ((i : ℝ) + 1) + 1 / (2 * ((i : ℝ) + 1) ^ 2) + 1 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) =
      y + y ^ 2 / 2 + y ^ 3 / (1 - y) := by
    rw [hy']; simp only [y]; field_simp
  rw [e1, e2, eR]
  linarith

lemma ceil_ge_div (x d : ℕ) (hd : 0 < d) : (x : ℝ) / d / F ≤ (((x + d - 1) / d : ℕ) : ℝ) / F :=
  div_le_div_of_nonneg_right (cast_div_ceil x d hd) F_pos.le

theorem hN_sound {i L0 L1 hg : ℕ} (hi : 1 ≤ i) (hu0 : 2 * F ≤ i * hg * L0 / F) {L : ℝ}
    (h0 : (L0 : ℝ) / F ≤ L) (h1 : L ≤ (L1 : ℝ) / F) :
    winH (i * ((hg : ℝ) / F) * L) ((i + 1) * ((hg : ℝ) / F) * L + 2 / 100000) ≤
      (hN i L0 L1 hg : ℝ) / F := by
  have hF := F_pos
  have hFp : 0 < F := by unfold F; positivity
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  set h := (hg : ℝ) / F
  -- positivity facts
  have hpos : 0 < i * hg * L0 / F := lt_of_lt_of_le (by omega) hu0
  have hhg : 0 < hg := by
    rcases Nat.eq_zero_or_pos hg with h' | h'
    · rw [h'] at hpos; simp at hpos
    · exact h'
  have hL0pos : 0 < L0 := by
    rcases Nat.eq_zero_or_pos L0 with h' | h'
    · rw [h'] at hpos; simp at hpos
    · exact h'
  have hh : 0 < h := by positivity
  have hL0R : (0 : ℝ) < (L0 : ℝ) / F := by positivity
  have hL : 0 < L := lt_of_lt_of_le hL0R h0
  set u0N := i * hg * L0 / F
  set u0 : ℝ := (u0N : ℝ) / F
  have hu0R : 2 ≤ u0 := by
    simp only [u0]; rw [le_div_iff₀ hF]; exact_mod_cast hu0
  set u := i * h * L
  set v := (i + 1) * h * L + 2 / 100000
  have hu0u : u0 ≤ u := by
    calc u0 ≤ ((i * hg * L0 : ℕ) : ℝ) / F / F := div_le_div_of_nonneg_right (floorF_le _) hF.le
      _ = i * h * ((L0 : ℝ) / F) := by simp only [h]; push_cast; ring
      _ ≤ u := by
        simp only [u]
        exact mul_le_mul_of_nonneg_left h0 (by positivity)
  have hupos : 0 < u := by linarith
  have huv : u ≤ v := by simp only [u, v]; nlinarith
  unfold winH
  rw [ifT huv]
  -- the logarithm
  have hlog : Real.log (v / u) ≤ Real.log (((i : ℝ) + 1) / i) +
      (2 / 100000) / ((i + 1) * h * ((L0 : ℝ) / F)) := by
    have hw : 0 < (i + 1) * h * L := by positivity
    have e : v / u = (((i : ℝ) + 1) / i) * (1 + (2 / 100000) / ((i + 1) * h * L)) := by
      simp only [u, v]; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + (2 / 100000) / ((i + 1) * h * L) by
      positivity)
    have : (2 / 100000) / ((i + 1) * h * L) ≤ (2 / 100000) / ((i + 1) * h * ((L0 : ℝ) / F)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_left h0 (by positivity))
    linarith
  have hc4 : (2 / 100000) / ((i + 1) * h * ((L0 : ℝ) / F)) ≤
      (divU epsN ((i + 1) * hg * L0 / F) : ℝ) / F := by
    have hd : 0 < (i + 1) * hg * L0 / F := by
      have : i * hg * L0 ≤ (i + 1) * hg * L0 := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
      exact lt_of_lt_of_le hpos (Nat.div_le_div_right this)
    refine div_le_divU (by norm_num) epsN_ge hd ?_
    calc (((i + 1) * hg * L0 / F : ℕ) : ℝ) / F ≤ (((i + 1) * hg * L0 : ℕ) : ℝ) / F / F :=
          div_le_div_of_nonneg_right (floorF_le _) hF.le
      _ = _ := by simp only [h]; push_cast; ring
  have hls := log_succ_div_le i hi
  have hc1 : 1 / ((i : ℝ) + 1) ≤ (((F + i) / (i + 1) : ℕ) : ℝ) / F := by
    have := ceil_ge_div F (i + 1) (by omega)
    rw [show F + (i + 1) - 1 = F + i by omega] at this
    calc 1 / ((i : ℝ) + 1) = (F : ℝ) / ((i + 1 : ℕ) : ℝ) / F := by push_cast; field_simp
      _ ≤ _ := this
  have hc2 : 1 / (2 * ((i : ℝ) + 1) ^ 2) ≤
      (((F + 2 * (i + 1) ^ 2 - 1) / (2 * (i + 1) ^ 2) : ℕ) : ℝ) / F := by
    have := ceil_ge_div F (2 * (i + 1) ^ 2) (by positivity)
    calc 1 / (2 * ((i : ℝ) + 1) ^ 2) = (F : ℝ) / ((2 * (i + 1) ^ 2 : ℕ) : ℝ) / F := by
          push_cast; field_simp
      _ ≤ _ := this
  have hc3 : 1 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) ≤
      (((F + i * (i + 1) ^ 2 - 1) / (i * (i + 1) ^ 2) : ℕ) : ℝ) / F := by
    have := ceil_ge_div F (i * (i + 1) ^ 2) (by positivity)
    calc 1 / ((i : ℝ) * ((i : ℝ) + 1) ^ 2) = (F : ℝ) / ((i * (i + 1) ^ 2 : ℕ) : ℝ) / F := by
          push_cast; field_simp
      _ ≤ _ := this
  -- the error term
  have herr : winHErr u v ≤ (1 / 25) * Real.exp (-(u0 / 2)) *
      (2 * u0 + ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) * (u0 + 1)) := by
    unfold winHErr
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    have a1 : u * Real.exp (-u / 2) ≤ u0 * Real.exp (-u0 / 2) := xexp_anti' hu0R hu0u
    have a2 : v * Real.exp (-v / 2) ≤ u0 * Real.exp (-u0 / 2) := xexp_anti' hu0R (hu0u.trans huv)
    have a3 : Real.exp (-u / 2) ≤ Real.exp (-u0 / 2) := Real.exp_le_exp.mpr (by linarith)
    have hvu : v - u ≤ (hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000 := by
      have : v - u = h * L + 2 / 100000 := by simp only [u, v]; ring
      rw [this]; have := mul_le_mul_of_nonneg_left h1 hh.le; simp only [h] at this ⊢; linarith
    have hvu0 : 0 ≤ v - u := by linarith
    have a4 : (v - u) * (u + 1) * Real.exp (-u / 2) ≤
        ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) * (u0 + 1) * Real.exp (-u0 / 2) := by
      have e : (v - u) * (u + 1) * Real.exp (-u / 2) =
          (v - u) * (u * Real.exp (-u / 2) + Real.exp (-u / 2)) := by ring
      have e' : ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) * (u0 + 1) * Real.exp (-u0 / 2) =
          ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) *
            (u0 * Real.exp (-u0 / 2) + Real.exp (-u0 / 2)) := by ring
      rw [e, e']
      exact mul_le_mul hvu (by linarith) (by positivity) (by positivity)
    have e6 : Real.exp (-(u0 / 2)) = Real.exp (-u0 / 2) := by ring_nf
    rw [e6]
    nlinarith [Real.exp_pos (-u0 / 2)]
  have hE : Real.exp (-(u0 / 2)) ≤ (expNegUp (u0N / 2) : ℝ) / F := by
    refine expNegUp_ge ?_
    calc (((u0N / 2 : ℕ)) : ℝ) / F ≤ ((u0N : ℝ) / 2) / F := by
          apply div_le_div_of_nonneg_right _ hF.le
          have := Nat.cast_div_le (α := ℝ) (m := u0N) (n := 2); simpa using this
      _ = u0 / 2 := by simp only [u0]; ring
  set wN := (hg * L1 + F - 1) / F + epsN
  have hw : (hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000 ≤ (wN : ℝ) / F := by
    simp only [wN]; push_cast; rw [add_div]
    have := ceil_ge_div (hg * L1) F hFp
    have e : (hg : ℝ) / F * ((L1 : ℝ) / F) = ((hg * L1 : ℕ) : ℝ) / F / F := by push_cast; ring
    rw [e]; push_cast at this ⊢; linarith [epsN_ge]
  set X := 2 * u0N + mulU wN (u0N + F)
  have hX : 2 * u0 + ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) * (u0 + 1) ≤ (X : ℝ) / F := by
    have hm := mul_le_mulU (x := (hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) (y := u0 + 1)
      (by positivity) (by linarith) hw (b := u0N + F) (by
        simp only [u0]; push_cast; rw [add_div, div_self hF.ne'])
    simp only [X]; push_cast; rw [add_div]
    have : 2 * u0 = ((2 * u0N : ℕ) : ℝ) / F := by simp only [u0]; push_cast; ring
    push_cast at this; linarith
  have hErrN : (1 / 25) * Real.exp (-(u0 / 2)) *
      (2 * u0 + ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) * (u0 + 1)) ≤
      (divU (mulU (expNegUp (u0N / 2)) X) (25 * F) : ℝ) / F := by
    have hm := mul_le_mulU (Real.exp_pos _).le (by positivity) hE hX
    have hd := divU_ge (mulU (expNegUp (u0N / 2)) X) (25 * F) (by positivity)
    have e : ((25 * F : ℕ) : ℝ) / F = 25 := by push_cast; field_simp
    rw [e] at hd
    calc (1 / 25) * Real.exp (-(u0 / 2)) *
          (2 * u0 + ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) * (u0 + 1))
        = (Real.exp (-(u0 / 2)) *
          (2 * u0 + ((hg : ℝ) / F * ((L1 : ℝ) / F) + 2 / 100000) * (u0 + 1))) / 25 := by ring
      _ ≤ ((mulU (expNegUp (u0N / 2)) X : ℕ) : ℝ) / F / 25 := div_le_div_of_nonneg_right hm (by norm_num)
      _ ≤ _ := hd
  unfold hN
  simp only
  push_cast
  simp only [add_div] at *
  linarith

end ChenRay.Switched.Fx
