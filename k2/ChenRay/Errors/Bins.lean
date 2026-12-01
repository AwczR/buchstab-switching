import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundHarmonics

/-!
# Prime sums over the q-bins of a ray segment, uniformly in `L`

Bin `j` of a segment holds the primes `q` with `j L/1512 ≤ log q < (j+1) L/1512`. Under GRH
(`sumInvPrimesIcc_le_th_real`, k2) `Σ_{bin} 1/q ≤ S(j, L)` with

  `S(j, L) = log((j+1)/j) + (1/25)(a e^{-a/2} + b e^{-b/2} + (b-a)(a+1) e^{-a/2})`,
  `a = j L/1512`, `b = (j+1) L/1512`,

and `S(j, ·)` is nonincreasing once `a ≥ 4` (`Sbin_anti`). Hence for every `L ≥ L1`:

* `bin_recip_le`: `Σ_{bin} 1/(q-1) ≤ e^{a1}/(e^{a1}-1) · S(j, L1)` (`a1 = j L1/1512`),
* `bin_card_le`: `#bin ≤ e^{(j+1) L/1512} · S(j, L1)`.

`exp_lin_anti`: `e^{-rL}(c + sL) ≤ e^{-rL1}(c + sL1)` for `L ≥ L1` when `s ≤ r (c + s L1)`; every
error term of the ordinary side has this form.
-/

namespace ChenRay.Errors

open Real BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks

/-! ## Monotonicity -/

theorem exp_lin_anti {r s c L1 L : ℝ} (hc : 0 ≤ c + s * L1)
    (hs : s ≤ r * (c + s * L1)) (hL : L1 ≤ L) :
    exp (-r * L) * (c + s * L) ≤ exp (-r * L1) * (c + s * L1) := by
  set t := L - L1 with ht
  have ht0 : 0 ≤ t := by linarith
  have h1 : c + s * L ≤ (c + s * L1) * exp (r * t) := by
    have := add_one_le_exp (r * t)
    have h2 : c + s * L ≤ (c + s * L1) * (r * t + 1) := by
      have : s * t ≤ r * (c + s * L1) * t := mul_le_mul_of_nonneg_right hs ht0
      have e : c + s * L = c + s * L1 + s * t := by rw [ht]; ring
      rw [e]; nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left this hc)
  have e2 : exp (-r * L) = exp (-r * L1) * exp (-(r * t)) := by
    rw [← exp_add]; congr 1; rw [ht]; ring
  rw [e2]
  calc exp (-r * L1) * exp (-(r * t)) * (c + s * L)
      ≤ exp (-r * L1) * exp (-(r * t)) * ((c + s * L1) * exp (r * t)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = exp (-r * L1) * (c + s * L1) := by
        rw [show exp (-r * L1) * exp (-(r * t)) * ((c + s * L1) * exp (r * t)) =
          exp (-r * L1) * (c + s * L1) * (exp (-(r * t)) * exp (r * t)) by ring, ← exp_add]
        simp

lemma xexp_anti {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) : y * exp (-y / 2) ≤ x * exp (-x / 2) := by
  have h1 : y ≤ x * exp ((y - x) / 2) := by
    have := add_one_le_exp ((y - x) / 2)
    have h2 : y ≤ x * ((y - x) / 2 + 1) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_left this (by linarith))
  have e : exp (-x / 2) = exp ((y - x) / 2) * exp (-y / 2) := by rw [← exp_add]; congr 1; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right h1 (exp_pos (-y / 2)).le
  linarith

lemma xxexp_anti {x y : ℝ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    y * (y + 1) * exp (-y / 2) ≤ x * (x + 1) * exp (-x / 2) := by
  set t := y - x
  have ht : 0 ≤ t := by simp [t]; linarith
  have hq := add_one_le_exp (t / 4)
  have h1 : y ≤ x * (t / 4 + 1) := by simp only [t]; nlinarith
  have h2 : y + 1 ≤ (x + 1) * (t / 4 + 1) := by simp only [t]; nlinarith
  have h3 : y * (y + 1) ≤ x * (x + 1) * exp (t / 2) := by
    have e : exp (t / 2) = exp (t / 4) * exp (t / 4) := by rw [← exp_add]; congr 1; ring
    rw [e]
    have hy0 : 0 ≤ y := by linarith
    calc y * (y + 1) ≤ (x * (t / 4 + 1)) * ((x + 1) * (t / 4 + 1)) :=
          mul_le_mul h1 h2 (by linarith) (by nlinarith)
      _ ≤ (x * exp (t / 4)) * ((x + 1) * exp (t / 4)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hq (by linarith))
            (mul_le_mul_of_nonneg_left hq (by linarith)) (by nlinarith) (by positivity)
      _ = x * (x + 1) * (exp (t / 4) * exp (t / 4)) := by ring
  have e : exp (-x / 2) = exp (t / 2) * exp (-y / 2) := by
    rw [← exp_add]; congr 1; simp only [t]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right h3 (exp_pos (-y / 2)).le
  linarith

/-! ## The bin sums -/

/-- The GRH bound on `Σ_{e^a ≤ p ≤ e^b} 1/p` for bin `j` at `log N = L`. -/
noncomputable def Sbin (j : ℕ) (L : ℝ) : ℝ :=
  Real.log (((j : ℝ) + 1) / j) + (1 / 25 : ℝ) *
    ((j * L / 1512) * exp (-(j * L / 1512) / 2) + ((j + 1) * L / 1512) * exp (-((j + 1) * L / 1512) / 2)
      + (L / 1512) * ((j * L / 1512) + 1) * exp (-(j * L / 1512) / 2))

theorem Sbin_anti {j : ℕ} (hj : 1 ≤ j) {L1 L : ℝ} (ha : 4 ≤ j * L1 / 1512) (hL : L1 ≤ L) :
    Sbin j L ≤ Sbin j L1 := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hL1 : 0 < L1 := by
    by_contra h; push Not at h
    have : (j : ℝ) * L1 / 1512 ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num); nlinarith
    linarith
  have hax : j * L1 / 1512 ≤ j * L / 1512 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
  have hbx : (j + 1) * L1 / 1512 ≤ (j + 1) * L / 1512 := by
    apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
  have hb4 : 4 ≤ (j + 1) * L1 / 1512 := by
    have : (j : ℝ) * L1 / 1512 ≤ (j + 1) * L1 / 1512 := by
      apply div_le_div_of_nonneg_right _ (by norm_num); nlinarith
    linarith
  have h1 := xexp_anti (by linarith) hax
  have h2 := xexp_anti (by linarith) hbx
  have h3 := xxexp_anti ha hax
  -- `(L/1512) (a+1) e^{-a/2} = (1/j) · a (a+1) e^{-a/2}`
  have e : ∀ M : ℝ, (M / 1512) * ((j * M / 1512) + 1) * exp (-(j * M / 1512) / 2) =
      (1 / j) * ((j * M / 1512) * ((j * M / 1512) + 1) * exp (-(j * M / 1512) / 2)) := by
    intro M; field_simp
  unfold Sbin
  rw [e L, e L1]
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 / j by positivity)
  linarith

/-- The primes of bin `j` at `log N = L`. -/
def InBin (j : ℕ) (L : ℝ) (q : ℕ) : Prop :=
  q.Prime ∧ exp (j * L / 1512) ≤ q ∧ (q : ℝ) < exp ((j + 1) * L / 1512)

lemma sumInv_le_Sbin (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) {j : ℕ}
    (hj : 1 ≤ j) {L : ℝ} (ha : 8 ≤ j * L / 1512) :
    sumInvPrimesIcc (j * L / 1512) ((j + 1) * L / 1512) ≤ Sbin j L := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hL : 0 < L := by
    by_contra h; push Not at h
    have : (j : ℝ) * L / 1512 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by norm_num)
    linarith
  have hab : (j : ℝ) * L / 1512 ≤ (j + 1) * L / 1512 :=
    div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
  have h := sumInvPrimesIcc_le_th_real hGRH ha hab
  have e1 : ((j + 1) * L / 1512) / (j * L / 1512) = ((j : ℝ) + 1) / j := by
    field_simp
  have e2 : (j + 1) * L / 1512 - j * L / 1512 = L / 1512 := by ring
  rw [e1, e2] at h
  unfold Sbin
  linarith

lemma bin_subset {j : ℕ} {L : ℝ} (B : Finset ℕ) (hB : ∀ q ∈ B, InBin j L q) :
    B ⊆ (Finset.Icc 2 (Nat.floor (exp ((j + 1) * L / 1512)))).filter
      (fun p : ℕ => p.Prime ∧ exp (j * L / 1512) ≤ (p : ℝ)) := by
  intro q hq
  obtain ⟨hp, h1, h2⟩ := hB q hq
  simp only [Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨hp.two_le, Nat.le_floor h2.le⟩, hp, h1⟩

theorem bin_recip_le (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) {j : ℕ}
    (hj : 1 ≤ j) {L1 L : ℝ} (ha : 8 ≤ j * L1 / 1512) (hL : L1 ≤ L) (B : Finset ℕ)
    (hB : ∀ q ∈ B, InBin j L q) :
    ∑ q ∈ B, 1 / ((q : ℝ) - 1) ≤
      exp (j * L1 / 1512) / (exp (j * L1 / 1512) - 1) * Sbin j L1 := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hax : j * L1 / 1512 ≤ j * L / 1512 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    have : 0 ≤ L1 := by
      by_contra h; push Not at h
      have : (j : ℝ) * L1 / 1512 < 0 := div_neg_of_neg_of_pos (by nlinarith) (by norm_num)
      linarith
    nlinarith
  set A1 := exp (j * L1 / 1512)
  have hA1 : 1 < A1 := one_lt_exp_iff.2 (by linarith)
  have hA : A1 ≤ exp (j * L / 1512) := exp_le_exp.2 hax
  have hS := sumInv_le_Sbin hGRH hj (le_trans ha hax)
  have hS2 := Sbin_anti hj (by linarith) hL
  have hpt : ∀ q ∈ B, 1 / ((q : ℝ) - 1) ≤ A1 / (A1 - 1) * (1 / (q : ℝ)) := by
    intro q hq
    obtain ⟨_, h1, _⟩ := hB q hq
    have hq1 : A1 ≤ q := hA.trans h1
    have hq0 : (1 : ℝ) < q := lt_of_lt_of_le hA1 hq1
    rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  have hsub := bin_subset B hB
  calc ∑ q ∈ B, 1 / ((q : ℝ) - 1) ≤ ∑ q ∈ B, A1 / (A1 - 1) * (1 / (q : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = A1 / (A1 - 1) * ∑ q ∈ B, 1 / (q : ℝ) := by rw [Finset.mul_sum]
    _ ≤ A1 / (A1 - 1) * sumInvPrimesIcc (j * L / 1512) ((j + 1) * L / 1512) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (by linarith) (by linarith))
        unfold sumInvPrimesIcc
        exact Finset.sum_le_sum_of_subset_of_nonneg (by exact_mod_cast hsub)
          fun q _ _ => by positivity
    _ ≤ A1 / (A1 - 1) * Sbin j L1 :=
        mul_le_mul_of_nonneg_left (hS.trans hS2) (div_nonneg (by linarith) (by linarith))

theorem bin_card_le (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) {j : ℕ}
    (hj : 1 ≤ j) {L1 L : ℝ} (ha : 8 ≤ j * L1 / 1512) (hL : L1 ≤ L) (B : Finset ℕ)
    (hB : ∀ q ∈ B, InBin j L q) :
    (B.card : ℝ) ≤ exp ((j + 1) * L / 1512) * Sbin j L1 := by
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hL10 : 0 ≤ L1 := by
    by_contra h; push Not at h
    have : (j : ℝ) * L1 / 1512 < 0 := div_neg_of_neg_of_pos (by nlinarith) (by norm_num)
    linarith
  have hax : j * L1 / 1512 ≤ j * L / 1512 :=
    div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
  have hS := sumInv_le_Sbin hGRH hj (le_trans ha hax)
  have hS2 := Sbin_anti hj (by linarith) hL
  set E := exp ((j + 1) * L / 1512)
  have hpt : ∀ q ∈ B, (1 : ℝ) ≤ E * (1 / (q : ℝ)) := by
    intro q hq
    obtain ⟨hp, _, h2⟩ := hB q hq
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hp.pos
    rw [mul_one_div, le_div_iff₀ hq0]; linarith
  calc (B.card : ℝ) = ∑ q ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ B, E * (1 / (q : ℝ)) := Finset.sum_le_sum hpt
    _ = E * ∑ q ∈ B, 1 / (q : ℝ) := by rw [Finset.mul_sum]
    _ ≤ E * sumInvPrimesIcc (j * L / 1512) ((j + 1) * L / 1512) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        unfold sumInvPrimesIcc
        exact Finset.sum_le_sum_of_subset_of_nonneg (by exact_mod_cast bin_subset B hB)
          fun q _ _ => by positivity
    _ ≤ E * Sbin j L1 := mul_le_mul_of_nonneg_left (hS.trans hS2) (exp_pos _).le

end ChenRay.Errors
