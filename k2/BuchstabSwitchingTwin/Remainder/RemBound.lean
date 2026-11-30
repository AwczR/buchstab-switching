import BuchstabSwitchingTwin.Remainder.Basic

/-!
# Twin Shifted-Prime Remainder Bounds

Twin analogue of the `ShiftedRemainderBounds` section of
`BuchstabSwitching.Sieve.ShiftedPrimeRemainder.CountingAndRem`.

For `r_x(d) := sieveRem (twinShiftedSet x) 1 (1/φ) d`, with odd `3 ≤ d ≤ √x`:
`r_x(d) = (π(x; d, -2) - Li(x)/φ(d)) + (li(x) - π(x))/φ(d) + (1 - li(2))/φ(d)`.
The first term is bounded by Johnston–Starichkova Lemma 5.1 (`External.JSLemma51Premise`,
applied to the residue class `a = d - 2`, coprime to `d` since `d` is odd), the second by
Schoenfeld (`External.SchoenfeldPrimePremise`), and the third by `(1 + |li2|)/2`.
Robin's bound is *not* needed (the Goldbach `ω(N)` correction is replaced by the single
excluded prime `2`); the drop-in statement `twin_rem_bound` nevertheless keeps the Goldbach
envelope `(c_π + 1/(16π)) √x log x + ω_ub(x)` for interchangeability with `shifted_rem_bound`.
-/

namespace BuchstabSwitchingTwin

open BuchstabSwitching

section TwinRemainderBounds

/-- Remainder at `d = 1` vanishes identically. -/
@[simp]
theorem twin_rem_one (x : ℕ) :
    sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun d => 1 / (Nat.totient d : ℝ)) 1 = 0 := by
  unfold sieveRem sieveDivMass sieveMass
  simp

private lemma log_forty_lt_four' : Real.log 40 < 4 := by
  have hlt : (40 : ℝ) < Real.exp 4 := by
    have h1 : (40 : ℝ) < (27 / 10 : ℝ) ^ 4 := by norm_num
    have h2 : (27 / 10 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) exp_one_ge_27_div_10 4
    have h3 : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    linarith
  calc Real.log 40 < Real.log (Real.exp 4) := Real.log_lt_log (by norm_num) hlt
    _ = 4 := Real.log_exp 4

/-- Elementary: `ω_ub(x) = 1.3841 log x / log log x ≥ 2` for `x ≥ 4 * 10^18`. -/
theorem two_le_omegaUpperFn {x : ℝ} (hx : 4 * (10 : ℝ) ^ 18 ≤ x) :
    (2 : ℝ) ≤ External.omegaUpperFn x := by
  have h40 : (40 : ℝ) ≤ Real.log x := forty_le_log_of_four_mul_pow18 hx
  have hexp_le : Real.exp 1 ≤ 40 := by linarith [External.exp_one_lt_three]
  have hmono := External.div_log_monoOn hexp_le (hexp_le.trans h40) h40
  have h40_div : (10 : ℝ) ≤ 40 / Real.log 40 := by
    have hlog40_pos : 0 < Real.log 40 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog40_pos]
    linarith [log_forty_lt_four']
  have h10 : (10 : ℝ) ≤ Real.log x / Real.log (Real.log x) := h40_div.trans hmono
  unfold External.omegaUpperFn
  rw [mul_div_assoc]
  nlinarith

/-- Sharp twin remainder bound from the two analytic inputs at threshold `X_lo`:
`|r_x(d)| ≤ c_π(X_lo) √x log x + √x log x / (16π) + (1 + |li2|)/2`
for `4 * 10^18 ≤ X_lo ≤ x`, odd `3 ≤ d ≤ √x`. -/
theorem twin_rem_bound_of_bounds {li2 X_lo : ℝ} {x d : ℕ}
    (hAP : External.GrenieMolteniAPBound X_lo (External.c_pi X_lo li2))
    (hS : External.SchoenfeldRHBound li2)
    (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo) (hX_x : X_lo ≤ (x : ℝ))
    (hd : 3 ≤ d) (hd_sqrt : (d : ℝ) ≤ Real.sqrt (x : ℝ)) (hodd : Odd d) :
    |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) d| ≤
      External.c_pi X_lo li2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) + (1 + |li2|) / 2 := by
  have hx_real : 4 * (10 : ℝ) ^ 18 ≤ (x : ℝ) := hX_lo.trans hX_x
  have hx_ge3 : 3 ≤ x := by
    have : (3 : ℝ) ≤ (x : ℝ) := le_trans (by norm_num) hx_real
    exact_mod_cast this
  have hap : |(External.primeCountingAP (x : ℝ) d (d - 2) : ℝ) -
      External.offsetLogIntegral (x : ℝ) / (Nat.totient d : ℝ)| ≤
      External.c_pi X_lo li2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) :=
    hAP (x : ℝ) hX_x d (d - 2) hd hd_sqrt (coprime_sub_two_of_odd (by omega) hodd)
  have hrh : |(External.primeCounting (x : ℝ) : ℝ) -
      (External.offsetLogIntegral (x : ℝ) + li2)| ≤
      Real.sqrt (x : ℝ) * Real.log (x : ℝ) / (8 * Real.pi) := by
    simpa [External.logIntegral] using hS (x : ℝ) (by exact_mod_cast hx_ge3)
  have hphi2 : (2 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast two_le_totient_of_three_le hd
  have hphi_pos : 0 < (Nat.totient d : ℝ) := by linarith
  have hsplit :
      sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) d =
        ((External.primeCountingAP (x : ℝ) d (d - 2) : ℝ) -
          External.offsetLogIntegral (x : ℝ) / (Nat.totient d : ℝ)) +
        (((External.offsetLogIntegral (x : ℝ) + li2) - (External.primeCounting (x : ℝ) : ℝ)) /
          (Nat.totient d : ℝ)) +
        ((1 - li2) / (Nat.totient d : ℝ)) := by
    unfold sieveRem
    rw [sieveDivMass_twinShiftedSet_eq_piAP hd hodd,
      sieveMass_twinShiftedSet_eq_pi_sub_one (by omega)]
    field_simp [hphi_pos.ne']
    ring
  rw [hsplit]
  have hterm2 :
      |((External.offsetLogIntegral (x : ℝ) + li2) - (External.primeCounting (x : ℝ) : ℝ)) /
          (Nat.totient d : ℝ)| ≤
        (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
    rw [abs_div, abs_of_pos hphi_pos, abs_sub_comm]
    calc |(External.primeCounting (x : ℝ) : ℝ) - (External.offsetLogIntegral (x : ℝ) + li2)| /
          (Nat.totient d : ℝ)
        ≤ (Real.sqrt (x : ℝ) * Real.log (x : ℝ) / (8 * Real.pi)) / (Nat.totient d : ℝ) :=
          div_le_div_of_nonneg_right hrh hphi_pos.le
      _ ≤ (Real.sqrt (x : ℝ) * Real.log (x : ℝ) / (8 * Real.pi)) / 2 :=
          div_le_div_of_nonneg_left (by
            have hlogx : 0 ≤ Real.log (x : ℝ) :=
              Real.log_nonneg (by linarith : (1 : ℝ) ≤ (x : ℝ))
            have hpi : 0 < Real.pi := Real.pi_pos
            positivity) (by norm_num) hphi2
      _ = (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by ring
  have hterm3 : |(1 - li2) / (Nat.totient d : ℝ)| ≤ (1 + |li2|) / 2 := by
    rw [abs_div, abs_of_pos hphi_pos]
    have hnum : |1 - li2| ≤ 1 + |li2| :=
      abs_le.mpr ⟨by linarith [le_abs_self li2], by linarith [neg_abs_le li2]⟩
    calc |1 - li2| / (Nat.totient d : ℝ) ≤ (1 + |li2|) / (Nat.totient d : ℝ) :=
          div_le_div_of_nonneg_right hnum hphi_pos.le
      _ ≤ (1 + |li2|) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hphi2
  have htri :
      |((External.primeCountingAP (x : ℝ) d (d - 2) : ℝ) -
          External.offsetLogIntegral (x : ℝ) / (Nat.totient d : ℝ)) +
        (((External.offsetLogIntegral (x : ℝ) + li2) - (External.primeCounting (x : ℝ) : ℝ)) /
          (Nat.totient d : ℝ)) +
        ((1 - li2) / (Nat.totient d : ℝ))| ≤
      |(External.primeCountingAP (x : ℝ) d (d - 2) : ℝ) -
          External.offsetLogIntegral (x : ℝ) / (Nat.totient d : ℝ)| +
        |((External.offsetLogIntegral (x : ℝ) + li2) - (External.primeCounting (x : ℝ) : ℝ)) /
          (Nat.totient d : ℝ)| +
        |(1 - li2) / (Nat.totient d : ℝ)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Twin analogue of `shifted_rem_bound` (same premises, same envelope): under GRH and
`ClassicalPrimePremises li2`, for `4 * 10^18 ≤ X_lo ≤ x`, odd `3 ≤ d ≤ √x`,
`|r_x(d)| ≤ (c_π(X_lo) + 1/(16π)) √x log x + ω_ub(x)`.
(Only the `js_ap` and `schoenfeld` fields are used; `robin` is not needed.) -/
theorem twin_rem_bound {li2 X_lo : ℝ} {x d : ℕ}
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalPrimePremises li2)
    (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo) (hX_x : X_lo ≤ (x : ℝ))
    (hd : 3 ≤ d) (hd_sqrt : (d : ℝ) ≤ Real.sqrt (x : ℝ)) (hodd : Odd d) :
    |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) d| ≤
      (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        External.omegaUpperFn (x : ℝ) := by
  have hS : External.SchoenfeldRHBound li2 := hCls.schoenfeld hGRH
  have hli2_bd := li2_bounds_of_schoenfeld hS
  have hli2_abs : |li2| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hom := two_le_omegaUpperFn (hX_lo.trans hX_x)
  have h := twin_rem_bound_of_bounds (hCls.js_ap hGRH X_lo hX_lo) hS hX_lo hX_x hd hd_sqrt hodd
  have heq : (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) *
      Real.log (x : ℝ) =
      External.c_pi X_lo li2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        (1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by ring
  linarith

/-- `twin_rem_bound` with the coprimality hypothesis in the Goldbach shape `Nat.Coprime d 2`. -/
theorem twin_rem_bound_of_coprime {li2 X_lo : ℝ} {x d : ℕ}
    (hGRH : External.DirichletLNonvanishingRightOfHalf)
    (hCls : ClassicalPrimePremises li2)
    (hX_lo : 4 * (10 : ℝ) ^ 18 ≤ X_lo) (hX_x : X_lo ≤ (x : ℝ))
    (hd : 3 ≤ d) (hd_sqrt : (d : ℝ) ≤ Real.sqrt (x : ℝ)) (hcop : Nat.Coprime d 2) :
    |sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) d| ≤
      (External.c_pi X_lo li2 + 1 / (16 * Real.pi)) * Real.sqrt (x : ℝ) * Real.log (x : ℝ) +
        External.omegaUpperFn (x : ℝ) :=
  twin_rem_bound hGRH hCls hX_lo hX_x hd hd_sqrt (odd_of_coprime_two hcop)

/-- Exact remainder splitting identity for the `q`-divisible sub-sieve:
for `Nat.Coprime q d`, `r_{x,q}(d) = r_x(qd) - r_x(q) / φ(d)`. -/
theorem twin_rem_aq_eq (x q d : ℕ) (hcop : Nat.Coprime q d) :
    sieveRem ((twinShiftedSet x).filter (q ∣ ·)) (fun _ => (1 : ℝ))
        (fun k => 1 / (Nat.totient k : ℝ)) d =
      sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) (q * d) -
        sieveRem (twinShiftedSet x) (fun _ => (1 : ℝ)) (fun k => 1 / (Nat.totient k : ℝ)) q /
          (Nat.totient d : ℝ) := by
  have hfilt_div :
      sieveDivMass ((twinShiftedSet x).filter (q ∣ ·)) (fun _ => (1 : ℝ)) d =
        sieveDivMass (twinShiftedSet x) (fun _ => (1 : ℝ)) (q * d) := by
    unfold sieveDivMass
    congr 1
    ext m
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, hqm⟩, hdm⟩
      exact ⟨hm, hcop.mul_dvd_of_dvd_of_dvd hqm hdm⟩
    · rintro ⟨hm, hqdm⟩
      exact ⟨⟨hm, (dvd_mul_right q d).trans hqdm⟩, (dvd_mul_left d q).trans hqdm⟩
  have hfilt_mass :
      sieveMass ((twinShiftedSet x).filter (q ∣ ·)) (fun _ => (1 : ℝ)) =
        sieveDivMass (twinShiftedSet x) (fun _ => (1 : ℝ)) q := by
    rfl
  have htot : (Nat.totient (q * d) : ℝ) = (Nat.totient q : ℝ) * (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_mul hcop
  unfold sieveRem
  dsimp only
  rw [hfilt_div, hfilt_mass, htot]
  ring

end TwinRemainderBounds

end BuchstabSwitchingTwin
