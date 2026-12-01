import ChenRay.Switched.WinRem
import ChenRay.Switched.WinL2
import ChenRay.Switched.WinMain

/-!
# One window's nonprincipal part for the switched sieve

`win_np_toSieve` instantiates `win_np_bound` for `toSieve h k`:
* the `q`/`r` character `L²` bounds come from `win_char_l2` and harmonic sums `HQ`, `HR` of the windows;
* the kernel moments are k2's `linearKernelMoment_bounds` at `Δ = 1/1000`;
* the sieve moments are `M true k (L.map (scale (uw j)))`, `j = 0, 1, 2` (`toSieve_mom*`), with the
  log-weighted ones bounded by `INFL` times them (support bound D5).
The `s`-envelope `hEnv` stays a hypothesis.

`winE` is the resulting per-window constant: `‖np_w‖ ≤ √N · winE …`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical
open Complex MeasureTheory Set

/-- `∫₀^∞ |M(1/2+it)| ≤ km0 · e^{3Δ/2}` for `Δ = 1/1000`. -/
noncomputable def km0 : ℝ := 5 / 3 + Real.log (2 / (1 / 1000))
/-- `∫₀^∞ log(4+t) |M(1/2+it)| ≤ km1 · e^{3Δ/2}`. -/
noncomputable def km1 : ℝ :=
  (2 / 3) * Real.log 5 + (Real.log (2 / (1 / 1000)) ^ 2 / 2 + 4 * (1 - 1 / (2 / (1 / 1000)))) +
    Real.log (2 / (1 / 1000)) + 1 + 2 / (2 / (1 / 1000))

/-- The per-window remainder constant. -/
noncomputable def winE (HQ qHi HR rHi cE sE fE M0 MH M1 INFL : ℝ) : ℝ :=
  let q0 := Real.sqrt HQ
  let qh := Real.sqrt (HQ * qHi / 2)
  let r0 := Real.sqrt HR
  let rh := Real.sqrt (HR * rHi / 2)
  let mass := (q0 * r0) * M0 + (qh * r0 + q0 * rh) * MH + (qh * rh) * M1
  singleEnvReal km0 km1 (Real.exp (3 * (1 / 1000) / 2)) cE sE fE mass (INFL * mass)

lemma mem_win_prime {N : ℕ} {loU hiU p : ℕ} (hlo : 100000 ≤ loU)
    (hp : p ∈ (Finset.Ioc (Nat.floor (Real.exp ((loU : ℝ) / 100000)))
      (Nat.floor (Real.exp ((hiU : ℝ) / 100000)))).filter (fun p => p.Prime ∧ ¬ p ∣ N)) :
    p.Prime ∧ 2 < p ∧ (p : ℝ) ≤ Real.exp ((hiU : ℝ) / 100000) := by
  have h := Finset.mem_filter.1 hp
  have hI := Finset.mem_Ioc.1 h.1
  refine ⟨h.2.1, ?_, (Nat.cast_le.2 hI.2).trans (Nat.floor_le (Real.exp_pos _).le)⟩
  have h1 : (1 : ℝ) ≤ (loU : ℝ) / 100000 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 1 * 100000 ≤ loU)
  have h2 : (2 : ℝ) < Real.exp ((loU : ℝ) / 100000) :=
    lt_of_lt_of_le (by have := Real.exp_one_gt_d9; linarith) (Real.exp_le_exp.2 h1)
  have h3 : (2 : ℕ) ≤ Nat.floor (Real.exp ((loU : ℝ) / 100000)) := Nat.le_floor (by exact_mod_cast h2.le)
  omega

theorem win_np_toSieve {N : ℕ} (hN_pos : 0 < N) {L : List PItem} (h : PrimeList N L) (hP : PNN L)
    (k : ℤ) {zs : ℝ} (hz : ∀ y ∈ L, (y.p : ℝ) ≤ zs) {w : CoarseWindowU}
    (hsz : zs ≤ Real.exp ((w.sLoU : ℝ) / 100000 - 1 / 100))
    (hqLo : 100000 ≤ w.qLoU) (hrLo : 100000 ≤ w.rLoU)
    {HQ HR : ℝ} (hHQ : ∑ q ∈ coarseWinQ N w, (1 : ℝ) / (q : ℝ) ≤ HQ)
    (hHR : ∑ r ∈ coarseWinR N w, (1 : ℝ) / (r : ℝ) ≤ HR)
    {cE sE fE : ℝ} (hc : 0 ≤ cE) (hs : 0 ≤ sE) (hf : 0 ≤ fE)
    (hEnv : ∀ (f : ℕ) [NeZero f] (ψ : DirichletCharacter ℂ f), ψ.IsPrimitive → ψ ≠ 1 → ∀ t : ℝ,
      ‖trapezoidPrimeSum ((w.sLoU : ℝ) / 100000) ((w.sHiU : ℝ) / 100000) (1 / 100) (1 / 100) N ψ t‖ ≤
        cE + sE * Real.log (f : ℝ) + fE * Real.log (4 + |t|))
    {M0 MH M1 INFL : ℝ} (hM0 : M true k (L.map (scale (uw 0))) ≤ M0)
    (hMH : M true k (L.map (scale (uw 1))) ≤ MH) (hM1 : M true k (L.map (scale (uw 2))) ≤ M1)
    (hINFL : 0 ≤ INFL)
    (hsupp : ∀ d ∈ (toSieve h k).supp, (toSieve h k).wt d ≠ 0 → Real.log (d : ℝ) ≤ INFL) :
    ‖coarseWinNonPrincipalSum N w (toSieve h k)‖ ≤
      Real.sqrt (N : ℝ) * winE HQ (Real.exp ((w.qHiU : ℝ) / 100000)) HR
        (Real.exp ((w.rHiU : ℝ) / 100000)) cE sE fE M0 MH M1 INFL := by
  set S := toSieve h k
  have hpr : S.primesIn (allOddSievePrimes N zs) := toSieve_primesIn h k fun y hy =>
    Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by have := h.three y hy; omega,
      Nat.le_floor (hz y hy)⟩, h.prime y hy, h.ndvd y hy⟩
  have hS_cop : ∀ d ∈ S.supp, ∀ s ∈ coarseWinS N w, Nat.Coprime s d := fun d hd s hs => by
    have hs' := Finset.mem_filter.1 hs
    exact coprime_of_gt hpr hs'.2.1 (lt_of_le_of_lt hsz (mem_win_gt hs)) d hd
  have hQ : ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ t : ℝ, _ := fun d _ hd hd' t =>
    win_char_l2 (P := coarseWinQ N w) hd hd' (fun p hp => mem_win_prime hqLo hp) (Real.exp_pos _) hHQ t
  have hR : ∀ (d : ℕ) [NeZero d], Odd d → Squarefree d → ∀ t : ℝ, _ := fun d _ hd hd' t =>
    win_char_l2 (P := coarseWinR N w) hd hd' (fun p hp => mem_win_prime hrLo hp) (Real.exp_pos _) hHR t
  have hmom := linearKernelMoment_bounds (Δ := 1 / 1000) (by norm_num) (by norm_num)
  set q0 := Real.sqrt HQ
  set qh := Real.sqrt (HQ * Real.exp ((w.qHiU : ℝ) / 100000) / 2)
  set r0 := Real.sqrt HR
  set rh := Real.sqrt (HR * Real.exp ((w.rHiU : ℝ) / 100000) / 2)
  have hq0 : 0 ≤ q0 := Real.sqrt_nonneg _
  have hqh : 0 ≤ qh := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r0 := Real.sqrt_nonneg _
  have hrh : 0 ≤ rh := Real.sqrt_nonneg _
  have hm0 := toSieve_mom0 h hP k
  have hmH := toSieve_momH h hP k
  have hm1 := toSieve_mom1 h hP k
  have hmass : (q0 * r0) * (∑ d ∈ S.supp, |S.wt d|) +
      (qh * r0 + q0 * rh) * (∑ d ∈ S.supp, |S.wt d| / Real.sqrt (d : ℝ)) +
      (qh * rh) * (∑ d ∈ S.supp, |S.wt d| / (d : ℝ)) ≤
      (q0 * r0) * M0 + (qh * r0 + q0 * rh) * MH + (qh * rh) * M1 := by
    gcongr
    · exact hm0.trans hM0
    · exact hmH.trans hMH
    · exact hm1.trans hM1
  have hlog : ∀ f : ℕ → ℝ, (∀ d ∈ S.supp, 0 ≤ f d) →
      ∑ d ∈ S.supp, |S.wt d| * f d * Real.log (d : ℝ) ≤ INFL * ∑ d ∈ S.supp, |S.wt d| * f d :=
    fun f hf => logMom_le hsupp f hf
  have l0 := hlog (fun _ => 1) (fun _ _ => zero_le_one)
  have lH := hlog (fun d => 1 / Real.sqrt (d : ℝ)) (fun _ _ => by positivity)
  have l1 := hlog (fun d => 1 / (d : ℝ)) (fun _ _ => by positivity)
  simp only [mul_one, mul_one_div] at l0 lH l1
  have hlogM : (q0 * r0) * (∑ d ∈ S.supp, |S.wt d| * Real.log (d : ℝ)) +
      (qh * r0 + q0 * rh) * (∑ d ∈ S.supp, |S.wt d| / Real.sqrt (d : ℝ) * Real.log (d : ℝ)) +
      (qh * rh) * (∑ d ∈ S.supp, |S.wt d| / (d : ℝ) * Real.log (d : ℝ)) ≤
      INFL * ((q0 * r0) * M0 + (qh * r0 + q0 * rh) * MH + (qh * rh) * M1) := by
    have e : INFL * ((q0 * r0) * M0 + (qh * r0 + q0 * rh) * MH + (qh * rh) * M1) =
        (q0 * r0) * (INFL * M0) + (qh * r0 + q0 * rh) * (INFL * MH) + (qh * rh) * (INFL * M1) := by ring
    rw [e]
    gcongr
    · exact l0.trans (mul_le_mul_of_nonneg_left (hm0.trans hM0) hINFL)
    · exact lH.trans (mul_le_mul_of_nonneg_left (hmH.trans hMH) hINFL)
    · exact l1.trans (mul_le_mul_of_nonneg_left (hm1.trans hM1) hINFL)
  exact win_np_bound hN_pos (toSieve_sqfree h k) hS_cop hq0 hqh hr0 hrh hQ hR hc hs hf hEnv
    (by unfold km0; rw [mul_comm]; exact hmom.1) (by unfold km1; rw [mul_comm]; exact hmom.2.1) hmass hlogM

end ChenRay.Switched
