import ChenRay.Support.ExpChk
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Kernel-evaluable rational bounds for `exp`, `log` and `√`

* `expLoQ t k N p ≤ e^t` (`t ≥ 0`): Taylor sum at `t/2^k`, then `k` squarings, rounded down to `2^-p`;
* `e^t ≤ expUpQ t k N p` (`0 ≤ t ≤ 2^k`, `N ≥ 1`): Taylor sum plus `exp_bound'`'s remainder, then `k`
  squarings, rounded up;
* `log x ≤ λ` from `x ≤ expLoQ λ ..` (`log_le_of_expLoQ`), `e^{-t} ≤ 1/expLoQ t ..`;
* `√x ≤ s` from `x ≤ s²`.
-/

namespace ChenRay.Switched

open ChenRay.Support Real Finset

/-- Round down to a multiple of `2^-p`. -/
def rdn (p : ℕ) (x : ℚ) : ℚ := ((⌊x * 2 ^ p⌋ : ℤ) : ℚ) / 2 ^ p

/-- Round up to a multiple of `2^-p`. -/
def rup (p : ℕ) (x : ℚ) : ℚ := ((⌈x * 2 ^ p⌉ : ℤ) : ℚ) / 2 ^ p

lemma rdn_le (p : ℕ) (x : ℚ) : rdn p x ≤ x := by
  unfold rdn
  rw [div_le_iff₀ (by positivity)]
  exact Int.floor_le _

lemma le_rup (p : ℕ) (x : ℚ) : x ≤ rup p x := by
  unfold rup
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

lemma rdn_nonneg (p : ℕ) {x : ℚ} (hx : 0 ≤ x) : 0 ≤ rdn p x := by
  unfold rdn
  apply div_nonneg _ (by positivity)
  exact_mod_cast Int.floor_nonneg.2 (by positivity : (0 : ℚ) ≤ x * 2 ^ p)

/-- `k` squarings, each followed by `f`. -/
def sqIter (f : ℚ → ℚ) : ℕ → ℚ → ℚ
  | 0, z => z
  | k + 1, z => sqIter f k (f (z * z))

/-- Lower bound for `e^t`, `t ≥ 0`. -/
def expLoQ (t : ℚ) (k N p : ℕ) : ℚ := sqIter (rdn p) k (rdn p (taySum (t / 2 ^ k) N))

/-- Upper bound for `e^t`, `0 ≤ t ≤ 2^k`, `N ≥ 1`. -/
def expUpQ (t : ℚ) (k N p : ℕ) : ℚ :=
  sqIter (rup p) k (rup p (taySum (t / 2 ^ k) N + (t / 2 ^ k) ^ N * (N + 1) / (N.factorial * N)))

lemma sqIter_lo (p : ℕ) : ∀ (k : ℕ) (z : ℚ) (s : ℝ), 0 ≤ z → (z : ℝ) ≤ exp s →
    (sqIter (rdn p) k z : ℝ) ≤ exp (s * 2 ^ k)
  | 0, z, s, _, h => by simpa [sqIter] using h
  | k + 1, z, s, hz, h => by
    simp only [sqIter]
    have hz' : 0 ≤ rdn p (z * z) := rdn_nonneg p (mul_nonneg hz hz)
    have h2 : (rdn p (z * z) : ℝ) ≤ exp (2 * s) := by
      have := rdn_le p (z * z)
      have hz0 : (0 : ℝ) ≤ z := by exact_mod_cast hz
      calc (rdn p (z * z) : ℝ) ≤ (z : ℝ) * z := by exact_mod_cast this
        _ ≤ exp s * exp s := mul_le_mul h h hz0 (exp_pos _).le
        _ = exp (2 * s) := by rw [← exp_add]; ring_nf
    have := sqIter_lo p k _ (2 * s) hz' h2
    rw [pow_succ]
    calc (sqIter (rdn p) k (rdn p (z * z)) : ℝ) ≤ exp (2 * s * 2 ^ k) := this
      _ = exp (s * (2 ^ k * 2)) := by ring_nf

lemma sqIter_up (p : ℕ) : ∀ (k : ℕ) (z : ℚ) (s : ℝ), exp s ≤ (z : ℝ) →
    exp (s * 2 ^ k) ≤ (sqIter (rup p) k z : ℝ)
  | 0, z, s, h => by simpa [sqIter] using h
  | k + 1, z, s, h => by
    simp only [sqIter]
    have h2 : exp (2 * s) ≤ (rup p (z * z) : ℝ) := by
      have := le_rup p (z * z)
      calc exp (2 * s) = exp s * exp s := by rw [← exp_add]; ring_nf
        _ ≤ (z : ℝ) * z := mul_le_mul h h (exp_pos _).le ((exp_pos _).le.trans h)
        _ ≤ (rup p (z * z) : ℝ) := by exact_mod_cast this
    have := sqIter_up p k _ (2 * s) h2
    rw [pow_succ]
    calc exp (s * (2 ^ k * 2)) = exp (2 * s * 2 ^ k) := by ring_nf
      _ ≤ _ := this

lemma taySum_cast (y : ℚ) (N : ℕ) :
    ((taySum y N : ℚ) : ℝ) = ∑ i ∈ range N, (y : ℝ) ^ i / (i.factorial : ℝ) := by
  unfold taySum; push_cast [Rat.cast_sum]; rfl

theorem expLoQ_le {t : ℚ} (ht : 0 ≤ t) (k N p : ℕ) : (expLoQ t k N p : ℝ) ≤ exp (t : ℝ) := by
  unfold expLoQ
  set y : ℚ := t / 2 ^ k
  have hy : (0 : ℝ) ≤ y := by exact_mod_cast div_nonneg ht (by positivity)
  have h0 : 0 ≤ taySum y N := by
    unfold taySum
    exact sum_nonneg fun i _ => div_nonneg (pow_nonneg (by positivity) _) (by positivity)
  have h1 : (rdn p (taySum y N) : ℝ) ≤ exp (y : ℝ) := by
    have := rdn_le p (taySum y N)
    calc (rdn p (taySum y N) : ℝ) ≤ (taySum y N : ℝ) := by exact_mod_cast this
      _ = _ := taySum_cast y N
      _ ≤ _ := sum_le_exp_of_nonneg hy N
  have := sqIter_lo p k _ _ (rdn_nonneg p h0) h1
  have e : (y : ℝ) * 2 ^ k = t := by simp [y]
  rwa [e] at this

theorem le_expUpQ {t : ℚ} (ht : 0 ≤ t) {k : ℕ} (htk : t ≤ 2 ^ k) {N : ℕ} (hN : 0 < N) (p : ℕ) :
    exp (t : ℝ) ≤ (expUpQ t k N p : ℝ) := by
  unfold expUpQ
  set y : ℚ := t / 2 ^ k
  have hy : (0 : ℝ) ≤ y := by exact_mod_cast div_nonneg ht (by positivity)
  have hy1 : (y : ℝ) ≤ 1 := by
    have : y ≤ 1 := (div_le_one (by positivity)).2 htk
    exact_mod_cast this
  have h1 : exp (y : ℝ) ≤ (rup p (taySum y N + y ^ N * (N + 1) / (N.factorial * N)) : ℝ) := by
    have hb := Real.exp_bound' hy hy1 hN
    have := le_rup p (taySum y N + y ^ N * (N + 1) / (N.factorial * N))
    calc exp (y : ℝ) ≤ _ := hb
      _ = ((taySum y N + y ^ N * (N + 1) / (N.factorial * N) : ℚ) : ℝ) := by
          rw [Rat.cast_add, taySum_cast]; push_cast; ring
      _ ≤ _ := by exact_mod_cast this
  have := sqIter_up p k _ _ h1
  have e : (y : ℝ) * 2 ^ k = t := by simp [y]
  rwa [e] at this

/-- `e^{-t} ≤ 1/expLoQ t ..`. -/
theorem exp_neg_le {t : ℚ} (ht : 0 ≤ t) {k N p : ℕ} (hpos : 0 < expLoQ t k N p) :
    exp (-(t : ℝ)) ≤ ((1 / expLoQ t k N p : ℚ) : ℝ) := by
  have h := expLoQ_le ht k N p
  have hp : (0 : ℝ) < expLoQ t k N p := by exact_mod_cast hpos
  rw [Real.exp_neg, Rat.cast_div, Rat.cast_one]
  exact one_div_le_one_div_of_le hp h |>.trans_eq' (by rw [one_div])

/-- `log x ≤ λ` from `x ≤ expLoQ λ`. -/
theorem log_le_of_expLoQ {x : ℝ} (hx : 0 < x) {l : ℚ} (hl : 0 ≤ l) {k N p : ℕ}
    (h : x ≤ (expLoQ l k N p : ℝ)) : Real.log x ≤ l := by
  rw [Real.log_le_iff_le_exp hx]
  exact h.trans (expLoQ_le hl k N p)

/-- `√x ≤ s` from `x ≤ s²`, `s ≥ 0`. -/
lemma sqrt_le_of {x s : ℝ} (hs : 0 ≤ s) (h : x ≤ s * s) : Real.sqrt x ≤ s :=
  Real.sqrt_le_iff.2 ⟨hs, by nlinarith⟩

end ChenRay.Switched
