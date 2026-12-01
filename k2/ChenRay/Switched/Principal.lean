import ChenRay.Switched.Split

/-!
# The principal part: from `mainNotDvd` to the sieve volume

`toSieve_mainNotDvd` turns the principal part of the switched majorant into masses of the
switched items with the prime `q` deleted. With the deletion-monotone mass bound (`DelMass`,
supplied by the data layer, design note D4) each such mass is at most `(1 + T) V_q`, where
`V_q = Π_{p ∈ L, p ≠ q} (1 - 1/(p-1))` is `V · (q-1)/(q-2)` for `q ∈ L` and `V` otherwise.
With the item primes exactly the odd primes `≤ zs` coprime to `N`, `V = sieveVolume N zs`.

Public:
* `DelMass` (hypothesis shape), `Vall`, `Vdel`, `cq`;
* `Vdel_eq`: `Vdel L q = Vall L * cq L q`;
* `Vall_eq_sieveVolume`;
* `principal_le`: `Σ_t φ_t mainNotDvd q_t ≤ (1+T) Vall L · Σ_t φ_t cq L q_t`;
* `cq_le`: `cq L q ≤ (zq - 1)/(zq - 2)` for `zq ≤ q`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Support BuchstabSwitchingK2.FiniteSlabs Finset

/-- `1 - 1/(p-1)`. -/
noncomputable def surv (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) - 1)

/-- `Π_{y ∈ L} (1 - 1/(p-1))`. -/
noncomputable def Vall (L : List PItem) : ℝ := (L.map fun y => surv y.p).prod

/-- `Π_{y ∈ L, p ≠ q} (1 - 1/(p-1))`. -/
noncomputable def Vdel (L : List PItem) (q : ℕ) : ℝ :=
  ((L.filter fun y => y.p ≠ q).map fun y => surv y.p).prod

/-- The local factor of `q`: `(q-1)/(q-2)` if `q` is a sieving prime, else `1`. -/
noncomputable def cq (L : List PItem) (q : ℕ) : ℝ :=
  if q ∈ L.map PItem.p then ((q : ℝ) - 1) / ((q : ℝ) - 2) else 1

/-- Deletion-monotone mass bound at level `k` with gap `T` (data layer, D4). -/
def DelMass (L : List PItem) (k : ℤ) (T : ℝ) : Prop :=
  ∀ q : ℕ, q.Prime → W true k (L.map (scale (gq q))) ≤ Vdel L q * (1 + T)

lemma surv_mul_ratio {q : ℕ} (hq : 3 ≤ q) : surv q * (((q : ℝ) - 1) / ((q : ℝ) - 2)) = 1 := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold surv
  field_simp [show (q : ℝ) - 1 ≠ 0 by linarith, show (q : ℝ) - 2 ≠ 0 by linarith]
  ring

theorem Vdel_eq {N : ℕ} : ∀ {L : List PItem}, PrimeList N L → ∀ q : ℕ,
    Vdel L q = Vall L * cq L q
  | [], _, q => by simp [Vdel, Vall, cq]
  | y :: L, h, q => by
    have hL : PrimeList N L := ⟨(List.nodup_cons.1 (by simpa using h.nodup)).2,
      fun z hz => h.prime z (by simp [hz]), fun z hz => h.three z (by simp [hz]),
      fun z hz => h.ndvd z (by simp [hz])⟩
    have ih := Vdel_eq hL q
    have hnot : y.p ∉ L.map PItem.p := (List.nodup_cons.1 (by simpa using h.nodup)).1
    by_cases hyq : y.p = q
    · subst hyq
      have hfil : (y :: L).filter (fun z => z.p ≠ y.p) = L.filter (fun z => z.p ≠ y.p) := by
        simp
      have hcqL : cq L y.p = 1 := by simp [cq, hnot]
      unfold Vdel at ih ⊢
      rw [hfil, ih, hcqL]
      simp only [Vall, cq, List.map_cons, List.prod_cons, List.mem_cons, true_or, ite_true, mul_one]
      rw [mul_comm (surv y.p), mul_assoc, surv_mul_ratio (h.three y (by simp)), mul_one]
    · have hfil : (y :: L).filter (fun z => z.p ≠ q) = y :: L.filter (fun z => z.p ≠ q) := by
        simp [hyq]
      have hcq : cq (y :: L) q = cq L q := by
        simp only [cq, List.map_cons, List.mem_cons]
        by_cases hm : q ∈ L.map PItem.p
        · simp [hm]
        · simp [hm, Ne.symm hyq]
      unfold Vdel at ih ⊢
      rw [hfil, hcq]
      simp only [Vall, List.map_cons, List.prod_cons]
      rw [ih, Vall]; ring

lemma surv_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ surv p := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold surv
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

lemma Vall_nonneg {N : ℕ} {L : List PItem} (h : PrimeList N L) : 0 ≤ Vall L :=
  List.prod_nonneg fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact surv_nonneg (h.three y hy)

lemma cq_nonneg (L : List PItem) {q : ℕ} (hq : 3 ≤ q) : 0 ≤ cq L q := by
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  unfold cq; split_ifs
  · exact div_nonneg (by linarith) (by linarith)
  · exact zero_le_one

/-- For `3 ≤ zq ≤ q`, the local factor is at most `(zq - 1)/(zq - 2)`. -/
lemma cq_le (L : List PItem) {q : ℕ} {zq : ℝ} (hz : 3 ≤ zq) (hzq : zq ≤ q) :
    cq L q ≤ (zq - 1) / (zq - 2) := by
  have h1 : 1 ≤ (zq - 1) / (zq - 2) := by rw [le_div_iff₀ (by linarith)]; linarith
  unfold cq; split_ifs
  · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  · exact h1

/-- With the item primes exactly the odd primes `≤ zs` coprime to `N` (`N` even),
`Vall = sieveVolume N zs`. -/
theorem Vall_eq_sieveVolume {N : ℕ} {L : List PItem} (h : PrimeList N L) {zs : ℝ}
    (hset : (L.map PItem.p).toFinset =
      (Finset.range (Nat.floor zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N)) :
    Vall L = sieveVolume N zs := by
  unfold sieveVolume Vall
  rw [← hset, List.prod_toFinset _ h.nodup, List.map_map]
  rfl

/-- The principal part of the switched majorant. -/
theorem principal_le {N : ℕ} {L : List PItem} (h : PrimeList N L) {k : ℤ} {Tg : ℝ}
    (hD : DelMass L k Tg) (T : Finset (ℕ × ℕ × ℕ)) (φ : ℕ × ℕ × ℕ → ℝ)
    (hφ : ∀ t ∈ T, 0 ≤ φ t) (hq : ∀ t ∈ T, t.1.Prime) :
    ∑ t ∈ T, φ t * (toSieve h k).mainNotDvd t.1 ≤
      (1 + Tg) * Vall L * ∑ t ∈ T, φ t * cq L t.1 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [toSieve_mainNotDvd h k (hq t ht)]
  have := hD t.1 (hq t ht)
  rw [Vdel_eq h] at this
  calc φ t * W true k (L.map (scale (gq t.1)))
      ≤ φ t * (Vall L * cq L t.1 * (1 + Tg)) := mul_le_mul_of_nonneg_left this (hφ t ht)
    _ = (1 + Tg) * Vall L * (φ t * cq L t.1) := by ring

end ChenRay.Switched
