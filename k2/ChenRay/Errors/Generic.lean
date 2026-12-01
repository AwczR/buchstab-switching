import ChenRay.Rosser.Expand
import ChenRay.Rosser.RealiseMass
import Mathlib.Data.Nat.Totient

/-!
# Generic facts on the expansions for the ordinary side

* `Ex_congr_sub`: `Ex F` only reads `F` on the reversed sublists of the item primes.
* `Ea_le_const`: if the costs are (almost, `CostAnti`) nonincreasing along the list and at most the capacity, every
  configuration reached has total cost at most the capacity; with a potential `P` (e.g. `log` of
  the modulus) growing by at most `a c + b(y)` per chosen part, `P ≤ R` on every reached
  configuration, so `Ea F ≤ C · Ea 1` when `F ≤ C` wherever `P ≤ R`.
* `Ea_sublist_le`: deleting items lowers `Ea` of a nonnegative `F`.
* `foldr_step_sublist_le`: deleting items lowers the exact DP tables.
* `prodg_ind_eq`, `prodg_totient`: on lists of distinct primes, `Π [p ∣ m] = [Π p ∣ m]` and
  `Π 1/(p-1) = 1/φ(Π p)`.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Support

/-! ## Congruence on reached configurations -/

theorem Ex_congr_sub {F G : List ℕ → ℝ} : ∀ (L : List PItem) (ε : Bool) (k : ℤ) (acc : List ℕ),
    (∀ S : List ℕ, S.Sublist (L.map PItem.p) → F (S.reverse ++ acc) = G (S.reverse ++ acc)) →
    Ex F ε k L acc = Ex G ε k L acc
  | [], ε, k, acc, h => by cases ε <;> simpa [Ex] using h [] List.Sublist.slnil
  | y :: L, ε, k, acc, h => by
    have h1 : ∀ S : List ℕ, S.Sublist (L.map PItem.p) → F (S.reverse ++ acc) = G (S.reverse ++ acc) :=
      fun S hS => h S (by simpa using hS.cons y.p)
    have h2 : ∀ S : List ℕ, S.Sublist (L.map PItem.p) →
        F (S.reverse ++ y.p :: acc) = G (S.reverse ++ y.p :: acc) := fun S hS => by
      have := h (y.p :: S) (by simpa using hS.cons_cons y.p); simpa using this
    cases ε <;> simp only [Ex, Ex_congr_sub L _ _ _ h1, Ex_congr_sub L _ _ _ h2]

/-! ## Reached configurations: total cost and potential -/

/-- Costs along the list: a later cost is at most `2c + 1` for every earlier cost `c` (in particular
when the costs are nonincreasing). This is what the Rosser condition `3c < k` needs. -/
def CostAnti (L : List PItem) : Prop :=
  L.Pairwise fun y y' => ∀ c ∈ y.x.parts, ∀ c' ∈ y'.x.parts, c'.1 ≤ 2 * c.1 + 1

theorem Ea_le_const (F : List ℕ → ℝ) (C R a : ℝ) (ha : 0 ≤ a) (P : List ℕ → ℝ)
    (b : PItem → ℝ) :
    ∀ (L : List PItem), PNN L → (∀ y ∈ L, 0 ≤ b y) → CostAnti L →
    (∀ y ∈ L, ∀ c ∈ y.x.parts, ∀ acc, P (y.p :: acc) ≤ P acc + a * c.1 + b y) →
    ∀ (ε : Bool) (k : ℤ) (acc : List ℕ), 0 ≤ k →
    (ε = false → ∀ y ∈ L, ∀ c ∈ y.x.parts, (c.1 : ℤ) ≤ k) →
    P acc + a * k + (L.map b).sum ≤ R →
    (∀ S : List ℕ, S.Sublist (L.map PItem.p) → P (S.reverse ++ acc) ≤ R →
      F (S.reverse ++ acc) ≤ C) →
    Ea F ε k L acc ≤ C * Ea (fun _ => 1) ε k L acc
  | [], _, _, _, _, ε, k, acc, hk, _, hP, hF => by
    have hk' : 0 ≤ a * (k : ℝ) := mul_nonneg ha (by exact_mod_cast hk)
    have := hF [] List.Sublist.slnil (by simp at hP ⊢; linarith)
    cases ε <;> simpa [Ea] using this
  | y :: L, hN, hb, hA, hS, ε, k, acc, hk, hfc, hP, hF => by
    have hNL := hN.tail
    have hbL : ∀ y' ∈ L, 0 ≤ b y' := fun y' hy => hb y' (by simp [hy])
    have hby : 0 ≤ b y := hb y (by simp)
    have hAL : CostAnti L := (List.pairwise_cons.1 hA).2
    have hAy := (List.pairwise_cons.1 hA).1
    have hSL : ∀ y' ∈ L, ∀ c ∈ y'.x.parts, ∀ acc, P (y'.p :: acc) ≤ P acc + a * c.1 + b y' :=
      fun y' hy => hS y' (by simp [hy])
    have hsum : ((y :: L).map b).sum = b y + (L.map b).sum := by simp
    rw [hsum] at hP
    -- skipping `y`
    have hskip : ∀ ε', (ε' = false → ∀ y' ∈ L, ∀ c ∈ y'.x.parts, (c.1 : ℤ) ≤ k) →
        Ea F ε' k L acc ≤ C * Ea (fun _ => 1) ε' k L acc := fun ε' h' =>
      Ea_le_const F C R a ha P b L hNL hbL hAL hSL ε' k acc hk h' (by linarith)
        (fun S hS' => hF S (by simpa using hS'.cons y.p))
    -- choosing `y` with part `c`
    have hchoose : ∀ c ∈ y.x.parts, ∀ ε', 0 ≤ k - c.1 →
        (ε' = false → ∀ y' ∈ L, ∀ c' ∈ y'.x.parts, (c'.1 : ℤ) ≤ k - c.1) →
        c.2 * Ea F ε' (k - c.1) L (y.p :: acc) ≤
          C * (c.2 * Ea (fun _ => 1) ε' (k - c.1) L (y.p :: acc)) := by
      intro c hc ε' hk' h'
      have := Ea_le_const F C R a ha P b L hNL hbL hAL hSL ε' (k - c.1) (y.p :: acc) hk' h'
        (by have := hS y (by simp) c hc acc; push_cast; nlinarith)
        (fun S hS' hPS => by
          have := hF (y.p :: S) (by simpa using hS'.cons_cons y.p) (by simpa using hPS)
          simpa using this)
      have h0 := hN.head c hc
      nlinarith
    cases ε
    · simp only [Ea]
      rw [mul_add, ← psum_mul_left]
      refine add_le_add (hskip false fun _ y' hy => hfc rfl y' (by simp [hy])) (psum_le fun c hc => ?_)
      have hc1 : (c.1 : ℤ) ≤ k := hfc rfl y (by simp) c hc
      exact hchoose c hc true (by omega) (by simp)
    · simp only [Ea]
      rw [mul_add, ← psum_mul_left]
      refine add_le_add (hskip true (by simp)) (psum_le fun c hc => ?_)
      split_ifs with h3
      · refine hchoose c hc false (by omega) fun _ y' hy c' hc' => ?_
        have := hAy y' hy c hc c' hc'
        have : (c'.1 : ℤ) ≤ 2 * c.1 + 1 := by exact_mod_cast this
        omega
      · simp

/-! ## Deleting items -/

theorem Ea_nonneg {F : List ℕ → ℝ} (hF : ∀ a, 0 ≤ F a) :
    ∀ {L : List PItem}, PNN L → ∀ ε k acc, 0 ≤ Ea F ε k L acc
  | [], _, ε, k, acc => by cases ε <;> exact hF acc
  | y :: L, h, true, k, acc => by
    simp only [Ea]
    refine add_nonneg (Ea_nonneg hF h.tail _ _ _) (psum_nonneg fun c hc => ?_)
    split_ifs
    · exact mul_nonneg (h.head c hc) (Ea_nonneg hF h.tail _ _ _)
    · exact le_rfl
  | y :: L, h, false, k, acc => by
    simp only [Ea]
    exact add_nonneg (Ea_nonneg hF h.tail _ _ _)
      (psum_nonneg fun c hc => mul_nonneg (h.head c hc) (Ea_nonneg hF h.tail _ _ _))

theorem Ea_sublist_le {F : List ℕ → ℝ} (hF : ∀ a, 0 ≤ F a) {L' L : List PItem}
    (h : L'.Sublist L) (hP : PNN L) : ∀ ε k acc, Ea F ε k L' acc ≤ Ea F ε k L acc := by
  induction h with
  | slnil => intro ε k acc; exact le_rfl
  | cons y _ ih =>
    intro ε k acc
    refine (ih hP.tail ε k acc).trans ?_
    cases ε <;> simp only [Ea]
    · exact le_add_of_nonneg_right
        (psum_nonneg fun c hc => mul_nonneg (hP.head c hc) (Ea_nonneg hF hP.tail _ _ _))
    · refine le_add_of_nonneg_right (psum_nonneg fun c hc => ?_)
      split_ifs
      · exact mul_nonneg (hP.head c hc) (Ea_nonneg hF hP.tail _ _ _)
      · exact le_rfl
  | cons_cons y _ ih =>
    intro ε k acc
    cases ε <;> simp only [Ea]
    · exact add_le_add (ih hP.tail _ _ _) (psum_le fun c hc =>
        mul_le_mul_of_nonneg_left (ih hP.tail _ _ _) (hP.head c hc))
    · refine add_le_add (ih hP.tail _ _ _) (psum_le fun c hc => ?_)
      split_ifs
      · exact mul_le_mul_of_nonneg_left (ih hP.tail _ _ _) (hP.head c hc)
      · exact le_rfl

theorem step_ge {x : Item} {T : Tab} (hx : x.Valid) (hg : x.g < 1) (h : ∀ ε k, 0 ≤ T ε k) :
    TLe T (Step x T) := by
  have h1g : 0 < 1 - x.g := by linarith
  have hg0 : 0 ≤ x.g := psum_nonneg hx.nonneg
  intro ε k
  cases ε
  · simp only [Step]
    rw [le_div_iff₀ h1g]
    have := psum_nonneg (l := x.parts) (f := fun p => p.2 * T true (k - p.1))
      fun p hp => mul_nonneg (hx.nonneg p hp) (h true _)
    nlinarith [h false k]
  · simp only [Step]
    rw [le_div_iff₀ h1g]
    have := psum_nonneg (l := x.parts)
      (f := fun p => p.2 * (if 3 * p.1 < k then T false (k - p.1) else 1)) fun p hp => by
        refine mul_nonneg (hx.nonneg p hp) ?_
        split_ifs
        · exact h false _
        · exact zero_le_one
    nlinarith [h true k]

theorem foldr_step_sublist_le {L' L : List Item} (h : L'.Sublist L)
    (hL : ∀ x ∈ L, x.Valid ∧ x.g < 1) :
    TLe (L'.foldr Step fun _ _ => 0) (L.foldr Step fun _ _ => 0) := by
  induction h with
  | slnil => intro ε k; exact le_rfl
  | @cons l₁ l₂ x _ ih =>
    have hx := hL x (by simp)
    have hL' : ∀ y ∈ l₂, y.Valid ∧ y.g < 1 := fun y hy => hL y (by simp [hy])
    intro ε k
    refine (ih hL' ε k).trans ?_
    simp only [List.foldr_cons]
    exact step_ge hx.1 hx.2 (Packed.foldr_nonneg_valid (fun _ _ => le_rfl) _ hL') ε k
  | @cons_cons l₁ l₂ x _ ih =>
    have hx := hL x (by simp)
    have hL' : ∀ y ∈ l₂, y.Valid ∧ y.g < 1 := fun y hy => hL y (by simp [hy])
    simp only [List.foldr_cons]
    exact step_mono hx.1 hx.2 (ih hL')

/-! ## Products over distinct primes -/

lemma coprime_prod_of_nodup {p : ℕ} (hp : p.Prime) : ∀ {l : List ℕ}, (∀ q ∈ l, q.Prime) →
    p ∉ l → Nat.Coprime p l.prod
  | [], _, _ => by simp
  | q :: l, hl, hpl => by
    rw [List.prod_cons]
    refine Nat.Coprime.mul_right ((Nat.coprime_primes hp (hl q (by simp))).2 fun h => hpl ?_)
      (coprime_prod_of_nodup hp (fun r hr => hl r (by simp [hr])) fun h => hpl (by simp [h]))
    simp [h]

theorem prodg_ind_eq (m : ℕ) : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) →
    prodg (fun p => if p ∣ m then (1 : ℝ) else 0) l = if l.prod ∣ m then 1 else 0
  | [], _, _ => by simp [prodg]
  | p :: l, hn, hl => by
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.Prime := fun q hq => hl q (by simp [hq])
    have hn' := (List.nodup_cons.1 hn)
    have ih := prodg_ind_eq m l hn'.2 hl'
    have hc := coprime_prod_of_nodup hp hl' hn'.1
    have hiff : p * l.prod ∣ m ↔ p ∣ m ∧ l.prod ∣ m :=
      ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have e : prodg (fun p => if p ∣ m then (1 : ℝ) else 0) (p :: l) =
        (if p ∣ m then (1 : ℝ) else 0) * prodg (fun p => if p ∣ m then (1 : ℝ) else 0) l := by
      simp [prodg]
    rw [e, ih, List.prod_cons]
    by_cases h1 : p ∣ m <;> by_cases h2 : l.prod ∣ m <;> simp [h1, h2, hiff]

theorem prodg_totient : ∀ l : List ℕ, l.Nodup → (∀ p ∈ l, p.Prime) →
    (1 : ℝ) / (Nat.totient l.prod : ℝ) = prodg (fun p => 1 / ((p : ℝ) - 1)) l
  | [], _, _ => by simp [prodg]
  | p :: l, hn, hl => by
    have hp := hl p (by simp)
    have hl' : ∀ q ∈ l, q.Prime := fun q hq => hl q (by simp [hq])
    have hn' := (List.nodup_cons.1 hn)
    have hc := coprime_prod_of_nodup hp hl' hn'.1
    have e : prodg (fun p => 1 / ((p : ℝ) - 1)) (p :: l) =
        1 / ((p : ℝ) - 1) * prodg (fun p => 1 / ((p : ℝ) - 1)) l := by simp [prodg]
    rw [e, ← prodg_totient l hn'.2 hl', List.prod_cons, Nat.totient_mul hc,
      Nat.totient_prime hp, Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one,
      one_div_mul_one_div]

end ChenRay.Errors
