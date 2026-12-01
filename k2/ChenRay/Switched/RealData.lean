import ChenRay.Switched.SegmentCommon
import ChenRay.Errors.OrdCertValid

/-!
# The switched side's item hypotheses from the real items (item 3: D2, D4, D5, `hset`)

The switched sieve uses the items `LN = delN N (realPItems z Z js)` (the odd primes `< z` not dividing
`N`), exactly as the ordinary side (`Errors/`). For these:

* `primeList_delN`, `prob_delN`: the `PrimeList`/`Prob` hypotheses;
* `hset_delN`, `hz_delN`: the prime set is `{p ≤ zs : p prime, p ∤ N}` for `z = ⌊zs⌋₊ + 1`;
* `delMass_delN` (D4): `DelMass LN k T` from the exact tables of the full list (`tabs L true k ≤ T`),
  since the item of `q` scaled by `gq q` has zero weights (an identity step) and the other items
  form a sublist;
* `mom_delN` (D2): moments of `LN` are at most those of the full list (`M_sublist`);
* `supp_delN` (D5): every `d` with `wt d ≠ 0` has `log d ≤ R` under `CostHyp L a R b K`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Errors
  BuchstabSwitchingK2.FiniteSlabs Finset
open scoped Classical

variable {N : ℕ} {Zs : ℝ} {L : List PItem}

lemma primeList_delN (H : ItemHyp N Zs L) : PrimeList N (delN N L) where
  nodup := H.nodup.sublist ((delN_sublist N L).map _)
  prime y hy := (H.prime y (mem_delN.1 hy).1).1
  three y hy := (H.prime y (mem_delN.1 hy).1).2
  ndvd y hy := (mem_delN.1 hy).2

lemma prob_delN (H : ItemHyp N Zs L) : Prob (delN N L) := H.probN

/-! ## The prime set -/

lemma floor_iff {x : ℝ} (hx : 0 ≤ x) : ∀ r : ℕ, (r : ℝ) ≤ x ↔ (r : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := by
  intro r
  rw [Nat.cast_lt, Nat.lt_succ_iff, Nat.le_floor_iff hx]

lemma hset_delN (H : ItemHyp N Zs L) (hZs : 0 ≤ Zs) :
    ((delN N L).map PItem.p).toFinset =
      (Finset.range (Nat.floor Zs + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N) := by
  ext p
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyL, hyN⟩ := mem_delN.1 hy
    have hp := (H.prime y hyL).1
    have hZ := (H.cover y.p hp hyN).2 (List.mem_map_of_mem hyL)
    exact ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hZs).2 hZ), hp, hyN⟩
  · rintro ⟨hpfl, hp, hpN⟩
    have hpZ : (p : ℝ) ≤ Zs := (Nat.le_floor_iff hZs).1 (Nat.lt_succ_iff.1 hpfl)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((H.cover p hp hpN).1 hpZ)
    exact ⟨y, mem_delN.2 ⟨hy, hpN⟩, rfl⟩

lemma hz_delN (H : ItemHyp N Zs L) : ∀ y ∈ delN N L, (y.p : ℝ) ≤ Zs := fun y hy => by
  obtain ⟨hyL, hyN⟩ := mem_delN.1 hy
  exact (H.cover y.p (H.prime y hyL).1 hyN).2 (List.mem_map_of_mem hyL)

/-! ## D4: deletion -/

lemma step_zero {x : Item} (h : ∀ c ∈ x.parts, c.2 = 0) (T : Tab) : Step x T = T := by
  have hg : x.g = 0 := by
    unfold Item.g
    have : ChenRay.Rosser.psum Prod.snd x.parts = ChenRay.Rosser.psum (fun _ => (0 : ℝ)) x.parts :=
      le_antisymm (ChenRay.Rosser.psum_le fun c hc => (h c hc).le) (ChenRay.Rosser.psum_le fun c hc => (h c hc).ge)
    rw [this]
    have := ChenRay.Rosser.psum_mul_left 0 (fun _ => (0 : ℝ)) x.parts
    simpa using this
  have hz : ∀ f : ℕ × ℝ → ℝ, ChenRay.Rosser.psum (fun p => p.2 * f p) x.parts = 0 := by
    intro f
    have : ChenRay.Rosser.psum (fun p => p.2 * f p) x.parts = ChenRay.Rosser.psum (fun p => 0 * f p) x.parts :=
      le_antisymm (ChenRay.Rosser.psum_le fun c hc => by rw [h c hc]) (ChenRay.Rosser.psum_le fun c hc => by rw [h c hc])
    rw [this, ChenRay.Rosser.psum_mul_left, zero_mul]
  funext ε k
  cases ε <;> simp only [Step, hg, sub_zero, div_one] <;> rw [hz] <;> ring

lemma gq_eq_gR {q p : ℕ} (h : p ≠ q) : gq q p = gR p := by
  simp [gq, gR, h]

lemma scale_gq_ne {q : ℕ} {y : PItem} (h : y.p ≠ q) : scale (gq q) y = scale gR y := by
  unfold scale; rw [gq_eq_gR h]

lemma scale_gq_eq_zero {q : ℕ} {y : PItem} (h : y.p = q) : ∀ c ∈ (scale (gq q) y).parts, c.2 = 0 := by
  intro c hc
  unfold scale at hc
  obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
  simp [gq, h]

lemma foldr_gq (q : ℕ) (T : Tab) : ∀ l : List PItem,
    (l.map (scale (gq q))).foldr Step T = ((l.filter fun y => y.p ≠ q).map (scale gR)).foldr Step T
  | [] => rfl
  | y :: l => by
    by_cases h : y.p = q
    · simp only [List.map_cons, List.foldr_cons, List.filter_cons, h, ne_eq, not_true_eq_false,
        decide_false, Bool.false_eq_true, if_false]
      rw [step_zero (scale_gq_eq_zero h), foldr_gq q T l]
    · simp only [List.map_cons, List.foldr_cons, List.filter_cons, ne_eq, h, not_false_eq_true,
        decide_true, if_true, List.map_cons, List.foldr_cons]
      rw [scale_gq_ne h, foldr_gq q T l]

lemma V_gq (q : ℕ) : ∀ l : List PItem, (∀ y ∈ l, ChenRay.Rosser.psum Prod.snd y.x.parts = 1) →
    V (l.map (scale (gq q))) = Vdel l q
  | [], _ => by simp [V, Vdel]
  | y :: l, h => by
    have hl := V_gq q l fun z hz => h z (by simp [hz])
    have hg : (scale (gq q) y).g = gq q y.p := by
      unfold Item.g; rw [ChenRay.Rosser.psum_scale]
      have := ChenRay.Rosser.psum_mul_left (gq q y.p) Prod.snd y.x.parts
      simp only at this ⊢
      rw [this, h y (by simp), mul_one]
    simp only [List.map_cons, V, hl, hg]
    unfold Vdel
    by_cases hq : y.p = q
    · simp [hq, gq]
    · simp [List.filter_cons, hq, gq, surv]

/-- **D4.** The deletion-monotone mass bound from the exact tables of the full list. -/
theorem delMass_delN (H : ItemHyp N Zs L) {k : ℤ} {T : ℝ} (htab : tabs L true k.toNat ≤ T) :
    DelMass (delN N L) k T := by
  intro q _
  set LD := delN N L
  have hval := scale_gR_valid H
  have hvq : ∀ x ∈ LD.map (scale (gq q)), x.Valid ∧ x.g < 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hyL := (mem_delN.1 hy).1
    by_cases h : y.p = q
    · have h0 := scale_gq_eq_zero h
      have hg : (scale (gq q) y).g = 0 := by
        unfold Item.g
        have : ChenRay.Rosser.psum Prod.snd (scale (gq q) y).parts = ChenRay.Rosser.psum (fun _ => (0 : ℝ)) (scale (gq q) y).parts :=
          le_antisymm (ChenRay.Rosser.psum_le fun c hc => (h0 c hc).le) (ChenRay.Rosser.psum_le fun c hc => (h0 c hc).ge)
        rw [this]
        have := ChenRay.Rosser.psum_mul_left 0 (fun _ => (0 : ℝ)) (scale (gq q) y).parts
        simpa using this
      exact ⟨⟨fun c hc => (h0 c hc).ge, by rw [hg]; norm_num⟩, by rw [hg]; norm_num⟩
    · rw [scale_gq_ne h]; exact hval _ (List.mem_map_of_mem hyL)
  have hB := (bnd_foldr _ hvq (T := fun _ _ => 0) (fun _ _ => le_rfl) k).1
  rw [V_gq q LD fun y hy => H.prob.2 y (mem_delN.1 hy).1, foldr_gq] at hB
  have hsub : ((LD.filter fun y => y.p ≠ q).map (scale gR)).Sublist (L.map (scale gR)) :=
    ((List.filter_sublist).trans (delN_sublist N L)).map _
  have hT := foldr_step_sublist_le hsub hval true k.toNat
  have hV : 0 ≤ Vdel LD q := by
    rw [← V_gq q LD fun y hy => H.prob.2 y (mem_delN.1 hy).1]
    exact V_nonneg fun x hx => (hvq x hx).1
  refine hB.trans (mul_le_mul_of_nonneg_left ?_ hV)
  unfold tabs at htab
  linarith

/-! ## D2: moments -/

/-- **D2.** The moments of `delN N L` are at most those of `L`. -/
theorem mom_delN (H : ItemHyp N Zs L) (σ : ℕ) (ε : Bool) (k : ℤ) :
    M ε k ((delN N L).map (scale (uw σ))) ≤ M ε k (L.map (scale (uw σ))) := by
  refine M_sublist ((delN_sublist N L).map _) (fun x hx => ?_) ε k
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  intro c hc
  unfold scale at hc
  obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
  exact mul_nonneg (uw_nonneg _ _) (H.prob.1 y hy c' hc')

/-! ## D5: support -/

/-- **D5.** Under `CostHyp L a R b K`, every modulus with nonzero weight has `log d ≤ R`. -/
theorem supp_delN (H : ItemHyp N Zs L) {a R : ℝ} {b : PItem → ℝ} {K : ℤ} (C : CostHyp L a R b K) :
    ∀ d ∈ (toSieve (primeList_delN H) K).supp, (toSieve (primeList_delN H) K).wt d ≠ 0 →
      Real.log (d : ℝ) ≤ R := by
  intro d _ hwt
  by_contra hlt
  rw [not_le] at hlt
  apply hwt
  have hsub := delN_sublist N L
  set P : List ℕ → ℝ := fun acc => (acc.map fun p : ℕ => Real.log p).sum with hPdef
  set Fd : List ℕ → ℝ := fun S => if S.prod = d then 1 else 0 with hFd
  have h1 := Ea_le_const Fd 0 R a C.a_nonneg P b (delN N L) H.probN.1
    (fun y hy => C.b_nonneg y (hsub.subset hy)) (C.anti.sublist hsub)
    (fun y hy c hc acc => by
      have := C.log_le y (hsub.subset hy) c hc
      simp only [hPdef, List.map_cons, List.sum_cons]; linarith)
    true K [] C.K_nonneg (by simp)
    (by
      have := (hsub.map b).sum_le_sum fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact C.b_nonneg y hy
      have := C.R_ge
      simp only [hPdef, List.map_nil, List.sum_nil]; linarith)
    (fun S hS hPS => by
      simp only [List.append_nil] at hPS ⊢
      obtain ⟨-, hpr⟩ := H.sub hS
      have hl1 : ∀ p ∈ S.reverse, 1 ≤ p := fun p hp => by
        obtain ⟨-, -, -, -, hp3, -⟩ := hpr p hp; omega
      simp only [hFd]
      split_ifs with he
      · exfalso
        have := log_list_prod S.reverse hl1
        rw [he] at this
        simp only [hPdef] at hPS
        linarith
      · exact le_rfl)
  have h2 := abs_Ex_le Fd H.probN.1 true K []
  have hFabs : (fun a => |Fd a|) = Fd := by
    funext S; simp only [hFd]; split_ifs <;> simp
  rw [hFabs] at h2
  have h3 : |Ex Fd true K (delN N L) []| ≤ 0 := h2.trans (by simpa using h1)
  show wtOf K (delN N L) d = 0
  exact abs_nonpos_iff.1 h3

end ChenRay.Switched
