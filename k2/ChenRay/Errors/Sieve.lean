import ChenRay.Errors.Generic
import ChenRay.Support.RealMoments
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryProgressionBounds

/-!
# The ordinary sieve with random-label Rosser weights (generic item lists)

For a list `L` of items over distinct odd primes, the sieve weight acting on `n < N` is the
expansion over `delN N L` (the items with `p ∤ N`), as in k2 (`sievedVonMangoldt` and
`sieveVolume` only see primes `r ∤ N`). With `g p = 1/(p-1)` and `T = (L.map (scale g)).foldr Step 0`
(the exact tables of the *full* list):

* `lower_W`, `upper_W`: the expansion of the sieved sums into main term and remainder;
* `lower_mass`, `upper_mass`: `V_N (1 - T⁻) ≤ W⁻` and `W⁺ ≤ V_N (1 + T⁺)` for the deleted list;
* `rem_bound`: under GRH, `|R_q| ≤ √N (max (3127/500) ((43/80)(lq + R)) + log N/800) · M`,
  `M` the `σ = 0` count moment of the full list (`Ea_uw_eq` with `k = 0`).

Public results: `ord_lower_gen`, `ord_upper_gen`, `ord_upper_sum_gen`.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support BuchstabSwitchingK2.FiniteSlabs
open scoped Classical

/-- `g(p) = 1/(p-1)`. -/
noncomputable def gR (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

/-- The items whose prime does not divide `N`. -/
def delN (N : ℕ) (L : List PItem) : List PItem := L.filter fun y => decide (¬ y.p ∣ N)

lemma delN_sublist (N : ℕ) (L : List PItem) : (delN N L).Sublist L := List.filter_sublist

lemma mem_delN {N : ℕ} {L : List PItem} {y : PItem} : y ∈ delN N L ↔ y ∈ L ∧ ¬ y.p ∣ N := by
  simp [delN]

/-- The hypotheses on an item list: probabilities, distinct odd primes, and the primes not
dividing `N` are exactly those `≤ Zs`. -/
structure ItemHyp (N : ℕ) (Zs : ℝ) (L : List PItem) : Prop where
  prob : Prob L
  prime : ∀ y ∈ L, y.p.Prime ∧ 3 ≤ y.p
  nodup : (L.map PItem.p).Nodup
  cover : ∀ r : ℕ, r.Prime → ¬ r ∣ N → ((r : ℝ) ≤ Zs ↔ r ∈ L.map PItem.p)

variable {N : ℕ} {Zs : ℝ} {L : List PItem}

lemma ItemHyp.probN (H : ItemHyp N Zs L) : Prob (delN N L) :=
  ⟨fun y hy => H.prob.1 y (mem_delN.1 hy).1, fun y hy => H.prob.2 y (mem_delN.1 hy).1⟩

lemma ItemHyp.sub (H : ItemHyp N Zs L) {S : List ℕ} (hS : S.Sublist ((delN N L).map PItem.p)) :
    S.reverse.Nodup ∧ ∀ p ∈ S.reverse, ∃ y ∈ delN N L, y.p = p ∧ p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ N := by
  refine ⟨List.nodup_reverse.2 ((H.nodup.sublist ((delN_sublist N L).map _)).sublist hS), ?_⟩
  intro p hp
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (hS.subset (List.mem_reverse.1 hp))
  have := mem_delN.1 hy
  exact ⟨y, hy, rfl, (H.prime y this.1).1, (H.prime y this.1).2, this.2⟩

lemma coprime_list (m : ℕ) : ∀ l : List ℕ, (∀ p ∈ l, Nat.Coprime m p) → Nat.Coprime m l.prod
  | [], _ => by simp
  | p :: l, h => by
    rw [List.prod_cons]
    exact Nat.Coprime.mul_right (h p (by simp)) (coprime_list m l fun q hq => h q (by simp [hq]))

/-! ## Expansion -/

theorem expand (mode : WeightMode) (H : ItemHyp N Zs L) (q : ℕ)
    (hq : ∀ y ∈ delN N L, Nat.Coprime q y.p) (ε : Bool) (k : ℤ) :
    ∑ n ∈ (Finset.range N).filter (fun n => q ∣ N - n), vonMangoldtWeight mode N n *
        Ex (prodg fun p => if p ∣ N - n then 1 else 0) ε k (delN N L) [] =
      modeVolumeX mode (N : ℝ) / (Nat.totient q : ℝ) * W ε k ((delN N L).map (scale gR)) +
        Ex (fun acc => progressionRem mode N (q * acc.prod)) ε k (delN N L) [] := by
  have h1 : ∑ n ∈ (Finset.range N).filter (fun n => q ∣ N - n), vonMangoldtWeight mode N n *
        Ex (prodg fun p => if p ∣ N - n then 1 else 0) ε k (delN N L) [] =
      Ex (fun acc => ∑ n ∈ (Finset.range N).filter (fun n => q ∣ N - n),
        vonMangoldtWeight mode N n * prodg (fun p => if p ∣ N - n then 1 else 0) acc)
        ε k (delN N L) [] := by
    rw [Ex_sum]
    exact Finset.sum_congr rfl fun n _ => (Ex_smul _ _ _ _ _ _).symm
  rw [h1]
  have h2 : Ex (fun acc => ∑ n ∈ (Finset.range N).filter (fun n => q ∣ N - n),
        vonMangoldtWeight mode N n * prodg (fun p => if p ∣ N - n then 1 else 0) acc)
        ε k (delN N L) [] =
      Ex (fun acc => modeVolumeX mode (N : ℝ) / (Nat.totient q : ℝ) * prodg gR acc +
        progressionRem mode N (q * acc.prod)) ε k (delN N L) [] := by
    apply Ex_congr_sub
    intro S hS
    simp only [List.append_nil]
    obtain ⟨hnd, hpr⟩ := H.sub hS
    generalize S.reverse = l at hnd hpr ⊢
    have hprime : ∀ p ∈ l, p.Prime := fun p hp => by obtain ⟨_, _, _, h, _⟩ := hpr p hp; exact h
    have hcop : Nat.Coprime q l.prod := coprime_list q _ fun p hp => by
      obtain ⟨y, hy, rfl, -⟩ := hpr p hp
      exact hq y hy
    have hind : ∀ n, prodg (fun p => if p ∣ N - n then (1 : ℝ) else 0) l =
        if l.prod ∣ N - n then 1 else 0 := fun n => prodg_ind_eq _ _ hnd hprime
    have htot : (1 : ℝ) / (Nat.totient (q * l.prod) : ℝ) =
        1 / (Nat.totient q : ℝ) * prodg gR l := by
      rw [Nat.totient_mul hcop, Nat.cast_mul, ← one_div_mul_one_div, prodg_totient _ hnd hprime]
      rfl
    have hsum : ∑ n ∈ (Finset.range N).filter (fun n => q ∣ N - n),
        vonMangoldtWeight mode N n * prodg (fun p => if p ∣ N - n then 1 else 0) l =
        progressionSum mode N (q * l.prod) := by
      unfold progressionSum
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hind]
      have hiff : q * l.prod ∣ N - n ↔ q ∣ N - n ∧ l.prod ∣ N - n :=
        ⟨fun h => ⟨(dvd_mul_right _ _).trans h, (dvd_mul_left _ _).trans h⟩,
          fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      by_cases ha : q ∣ N - n <;> by_cases hb : l.prod ∣ N - n <;> simp [ha, hb, hiff]
    rw [hsum]
    unfold progressionRem
    rw [div_eq_mul_one_div (modeVolumeX mode (N : ℝ)) (Nat.totient (q * l.prod) : ℝ), htot,
      div_eq_mul_one_div (modeVolumeX mode (N : ℝ)) (Nat.totient q : ℝ)]
    ring
  rw [h2, Ex_add (fun acc => modeVolumeX mode (N : ℝ) / (Nat.totient q : ℝ) * prodg gR acc),
    Ex_smul, Ex_mul]
  simp [prodg]

/-! ## Sieve inequalities -/

theorem lower_W (mode : WeightMode) (H : ItemHyp N Zs L) (k : ℤ) :
    modeVolumeX mode (N : ℝ) * W false k ((delN N L).map (scale gR)) +
        Ex (fun acc => progressionRem mode N acc.prod) false k (delN N L) [] ≤
      sievedVonMangoldt mode N Zs := by
  have hexp := expand mode H 1 (fun y _ => Nat.coprime_one_left _) false k
  rw [Finset.filter_true_of_mem (fun n _ => one_dvd (N - n))] at hexp
  simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at hexp
  rw [← hexp]
  unfold sievedVonMangoldt
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun n hn => ?_
  have hw := vonMangoldtWeight_nonneg mode (N := N) (n := n) (Finset.mem_range.1 hn).le
  have hs := (sieve_property H.probN (N - n) k).2
  split_ifs with hsv
  · have : Ex (prodg fun p => if p ∣ N - n then (1 : ℝ) else 0) false k (delN N L) [] ≤ 1 :=
      hs.trans (by split_ifs <;> norm_num)
    nlinarith
  · have hnot : ¬ ∀ y ∈ delN N L, ¬ y.p ∣ N - n := by
      intro h; apply hsv; intro r hr hrN hrZ hdvd
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((H.cover r hr hrN).1 hrZ)
      exact h y (mem_delN.2 ⟨hy, hrN⟩) hdvd
    simp only [hnot, ↓reduceIte] at hs
    nlinarith

theorem upper_W (mode : WeightMode) (H : ItemHyp N Zs L) (q : ℕ)
    (hq : ∀ y ∈ delN N L, Nat.Coprime q y.p) (k : ℤ) :
    sievedVonMangoldtDvd mode N Zs q ≤
      modeVolumeX mode (N : ℝ) / (Nat.totient q : ℝ) * W true k ((delN N L).map (scale gR)) +
        Ex (fun acc => progressionRem mode N (q * acc.prod)) true k (delN N L) [] := by
  rw [← expand mode H q hq true k]
  unfold sievedVonMangoldtDvd
  rw [← Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_le_sum fun n hn => ?_
  have hw := vonMangoldtWeight_nonneg mode (N := N) (n := n)
    (Finset.mem_range.1 (Finset.mem_filter.1 hn).1).le
  have hs := (sieve_property H.probN (N - n) k).1
  split_ifs with hsv
  · have hall : ∀ y ∈ delN N L, ¬ y.p ∣ N - n := fun y hy hd => by
      obtain ⟨hyL, hyN⟩ := mem_delN.1 hy
      have hp := (H.prime y hyL).1
      exact hsv y.p hp hyN ((H.cover y.p hp hyN).2 (List.mem_map_of_mem hyL)) hd
    rw [ite_cond_eq_true _ _ (eq_true hall)] at hs
    nlinarith
  · exact mul_nonneg hw (le_trans (by split_ifs <;> norm_num) hs)

/-! ## Masses -/

lemma gR_bounds {p : ℕ} (hp : 3 ≤ p) : 0 ≤ gR p ∧ gR p ≤ 1 / 2 := by
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  unfold gR
  exact ⟨div_nonneg zero_le_one (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

lemma g_scale {y : PItem} (h : psum Prod.snd y.x.parts = 1) : (scale gR y).g = gR y.p := by
  unfold Item.g; rw [psum_scale]
  have := psum_mul_left (gR y.p) Prod.snd y.x.parts
  simp only at this ⊢
  rw [this, h, mul_one]

lemma scale_gR_valid (H : ItemHyp N Zs L) : ∀ x ∈ L.map (scale gR), x.Valid ∧ x.g < 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have hb := gR_bounds (H.prime y hy).2
  refine ⟨⟨fun c hc => ?_, ?_⟩, ?_⟩
  · unfold scale at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    exact mul_nonneg hb.1 (H.prob.1 y hy c' hc')
  · rw [g_scale (H.prob.2 y hy)]; linarith
  · rw [g_scale (H.prob.2 y hy)]; linarith

lemma V_scale : ∀ l : List PItem, (∀ y ∈ l, psum Prod.snd y.x.parts = 1) →
    V (l.map (scale gR)) = ((l.map PItem.p).map fun p => 1 - gR p).prod
  | [], _ => rfl
  | y :: l, h => by
    simp only [List.map_cons, V, List.prod_cons, g_scale (h y (by simp)),
      V_scale l fun z hz => h z (by simp [hz])]

theorem V_delN (H : ItemHyp N Zs L) :
    V ((delN N L).map (scale gR)) = sieveVolume N Zs := by
  have hnd : ((delN N L).map PItem.p).Nodup := H.nodup.sublist ((delN_sublist N L).map _)
  rw [V_scale _ fun y hy => H.prob.2 y (mem_delN.1 hy).1, ← List.prod_toFinset _ hnd]
  unfold sieveVolume gR
  congr 1
  ext p
  simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_range, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hyL, hyN⟩ := mem_delN.1 hy
    have hp := (H.prime y hyL).1
    have hZ := (H.cover y.p hp hyN).2 (List.mem_map_of_mem hyL)
    have hZ0 : 0 ≤ Zs := le_trans (Nat.cast_nonneg _) hZ
    exact ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hZ0).2 hZ), hp, hyN⟩
  · rintro ⟨hpfl, hp, hpN⟩
    have hZ0 : 0 ≤ Zs := by
      by_contra hneg
      have : Nat.floor Zs = 0 := Nat.floor_of_nonpos (le_of_not_ge hneg)
      have := hp.two_le; omega
    have hpZ : (p : ℝ) ≤ Zs := (Nat.le_floor_iff hZ0).1 (Nat.lt_succ_iff.1 hpfl)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ((H.cover p hp hpN).1 hpZ)
    exact ⟨y, mem_delN.2 ⟨hy, hpN⟩, rfl⟩

/-- The exact DP tables of the full list. -/
noncomputable def tabs (L : List PItem) : Tab := (L.map (scale gR)).foldr Step fun _ _ => 0

theorem mass_delN (H : ItemHyp N Zs L) (k : ℤ) :
    W true k ((delN N L).map (scale gR)) ≤ sieveVolume N Zs * (1 + tabs L true k.toNat) ∧
      sieveVolume N Zs * (1 - tabs L false k.toNat) ≤ W false k ((delN N L).map (scale gR)) := by
  unfold tabs
  have hval := scale_gR_valid H
  have hsub : ((delN N L).map (scale gR)).Sublist (L.map (scale gR)) := (delN_sublist N L).map _
  have hvalN : ∀ x ∈ (delN N L).map (scale gR), x.Valid ∧ x.g < 1 :=
    fun x hx => hval x (hsub.subset hx)
  have hB := bnd_foldr _ hvalN (T := fun _ _ => 0) (fun _ _ => le_rfl) k
  have hT := foldr_step_sublist_le hsub hval
  have hV := V_nonneg fun x hx => (hvalN x hx).1
  rw [V_delN H] at hB hV
  obtain ⟨b1, b2⟩ := hB
  constructor
  · exact b1.trans (mul_le_mul_of_nonneg_left (by linarith [hT true k.toNat]) hV)
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hT false k.toNat]) hV) b2

/-! ## The remainder under GRH -/

theorem progressionRem_linear_eq (N d : ℕ) :
    progressionRem .linear N d =
      smoothedPsiAPCoprime BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel (N : ℝ) 1 d N -
        ((N : ℝ) / 2) / (Nat.totient d : ℝ) := by
  have hPhi1 : BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel 1 = 0 := by
    simp [BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel]
  unfold progressionRem modeVolumeX modeNormConst
  rw [smoothedPsiAPCoprime_one_eq_range_dvd _ hPhi1 N d]
  congr 1
  unfold progressionSum vonMangoldtWeight modeWeight
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnN : n < N := (Finset.mem_filter.mp hn).1 |> Finset.mem_range.mp
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hnN)
  have hdiv : (n : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hnN.le)
  have hdiv_nn : 0 ≤ (n : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg n) hNpos.le
  simp [BuchstabSwitchingK2.SmoothExplicitFormula.cesaroKernel, hdiv, hdiv_nn]

lemma log_list_prod : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ p) →
    Real.log ((l.prod : ℕ) : ℝ) = (l.map fun p : ℕ => Real.log p).sum
  | [], _ => by simp
  | p :: l, h => by
    have hp : (0 : ℝ) < p := by have := h p (by simp); exact_mod_cast this
    have hl : (0 : ℝ) < ((l.prod : ℕ) : ℝ) := by
      exact_mod_cast List.prod_pos fun q hq => h q (by simp [hq])
    rw [List.prod_cons, Nat.cast_mul, Real.log_mul hp.ne' hl.ne',
      log_list_prod l fun q hq => h q (by simp [hq])]
    simp

lemma odd_list_prod : ∀ l : List ℕ, (∀ p ∈ l, Odd p) → Odd l.prod
  | [], _ => by simp
  | p :: l, h => by
    rw [List.prod_cons]; exact (h p (by simp)).mul (odd_list_prod l fun q hq => h q (by simp [hq]))

/-- The GRH error constant at log-level `ℓ`. -/
noncomputable def errC (N : ℕ) (ℓ : ℝ) : ℝ :=
  Real.sqrt N * (max (3127 / 500 : ℝ) ((43 / 80 : ℝ) * ℓ) + Real.log N / 800)

lemma errC_nonneg (N : ℕ) (ℓ : ℝ) : 0 ≤ errC N ℓ := by
  unfold errC
  refine mul_nonneg (Real.sqrt_nonneg _) (add_nonneg ?_ ?_)
  · exact le_trans (by norm_num) (le_max_left _ _)
  · exact div_nonneg (Real.log_natCast_nonneg N) (by norm_num)

lemma Ea_one_eq_M (ε : Bool) (k : ℤ) (L : List PItem) :
    Ea (fun _ => 1) ε k L [] = M ε k (L.map (scale (uw 0))) := by
  rw [← Ea_uw_eq]
  congr 1
  have hu : uw 0 = fun _ => 1 := by funext p; simp [uw]
  funext acc
  simp [prodg, hu]

theorem rem_bound (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (H : ItemHyp N Zs L) {a R : ℝ} (ha : 0 ≤ a) (b : PItem → ℝ) (hb : ∀ y ∈ L, 0 ≤ b y)
    (hA : CostAnti L) (hlog : ∀ y ∈ L, ∀ c ∈ y.x.parts, Real.log y.p ≤ a * c.1 + b y)
    (q : ℕ) (hqodd : Odd q) (hqN : Nat.Coprime N q)
    {lq : ℝ} (hlq : Real.log q ≤ lq) (hN42 : 4283 / 100 ≤ Real.log N)
    (hRN : lq + R ≤ Real.log N) (ε : Bool) (K : ℤ) (hK0 : 0 ≤ K)
    (hKc : ∀ y ∈ L, ∀ c ∈ y.x.parts, (c.1 : ℤ) ≤ K) (hR : a * K + (L.map b).sum ≤ R) :
    |Ex (fun acc => progressionRem .linear N (q * acc.prod)) ε K (delN N L) []| ≤
      errC N (lq + R) * M ε K (L.map (scale (uw 0))) := by
  have hsub := delN_sublist N L
  have hq0 : 0 < q := hqodd.pos
  set P : List ℕ → ℝ := fun acc => (acc.map fun p : ℕ => Real.log p).sum with hPdef
  have h1 := Ea_le_const (fun acc => |progressionRem .linear N (q * acc.prod)|) (errC N (lq + R))
    R a ha P b (delN N L) H.probN.1 (fun y hy => hb y (hsub.subset hy)) (hA.sublist hsub)
    (fun y hy c hc acc => by
      have := hlog y (hsub.subset hy) c hc
      simp only [hPdef, List.map_cons, List.sum_cons]; linarith)
    ε K [] hK0 (fun _ y hy => hKc y (hsub.subset hy))
    (by
      have := (hsub.map b).sum_le_sum fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hb y hy
      simp only [hPdef, List.map_nil, List.sum_nil]; linarith)
    (fun S hS hPS => by
      simp only [List.append_nil] at hPS ⊢
      obtain ⟨hnd, hpr⟩ := H.sub hS
      set l := S.reverse
      have hl1 : ∀ p ∈ l, 1 ≤ p := fun p hp => by
        obtain ⟨-, -, -, -, hp3, -⟩ := hpr p hp; omega
      have hd0 : 0 < q * l.prod := Nat.mul_pos hq0 (List.prod_pos fun p hp => hl1 p hp)
      have : NeZero (q * l.prod) := ⟨hd0.ne'⟩
      have hodd : Odd (q * l.prod) := hqodd.mul (odd_list_prod l fun p hp => by
        obtain ⟨-, -, -, hpp, hp3, -⟩ := hpr p hp
        exact hpp.odd_of_ne_two (by omega))
      have hcop : Nat.Coprime N (q * l.prod) := Nat.Coprime.mul_right hqN
        (coprime_list N l fun p hp => by
          obtain ⟨-, -, -, hpp, -, hpN⟩ := hpr p hp
          exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hpp).2 hpN)))
      have hlogd : Real.log ((q * l.prod : ℕ) : ℝ) ≤ lq + R := by
        rw [Nat.cast_mul, Real.log_mul (by positivity) (by exact_mod_cast (List.prod_pos fun p hp => hl1 p hp).ne'),
          log_list_prod l hl1]
        exact add_le_add hlq hPS
      have hg := linear_progression_error_bound_plain hGRH (N := N) (d := q * l.prod) (r := N)
        hodd hcop hN42 (hlogd.trans hRN)
      rw [progressionRem_linear_eq]
      refine hg.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
      exact add_le_add (max_le_max le_rfl (mul_le_mul_of_nonneg_left hlogd (by norm_num))) le_rfl)
  have h2 := Ea_sublist_le (F := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hsub H.prob.1 ε K []
  rw [Ea_one_eq_M ε K L] at h2
  exact (abs_Ex_le _ H.probN.1 ε K []).trans
    (h1.trans (mul_le_mul_of_nonneg_left h2 (errC_nonneg N _)))

/-! ## Combined statements -/

/-- Cost and support hypotheses: costs nonincreasing, at most `K`, and `log p ≤ a c + b(p)`
with `a K + Σ b ≤ R`. -/
structure CostHyp (L : List PItem) (a R : ℝ) (b : PItem → ℝ) (K : ℤ) : Prop where
  a_nonneg : 0 ≤ a
  b_nonneg : ∀ y ∈ L, 0 ≤ b y
  anti : CostAnti L
  log_le : ∀ y ∈ L, ∀ c ∈ y.x.parts, Real.log y.p ≤ a * c.1 + b y
  K_nonneg : 0 ≤ K
  cost_le : ∀ y ∈ L, ∀ c ∈ y.x.parts, (c.1 : ℤ) ≤ K
  R_ge : a * K + (L.map b).sum ≤ R

theorem ord_lower_gen (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (H : ItemHyp N Zs L) {a R : ℝ} {b : PItem → ℝ} {K : ℤ} (C : CostHyp L a R b K)
    (hN42 : 4283 / 100 ≤ Real.log N) (hRN : R ≤ Real.log N) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N Zs * (1 - tabs L false K.toNat) -
        errC N R * M false K (L.map (scale (uw 0))) ≤ sievedVonMangoldt .linear N Zs := by
  have h1 := lower_W .linear H K
  have h2 := (mass_delN H K).2
  have hr := rem_bound hGRH H C.a_nonneg b C.b_nonneg C.anti C.log_le 1 odd_one
    (Nat.coprime_one_right N) (lq := 0) (by simp) hN42
    (by linarith) false K C.K_nonneg C.cost_le C.R_ge
  simp only [one_mul, zero_add] at hr
  have hX : 0 ≤ modeVolumeX .linear (N : ℝ) := div_nonneg (Nat.cast_nonneg N) (by norm_num [modeNormConst])
  have := mul_le_mul_of_nonneg_left h2 hX
  have := neg_abs_le (Ex (fun acc => progressionRem .linear N acc.prod) false K (delN N L) [])
  nlinarith

theorem ord_upper_gen (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (heven : Even N) (H : ItemHyp N Zs L) {a R : ℝ} {b : PItem → ℝ} {K : ℤ}
    (C : CostHyp L a R b K) (hN42 : 4283 / 100 ≤ Real.log N) {q : ℕ} (hq : q.Prime)
    (hqN : ¬ q ∣ N) (hqZ : Zs < q) {lq : ℝ} (hlq : Real.log q ≤ lq) (hRN : lq + R ≤ Real.log N) :
    sievedVonMangoldtDvd .linear N Zs q ≤
      modeVolumeX .linear (N : ℝ) / (Nat.totient q : ℝ) * sieveVolume N Zs *
          (1 + tabs L true K.toNat) +
        errC N (lq + R) * M true K (L.map (scale (uw 0))) := by
  have hcopq : ∀ y ∈ delN N L, Nat.Coprime q y.p := fun y hy => by
    obtain ⟨hyL, hyN⟩ := mem_delN.1 hy
    have hp := (H.prime y hyL).1
    have hyZ := (H.cover y.p hp hyN).2 (List.mem_map_of_mem hyL)
    refine (Nat.coprime_primes hq hp).2 fun h => ?_
    rw [h] at hqZ; linarith
  have hodd : Odd q := hq.odd_of_ne_two fun h => hqN (h ▸ even_iff_two_dvd.1 heven)
  have h1 := upper_W .linear H q hcopq K
  have h2 := (mass_delN H K).1
  have hr := rem_bound hGRH H C.a_nonneg b C.b_nonneg C.anti C.log_le q hodd
    ((Nat.Prime.coprime_iff_not_dvd hq).2 hqN).symm hlq hN42 hRN true K C.K_nonneg
    C.cost_le C.R_ge
  have hX : 0 ≤ modeVolumeX .linear (N : ℝ) / (Nat.totient q : ℝ) :=
    div_nonneg (div_nonneg (Nat.cast_nonneg N) (by norm_num [modeNormConst])) (Nat.cast_nonneg _)
  have := mul_le_mul_of_nonneg_left h2 hX
  have := le_abs_self (Ex (fun acc => progressionRem .linear N (q * acc.prod)) true K (delN N L) [])
  nlinarith

/-- Sum over a finite set of primes `q ∤ N`, `Zs < q`, `log q ≤ lq` (one q-bin). -/
theorem ord_upper_sum_gen (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (heven : Even N) (H : ItemHyp N Zs L) {a R : ℝ} {b : PItem → ℝ} {K : ℤ}
    (C : CostHyp L a R b K) (hN42 : 4283 / 100 ≤ Real.log N) (Q : Finset ℕ) {lq : ℝ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ N ∧ Zs < q ∧ Real.log q ≤ lq) (hRN : lq + R ≤ Real.log N) :
    ∑ q ∈ Q, sievedVonMangoldtDvd .linear N Zs q ≤
      (∑ q ∈ Q, 1 / (Nat.totient q : ℝ)) * modeVolumeX .linear (N : ℝ) * sieveVolume N Zs *
          (1 + tabs L true K.toNat) +
        (Q.card : ℝ) * errC N (lq + R) * M true K (L.map (scale (uw 0))) := by
  refine (Finset.sum_le_sum fun q hq => ord_upper_gen hGRH heven H C hN42 (hQ q hq).1
    (hQ q hq).2.1 (hQ q hq).2.2.1 (hQ q hq).2.2.2 hRN).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    ring
  · ring

end ChenRay.Errors
