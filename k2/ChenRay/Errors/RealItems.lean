import ChenRay.Errors.Sieve
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The real items of a segment satisfy the hypotheses of the ordinary sieve

`L = realPItems z Z js` with `js.map Prod.snd` the odd primes `≤ 3000` (`SmallJs`):

* `itemHyp_real`: `ItemHyp N Zs L` for even `N` and any `Zs` with `r ≤ Zs ↔ r < z` on naturals
  (probabilities, distinct odd primes, the primes of `L` are exactly the odd primes `< z`);
* `scale_real`: `L.map (scale g) = segItems …` (the items of the packed mass data), so
  `tabs L` is the exact table that `seg_tab_bound` bounds;
* `costHyp_real`: the cost hypotheses with `a = zl / (Z (1-η))`, `b = 0` on labels (by
  `LabelPremise`) and `b = max 0 (log p - a j)` on small primes, any `K ≥ Z + 1`.
-/

namespace ChenRay.Errors

/-- The small primes of `js` are exactly the odd primes `≤ 3000`, each once (follows from
`js.map Prod.snd = oddPrimes3000`, `mem_oddPrimes3000`, `oddPrimesTo_nodup`). -/
structure SmallJs (js : List (ℕ × ℕ)) : Prop where
  mem : ∀ p, p ∈ js.map Prod.snd ↔ p.Prime ∧ 3 ≤ p ∧ p ≤ 3000
  nodup : (js.map Prod.snd).Nodup

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels Real

section Labels

variable {ps : List ℕ} {Z : ℕ}

lemma labelP_p {i : ℕ} (hi : i < ps.length) : (labelP ps Z i).p = ps[i] := by
  simp [labelP, List.getD, hi]

lemma label_common (h3 : ∀ p ∈ ps, 3 ≤ p) {i : ℕ} (hi : i < ps.length) :
    gR ps[i] = 1 - endpoint (gOf ps) (i + 1) / endpoint (gOf ps) i ∧
      0 < 1 - endpoint (gOf ps) (i + 1) / endpoint (gOf ps) i := by
  have hg := g_endpoint ps h3 hi
  have hp3 : (3 : ℝ) ≤ ps[i] := by exact_mod_cast h3 _ (List.getElem_mem hi)
  refine ⟨by rw [hg]; rfl, by rw [hg]; apply div_pos one_pos; linarith⟩

/-- Cost range, probabilities and mass form of a label. -/
theorem label_facts (hZ : 0 < Z) (H : WinHyp (endpoint (gOf ps)) Z ps.length)
    (h3 : ∀ p ∈ ps, 3 ≤ p) {i : ℕ} (hi : i < ps.length) :
    (∀ c ∈ (labelP ps Z i).x.parts, cl (endpoint (gOf ps)) Z i ≤ c.1 ∧
        c.1 ≤ ct (endpoint (gOf ps)) Z i ∧ 0 ≤ c.2) ∧
      psum Prod.snd (labelP ps Z i).x.parts = 1 ∧
      scale gR (labelP ps Z i) = labelItem (endpoint (gOf ps)) Z i := by
  set e := endpoint (gOf ps) with he
  obtain ⟨hgR, hg0⟩ := label_common h3 hi
  rw [← he] at hgR hg0
  have hgetD : ps.getD i 0 = ps[i] := by simp [List.getD, hi]
  have he1 : 0 ≤ e (i + 1) := (H.pos (i + 1) (by omega)).le
  have hcl := e_lt_cl H hi
  have hclct := cl_le_ct H hi
  unfold labelP labelItem scale
  simp only [hgetD, ← he]
  by_cases hs : ct e Z i = cl e Z i
  · simp only [hs, ↓reduceIte, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, psum_cons, psum_nil, det, mul_one, hgR]
    exact ⟨⟨le_rfl, le_rfl, zero_le_one⟩, by norm_num, trivial⟩
  · simp only [hs, ↓reduceIte, List.map_cons, List.map_nil]
    have hs' : ct e Z i = cl e Z i + 1 := by have := H.width i hi; omega
    have hb2 : ((cl e Z i : ℕ) : ℝ) / Z ≤ e i := by
      have := ctm1_lt_e H hi.le
      rw [hs', Nat.add_sub_cancel] at this; exact this.le
    have hbpos : (0 : ℝ) < ((cl e Z i : ℕ) : ℝ) / Z := he1.trans_lt hcl
    have hei := H.pos i hi.le
    have hclR : (0 : ℝ) < cl e Z i := by exact_mod_cast cl_pos (e := e) (Z := Z) i
    have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
    have hX1 : 0 ≤ 1 - e (i + 1) / ((cl e Z i : ℝ) / Z) := by
      rw [sub_nonneg, div_le_one hbpos]; exact hcl.le
    have hX2 : 0 ≤ (1 - ((cl e Z i : ℝ) / Z) / e i) * (e (i + 1) / ((cl e Z i : ℝ) / Z)) := by
      apply mul_nonneg
      · rw [sub_nonneg, div_le_one hei]; exact hb2
      · exact div_nonneg he1 hbpos.le
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨le_rfl, hclct, div_nonneg hX1 hg0.le⟩
      · exact ⟨by omega, by omega, div_nonneg hX2 hg0.le⟩
    · simp only [psum_cons, psum_nil, add_zero]
      rw [← add_div, div_eq_one_iff_eq hg0.ne']
      field_simp
      ring
    · simp only [straddle, hgR, Item.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true]
      constructor
      · exact mul_div_cancel₀ _ hg0.ne'
      · rw [mul_div_cancel₀ _ hg0.ne']
        ring

end Labels

/-! ## The list of a segment -/

section Real

variable {z : ℝ} {Z : ℕ} {js : List (ℕ × ℕ)}

lemma three_thousand_lt_exp20 : (3001 : ℝ) < exp 20 := by
  have h1 := Real.exp_one_gt_d9
  have h2 : exp 20 = exp 1 ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (3001 : ℝ) < 2.7182818283 ^ 20 := by norm_num
    _ ≤ exp 1 ^ 20 := pow_le_pow_left₀ (by norm_num) h1.le 20

lemma realP_map_p (js : List (ℕ × ℕ)) :
    (realPItems z Z js).map PItem.p = primesDesc z ++ (js.map Prod.snd).reverse := by
  unfold realPItems
  rw [List.map_append, List.map_map, List.map_reverse, List.map_map]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp]
    exact labelP_p (by simpa using h1)

lemma mem_primesDesc {p : ℕ} : p ∈ primesDesc z ↔ p.Prime ∧ 3001 ≤ p ∧ (p : ℝ) < z := by
  simp only [primesDesc, List.mem_reverse, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Nat.lt_ceil]
  tauto

lemma primesDesc_three (z : ℝ) : ∀ p ∈ primesDesc z, 3 ≤ p := fun p hp => by
  have := primesDesc_ge z p hp; omega

/-- The real items of a segment satisfy `ItemHyp`. -/
theorem itemHyp_real {N : ℕ} (heven : Even N) {Zs : ℝ} (hz : exp 20 ≤ z) (hZ : 0 < Z)
    (hZp : Z + 2 ≤ 3001) (hjs : SmallJs js)
    (hZs : ∀ r : ℕ, (r : ℝ) ≤ Zs ↔ (r : ℝ) < z) : ItemHyp N Zs (realPItems z Z js) := by
  set ps := primesDesc z with hps
  have h3 := primesDesc_three z
  have H := winHyp_primes ps hZ fun p hp => by have := primesDesc_ge z p hp; omega
  have hmem : ∀ p, p ∈ (realPItems z Z js).map PItem.p ↔ p.Prime ∧ 3 ≤ p ∧ (p : ℝ) < z := by
    intro p
    rw [realP_map_p, List.mem_append, List.mem_reverse, hjs.mem, mem_primesDesc]
    have hz3 := three_thousand_lt_exp20.trans_le hz
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, by omega, h3⟩
      · refine ⟨h1, h2, lt_of_le_of_lt ?_ hz3⟩
        exact_mod_cast (show p ≤ 3001 by omega)
    · rintro ⟨h1, h2, h3⟩
      by_cases hp : 3001 ≤ p
      · exact Or.inl ⟨h1, hp, h3⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro y hy c hc
    simp only [realPItems, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨jp, -, rfl⟩
    · exact ((label_facts hZ H h3 hi).1 c hc).2.2
    · simp [smallP] at hc; rw [hc]; norm_num
  · intro y hy
    simp only [realPItems, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨jp, -, rfl⟩
    · exact (label_facts hZ H h3 hi).2.1
    · simp [smallP]
  · intro y hy
    have := (hmem y.p).1 (List.mem_map_of_mem hy)
    exact ⟨this.1, this.2.1⟩
  · rw [realP_map_p]
    refine List.Nodup.append ?_ (List.nodup_reverse.2 hjs.nodup) ?_
    · exact List.nodup_reverse.2 ((List.nodup_range).filter _)
    · intro p hp1 hp2
      rw [List.mem_reverse, hjs.mem] at hp2
      have := primesDesc_ge z p hp1; omega
  · intro r hr hrN
    rw [hmem, hZs]
    have hr3 : 3 ≤ r := by
      have := hr.two_le
      by_contra h
      exact hrN (by rw [show r = 2 by omega]; exact even_iff_two_dvd.1 heven)
    tauto

/-- The masses of the real items are those of the packed data's items. -/
theorem scale_real (hZ : 0 < Z) (hZp : Z + 2 ≤ 3001) :
    (realPItems z Z js).map (scale gR) =
      segItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length js := by
  set ps := primesDesc z with hps
  have h3 := primesDesc_three z
  have H := winHyp_primes ps hZ fun p hp => by have := primesDesc_ge z p hp; omega
  unfold realPItems segItems labelList smallItems
  rw [List.map_append, List.map_map, List.map_reverse, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    exact (label_facts hZ H h3 (by simpa using hi)).2.2
  · congr 1
    refine List.map_congr_left fun jp _ => ?_
    simp [scale, smallP, det, gR]

/-! ## Costs -/

/-- Slack of the small primes: `Σ max(0, log p - a j)`. -/
noncomputable def smallSlack (a : ℝ) (js : List (ℕ × ℕ)) : ℝ :=
  (js.map fun jp => max 0 (Real.log jp.2 - a * jp.1)).sum

/-- The per-item slack: zero on labels, `max(0, log p - a j)` on small primes. -/
noncomputable def bSlack (a : ℝ) (y : PItem) : ℝ :=
  if y.p ≤ 3000 then max 0 (Real.log y.p - a * (y.x.parts.headD (0, 0)).1) else 0

/-- The cost hypotheses for the real items: `a = zl / (Z (1 - 1/2000))`, `K ≥ Z + 1`,
`a K + smallSlack a js ≤ R`; `js` ascending in `j`, every `j - 1 ≤ t Z` with `t ≤ e N`. -/
theorem costHyp_real (hL : LabelPremise) (hz1 : exp 20 ≤ z) (hz2 : z ≤ exp 54) (hZ : 0 < Z)
    (hZp : Z + 2 ≤ 3001) {zl : ℝ} (hzl : Real.log z ≤ zl)
    (hjs : SmallJs js)
    (hsort : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) js) {t : ℝ}
    (ht : t ≤ endpoint (gOf (primesDesc z)) (primesDesc z).length)
    (hjt : ∀ jp ∈ js, ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * (t * Z)) (hjZ : ∀ jp ∈ js, jp.1 ≤ Z + 1) {K : ℤ} (hK : (Z : ℤ) + 1 ≤ K) {R : ℝ}
    (hR : zl / (Z * (1 - 1 / 2000)) * K + smallSlack (zl / (Z * (1 - 1 / 2000))) js ≤ R) :
    CostHyp (realPItems z Z js) (zl / (Z * (1 - 1 / 2000))) R
      (bSlack (zl / (Z * (1 - 1 / 2000)))) K := by
  set ps := primesDesc z with hps
  set e := endpoint (gOf ps) with he
  set a := zl / (Z * (1 - 1 / 2000)) with ha
  have h3 := primesDesc_three z
  have H := winHyp_primes ps hZ fun p hp => by have := primesDesc_ge z p hp; omega
  have hZR : (0 : ℝ) < Z := by exact_mod_cast hZ
  have hlogz : 20 ≤ Real.log z := by
    rw [← Real.log_exp 20]; exact Real.log_le_log (exp_pos _) hz1
  have hzl0 : 0 ≤ zl := by linarith
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hadm : Admissible (gOf ps) :=
    ⟨fun j => (gOf_bounds ps h3 j).1, fun j => (gOf_bounds ps h3 j).2⟩
  have hanti := endpoint_antitone hadm
  rw [← he] at hanti
  -- small primes: `j ≤ 2 cl i + 1` for every label `i`
  have hjcl : ∀ jp ∈ js, ∀ i < ps.length, jp.1 ≤ 2 * cl e Z i + 1 := by
    intro jp hjp i hi
    have h1 : ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * (e (i + 1) * Z) :=
      (hjt jp hjp).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ht.trans (hanti (by omega))) hZR.le) (by norm_num))
    have h2 := Nat.lt_floor_add_one (e (i + 1) * Z)
    have h3 : ((jp.1 - 1 : ℕ) : ℝ) < 2 * ((⌊e (i + 1) * Z⌋₊ : ℝ) + 1) := by linarith
    have h4 : jp.1 - 1 < 2 * (⌊e (i + 1) * Z⌋₊ + 1) := by exact_mod_cast h3
    unfold cl; omega
  have hmemL : ∀ y ∈ realPItems z Z js,
      (∃ i < ps.length, y = labelP ps Z i) ∨ (∃ jp ∈ js, y = smallP jp) := by
    intro y hy
    simp only [realPItems, List.mem_append, List.mem_map, List.mem_range, List.mem_reverse] at hy
    rcases hy with ⟨i, hi, rfl⟩ | ⟨jp, hjp, rfl⟩
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨jp, hjp, rfl⟩
  have hsmall : ∀ jp ∈ js, jp.2 ≤ 3000 ∧ 3 ≤ jp.2 := fun jp hjp => by
    have := (hjs.mem jp.2).1 (List.mem_map_of_mem hjp)
    exact ⟨this.2.2, this.2.1⟩
  have hbl : ∀ i < ps.length, bSlack a (labelP ps Z i) = 0 := fun i hi => by
    unfold bSlack; rw [labelP_p hi]
    have := primesDesc_ge z _ (List.getElem_mem hi)
    simp only [show ¬ ps[i] ≤ 3000 by omega, ↓reduceIte]
  refine ⟨ha0, ?_, ?_, ?_, by omega, ?_, ?_⟩
  · intro y hy
    unfold bSlack; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  · -- costs nonincreasing
    unfold CostAnti realPItems
    rw [List.pairwise_append, List.pairwise_map, List.pairwise_reverse, List.pairwise_map]
    refine ⟨List.pairwise_lt_range.imp_of_mem fun {i j} hi hj hij => ?_, ?_, ?_⟩
    · rw [List.mem_range] at hi hj
      intro c hc c' hc'
      have h1 := (label_facts hZ H h3 hi).1 c hc
      have h2 := (label_facts hZ H h3 hj).1 c' hc'
      rw [← he] at h1 h2
      have h4 : ct e Z j ≤ ct e Z (i + 1) := Nat.ceil_mono
        (mul_le_mul_of_nonneg_right (hanti (by omega)) hZR.le)
      have h5 : ct e Z (i + 1) ≤ cl e Z i := Nat.ceil_le_floor_add_one _
      omega
    · refine (List.isChain_iff_pairwise.1 hsort).imp fun {a' b'} hab => ?_
      intro c hc c' hc'
      simp only [smallP, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
      subst hc hc'; simp only; omega
    · intro y hy y' hy' c hc c' hc'
      rw [List.mem_map] at hy
      rw [List.mem_reverse, List.mem_map] at hy'
      obtain ⟨i, hi, rfl⟩ := hy
      obtain ⟨jp, hjp, rfl⟩ := hy'
      rw [List.mem_range] at hi
      simp only [smallP, List.mem_cons, List.not_mem_nil, or_false] at hc'
      subst hc'
      have h5 := ((label_facts hZ H h3 hi).1 c hc).1
      rw [← he] at h5
      have := hjcl jp hjp i hi
      omega
  · -- `log p ≤ a c + b`
    intro y hy c hc
    rcases hmemL y hy with ⟨i, hi, rfl⟩ | ⟨jp, hjp, rfl⟩
    · rw [hbl i hi, add_zero, labelP_p hi]
      have hlab := hL z hz1 hz2 i hi
      change (1 - 1 / 2000) * Real.log (ps[i] : ℝ) ≤ Real.log z * e (i + 1) at hlab
      have hcl := ((label_facts hZ H h3 hi).1 c hc).1
      have hc' : e (i + 1) < (c.1 : ℝ) / Z := (e_lt_cl H hi).trans_le
        (div_le_div_of_nonneg_right (by exact_mod_cast hcl) hZR.le)
      have he1 : 0 ≤ e (i + 1) := (H.pos (i + 1) (by omega)).le
      have : Real.log z * e (i + 1) ≤ zl * ((c.1 : ℝ) / Z) :=
        mul_le_mul hzl hc'.le he1 hzl0
      rw [ha, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h' := hlab.trans this
      rw [← mul_div_assoc, le_div_iff₀ hZR] at h'
      linarith
    · simp only [smallP, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      unfold bSlack
      simp only [smallP, (hsmall jp hjp).1, ↓reduceIte, List.headD_cons]
      linarith [le_max_right 0 (Real.log jp.2 - a * jp.1)]
  · intro y hy c hc
    rcases hmemL y hy with ⟨i, hi, rfl⟩ | ⟨jp, hjp, rfl⟩
    · have := ((label_facts hZ H h3 hi).1 c hc).2.1
      have := ct_le_Z H hi.le
      omega
    · simp only [smallP, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      have := hjZ jp hjp
      simp only; omega
  · refine le_trans (le_of_eq ?_) hR
    congr 1
    unfold realPItems smallSlack
    rw [List.map_append, List.sum_append, List.map_map, List.map_reverse, List.sum_reverse,
      List.map_map]
    have h0 : ((List.range ps.length).map (bSlack a ∘ labelP ps Z)).sum = 0 := by
      rw [List.sum_eq_zero]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hbl i (List.mem_range.1 hi)
    rw [h0, zero_add]
    congr 1
    refine List.map_congr_left fun jp hjp => ?_
    simp [bSlack, smallP, (hsmall jp hjp).1]

end Real

end ChenRay.Errors
