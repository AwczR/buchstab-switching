import ChenRay.Errors.RealItems

/-!
# A lower bound for the sieve volume of a segment

`sieveVolume N Zs = V_N` is the product of `1 - 1/(p-1)` over the odd primes `p < z`, `p ∤ N`.
Dropping the condition `p ∤ N` lowers it, and the full product is `e(n) · Π_{js} (1 - 1/(p-1))`
(labels telescope to the last label coordinate `e(n) = endpoint (gOf (primesDesc z)) n`). With
`t ≤ e(n)` (`t0_ge_chk`) and a rational `vs` below the small-prime product (a kernel check):

* `sieveVolume_ge`: `t · vs ≤ sieveVolume N Zs`.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels BuchstabSwitchingK2.FiniteSlabs
  Real

lemma V_sublist_le {l' l : List Item} (h : l'.Sublist l) (hv : ∀ x ∈ l, x.Valid) :
    V l ≤ V l' := by
  induction h with
  | slnil => exact le_rfl
  | @cons l₁ l₂ x _ ih =>
    have hx := hv x (by simp)
    have hl : ∀ y ∈ l₂, y.Valid := fun y hy => hv y (by simp [hy])
    have hg0 : 0 ≤ x.g := psum_nonneg hx.nonneg
    have := V_nonneg hl
    simp only [V]
    nlinarith [ih hl, hx.g_le]
  | @cons_cons l₁ l₂ x _ ih =>
    have hx := hv x (by simp)
    have hl : ∀ y ∈ l₂, y.Valid := fun y hy => hv y (by simp [hy])
    simp only [V]
    exact mul_le_mul_of_nonneg_left (ih hl) (by linarith [hx.g_le])

lemma endpoint_eq_prod (ps : List ℕ) : ∀ m ≤ ps.length,
    endpoint (gOf ps) m = ((ps.take m).map fun p => 1 - gR p).prod
  | 0, _ => by simp
  | m + 1, hm => by
    have hm' : m < ps.length := by omega
    rw [endpoint_succ, endpoint_eq_prod ps m (by omega), List.take_add_one,
      List.getElem?_eq_getElem hm']
    simp [gOf, hm', gR]

theorem sieveVolume_ge {N : ℕ} (heven : Even N) {z : ℝ} {Z : ℕ} {js : List (ℕ × ℕ)} {Zs : ℝ}
    (hz : exp 20 ≤ z) (hZ : 0 < Z) (hZp : Z + 2 ≤ 3001) (hjs : SmallJs js)
    (hZs : ∀ r : ℕ, (r : ℝ) ≤ Zs ↔ (r : ℝ) < z) {t : ℝ}
    (ht : t ≤ endpoint (gOf (primesDesc z)) (primesDesc z).length) (ht0 : 0 ≤ t) {vs : ℚ}
    (hvs : vs ≤ (js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod) :
    t * vs ≤ sieveVolume N Zs := by
  have H := itemHyp_real (N := N) heven hz hZ hZp hjs hZs
  set L := realPItems z Z js
  have hval := scale_gR_valid H
  rw [← V_delN H]
  refine le_trans ?_ (V_sublist_le ((delN_sublist N L).map _) fun x hx => (hval x hx).1)
  have hend := endpoint_eq_prod (primesDesc z) _ le_rfl
  rw [List.take_length] at hend
  rw [V_scale L H.prob.2, realP_map_p, List.map_append, List.prod_append, ← hend]
  -- the small primes
  have hsm : (((js.map Prod.snd).reverse).map fun p => 1 - gR p).prod =
      (((js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod : ℚ) : ℝ) := by
    rw [List.map_reverse, List.prod_reverse, List.map_map, Rat.cast_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun jp hjp => ?_
    have h3 : (3 : ℝ) ≤ jp.2 := by
      have := ((hjs.mem jp.2).1 (List.mem_map_of_mem hjp)).2.1
      exact_mod_cast this
    have hne : (jp.2 : ℝ) - 1 ≠ 0 := by linarith
    simp only [Function.comp, gR]
    push_cast
    rw [eq_div_iff hne, sub_mul, one_div, inv_mul_cancel₀ hne]
    ring
  rw [hsm]
  have hP0 : (0 : ℝ) ≤ (((js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod : ℚ) : ℝ) := by
    rw [← hsm]
    apply List.prod_nonneg
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    have h3 : (3 : ℝ) ≤ p := by
      have := ((hjs.mem p).1 (List.mem_reverse.1 hp)).2.1
      exact_mod_cast this
    have := (gR_bounds (p := p) (by exact_mod_cast h3)).2
    linarith
  have hvsR : (vs : ℝ) ≤ (((js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod : ℚ) : ℝ) := by
    exact_mod_cast hvs
  calc t * vs ≤ t * (((js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hvsR ht0
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hP0

end ChenRay.Errors
