import ChenRay.Errors.RealItems

/-!
# The ordinary side of a ray segment

For the real items `L = realPItems z Z js` of a segment:

* `seg_tab_bound`: the exact DP tables of `segItems` (`= L.map (scale g)`) are at most the
  final packed slots `/ 2^s` (the table form of `seg_mass_bound`, same hypotheses);
* `ord_lower_real`: `X V_N (1 - T⁻) - E(R) · M⁻ ≤ sievedVonMangoldt .linear N Zs`;
* `ord_upper_real`: `sievedVonMangoldtDvd .linear N Zs q ≤ X/φ(q) V_N (1 + T⁺) + E(lq + R) · M⁺`;
* `ord_upper_sum_real`: the sum over a finite set of such `q` (one q-bin).

Here `X = modeVolumeX .linear N = N/2`, `V_N = sieveVolume N Zs`, `T±` any upper bounds of the
tables at `K.toNat` (e.g. from `seg_tab_bound`), `E(ℓ) = errC N ℓ =
√N (max (3127/500) ((43/80) ℓ) + log N/800)`, `M± = M ± K (L.map (scale (uw 0)))` (the σ = 0
count moment, bounded by the segment's `real_mom_bound`), and
`R ≥ a K + smallSlack a js`, `a = zl / (Z (1 - 1/2000))`.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

/-- The exact DP tables of the real items of a segment are bounded by a successful packed run. -/
theorem seg_tab_bound (n s b : ℕ) (hn : 1 ≤ n) (hs : s ≤ 96) (hb : b ≤ 96) {e : ℕ → ℝ} {Z N : ℕ}
    (H : WinHyp e Z N) (t0 : ℚ) (ht0 : (t0 : ℝ) ≤ e N) (js : List (ℕ × ℕ))
    (dsS dsC : List StepData) (msS msC : List StepMeta) (a : ℕ)
    (hS : smallsChk js dsS msS = true) (hC : cellsChk Z t0 (a + 1) dsC msC = true)
    (ha : (a : ℚ) / Z ≤ t0) (hmeta : metaOk n s (dsS ++ dsC) (msS ++ msC) = true) (Y : ℕ × ℕ)
    (hrun : run 96 n s b (dsS ++ dsC) (0, 0) = some Y) :
    ∀ k : ℕ, k < n →
      (segItems e Z N js).foldr Step (fun _ _ => 0) true k ≤ (slot 96 Y.1 k : ℝ) / 2 ^ s ∧
      (segItems e Z N js).foldr Step (fun _ _ => 0) false k ≤ (slot 96 Y.2 k : ℝ) / 2 ^ s := by
  obtain ⟨hFS, hlS, h3⟩ := smalls_forall₂ js dsS msS hS
  obtain ⟨hFC, hlC, hZ⟩ := cells_forall₂ H ht0 (a + 1) dsC msC (by omega) hC
  rw [Nat.add_sub_cancel] at hFC
  have hF : List.Forall₂ (fun (dm : StepData × StepMeta) R => MetaReal dm.1 dm.2 R)
      ((dsS ++ dsC).zip (msS ++ msC)) (smallRs js ++ cellRs e Z N a dsC.length) := by
    rw [List.zip_append hlS]
    exact List.rel_append hFS hFC
  have hD := forall₂_dom n s _ _ _ hmeta hF
  have hle := run_sound_zero n s b hn hs hb hD Y hrun
  rw [List.foldl_append, foldl_smallRs] at hle
  set T1 := (smallItems js).foldr Step (fun _ _ => 0) with hT1
  have hval := smallItems_valid js h3
  have hT1n : ∀ ε k, 0 ≤ T1 ε k := foldr_nonneg_valid (fun _ _ => le_rfl) _ hval
  have haR : (a : ℝ) / Z ≤ e N := by
    refine le_trans ?_ ht0
    have := (Rat.cast_le (K := ℝ)).2 ha; push_cast at this; exact this
  have hid := cellsOp_id_low H haR a le_rfl
  have hcells : (cellRs e Z N a dsC.length).foldl (fun T R => R T) T1 = cellsOp e Z N Z T1 := by
    have := foldl_cellRs (e := e) (Z := Z) N a dsC.length T1
    rw [hid, id] at this
    rw [this]; congr 1; omega
  rw [hcells, ← fold_pieces_eq_cellsOp H le_rfl N le_rfl T1] at hle
  have href := refines_labels H N le_rfl
  have hTLe := foldr_le_of_refines hT1n href
  have hfold : (segItems e Z N js).foldr Step (fun _ _ => 0) = (labelList e Z N).foldr Step T1 := by
    simp [segItems, List.foldr_append, hT1]
  rw [hfold]
  intro k hk
  have u1 := (hTLe true k).trans (hle true k hk)
  have u2 := (hTLe false k).trans (hle false k hk)
  simp only [↓reduceIte, Bool.false_eq_true] at u1 u2
  exact ⟨u1, u2⟩

/-- The standing hypotheses on a segment's real items (all but the GRH and `N`-dependent ones). -/
structure SegHyp (z : ℝ) (Z : ℕ) (js : List (ℕ × ℕ)) (zl t : ℝ) (K : ℤ) (R : ℝ) : Prop where
  z_ge : exp 20 ≤ z
  z_le : z ≤ exp 54
  Z_pos : 0 < Z
  Z_le : Z + 2 ≤ 3001
  zl_ge : Real.log z ≤ zl
  js_eq : SmallJs js
  js_sorted : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) js
  t_le : t ≤ endpoint (gOf (primesDesc z)) (primesDesc z).length
  js_le : ∀ jp ∈ js, ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * (t * Z)
  js_Z : ∀ jp ∈ js, jp.1 ≤ Z + 1
  K_ge : (Z : ℤ) + 1 ≤ K
  R_ge : zl / (Z * (1 - 1 / 2000)) * K + smallSlack (zl / (Z * (1 - 1 / 2000))) js ≤ R

lemma tabs_real {z : ℝ} {Z : ℕ} {js : List (ℕ × ℕ)} (hZ : 0 < Z) (hZp : Z + 2 ≤ 3001) :
    tabs (realPItems z Z js) =
      (segItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length js).foldr Step
        (fun _ _ => 0) := by
  unfold tabs; rw [scale_real hZ hZp]

lemma X_nonneg (N : ℕ) : 0 ≤ modeVolumeX .linear (N : ℝ) :=
  div_nonneg (Nat.cast_nonneg N) (by norm_num [modeNormConst])

lemma sieveVolume_nonneg_of_even {N : ℕ} (heven : Even N) (Zs : ℝ) : 0 ≤ sieveVolume N Zs :=
  (sieveVolume_pos_of_even heven Zs).le

theorem ord_lower_real (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) {z : ℝ} {Z : ℕ} {js : List (ℕ × ℕ)} {zl t R : ℝ} {K : ℤ}
    (S : SegHyp z Z js zl t K R) {N : ℕ} (heven : Even N) {Zs : ℝ}
    (hZs : ∀ r : ℕ, (r : ℝ) ≤ Zs ↔ (r : ℝ) < z)
    (hN42 : 4283 / 100 ≤ Real.log N) (hRN : R ≤ Real.log N) {Tm : ℝ}
    (hTm : (segItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length js).foldr Step
      (fun _ _ => 0) false K.toNat ≤ Tm) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N Zs * (1 - Tm) -
        errC N R * M false K ((realPItems z Z js).map (scale (uw 0))) ≤
      sievedVonMangoldt .linear N Zs := by
  have H := itemHyp_real heven S.z_ge S.Z_pos S.Z_le S.js_eq hZs
  have C := costHyp_real hL S.z_ge S.z_le S.Z_pos S.Z_le S.zl_ge S.js_eq S.js_sorted S.t_le
    S.js_le S.js_Z S.K_ge S.R_ge
  have h := ord_lower_gen hGRH H C hN42 hRN
  rw [tabs_real S.Z_pos S.Z_le] at h
  have hXV := mul_nonneg (X_nonneg N) (sieveVolume_nonneg_of_even heven Zs)
  nlinarith

theorem ord_upper_real (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) {z : ℝ} {Z : ℕ} {js : List (ℕ × ℕ)} {zl t R : ℝ} {K : ℤ}
    (S : SegHyp z Z js zl t K R) {N : ℕ} (heven : Even N) {Zs : ℝ}
    (hZs : ∀ r : ℕ, (r : ℝ) ≤ Zs ↔ (r : ℝ) < z)
    (hN42 : 4283 / 100 ≤ Real.log N) {Tp : ℝ}
    (hTp : (segItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length js).foldr Step
      (fun _ _ => 0) true K.toNat ≤ Tp)
    {q : ℕ} (hq : q.Prime) (hqN : ¬ q ∣ N) (hqZ : Zs < q) {lq : ℝ} (hlq : Real.log q ≤ lq)
    (hRN : lq + R ≤ Real.log N) :
    sievedVonMangoldtDvd .linear N Zs q ≤
      modeVolumeX .linear (N : ℝ) / (Nat.totient q : ℝ) * sieveVolume N Zs * (1 + Tp) +
        errC N (lq + R) * M true K ((realPItems z Z js).map (scale (uw 0))) := by
  have H := itemHyp_real heven S.z_ge S.Z_pos S.Z_le S.js_eq hZs
  have C := costHyp_real hL S.z_ge S.z_le S.Z_pos S.Z_le S.zl_ge S.js_eq S.js_sorted S.t_le
    S.js_le S.js_Z S.K_ge S.R_ge
  have h := ord_upper_gen hGRH heven H C hN42 hq hqN hqZ hlq hRN
  rw [tabs_real S.Z_pos S.Z_le] at h
  have hXV := mul_nonneg (div_nonneg (X_nonneg N) (Nat.cast_nonneg (Nat.totient q)))
    (sieveVolume_nonneg_of_even heven Zs)
  nlinarith

theorem ord_upper_sum_real (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) {z : ℝ} {Z : ℕ} {js : List (ℕ × ℕ)} {zl t R : ℝ} {K : ℤ}
    (S : SegHyp z Z js zl t K R) {N : ℕ} (heven : Even N) {Zs : ℝ}
    (hZs : ∀ r : ℕ, (r : ℝ) ≤ Zs ↔ (r : ℝ) < z)
    (hN42 : 4283 / 100 ≤ Real.log N) {Tp : ℝ}
    (hTp : (segItems (endpoint (gOf (primesDesc z))) Z (primesDesc z).length js).foldr Step
      (fun _ _ => 0) true K.toNat ≤ Tp)
    (Q : Finset ℕ) {lq : ℝ} (hQ : ∀ q ∈ Q, q.Prime ∧ ¬ q ∣ N ∧ Zs < q ∧ Real.log q ≤ lq)
    (hRN : lq + R ≤ Real.log N) :
    ∑ q ∈ Q, sievedVonMangoldtDvd .linear N Zs q ≤
      (∑ q ∈ Q, 1 / (Nat.totient q : ℝ)) * modeVolumeX .linear (N : ℝ) * sieveVolume N Zs *
          (1 + Tp) +
        (Q.card : ℝ) * errC N (lq + R) * M true K ((realPItems z Z js).map (scale (uw 0))) := by
  have H := itemHyp_real heven S.z_ge S.Z_pos S.Z_le S.js_eq hZs
  have C := costHyp_real hL S.z_ge S.z_le S.Z_pos S.Z_le S.zl_ge S.js_eq S.js_sorted S.t_le
    S.js_le S.js_Z S.K_ge S.R_ge
  have h := ord_upper_sum_gen hGRH heven H C hN42 Q hQ hRN
  rw [tabs_real S.Z_pos S.Z_le] at h
  have hS : 0 ≤ ∑ q ∈ Q, 1 / (Nat.totient q : ℝ) :=
    Finset.sum_nonneg fun q _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hXV := mul_nonneg (mul_nonneg hS (X_nonneg N)) (sieveVolume_nonneg_of_even heven Zs)
  nlinarith

/-- `Zs = ⌈z⌉₊ - 1` satisfies the level condition. -/
lemma Zs_ceil {z : ℝ} (hz : 0 < z) : ∀ r : ℕ, (r : ℝ) ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ) ↔ (r : ℝ) < z := by
  intro r
  have h1 : 0 < ⌈z⌉₊ := Nat.ceil_pos.2 hz
  rw [Nat.cast_le, ← Nat.lt_ceil]
  omega

end ChenRay.Errors
