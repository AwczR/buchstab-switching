import ChenRay.Errors.OrdCertValidS
import ChenRay.Errors.OrdCertNet

/-!
# The scale-covariant certificate: validity, rational net, ordinary side

`valid_of_chkS` derives `toSeg.ValidS` from `basicChkS`, the table runs (`tabChk`, as for
`valid_of_chk`) and two moment runs (`momChkS`). `netChkS` evaluates
`lowerMain - halfMain - sqT - endT - errOrdS` through `u = exp(-L1/3024)`: with `ρ = m/3024`,
`exp(-(1/2 - ρ) L1) = u^(1512 - m)` and, per bin, `exp(-(1/2 - (j+1)/1512 - ρ_b) L1) = u^(n_b)`,
`n_b = 1512 - 2(j+1) - m_b`, nondecreasing along the bins (a fourth cursor `pw.drop n_b`).
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

namespace OSegQ

theorem valid_of_chkS (hL : LabelPremise) (D : OSegQ) {aLo E : ℚ} (hB : D.basicChkS aLo E = true)
    (hsort : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) D.js)
    (hjs : D.js.map Prod.snd = oddP3000) (ht0 : t0Chk (634 / 100000) D.t0 D.zl = true)
    {nM : ℕ} {YM : ℕ × ℕ}
    (hTab : ∀ z, exp 20 ≤ z → Real.log z ≤ D.zl → ∀ k < nM,
      D.toSeg.Tab z true k ≤ (slot 96 YM.1 k : ℝ) / 2 ^ 40 ∧
      D.toSeg.Tab z false k ≤ (slot 96 YM.2 k : ℝ) / 2 ^ 40)
    (hT : D.tabChk nM YM = true)
    {zlb zlt αb αt : ℚ} {nb Wb nt Wt : ℕ} {Yb Yt : ℕ × ℕ} (hzlb : D.zl ≤ zlb) (hzlt : D.zl ≤ zlt)
    (hMb : MomRun D.Z D.js zlb αb nb Wb Yb) (hMt : MomRun D.Z D.js zlt αt nt Wt Yt)
    (hM : D.momChkS nb Wb Yb nt Wt Yt αb αt = true) : D.toSeg.ValidS := by
  unfold basicChkS at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hZeq, hZpos⟩, hZle⟩, hjle⟩, ht0p⟩, hvsp⟩, hvsle⟩, hL1⟩, hzlo⟩, hzhi⟩,
    hKlo⟩, hRlo⟩, hRr⟩, hbinsj⟩, hbins⟩, haLo0⟩, haLo⟩, hslack⟩ := hB
  unfold tabChk at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hT
  obtain ⟨⟨hKn, hTm⟩, hTb⟩ := hT
  unfold momChkS at hM
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hM
  obtain ⟨⟨⟨⟨⟨⟨hαb0, hαb⟩, hαt⟩, hKb⟩, hKt⟩, hMlo⟩, hMbins⟩ := hM
  have hαbR : (αb : ℝ) * (4536 * (1 - 1 / 2000)) ≤ D.L1 := by
    have := (Rat.cast_le (K := ℝ)).2 hαb; push_cast at this; exact this
  have hbinsD : ∀ c ∈ D.bins, D.binChkS c = true := hbins
  have hc0 : OrdSeg.c0 = (4536 * (1 - 1 / 2000) : ℝ) := rfl
  have hc0p : (0 : ℝ) < 4536 * (1 - 1 / 2000) := by norm_num
  have hjsle : ∀ jp ∈ D.toSeg.js, ((jp.1 - 1 : ℕ) : ℝ) ≤ 2 * (D.toSeg.t0 * D.toSeg.Z) := by
    intro jp hjp
    have := (hjle jp hjp).1
    show (((jp.1 - 1 : ℕ) : ℚ) : ℝ) ≤ 2 * ((D.t0 : ℝ) * (D.Z : ℝ))
    exact_mod_cast this
  have hTm' : ∀ z, exp 20 ≤ z → Real.log z ≤ D.toSeg.zl →
      D.toSeg.Tab z false D.toSeg.Klo.toNat ≤ D.toSeg.Tm := by
    intro z hz1 hz2
    show D.toSeg.Tab z false ((D.Klo : ℤ).toNat) ≤ (D.Tm : ℝ)
    rw [Int.toNat_natCast]
    refine (hTab z hz1 hz2 D.Klo hKn).2.trans ?_
    have : (((slot 96 YM.2 D.Klo : ℚ) / 2 ^ 40 : ℚ) : ℝ) ≤ (D.Tm : ℝ) := by exact_mod_cast hTm
    push_cast at this; exact this
  have hbj : D.toSeg.bins.map OBin.j = List.range' D.toSeg.jlo (D.toSeg.Yc - D.toSeg.jlo) := by
    show (D.bins.map OBinQ.toOBin).map OBin.j = _
    rw [List.map_map]; exact hbinsj
  have hmom := fun z hz1 hzlo hzhi ε K hKb' hKt' =>
    mom_interp_le (D := D) hL hZpos hZle (z := z) hz1 hzlo hzhi hαb0 hαbR hαt hzlb hzlt hMb hMt ε K
      hKb' hKt'
  refine ⟨⟨hZeq, hZpos, hZle, smallJs_of_eq hjs, hsort, hjsle, fun jp hjp => (hjle jp hjp).2, ht0,
    ht0p, hvsp, hvsle, ?_, ?_, ?_, ?_, hTm', hbj, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := (Rat.cast_le (K := ℝ)).2 hL1; push_cast at h; exact h
  · show (20 : ℝ) ≤ (D.Z : ℝ) * (D.L1 : ℝ) / 4536; exact_mod_cast hzlo
  · show (D.Z : ℝ) * ((D.Λ : ℝ) * (D.L1 : ℝ)) / 4536 ≤ (D.zl : ℝ); exact_mod_cast hzhi
  · show (D.Z : ℤ) + 1 ≤ (D.Klo : ℤ); exact_mod_cast hKlo
  rotate_left 3
  · show (((D.Klo : ℤ) : ℝ)) / OrdSeg.c0 ≤ (D.Rlo : ℝ)
    rw [hc0, div_le_iff₀ hc0p]
    have := (Rat.cast_le (K := ℝ)).2 hRlo; push_cast at this; push_cast; linarith
  · show 1 ≤ (1 / 2 - (D.Rlo : ℝ)) * D.L1
    have := (Rat.cast_le (K := ℝ)).2 hRr; push_cast at this; exact this
  · intro a ha
    refine slack_le_zero ?_ hslack
    rw [hc0] at ha
    have h1 : (aLo : ℝ) * (4536 * (1 - 1 / 2000)) ≤ D.L1 := by
      have := (Rat.cast_le (K := ℝ)).2 haLo; push_cast at this; exact this
    have h2 : (aLo : ℝ) ≤ (D.L1 : ℝ) / (4536 * (1 - 1 / 2000)) := by rw [le_div_iff₀ hc0p]; exact h1
    exact h2.trans ha
  · intro z hz1 hzlo' hzhi'
    show D.toSeg.Mom z false (D.Klo : ℤ) ≤ _
    refine (hmom z hz1 hzlo' hzhi' false D.Klo hKb hKt).trans ?_
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have := (Rat.cast_le (K := ℝ)).2 hMlo; push_cast at this
    exact this
  all_goals first
    | (intro b hb
       obtain ⟨c, hc, rfl⟩ := mem_toSeg_bins hb
       have h := hbinsD c hc
       unfold binChkS at h
       simp only [Bool.and_eq_true, decide_eq_true_eq] at h
       obtain ⟨⟨⟨hK, hR⟩, hr⟩, hj⟩ := h
       first
         | (show (D.Z : ℤ) + 1 ≤ (c.K : ℤ); exact_mod_cast hK)
         | (show (((c.K : ℤ) : ℝ)) / OrdSeg.c0 ≤ (c.R : ℝ)
            rw [hc0, div_le_iff₀ hc0p]
            have := (Rat.cast_le (K := ℝ)).2 hR; push_cast at this; push_cast; linarith)
         | (show 1 ≤ (1 / 2 - ((c.j : ℝ) + 1) / 1512 - (c.R : ℝ)) * D.L1
            have := (Rat.cast_le (K := ℝ)).2 hr; push_cast at this; exact this)
         | (exact hj)
         | (intro z hz1 hz2
            show D.toSeg.Tab z true ((c.K : ℤ).toNat) ≤ (c.Tp : ℝ)
            rw [Int.toNat_natCast]
            obtain ⟨hKn', hTp⟩ := hTb c hc
            refine (hTab z hz1 hz2 c.K hKn').1.trans ?_
            have : (((slot 96 YM.1 c.K : ℚ) / 2 ^ 40 : ℚ) : ℝ) ≤ (c.Tp : ℝ) := by exact_mod_cast hTp
            push_cast at this; exact this)
         | (intro z hz1 hzlo' hzhi'
            show D.toSeg.Mom z true (c.K : ℤ) ≤ _
            obtain ⟨⟨hKb', hKt'⟩, hMp⟩ := hMbins c hc
            refine (hmom z hz1 hzlo' hzhi' true c.K hKb' hKt').trans ?_
            apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
            have := (Rat.cast_le (K := ℝ)).2 hMp; push_cast at this
            exact this))

/-! ## The rational net -/

/-- The bound of `EbinS b`, with `pE ≥ u^(1512 - 2(j+1) - 3024 ρ)`. -/
def eTS (L1 vQ : ℚ) (b : OBinQ) (a a1 pE : ℚ) : ℚ :=
  rdUp (2 * sb L1 b.j a a1 * b.Mp / vQ * (pE *
    (max (3127 / 500) (43 / 80 * (b.R * L1)) + (43 / 80 * (((b.j : ℚ) + 1) / 1512) + 1 / 800) * L1)))

/-- The bins with their exponents `n_b` (nondecreasing): cursors `pw.drop j`, `pw.drop (2j)`,
`pw.drop n_b`. -/
def walkS (L1 vQ : ℚ) : ℕ → ℕ → List ℚ → List ℚ → List ℚ → List OBinQ → List ℕ → Option (ℚ × ℚ)
  | _, _, _, _, _, [], [] => some (0, 0)
  | j, n0, pj, p2, pE, b :: bs, n :: ns =>
    if decide (b.j = j) && binOk b (p2.headD 0) && decide (n0 ≤ n) &&
        decide (b.R = ((1512 - 2 * (b.j + 1) - n : ℕ) : ℚ) / 3024) && decide (n + 2 * (b.j + 1) ≤ 1512)
    then
      match walkS L1 vQ (j + 1) n (pj.drop 1) (p2.drop 2) (pE.drop (n - n0)) bs ns with
      | some hs => some (hs.1 + hT L1 b (pj.headD 0) ((pj.drop 1).headD 0) (p2.headD 0),
          hs.2 + eTS L1 vQ b (pj.headD 0) ((pj.drop 1).headD 0) ((pE.drop (n - n0)).headD 0))
      | none => none
    else none
  | _, _, _, _, _, _, _ => none

variable (D : OSegQ) (pw : List ℚ)

def eloUpS (mlo : ℕ) : ℚ :=
  2 * D.Mlo / D.vQ * (P pw (1512 - mlo) * (max (3127 / 500) (43 / 80 * (D.Rlo * D.L1)) + 1 / 800 * D.L1))

def netOfS (mlo : ℕ) (hs : ℚ × ℚ) : ℚ :=
  (1 - D.Tm) - 1 / 2 * hs.1 - D.sqUp pw - D.endUp pw - (D.eloUpS pw mlo + 1 / 2 * hs.2)

def netChkS (ub ordLo : ℚ) (mlo : ℕ) (ns : List ℕ) : Bool :=
  decide (0 < ub) && expLowChk (D.L1 / 3024) 16 (1 / ub) && decide (pw.length = 1513) &&
  decide (1 ≤ pw.headD 0) && pwChk ub pw && decide (0 < D.vQ) && decide (0 ≤ D.Mlo) &&
  decide (P pw (2 * D.jlo) < 1 / 2) && decide (0 < D.L1) && decide (2 * D.jlo ≤ 1512) &&
  decide (mlo ≤ 1512) && decide (D.Rlo = (mlo : ℚ) / 3024) &&
  match walkS D.L1 D.vQ D.jlo 0 (pw.drop D.jlo) (pw.drop (2 * D.jlo)) pw D.bins ns with
  | some hs => decide (ordLo ≤ D.netOfS pw mlo hs)
  | none => false


/-! ## Soundness -/

/-- One bin's `EbinS`. -/
lemma ebin_boundS (D : OSegQ) (hL : (0 : ℝ) < D.L1) (hvQ : D.toSeg.v = (D.vQ : ℝ))
    (hv : (0 : ℝ) < D.vQ) (c : OBinQ) {a a1 p2 pE : ℚ}
    (ha : exp (-((c.j : ℝ) * D.L1 / 1512) / 2) ≤ a)
    (ha1 : exp (-(((c.j : ℝ) + 1) * D.L1 / 1512) / 2) ≤ a1)
    (hpE : exp (-(1 / 2 - ((c.j : ℝ) + 1) / 1512 - (c.R : ℝ)) * D.L1) ≤ pE)
    (hok : binOk c p2 = true) :
    D.toSeg.EbinS c.toOBin ≤ (eTS D.L1 D.vQ c a a1 pE : ℝ) := by
  unfold binOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hj1, hTp0⟩, hMp0⟩, hP2⟩, hln0⟩, hlnc⟩, -⟩ := hok
  set L : ℝ := (D.L1 : ℝ) with hLdef
  have hL0R : (0 : ℝ) ≤ L := hL.le
  have hlog : Real.log (((c.j : ℝ) + 1) / c.j) ≤ (lnUp c.j : ℝ) := by
    have h1 := le_exp_of_chk (x := lnUp c.j) (N := 6) (r := ((c.j : ℚ) + 1) / c.j)
      (by unfold expLowChk; simp [hln0, hlnc])
    push_cast at h1
    have hjR : (1 : ℝ) ≤ c.j := by exact_mod_cast hj1
    have h0 : (0 : ℝ) < ((c.j : ℝ) + 1) / c.j := by positivity
    have := Real.log_le_log h0 h1
    rwa [Real.log_exp] at this
  have hS : Sbin c.j L ≤ (sb D.L1 c.j a a1 : ℝ) := by
    have := sbin_le hj1 hL0R hlog ha ha1
    unfold sb; push_cast; exact this
  have hS0 : 0 ≤ Sbin c.j L := OrdSeg.Sbin_nonneg hj1 hL0R
  have hMp0R : (0 : ℝ) ≤ c.Mp := by exact_mod_cast hMp0
  have hSu0 : (0 : ℝ) ≤ (sb D.L1 c.j a a1 : ℝ) := hS0.trans hS
  have hv' : (0 : ℝ) < D.toSeg.v := by rw [hvQ]; exact hv
  set br : ℝ := max (3127 / 500) (43 / 80 * ((c.R : ℝ) * L)) +
    (43 / 80 * (((c.j : ℝ) + 1) / 1512) + 1 / 800) * L with hbr
  have hbr0 : 0 ≤ br := by
    have := le_max_left (3127 / 500 : ℝ) (43 / 80 * ((c.R : ℝ) * L))
    have : 0 ≤ (43 / 80 * (((c.j : ℝ) + 1) / 1512) + 1 / 800) * L := by positivity
    linarith
  have hEbD : D.toSeg.EbinS c.toOBin = 2 * Sbin c.j L * (c.Mp : ℝ) / D.toSeg.v *
      (exp (-(1 / 2 - ((c.j : ℝ) + 1) / 1512 - (c.R : ℝ)) * L) * br) := rfl
  have h1 : 2 * Sbin c.j L * (c.Mp : ℝ) / D.toSeg.v ≤
      2 * (sb D.L1 c.j a a1 : ℝ) * (c.Mp : ℝ) / D.toSeg.v :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hMp0R) hv'.le
  have h2 : exp (-(1 / 2 - ((c.j : ℝ) + 1) / 1512 - (c.R : ℝ)) * L) * br ≤ (pE : ℝ) * br :=
    mul_le_mul_of_nonneg_right hpE hbr0
  calc D.toSeg.EbinS c.toOBin ≤ 2 * (sb D.L1 c.j a a1 : ℝ) * (c.Mp : ℝ) / D.toSeg.v *
        ((pE : ℝ) * br) := by
        rw [hEbD]
        exact mul_le_mul h1 h2 (mul_nonneg (exp_pos _).le hbr0) (by positivity)
    _ = ((2 * sb D.L1 c.j a a1 * c.Mp / D.vQ * (pE *
        (max (3127 / 500) (43 / 80 * (c.R * D.L1)) + (43 / 80 * (((c.j : ℚ) + 1) / 1512) + 1 / 800) *
          D.L1)) : ℚ) : ℝ) := by
        rw [hvQ, hbr]; push_cast; ring
    _ ≤ (eTS D.L1 D.vQ c a a1 pE : ℝ) := by unfold eTS; exact_mod_cast le_rdUp _

/-- The walk over the bins. -/
lemma walkS_sound (D : OSegQ) (pw : List ℚ) (hlen : pw.length = 1513)
    (hE : ∀ m : ℕ, m ≤ 1512 → ∀ y : ℝ, y = -((m : ℝ) * ((D.L1 : ℝ) / 3024)) →
      exp y ≤ (P pw m : ℝ))
    (hL : (0 : ℝ) < D.L1) (hvQ : D.toSeg.v = (D.vQ : ℝ)) (hv : (0 : ℝ) < D.vQ) :
    ∀ (bins : List OBinQ) (ns : List ℕ) (j n0 : ℕ) (hs : ℚ × ℚ),
      walkS D.L1 D.vQ j n0 (pw.drop j) (pw.drop (2 * j)) (pw.drop n0) bins ns = some hs →
      (bins.map fun c => D.toSeg.Hb c.j * (1 + (c.Tp : ℝ))).sum ≤ (hs.1 : ℝ) ∧
      (bins.map fun c => D.toSeg.EbinS c.toOBin).sum ≤ (hs.2 : ℝ)
  | [], [], j, n0, hs, h => by
    simp only [walkS, Option.some.injEq] at h
    subst h; simp
  | [], _ :: _, _, _, _, h => by simp [walkS] at h
  | _ :: _, [], _, _, _, h => by simp [walkS] at h
  | b :: bs, n :: ns, j, n0, hs, h => by
    unfold walkS at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hbj, hok⟩, hn0⟩, hR⟩, hn⟩ := hc
    have e1 : (pw.drop j).drop 1 = pw.drop (j + 1) := by
      rw [List.drop_drop] <;> (try congr 1) <;> omega
    have e2 : (pw.drop (2 * j)).drop 2 = pw.drop (2 * (j + 1)) := by
      rw [List.drop_drop] <;> (try congr 1) <;> omega
    have e3 : (pw.drop n0).drop (n - n0) = pw.drop n := by
      rw [List.drop_drop] <;> (try congr 1) <;> omega
    rw [e1, e2, e3] at h
    rcases hw : walkS D.L1 D.vQ (j + 1) n (pw.drop (j + 1)) (pw.drop (2 * (j + 1))) (pw.drop n)
      bs ns with _ | hs'
    · rw [hw] at h; simp at h
    rw [hw] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨ih1, ih2⟩ := walkS_sound D pw hlen hE hL hvQ hv bs ns (j + 1) n hs' hw
    subst hbj
    have hA : ((pw.drop b.j).headD 0 : ℚ) = P pw b.j := headD_drop _ _
    have hA1 : ((pw.drop (b.j + 1)).headD 0 : ℚ) = P pw (b.j + 1) := headD_drop _ _
    have hA2 : ((pw.drop (2 * b.j)).headD 0 : ℚ) = P pw (2 * b.j) := headD_drop _ _
    have hAE : ((pw.drop n).headD 0 : ℚ) = P pw n := headD_drop _ _
    rw [hA2] at hok
    have hok' := hok
    unfold binOk at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    have hj2 : 2 * (b.j + 1) ≤ 1512 := hok'.2
    have hB := bin_bound D hL hvQ hv b (a := P pw b.j) (a1 := P pw (b.j + 1))
      (p2 := P pw (2 * b.j)) (pE := P pw (1512 - 2 * (b.j + 1)))
      (hE _ (by omega) _ (by ring)) (hE _ (by omega) _ (by push_cast; try ring))
      (hE _ (by omega) _ (by push_cast; try ring))
      (hE _ (by omega) _ (by rw [Nat.cast_sub (by omega)]; push_cast; try ring)) hok
    have hRR : (b.R : ℝ) = ((1512 - 2 * (b.j + 1) - n : ℕ) : ℝ) / 3024 := by
      rw [hR]; push_cast; ring
    have hBS := ebin_boundS D hL hvQ hv b (a := P pw b.j) (a1 := P pw (b.j + 1))
      (p2 := P pw (2 * b.j)) (pE := P pw n)
      (hE _ (by omega) _ (by ring)) (hE _ (by omega) _ (by push_cast; try ring))
      (hE _ (by omega) _ (by
        rw [hRR, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring)) hok
    simp only [List.map_cons, List.sum_cons]
    rw [hA, hA1, hA2, hAE]
    push_cast
    constructor <;> linarith [hB.1, hBS]

variable {D pw}

theorem net_of_chkS (hZ : D.Z = 3 * D.jlo) {ub ordLo : ℚ} {mlo : ℕ} {ns : List ℕ}
    (h : D.netChkS pw ub ordLo mlo ns = true) :
    (ordLo : ℝ) ≤ D.toSeg.lowerMain - D.toSeg.halfMain - D.toSeg.sqT - D.toSeg.endT -
      D.toSeg.errOrdS := by
  unfold netChkS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hub0, hexp⟩, hlen⟩, hhead⟩, hpw⟩, hv0⟩, hMlo0⟩, hPlo⟩, hL0⟩, hjlo⟩,
    hmlo⟩, hRlo⟩, hwalk⟩ := h
  rcases hw : walkS D.L1 D.vQ D.jlo 0 (pw.drop D.jlo) (pw.drop (2 * D.jlo)) pw D.bins ns
    with _ | hs
  · rw [hw] at hwalk; simp at hwalk
  rw [hw] at hwalk
  simp only [decide_eq_true_eq] at hwalk
  set L : ℝ := (D.L1 : ℝ) with hLdef
  set u : ℝ := exp (-(L / 3024)) with hudef
  have hLpos : (0 : ℝ) < L := by rw [hLdef]; exact_mod_cast hL0
  have hL0R : (0 : ℝ) ≤ L := hLpos.le
  have hu0 : 0 ≤ u := (exp_pos _).le
  have hub : u ≤ ub := by
    have h1 := le_exp_of_chk hexp
    push_cast at h1
    have hub0R : (0 : ℝ) < ub := by exact_mod_cast hub0
    rw [hudef, exp_neg]
    calc (exp (L / 3024))⁻¹ ≤ (1 / (ub : ℝ))⁻¹ := inv_anti₀ (by positivity) h1
      _ = ub := by rw [one_div, inv_inv]
  have hP : ∀ m ≤ 1512, u ^ m ≤ (P pw m : ℝ) := by
    intro m hm
    have := pw_sound hu0 hub pw 1 hpw zero_le_one (by exact_mod_cast hhead) m (by omega)
    simpa [P] using this
  have hE : ∀ m : ℕ, m ≤ 1512 → ∀ y : ℝ, y = -((m : ℝ) * (L / 3024)) → exp y ≤ (P pw m : ℝ) := by
    intro m hm y hy
    rw [hy, exp_neg_nat]; exact hP m hm
  have hvR : (0 : ℝ) < D.vQ := by exact_mod_cast hv0
  have hvQ : D.toSeg.v = (D.vQ : ℝ) := by simp [OrdSeg.v, vQ, toSeg]
  have hv : (0 : ℝ) < D.toSeg.v := by rw [hvQ]; exact hvR
  have hw' : walkS D.L1 D.vQ D.jlo 0 (pw.drop D.jlo) (pw.drop (2 * D.jlo)) (pw.drop 0) D.bins ns =
      some hs := by simpa using hw
  obtain ⟨hH, hEs⟩ := walkS_sound D pw hlen hE hLpos hvQ hvR D.bins ns D.jlo 0 hs hw'
  have hMlo0R : (0 : ℝ) ≤ D.Mlo := by exact_mod_cast hMlo0
  have hElo : D.toSeg.EloS ≤ (D.eloUpS pw mlo : ℝ) := by
    have hRR : (D.Rlo : ℝ) = (mlo : ℝ) / 3024 := by rw [hRlo]; push_cast; ring
    have hex : exp (-(1 / 2 - (D.Rlo : ℝ)) * L) ≤ (P pw (1512 - mlo) : ℝ) :=
      hE _ (by omega) _ (by rw [hRR, Nat.cast_sub hmlo]; push_cast; ring)
    set br : ℝ := max (3127 / 500) (43 / 80 * ((D.Rlo : ℝ) * L)) + 1 / 800 * L with hbr
    have hbr0 : 0 ≤ br := by
      have := le_max_left (3127 / 500 : ℝ) (43 / 80 * ((D.Rlo : ℝ) * L)); positivity
    have hD : D.toSeg.EloS = 2 * (D.Mlo : ℝ) / D.toSeg.v * (exp (-(1 / 2 - (D.Rlo : ℝ)) * L) * br) := rfl
    rw [hD]
    calc 2 * (D.Mlo : ℝ) / D.toSeg.v * (exp (-(1 / 2 - (D.Rlo : ℝ)) * L) * br)
        ≤ 2 * (D.Mlo : ℝ) / D.toSeg.v * ((P pw (1512 - mlo) : ℝ) * br) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hex hbr0) (by positivity)
      _ = (D.eloUpS pw mlo : ℝ) := by unfold eloUpS; rw [hvQ, hbr]; push_cast; ring
  have hP1512 : exp (-L / 2) ≤ (P pw 1512 : ℝ) := hE 1512 le_rfl _ (by push_cast; ring)
  have hend : D.toSeg.endT ≤ (D.endUp pw : ℝ) := by
    have hD : D.toSeg.endT = 6 * L / D.toSeg.v * exp (-L / 2) := rfl
    rw [hD]
    calc 6 * L / D.toSeg.v * exp (-L / 2) ≤ 6 * L / D.toSeg.v * (P pw 1512 : ℝ) :=
          mul_le_mul_of_nonneg_left hP1512 (by positivity)
      _ = (D.endUp pw : ℝ) := by unfold endUp; rw [hvQ]; push_cast; ring
  have hsq : D.toSeg.sqT ≤ (D.sqUp pw : ℝ) := by
    have hZR : (D.Z : ℝ) = 3 * D.jlo := by exact_mod_cast hZ
    have hex : exp (-((D.Z : ℝ) * L / 4536)) ≤ (P pw (2 * D.jlo) : ℝ) :=
      hE _ (by omega) _ (by rw [hZR]; push_cast; ring)
    have hPpos : (0 : ℝ) < P pw (2 * D.jlo) := lt_of_lt_of_le (exp_pos _) hex
    have hPh : (P pw (2 * D.jlo) : ℝ) < 1 / 2 := by
      have := (Rat.cast_lt (K := ℝ)).2 hPlo; push_cast at this; exact this
    have hge : 1 / (P pw (2 * D.jlo) : ℝ) ≤ exp ((D.Z : ℝ) * L / 4536) := by
      rw [div_le_iff₀ hPpos]
      have : exp ((D.Z : ℝ) * L / 4536) * exp (-((D.Z : ℝ) * L / 4536)) = 1 := by
        rw [← exp_add]; simp
      nlinarith [exp_pos ((D.Z : ℝ) * L / 4536)]
    have h2 : 2 < 1 / (P pw (2 * D.jlo) : ℝ) := by
      rw [lt_div_iff₀ hPpos]; linarith
    have hD : D.toSeg.sqT = L / (2 * D.toSeg.v * (exp ((D.Z : ℝ) * L / 4536) - 2)) := rfl
    rw [hD]
    calc L / (2 * D.toSeg.v * (exp ((D.Z : ℝ) * L / 4536) - 2))
        ≤ L / (2 * D.toSeg.v * (1 / (P pw (2 * D.jlo) : ℝ) - 2)) := by
          apply div_le_div_of_nonneg_left hL0R
          · have : 0 < 1 / (P pw (2 * D.jlo) : ℝ) - 2 := by linarith
            positivity
          · apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (D.sqUp pw : ℝ) := by unfold sqUp; rw [hvQ]; push_cast; ring
  have hH' : ((D.toSeg.bins).map fun b => D.toSeg.Hb b.j * (1 + b.Tp)).sum ≤ (hs.1 : ℝ) := by
    rw [toSeg_bins, List.map_map]; exact hH
  have hEs' : ((D.toSeg.bins).map D.toSeg.EbinS).sum ≤ (hs.2 : ℝ) := by
    rw [toSeg_bins, List.map_map]; exact hEs
  have hnet : ((D.netOfS pw mlo hs : ℚ) : ℝ) = 1 - (D.Tm : ℝ) - 1 / 2 * (hs.1 : ℝ) -
      (D.sqUp pw : ℝ) - (D.endUp pw : ℝ) - ((D.eloUpS pw mlo : ℝ) + 1 / 2 * (hs.2 : ℝ)) := by
    unfold netOfS; push_cast; ring
  have hordR : (ordLo : ℝ) ≤ (D.netOfS pw mlo hs : ℝ) := by exact_mod_cast hwalk
  have hlow : D.toSeg.lowerMain = 1 - (D.Tm : ℝ) := rfl
  have hhalf : D.toSeg.halfMain =
      1 / 2 * ((D.toSeg.bins).map fun b => D.toSeg.Hb b.j * (1 + b.Tp)).sum := rfl
  have herr : D.toSeg.errOrdS = D.toSeg.EloS + 1 / 2 * ((D.toSeg.bins).map D.toSeg.EbinS).sum := rfl
  rw [hlow, hhalf, herr]
  linarith

/-- **The certified ordinary side of a segment** (scale-covariant form). -/
theorem ordinary_of_certS (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hP : T0Premise) (D : OSegQ) (hV : D.toSeg.ValidS) {ordLo : ℚ}
    (hnet : (ordLo : ℝ) ≤ D.toSeg.lowerMain - D.toSeg.halfMain - D.toSeg.sqT - D.toSeg.endT -
      D.toSeg.errOrdS)
    {N : ℕ} (heven : Even N) (hN1 : (D.L1 : ℝ) ≤ Real.log N)
    (hN2 : Real.log N ≤ (D.Λ : ℝ) * D.L1) {Y : ℝ}
    (hY : Y ≤ exp (D.Yc * Real.log N / 1512)) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N) * ordLo ≤
      ordinaryScore .linear N (D.toSeg.Zs N) Y :=
  (mul_le_mul_of_nonneg_left hnet (mul_nonneg (X_nonneg N)
    (sieveVolume_nonneg_of_even heven _))).trans
    (OrdSeg.ord_segment_boundS hGRH hL hP D.toSeg hV heven hN1 hN2 hY)

end OSegQ

end ChenRay.Errors
