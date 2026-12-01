import ChenRay.Errors.SegmentFinal
import ChenRay.Errors.SmallPrimesChk
import ChenRay.Support.ExpChk

/-!
# Rational segment data and `OrdSeg.Valid` from kernel checks

`OSegQ` is the rational form of an `OrdSeg` (`toSeg`). `valid_of_chk` derives `toSeg.Valid` from

* `basicChk D = true` (the arithmetic fields, the small-prime slack, the bins),
* `D.js.map Prod.snd = oddP3000`, `List.IsChain` on `js`, `t0Chk`,
* the segment's table bounds (`seg_tab_bound`) with `tabChk`,
* the segment's moment bounds (`real_mom_bound`), `exp α ≤ rr`, with `momChk`.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

/-- A rational q-bin. -/
structure OBinQ where
  j : ℕ
  K : ℕ
  R : ℚ
  Tp : ℚ
  Mp : ℚ

noncomputable def OBinQ.toOBin (b : OBinQ) : OBin := ⟨b.j, (b.K : ℤ), b.R, b.Tp, b.Mp⟩

/-- Rational segment data. -/
structure OSegQ where
  L1 : ℚ
  Λ : ℚ
  Z : ℕ
  jlo : ℕ
  Yc : ℕ
  js : List (ℕ × ℕ)
  zl : ℚ
  t0 : ℚ
  vs : ℚ
  Klo : ℕ
  Rlo : ℚ
  Tm : ℚ
  Mlo : ℚ
  bins : List OBinQ

namespace OSegQ

variable (D : OSegQ)

noncomputable def toSeg : OrdSeg :=
  ⟨D.L1, D.Λ, D.Z, D.jlo, D.Yc, D.js, D.zl, D.t0, D.vs, (D.Klo : ℤ), D.Rlo, D.Tm, D.Mlo,
    D.bins.map OBinQ.toOBin⟩

def aQ : ℚ := D.zl / (D.Z * (1 - 1 / 2000))

lemma toSeg_a : D.toSeg.a = (D.aQ : ℝ) := by
  simp only [OrdSeg.a, aQ, toSeg]; push_cast; ring

/-- `log p ≤ aLo · j` for every small prime: `0 ≤ E ≤ exp aLo` and `p ≤ E^j`. -/
def slackChk (aLo E : ℚ) (js : List (ℕ × ℕ)) : Bool :=
  decide (0 ≤ E) && expLowChk aLo 30 E &&
  js.all fun jp => decide (0 < jp.2) && decide ((jp.2 : ℚ) ≤ E ^ jp.1)

def binChk (b : OBinQ) : Bool :=
  decide (D.Z + 1 ≤ b.K) && decide (D.aQ * b.K ≤ b.R) &&
    decide (b.R ≤ D.L1 * (1 - ((b.j : ℚ) + 1) / 1512)) && decide (3 * (b.j + 1) ≤ 1512)

/-- The arithmetic conditions of `Valid`. -/
def basicChk (aLo E : ℚ) : Bool :=
  decide (D.Z = 3 * D.jlo) && decide (0 < D.Z) && decide (D.Z + 2 ≤ 3001) &&
  D.js.all (fun jp => decide (((jp.1 - 1 : ℕ) : ℚ) ≤ 2 * (D.t0 * D.Z)) && decide (jp.1 ≤ D.Z + 1)) &&
  decide (0 < D.t0) && decide (0 < D.vs) &&
  decide (D.vs ≤ (D.js.map fun jp => ((jp.2 : ℚ) - 2) / ((jp.2 : ℚ) - 1)).prod) &&
  decide (4283 / 100 ≤ D.L1) && decide (20 ≤ D.Z * D.L1 / 4536) &&
  decide (D.Z * (D.Λ * D.L1) / 4536 ≤ D.zl) &&
  decide (D.Z + 1 ≤ D.Klo) && decide (D.aQ * D.Klo ≤ D.Rlo) && decide (D.Rlo ≤ D.L1) &&
  decide (D.bins.map OBinQ.j = List.range' D.jlo (D.Yc - D.jlo)) &&
  D.bins.all D.binChk &&
  decide (0 ≤ aLo) && decide (aLo ≤ D.aQ) && slackChk aLo E D.js

/-- The table data cover the capacities. -/
def tabChk (n : ℕ) (Y : ℕ × ℕ) : Bool :=
  decide (D.Klo < n) && decide ((slot 96 Y.2 D.Klo : ℚ) / 2 ^ 40 ≤ D.Tm) &&
  D.bins.all fun b => decide (b.K < n) && decide ((slot 96 Y.1 b.K : ℚ) / 2 ^ 40 ≤ b.Tp)

/-- The moment data cover the capacities (`exp (α K) ≤ rr ^ K`). -/
def momChk (n W : ℕ) (Y : ℕ × ℕ) (rr : ℚ) : Bool :=
  decide (0 ≤ rr) && decide (D.Klo < n) &&
  decide (rr ^ D.Klo * (slot W Y.2 D.Klo : ℚ) / 2 ^ 40 ≤ D.Mlo) &&
  D.bins.all fun b => decide (b.K < n) && decide (rr ^ b.K * (slot W Y.1 b.K : ℚ) / 2 ^ 40 ≤ b.Mp)

end OSegQ

lemma slack_le_zero {a : ℝ} {aLo E : ℚ} (ha : (aLo : ℝ) ≤ a) {js : List (ℕ × ℕ)}
    (h : OSegQ.slackChk aLo E js = true) : smallSlack a js ≤ 0 := by
  unfold smallSlack
  have hz : (js.map fun _ => (0 : ℝ)).sum = 0 := by simp
  refine le_trans (List.sum_le_sum ?_) (le_of_eq hz)
  intro jp hjp
  unfold OSegQ.slackChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hE0, hEx⟩, hall⟩ := h
  obtain ⟨hp0, hp⟩ := hall jp hjp
  have hE := le_exp_of_chk hEx
  have hpR : (0 : ℝ) < jp.2 := by exact_mod_cast hp0
  have hpE : (jp.2 : ℝ) ≤ exp ((aLo : ℝ) * jp.1) := by
    have h2 : ((jp.2 : ℚ) : ℝ) ≤ ((E ^ jp.1 : ℚ) : ℝ) := by exact_mod_cast hp
    push_cast at h2
    refine h2.trans ?_
    rw [mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by exact_mod_cast hE0) hE _
  have hlog : Real.log jp.2 ≤ (aLo : ℝ) * jp.1 := by
    have := Real.log_le_log hpR hpE
    rwa [Real.log_exp] at this
  have : (aLo : ℝ) * jp.1 ≤ a * jp.1 := mul_le_mul_of_nonneg_right ha (by positivity)
  exact max_le le_rfl (by linarith)

lemma smallJs_of_eq {js : List (ℕ × ℕ)} (h : js.map Prod.snd = oddP3000) : SmallJs js :=
  ⟨fun p => by rw [h]; exact mem_oddP3000 p,
    by rw [h, ]; exact oddP3000_nodup⟩

namespace OSegQ

variable {D : OSegQ}

lemma toSeg_bins : D.toSeg.bins = D.bins.map OBinQ.toOBin := rfl

lemma mem_toSeg_bins {b : OBin} (hb : b ∈ D.toSeg.bins) : ∃ c ∈ D.bins, b = c.toOBin := by
  rw [toSeg_bins] at hb
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  exact ⟨c, hc, rfl⟩

lemma mom_pow_le {α rr : ℚ} (hα : exp (α : ℝ) ≤ rr) (K : ℕ) (s : ℕ) :
    exp ((α : ℝ) * K) * ((s : ℝ) / 2 ^ 40) ≤ ((rr ^ K * (s : ℚ) / 2 ^ 40 : ℚ) : ℝ) := by
  have h1 : exp ((α : ℝ) * K) = exp (α : ℝ) ^ K := by rw [← Real.exp_nat_mul]; ring_nf
  rw [h1]
  have h2 : exp (α : ℝ) ^ K ≤ (rr : ℝ) ^ K := pow_le_pow_left₀ (exp_pos _).le hα K
  push_cast
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

theorem valid_of_chk (D : OSegQ) {aLo E : ℚ} (hB : D.basicChk aLo E = true)
    (hsort : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) D.js)
    (hjs : D.js.map Prod.snd = oddP3000) (ht0 : t0Chk (634 / 100000) D.t0 D.zl = true)
    {nM : ℕ} {YM : ℕ × ℕ}
    (hTab : ∀ z, exp 20 ≤ z → Real.log z ≤ D.zl → ∀ k < nM,
      D.toSeg.Tab z true k ≤ (slot 96 YM.1 k : ℝ) / 2 ^ 40 ∧
      D.toSeg.Tab z false k ≤ (slot 96 YM.2 k : ℝ) / 2 ^ 40)
    (hT : D.tabChk nM YM = true)
    {nO W : ℕ} {YO : ℕ × ℕ} {α rr : ℚ}
    (hMom : ∀ z, exp 20 ≤ z → Real.log z ≤ D.zl → z ≤ exp 54 → ∀ (ε : Bool) (kk : ℤ),
      kk.toNat < nO → D.toSeg.Mom z ε kk ≤
        exp ((α : ℝ) * kk.toNat) * ((slot W (if ε then YO.1 else YO.2) kk.toNat : ℝ) / 2 ^ 40))
    (hα : exp (α : ℝ) ≤ rr) (hM : D.momChk nO W YO rr = true) : D.toSeg.Valid := by
  unfold basicChk at hB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hZeq, hZpos⟩, hZle⟩, hjle⟩, ht0p⟩, hvsp⟩, hvsle⟩, hL1⟩, hzlo⟩, hzhi⟩,
    hKlo⟩, hRlo⟩, hRloL⟩, hbinsj⟩, hbins⟩, haLo0⟩, haLo⟩, hslack⟩ := hB
  unfold tabChk at hT
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hT
  obtain ⟨⟨hKn, hTm⟩, hTb⟩ := hT
  unfold momChk at hM
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hM
  obtain ⟨⟨⟨hrr0, hKo⟩, hMlo⟩, hMb⟩ := hM
  have hzl54 : (D.zl : ℝ) ≤ 54 := by
    unfold t0Chk at ht0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ht0
    exact_mod_cast ht0.1.2
  have hz54 : ∀ z, exp 20 ≤ z → Real.log z ≤ D.zl → z ≤ exp 54 := fun z hz1 hz2 => by
    have hz0 : 0 < z := lt_of_lt_of_le (exp_pos _) hz1
    rw [← exp_log hz0]; exact exp_le_exp.2 (hz2.trans hzl54)
  have hsl : smallSlack D.toSeg.a D.toSeg.js ≤ 0 := by
    rw [toSeg_a]
    exact slack_le_zero (by exact_mod_cast haLo) hslack
  have haR : D.toSeg.a = (D.aQ : ℝ) := toSeg_a D
  have hsl' : smallSlack (D.aQ : ℝ) D.js ≤ 0 := by rw [← haR]; exact hsl
  have hbinsD : ∀ c ∈ D.bins, D.binChk c = true := hbins
  refine ⟨hZeq, hZpos, hZle, smallJs_of_eq hjs, hsort, ?_, fun jp hjp => (hjle jp hjp).2, ht0, ht0p,
    hvsp, hvsle,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro jp hjp
    have := (hjle jp hjp).1
    show (((jp.1 - 1 : ℕ) : ℚ) : ℝ) ≤ 2 * ((D.t0 : ℝ) * (D.Z : ℝ))
    exact_mod_cast this
  · have h := (Rat.cast_le (K := ℝ)).2 hL1; push_cast at h; exact h
  · show (20 : ℝ) ≤ (D.Z : ℝ) * (D.L1 : ℝ) / 4536; exact_mod_cast hzlo
  · show (D.Z : ℝ) * ((D.Λ : ℝ) * (D.L1 : ℝ)) / 4536 ≤ (D.zl : ℝ); exact_mod_cast hzhi
  · show (D.Z : ℤ) + 1 ≤ (D.Klo : ℤ); exact_mod_cast hKlo
  · rw [haR]
    have h1 : (D.aQ : ℝ) * (D.Klo : ℝ) ≤ (D.Rlo : ℝ) := by exact_mod_cast hRlo
    change (D.aQ : ℝ) * (((D.Klo : ℤ) : ℝ)) + smallSlack (D.aQ : ℝ) D.js ≤ (D.Rlo : ℝ)
    push_cast; linarith
  · show (D.Rlo : ℝ) ≤ (D.L1 : ℝ); exact_mod_cast hRloL
  · intro z hz1 hz2
    show D.toSeg.Tab z false ((D.Klo : ℤ).toNat) ≤ (D.Tm : ℝ)
    rw [Int.toNat_natCast]
    refine (hTab z hz1 hz2 D.Klo hKn).2.trans ?_
    have : (((slot 96 YM.2 D.Klo : ℚ) / 2 ^ 40 : ℚ) : ℝ) ≤ (D.Tm : ℝ) := by exact_mod_cast hTm
    push_cast at this; exact this
  · intro z hz1 hz2
    show D.toSeg.Mom z false (D.Klo : ℤ) ≤ (D.Mlo : ℝ)
    have h1 := hMom z hz1 hz2 (hz54 z hz1 hz2) false (D.Klo : ℤ) (by rw [Int.toNat_natCast]; exact hKo)
    rw [Int.toNat_natCast] at h1
    simp only [Bool.false_eq_true, ite_false] at h1
    refine h1.trans ((mom_pow_le hα D.Klo _).trans ?_)
    exact_mod_cast hMlo
  · show (D.bins.map OBinQ.toOBin).map OBin.j = _
    rw [List.map_map]; exact hbinsj
  all_goals first
    | (intro b hb
       obtain ⟨c, hc, rfl⟩ := mem_toSeg_bins hb
       have h := hbinsD c hc
       unfold binChk at h
       simp only [Bool.and_eq_true, decide_eq_true_eq] at h
       obtain ⟨⟨⟨hK, hR⟩, hRL⟩, hj⟩ := h
       first
         | (show (D.Z : ℤ) + 1 ≤ (c.K : ℤ); exact_mod_cast hK)
         | (rw [haR]
            change (D.aQ : ℝ) * ((c.K : ℤ) : ℝ) + smallSlack (D.aQ : ℝ) D.js ≤ (c.R : ℝ)
            have h1 : (D.aQ : ℝ) * (c.K : ℝ) ≤ (c.R : ℝ) := by exact_mod_cast hR
            push_cast; linarith)
         | (show (c.R : ℝ) ≤ (D.L1 : ℝ) * (1 - ((c.j : ℝ) + 1) / 1512)
            have h := (Rat.cast_le (K := ℝ)).2 hRL; push_cast at h; exact h)
         | (exact hj)
         | (intro z hz1 hz2
            show D.toSeg.Tab z true ((c.K : ℤ).toNat) ≤ (c.Tp : ℝ)
            rw [Int.toNat_natCast]
            obtain ⟨hKn', hTp⟩ := hTb c hc
            refine (hTab z hz1 hz2 c.K hKn').1.trans ?_
            have : (((slot 96 YM.1 c.K : ℚ) / 2 ^ 40 : ℚ) : ℝ) ≤ (c.Tp : ℝ) := by exact_mod_cast hTp
            push_cast at this; exact this)
         | (intro z hz1 hz2
            show D.toSeg.Mom z true (c.K : ℤ) ≤ (c.Mp : ℝ)
            obtain ⟨hKo', hMp⟩ := hMb c hc
            have h1 := hMom z hz1 hz2 (hz54 z hz1 hz2) true (c.K : ℤ)
              (by rw [Int.toNat_natCast]; exact hKo')
            rw [Int.toNat_natCast] at h1
            simp only [ite_true] at h1
            refine h1.trans ((mom_pow_le hα c.K _).trans ?_)
            exact_mod_cast hMp))

end OSegQ

end ChenRay.Errors
