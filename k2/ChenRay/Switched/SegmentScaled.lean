import ChenRay.Switched.SegmentGRH
import ChenRay.Switched.MassCheck

/-!
# The switched side with per-`N` windows and the certified mass

`switched_segment_scaled` is `switched_segment_grh` for the scale-covariant windows of a segment
certificate `d : SegData` (`segCheck d`, `winCheck d`): at `L = log N ∈ [L0/F, L1/F]`,

* `zU = ⌈(e₀/F) L 10⁵⌉`, `yU = ⌈(y/F) L 10⁵⌉`, `bU = ⌈L 10⁵⌉ + 1`, pieces `segPairs d.es L`;
* `hmass` from `seg_mass_le` with `massTot = MN/F³`;
* `hbU`, `hz19`, `hy`, `hzy`, `hpz`, `hpb`, `hpairs` from `winCheck`.

Still premises: `hD` (D4), `hsupp` (D5), the moments (D2), `hv`, `hset`, `hzs`, `hzls`, the zero
bins `hbins`, and `PSumUp`/`PSumLow`.
-/

namespace ChenRay.Switched

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support BuchstabSwitchingK2
  BuchstabSwitchingK2.FiniteSlabs Finset Fx
open scoped Classical
open Complex

/-- Window-side conditions of a certificate whose edge list is `e₀ :: rest`. -/
def winCheck (d : SegData) (e0 : ℕ) (rest : List ℕ) : Bool :=
  decide (d.es = e0 :: rest) && decide ((e0 :: rest).getLast (List.cons_ne_nil _ _) = d.y) &&
  decide (19 * F * F ≤ e0 * d.L0) && decide (16011 * F * F ≤ d.y * d.L0 * 1000) && decide (e0 ≤ d.y) &&
  (consPairs d.es).all fun p => decide (p.1 + 2 * d.y ≤ F ∧ 2 * F * F ≤ (F - p.1 - 2 * d.y) * d.L0 * 100000)

lemma edgeU_mono {e e' : ℕ} (h : e ≤ e') {L : ℝ} (hL : 0 ≤ L) : edgeU e L ≤ edgeU e' L := by
  unfold edgeU
  refine Nat.ceil_mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL) (by norm_num))
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) F_pos.le

lemma slope_ge {e L0 : ℕ} {c : ℝ} {L : ℝ} (_hc : 0 ≤ c) (h : c * F * F ≤ e * L0) (h0 : (L0 : ℝ) / F ≤ L) :
    c ≤ (e : ℝ) / F * L := by
  have hF := F_pos
  have : c ≤ (e : ℝ) / F * ((L0 : ℝ) / F) := by
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
  exact this.trans (mul_le_mul_of_nonneg_left h0 (by positivity))

/-- The pieces start at or above `e₀` when consecutive pairs increase. -/
lemma consPairs_ge : ∀ (es : List ℕ) (m : ℕ), (∀ x ∈ es.head?, m ≤ x) →
    (∀ p ∈ consPairs es, p.1 ≤ p.2) → ∀ p ∈ consPairs es, m ≤ p.1
  | [], _, _, _ => by simp [consPairs]
  | [_], _, _, _ => by simp [consPairs]
  | a :: b :: t, m, hm, hinc => by
    intro p hp
    simp only [consPairs, List.mem_cons] at hp
    have ha : m ≤ a := hm a (by simp)
    have hab : a ≤ b := hinc (a, b) (by simp [consPairs])
    rcases hp with rfl | hp
    · exact ha
    · exact consPairs_ge (b :: t) m (fun x hx => by simp at hx; omega)
        (fun q hq => hinc q (by simp only [consPairs]; exact List.mem_cons_of_mem _ hq)) p hp

theorem switched_segment_scaled (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    {d : SegData} (hd : segCheck d = true) {e0 : ℕ} {rest : List ℕ} (hw : winCheck d e0 rest = true)
    {N : ℕ} (heven : Even N) (hN_pos : 0 < N)
    (h0 : (d.L0 : ℝ) / F ≤ Real.log N) (h1 : Real.log N ≤ (d.L1 : ℝ) / F) {logZs a b v : ℝ}
    (ha2 : 2 ≤ a) (hlo : a ≤ Real.log (N : ℝ)) (hhi : Real.log (N : ℝ) ≤ b)
    (hv_pos : 0 < v) (hv : v ≤ sieveVolume N (Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000)))
    (hzs : logZs ≤ (edgeU d.y (Real.log N) : ℝ) / 100000 - 1 / 100)
    (hzls : (edgeU e0 (Real.log N) : ℝ) / 100000 ≤ logZs)
    {L : List PItem} (h : PrimeList N L) (hP : Prob L) (k : ℤ)
    (hset : (L.map PItem.p).toFinset =
      (Finset.range (Nat.floor (Real.exp logZs) + 1)).filter (fun p => p.Prime ∧ ¬ p ∣ N))
    (hz : ∀ y ∈ L, (y.p : ℝ) ≤ Real.exp logZs)
    {Tg : ℝ} (hT : 0 ≤ 1 + Tg) (hD : DelMass L k Tg)
    (rS ℓS : CoarseWindowU → ℝ) (nbS : CoarseWindowU → ℕ)
    (hbins : ∀ w ∈ segWins d.y d.es (Real.log N), 0 ≤ rS w ∧ 0 < ℓS w ∧ 1 ≤ rS w + (nbS w - 1) * ℓS w)
    {M0 MH M1 INFL : ℝ} (hM0 : M true k (L.map (scale (uw 0))) ≤ M0)
    (hMH : M true k (L.map (scale (uw 1))) ≤ MH) (hM1 : M true k (L.map (scale (uw 2))) ≤ M1)
    (hINFL : 0 ≤ INFL)
    (hsupp : ∀ d ∈ (toSieve h k).supp, (toSieve h k).wt d ≠ 0 → Real.log (d : ℝ) ≤ INFL) :
    switchedTripleSum .linear N (Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000))
        (Real.exp ((edgeU d.y (Real.log N) : ℝ) / 100000)) ≤
      ((2 * b / v) * Real.exp (logZs - a) +
        (1 + Tg) * ((Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 1) /
          (Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000) - 2)) *
          RVexpr ((edgeU e0 (Real.log N) : ℝ) / 100000) logZs b * ((d.MN : ℝ) / (F : ℝ) ^ 3) +
        (2 * a * Real.exp (-a / 2) / v) *
          ((segWins d.y d.es (Real.log N)).map fun w => (1 / (w.facDen : ℝ)) *
            winE (winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000))
              (Real.exp ((w.qHiU : ℝ) / 100000))
              (winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000))
              (Real.exp ((w.rHiU : ℝ) / 100000))
              (envC w b (rS w) (ℓS w) (nbS w)) (envS w (rS w) (ℓS w) (nbS w))
              (envS w (rS w) (ℓS w) (nbS w)) M0 MH M1 INFL).sum) *
      (modeVolumeX .linear (N : ℝ) * sieveVolume N (Real.exp ((edgeU e0 (Real.log N) : ℝ) / 100000))) := by
  have hF := F_pos
  have hd' := hd
  simp only [segCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hd'
  obtain ⟨⟨⟨⟨⟨⟨⟨hhg, hy2⟩, h3y⟩, htop⟩, hyL0⟩, hps⟩, hsp⟩, hsum⟩ := hd'
  simp only [winCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨⟨⟨⟨⟨hes, hlast⟩, hz19⟩, hy16⟩, hzy⟩, hpb⟩ := hw
  set Lg := Real.log (N : ℝ) with hLg
  have hL : 0 ≤ Lg := le_trans (by positivity) h0
  have hmass := seg_mass_le hGRH hU hLow hd hN_pos h0 h1
  -- edges
  have hz19' : (1900000 : ℕ) ≤ edgeU e0 Lg := by
    have h19 := slope_ge (c := 19) (by norm_num) (by exact_mod_cast hz19) h0
    have := (edge_lo (e := e0) (L := Lg))
    have : (1900000 : ℝ) ≤ edgeU e0 Lg := by linarith
    exact_mod_cast this
  have hy' : (1601000 : ℕ) ≤ edgeU d.y Lg := by
    have h16 := slope_ge (e := d.y) (c := 16011 / 1000) (by norm_num)
      (by have : ((16011 * F * F : ℕ) : ℝ) ≤ ((d.y * d.L0 * 1000 : ℕ) : ℝ) := by exact_mod_cast hy16
          push_cast at this; linarith) h0
    have := (edge_lo (e := d.y) (L := Lg))
    have : (1601000 : ℝ) ≤ edgeU d.y Lg := by linarith
    exact_mod_cast this
  have hzy' : edgeU e0 Lg ≤ edgeU d.y Lg := edgeU_mono hzy hL
  -- pieces
  have hinc : ∀ p ∈ consPairs d.es, p.1 ≤ p.2 := fun p hp => (hps p hp).1
  have hpz : ∀ pr ∈ segPairs d.es Lg, edgeU e0 Lg ≤ pr.1 := by
    intro pr hpr
    unfold segPairs at hpr
    rw [consPairs_map] at hpr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
    exact edgeU_mono (consPairs_ge d.es e0 (by rw [hes]; simp) hinc p hp) hL
  have hpb' : ∀ pr ∈ segPairs d.es Lg, pr.1 + 2 * edgeU d.y Lg ≤ bUof Lg := by
    intro pr hpr
    unfold segPairs at hpr
    rw [consPairs_map] at hpr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hpr
    obtain ⟨hle, hmarg⟩ := hpb p hp
    have e1 := edge_hi (e := p.1) hL
    have e2 := edge_hi (e := d.y) hL
    have b1 := bU_lo (L := Lg)
    have hm : (2 : ℝ) / 100000 ≤ (((F - p.1 - 2 * d.y : ℕ) : ℝ)) / F * Lg :=
      slope_ge (by norm_num) (by
        have : ((2 * F * F : ℕ) : ℝ) ≤ (((F - p.1 - 2 * d.y) * d.L0 * 100000 : ℕ) : ℝ) := by
          exact_mod_cast hmarg
        push_cast at this ⊢; linarith) h0
    have hc : (((F - p.1 - 2 * d.y : ℕ) : ℝ)) / F * Lg = Lg - (p.1 : ℝ) / F * Lg - 2 * ((d.y : ℝ) / F * Lg) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; field_simp
    have : ((edgeU p.1 Lg : ℕ) : ℝ) + 2 * (edgeU d.y Lg : ℕ) < (bUof Lg : ℕ) := by
      have h5 : (edgeU p.1 Lg : ℝ) / 100000 + 2 * ((edgeU d.y Lg : ℝ) / 100000) < (bUof Lg : ℝ) / 100000 := by
        linarith
      have h6 : ((edgeU p.1 Lg : ℝ) + 2 * (edgeU d.y Lg : ℝ)) / 100000 < (bUof Lg : ℝ) / 100000 := by
        rw [add_div, mul_div_assoc]; exact h5
      rwa [div_lt_div_iff_of_pos_right (by norm_num)] at h6
    exact_mod_cast this.le
  have hpairs : ∀ u : ℝ, (edgeU e0 Lg : ℝ) / 100000 < u → u ≤ (edgeU d.y Lg : ℝ) / 100000 →
      u + 2 * ((edgeU d.y Lg : ℝ) / 100000) < (bUof Lg : ℝ) / 100000 →
      ∃ pr ∈ segPairs d.es Lg, (pr.1 : ℝ) / 100000 < u ∧ u ≤ (pr.2 : ℝ) / 100000 := by
    have hsp : segPairs d.es Lg =
        (edgeU e0 Lg :: rest.map fun e => edgeU e Lg).zip (rest.map fun e => edgeU e Lg) := by
      unfold segPairs; rw [hes, List.map_cons, consPairs_eq_zip]
    rw [hsp]
    refine chain_hpairs _ (Or.inl (le_of_eq ?_))
    have : (edgeU e0 Lg :: rest.map fun e => edgeU e Lg) = (e0 :: rest).map fun e => edgeU e Lg := rfl
    simp only [this, List.getLast_map, hlast]
  exact switched_segment_grh hGRH heven hN_pos ha2 hlo hhi bU_lo hv_pos hv hz19' hy' hzs hzls h hP k hset hz
    hT hD (segPairs d.es Lg) hpairs hpz hpb' hzy' hmass rS ℓS nbS hbins hM0 hMH hM1 hINFL hsupp

end ChenRay.Switched
