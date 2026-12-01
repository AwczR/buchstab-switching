import ChenRay.Switched.HarmSharp
import ChenRay.Switched.SegmentFam
import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQrSoundHarmonics

/-!
# Window harmonic sums (premises `hHQ`, `hHR`)

`Σ_{q ∈ coarseWinQ N w} 1/q ≤ winH (qLoU/10⁵) (qHiU/10⁵)` and the same for `r`, under GRH, for
windows with `log`-lower edge `≥ 19`. With `u ≤ v`,

`winH u v = log(v/u) + min(harmErrHi u v, (3/25)(u e^{-u/2} + v e^{-v/2}),
                          (1/25)(u e^{-u/2} + v e^{-v/2} + (v-u)(u+1) e^{-u/2}))`,

the minimum of the three GRH bounds available (`invMass_le`, k2's `sumInvPrimesIcc_le_ep_real` and
`sumInvPrimesIcc_le_th_real`); the last two are the two branches of `harm.py`'s `harm_analytic`,
so `winH` is never larger than the certificate's `H.hi`.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
  Finset

noncomputable def winHErr (u v : ℝ) : ℝ :=
  min (harmErrHi u v)
    (min ((3 / 25 : ℝ) * u * Real.exp (-u / 2) + (3 / 25 : ℝ) * v * Real.exp (-v / 2))
      ((1 / 25 : ℝ) * (u * Real.exp (-u / 2) + v * Real.exp (-v / 2) +
        (v - u) * (u + 1) * Real.exp (-u / 2))))

noncomputable def winH (u v : ℝ) : ℝ :=
  if u ≤ v then Real.log (v / u) + winHErr u v else 0

lemma winSet_sub_Icc (N : ℕ) (u v : ℝ) :
    (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter
        (fun p => p.Prime ∧ ¬ p ∣ N) ⊆
      (Finset.Icc 2 (Nat.floor (Real.exp v))).filter
        (fun p : ℕ => p.Prime ∧ Real.exp u ≤ (p : ℝ)) := by
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
  obtain ⟨⟨h1, h2⟩, hpr, _⟩ := hp
  exact ⟨⟨hpr.two_le, h2⟩, hpr, ((Nat.floor_lt (Real.exp_pos u).le).mp h1).le⟩

lemma winSet_sub_prime (N : ℕ) (u v : ℝ) :
    (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter
        (fun p => p.Prime ∧ ¬ p ∣ N) ⊆
      (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime :=
  fun p hp => by
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩

theorem winSum_le (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ) {u v : ℝ} (hu : 19 ≤ u) :
    ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter
        (fun p => p.Prime ∧ ¬ p ∣ N), (1 : ℝ) / (p : ℝ) ≤ winH u v := by
  have hnn : ∀ p ∈ (Finset.Icc 2 (Nat.floor (Real.exp v))).filter
      (fun p : ℕ => p.Prime ∧ Real.exp u ≤ (p : ℝ)), (0 : ℝ) ≤ 1 / (p : ℝ) :=
    fun p _ => by positivity
  unfold winH
  split_ifs with huv
  · have hIcc : ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter
        (fun p => p.Prime ∧ ¬ p ∣ N), (1 : ℝ) / (p : ℝ) ≤ sumInvPrimesIcc u v :=
      Finset.sum_le_sum_of_subset_of_nonneg (winSet_sub_Icc N u v) fun p hp _ => hnn p hp
    have hP : ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter
        (fun p => p.Prime ∧ ¬ p ∣ N), (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v))).filter Nat.Prime,
          (1 : ℝ) / (p : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (winSet_sub_prime N u v) fun p _ _ => by positivity
    have h1 := invMass_le hGRH hu huv
    have h2 := sumInvPrimesIcc_le_ep_real hGRH (by linarith : (32 / 10 : ℝ) ≤ u) huv
    have h3 := sumInvPrimesIcc_le_th_real hGRH (by linarith : (8 : ℝ) ≤ u) huv
    unfold winHErr
    rcases min_choice (harmErrHi u v) (min ((3 / 25 : ℝ) * u * Real.exp (-u / 2) +
        (3 / 25 : ℝ) * v * Real.exp (-v / 2)) ((1 / 25 : ℝ) * (u * Real.exp (-u / 2) +
        v * Real.exp (-v / 2) + (v - u) * (u + 1) * Real.exp (-u / 2))))
      with h | h <;> rw [h]
    · linarith
    · rcases min_choice ((3 / 25 : ℝ) * u * Real.exp (-u / 2) +
          (3 / 25 : ℝ) * v * Real.exp (-v / 2)) ((1 / 25 : ℝ) * (u * Real.exp (-u / 2) +
          v * Real.exp (-v / 2) + (v - u) * (u + 1) * Real.exp (-u / 2))) with h' | h' <;> rw [h'] <;>
        linarith
  · push Not at huv
    have hempty : Finset.Ioc (Nat.floor (Real.exp u)) (Nat.floor (Real.exp v)) = ∅ :=
      Finset.Ioc_eq_empty (not_lt.mpr (Nat.floor_mono (Real.exp_le_exp.mpr huv.le)))
    rw [hempty]; simp

theorem winQ_le (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ) (w : CoarseWindowU)
    (hq : 1900000 ≤ w.qLoU) :
    ∑ q ∈ coarseWinQ N w, (1 : ℝ) / (q : ℝ) ≤
      winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000) :=
  winSum_le hGRH N (by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 19 * 100000 ≤ w.qLoU))

theorem winR_le (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ) (w : CoarseWindowU)
    (hr : 1900000 ≤ w.rLoU) :
    ∑ r ∈ coarseWinR N w, (1 : ℝ) / (r : ℝ) ≤
      winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000) :=
  winSum_le hGRH N (by rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : 19 * 100000 ≤ w.rLoU))

/-- `hHQ`, `hHR` of `switched_segment_fam` for the family windows, with `HQ`, `HR` given by `winH`. -/
theorem famWindows_harm (hGRH : CitedPremises.UpstreamGRHPremise) (N : ℕ)
    {pairs : List (ℕ × ℕ)} {zU yU bU : ℕ} (hz : 1900000 ≤ zU) (hzy : zU ≤ yU)
    (hpz : ∀ pr ∈ pairs, zU ≤ pr.1) (hpb : ∀ pr ∈ pairs, pr.1 + 2 * yU ≤ bU) :
    ∀ w ∈ famWindows pairs yU bU,
      (∑ q ∈ coarseWinQ N w, (1 : ℝ) / (q : ℝ) ≤
        winH ((w.qLoU : ℝ) / 100000) ((w.qHiU : ℝ) / 100000)) ∧
      (∑ r ∈ coarseWinR N w, (1 : ℝ) / (r : ℝ) ≤
        winH ((w.rLoU : ℝ) / 100000) ((w.rHiU : ℝ) / 100000)) := by
  intro w hw
  obtain ⟨hq, hr, _⟩ := famWindows_props hpb w hw
  refine ⟨winQ_le hGRH N w ?_, winR_le hGRH N w (by omega)⟩
  rcases hq with ⟨pr, hpr, he⟩ | he
  · have := hpz pr hpr; omega
  · omega

end ChenRay.Switched
