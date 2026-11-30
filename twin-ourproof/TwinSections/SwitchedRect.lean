import TwinSections.SwitchedDefs

/-!
# Twin switched branch: the geometric switch and rectangle columns

Twin analogues of `ChenSections.UpperBranchRect.switch_into_rectangles`,
`ChenSections.UpperBranchWeights.switched_charge` and
`ChenSections.UpperErrorRect.rectColumn_error`, with rectangles of length `X`
and residue `2`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections
open Real Finset ChenSections ChenSections.UpperSupport ChenSections.UpperBranchRect
open ChenSections.UpperBranchWeights ChenSections.UpperBranchProof
open ChenSections.UpperErrorProjection ChenSections.UpperErrorNonunits ChenSections.UpperErrorRect
open scoped Classical

private theorem ordered_products_eq' {r s r' s' : ℕ}
    (hr : r.Prime) (hr' : r'.Prime) (hs' : s'.Prime)
    (hrs : r ≤ s) (hrs' : r' ≤ s') (he : r*s=r'*s') : r=r' ∧ s=s' := by
  have hd : r ∣ r'*s' := he ▸ dvd_mul_right r s
  rcases hr.dvd_mul.mp hd with ha | hb
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hr').mp ha
    exact ⟨rfl,Nat.eq_of_mul_eq_mul_left hr.pos he⟩
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr hs').mp hb
    rw [mul_comm r' r] at he
    have h' := Nat.eq_of_mul_eq_mul_left hr.pos he
    omega

/-- Enlarge all twin switched triples into geometric rectangles of length `X`;
the sieve condition on `qrs - 2` becomes the congruence sieve `q·n ≢ 2`. -/
theorem twin_switch_into_rectangles (X : ℕ) {z y : ℝ} (hz : 0 < z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p ∣ 2) :
    (twinSwitchedTriples X z y).card ≤ ∑ i ∈ occupied X z y,
      (twinRectSifted X (blockStart z i) (blockEnd z y i) y P).card := by
  classical
  rw [← Finset.card_sigma]
  let encode (t : ℕ × ℕ × ℕ) : (i : ℕ) × (ℕ × ℕ) :=
    ⟨blockIndex z t.1,t.1,t.2.1*t.2.2⟩
  apply Finset.card_le_card_of_injOn encode
  · rintro ⟨q,r,s⟩ ht
    obtain ⟨⟨hqN',_,_⟩,hq,hr,hs,hqz,hqy,hry,hrs,hprod,_,hkeep⟩ := mem_twinSwitchedTriples.mp ht
    have hqN : q ∈ range X := Finset.mem_range.mpr hqN'
    have hm : q ∈ mediumPrimes X z y := Finset.mem_filter.mpr ⟨hqN,hq,hqz,hqy⟩
    have hrpos := hr.two_le
    have hspos := hs.two_le
    have hqp := hq.two_le
    change q*r*s < X at hprod
    have hrs2 : 2 ≤ r*s := by nlinarith
    have hqrs : 4 ≤ q*r*s := by
      rw [Nat.mul_assoc]; nlinarith
    have hn : r*s < X := by nlinarith
    have hblk := block_contains hz hqz hqy
    have hZ : 0 < blockStart z (blockIndex z q) := mul_pos hz (exp_pos _)
    have hnr : (↑(r*s) : ℝ) ≤ X/blockStart z (blockIndex z q) := by
      apply (le_div_iff₀ hZ).mpr
      calc
        _ ≤ (r*s:ℕ)*(q:ℝ) := mul_le_mul_of_nonneg_left hblk.1 (by positivity)
        _ ≤ _ := by exact_mod_cast (show (r*s)*q ≤ X by nlinarith)
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_image.mpr ⟨q,hm,rfl⟩,Finset.mem_filter.mpr ⟨?_,?_⟩⟩
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨hqN,Finset.mem_range.mpr hn⟩,hq,hblk.1,hblk.2,hnr,r,s,hr,hs,hry,hrs,rfl⟩
    · intro p hp hcong
      obtain ⟨hpr,hpy,hnd⟩ := hP p hp
      change Nat.ModEq p (q*(r*s)) 2 at hcong
      rw [←Nat.mul_assoc] at hcong
      have hdiv := (Nat.modEq_iff_dvd' (by omega : 2 ≤ q*r*s)).mp hcong.symm
      rcases hkeep p (Nat.mem_primeFactors.mpr ⟨hpr,hdiv,(show q*r*s - 2 ≠ 0 by omega)⟩) with a|a
      · exact hnd a
      · exact (not_lt_of_ge a) hpy
  · rintro ⟨q,r,s⟩ ht ⟨q',r',s'⟩ ht' he
    obtain ⟨_,_,hr,hs,_,_,_,hrs,_⟩ := mem_twinSwitchedTriples.mp ht
    obtain ⟨_,_,hr',hs',_,_,_,hrs',_⟩ := mem_twinSwitchedTriples.mp ht'
    have same := congrArg (fun t : (i : ℕ) × (ℕ × ℕ) => t.2) he
    have hq := congrArg Prod.fst same
    have hn := congrArg Prod.snd same
    change q=q' at hq
    change r*s=r'*s' at hn
    obtain ⟨rfl,rfl⟩ := ordered_products_eq' hr hr' hs' hrs hrs' hn
    subst q'
    rfl

/-- Summing a pointwise upper row over the twin rectangles. -/
theorem twin_switched_charge (X : ℕ) (z y : ℝ) (hz : 0 < z) (P : Finset ℕ) (R : DivisorRow)
    (hP : ∀ p ∈ P, p.Prime ∧ (p:ℝ) < y ∧ ¬p∣2) (hR : R.bounded)
    (hpoint : ∀ i ∈ occupied X z y, ∀ v ∈ rectPairs X (blockStart z i) (blockEnd z y i) y,
      (if twinRectKeep P v then (1:ℝ) else 0) ≤
        divisorWeight R.divisors R.coefficient (fun d => Nat.ModEq d (v.1*v.2) 2)) :
    ((twinSwitchedTriples X z y).card:ℝ) ≤
      R.mass * (∑ i ∈ occupied X z y, ((rectPairs X (blockStart z i) (blockEnd z y i) y).card:ℝ)) +
      ∑ i ∈ occupied X z y, ∑ d ∈ R.divisors,
        |((twinRectColumn X (blockStart z i) (blockEnd z y i) y d).card:ℝ) -
         ((rectPairs X (blockStart z i) (blockEnd z y i) y).card:ℝ)/(d.totient:ℝ)| := by
  classical
  have hcard := Nat.cast_le (α := ℝ) |>.mpr (twin_switch_into_rectangles X hz P hP)
  push_cast at hcard
  apply hcard.trans
  rw [Finset.mul_sum, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  let A := rectPairs X (blockStart z i) (blockEnd z y i) y
  let dtest := fun (v : ℕ × ℕ) d => Nat.ModEq d (v.1*v.2) 2
  have hsum := Finset.sum_le_sum (hpoint i hi)
  have hcols := sum_of_divisor_columns A dtest R.divisors R.coefficient
  have hleft : (∑ v ∈ A, if twinRectKeep P v then (1:ℝ) else 0) =
      ((twinRectSifted X (blockStart z i) (blockEnd z y i) y P).card:ℝ) := by
    rw [←Finset.sum_filter]; simp [twinRectSifted,A]
  rw [hleft,hcols] at hsum
  apply hsum.trans
  unfold DivisorRow.mass
  rw [Finset.sum_mul, ←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro d hd
  have hcol : column A dtest d = ((twinRectColumn X (blockStart z i) (blockEnd z y i) y d).card:ℝ) := by
    unfold column twinRectColumn A dtest
    congr 2
    ext v
    simp
  rw [←hcol]
  change _ ≤ R.coefficient d/(d.totient:ℝ)*A.card + |column A dtest d - (A.card:ℝ)/(d.totient:ℝ)|
  have h := mul_le_mul_of_nonneg_right (hR _ hd) (abs_nonneg (column A dtest d - (A.card:ℝ)/(d.totient:ℝ)))
  rw [←abs_mul,one_mul] at h
  have bound := (le_abs_self _).trans h
  calc
    _ = R.coefficient d/(d.totient:ℝ)*A.card +
        R.coefficient d*(column A dtest d - (A.card:ℝ)/(d.totient:ℝ)) := by ring
    _ ≤ _ := add_le_add le_rfl bound

/-- Fixed-modulus remainder of a twin rectangle column (residue `2`). -/
theorem twinRectColumn_error (X d : ℕ) [NeZero d] (hc : (2:ℕ).Coprime d)
    (Z Y y z : ℝ) (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) :
    |((twinRectColumn X Z Y y d).card:ℝ) - (rectPairs X Z Y y).card/(d.totient:ℝ)| ≤
      (1/(d.totient:ℝ)) * (∑ χ ∈ (@Finset.erase (DirichletCharacter ℂ d) (fun a b => Classical.propDecidable (a = b)) Finset.univ 1),
        ‖characterColumn (primeColumn X Z Y) χ‖*‖characterColumn (semiprimeColumn X Z y) χ‖)
      + 2 * ⌊Y⌋₊ * ⌊(X:ℝ)/Z⌋₊ * d.primeFactors.card / (z*d.totient) := by
  have hZ := hz.trans_le hzZ
  let s := primeColumn X Z Y
  let t := semiprimeColumn X Z y
  have hs : s ⊆ Finset.Icc 1 ⌊Y⌋₊ := by
    intro q hq
    obtain ⟨_,hp,_,hu⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨hp.one_le,Nat.le_floor hu.le⟩
  have ht : t ⊆ Finset.Icc 1 ⌊(X:ℝ)/Z⌋₊ := by
    intro n hn
    obtain ⟨_,hu,r,w,hr,hw,_,_,rfl⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hr.pos hw.pos,Nat.le_floor hu⟩
  have hsr : ∀ n ∈ s, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,hn,hl,_⟩ := Finset.mem_filter.mp hn
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hn).mp hd
    exact hzZ.trans hl
  have htr : ∀ n ∈ t, ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
    intro n hn p hp hd
    obtain ⟨_,_,r,w,hr,hw,hyr,hrw,rfl⟩ := Finset.mem_filter.mp hn
    rcases hp.dvd_mul.mp hd with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
      exact hzy.trans hyr
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hw).mp h
      exact (hzy.trans hyr).trans (by exact_mod_cast hrw)
  have h1 := rectangle_nonprincipal s t 2 d hc
  have h2 := full_center_cost s t (NeZero.ne d) hz hs ht hsr htr
  rw [abs_sub_comm] at h2
  have h3 := (abs_sub_le ((congruentPairs s t 2 d).card:ℝ) _ ((s.card:ℝ)*t.card/d.totient)).trans
    (add_le_add h1 h2)
  simpa only [twinRectColumn, rectPairs_eq, Finset.card_product, Nat.cast_mul, congruentPairs, s, t] using h3

end TwinSections
