import TwinSections.SwitchedRect
import ChenSections.UpperBranchBlockBudget

/-!
# Twin switched branch: conductor regrouping and block budget

Twin analogues of `ChenSections.UpperBranchConductor.rect_to_primitive` and
`ChenSections.UpperBranchBlockBudget.block_error_of_small_windows`: the length
is `N := X` (rectangles, prime and semiprime columns) and the residue is `2`,
so every odd modulus is admissible.  The variable named `N` below is the
natural length `X`.

Adapted from Our-Proof, *The global 1+2 Goldbach conjecture*, Shen–Li et al.,
`section-2-3-lean` (used with the authors' consent).
-/

namespace TwinSections
open Real Finset ChenSections ChenSections.UpperErrorRect ChenSections.UpperErrorProjection
open ChenSections.TailConductor ChenSections.UpperBranchRect
open scoped Classical

/-- The principal-character deletion and regrouping by the true primitive
conductor for the actual rectangular prime and semiprime columns. -/
theorem twin_rect_to_primitive (N H : ℕ) (D : Finset ℕ) (Z Y y z L : ℝ)
    (hz : 0 < z) (hzZ : z ≤ Z) (hzy : z ≤ y) (hY : 0 ≤ Y) (hH : 10 ≤ log H) (hH' : log H ≤ L/2)
    (hD : ∀ d ∈ D, 0<d ∧ Squarefree d ∧ Odd d ∧ d≤H) :
    (∑ d ∈ D, |((twinRectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)|) ≤
       (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, primitiveColumnCost
         (primeColumn N Z Y) (semiprimeColumn N Z y) (fun n => (n:ℤ)) (fun n => (n:ℤ))
          (fun _ => 1) (fun _ => 1) s r) + 2*((N:ℝ)/Z*Y)*L^2/z := by
  let X := (N:ℝ)/Z
  let Q := primeColumn N Z Y
  let M := semiprimeColumn N Z y
  let value := fun (d:ℕ) => (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ d),
      ‖characterColumn Q χ‖*‖characterColumn M χ‖)/(d.totient:ℝ)
  let W := X*Y
  have hX : 0 ≤ X := div_nonneg (Nat.cast_nonneg _) (hz.le.trans hzZ)
  have hL0 : 0 ≤ L := by linarith
  have hW : 0 ≤ W := mul_nonneg hX hY
  have hH0 : 0 ≤ log H := by linarith
  have hh := TailHarmonic.odd_reciprocal_totient hH D
    (fun d hd => ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2⟩)
  have hp := nonprincipal_to_primitive Q M (fun n => (n:ℤ)) (fun n => (n:ℤ))
    (fun _ => 1) (fun _ => 1) H D (fun d hd =>
      ⟨(hD d hd).2.1,(hD d hd).2.2.1,(hD d hd).2.2.2⟩)
  have heq (d : ℕ) (χ : DirichletCharacter ℂ d) (T : Finset ℕ) :
      column T (fun n:ℕ => (n:ℤ)) (fun _ => (1:ℂ)) χ = characterColumn T χ := by
    simp [column,characterColumn]
  simp_rw [heq] at hp
  have hfloor : (⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ) ≤ W := by
    unfold W; rw [mul_comm X Y]
    exact mul_le_mul (Nat.floor_le hY) (Nat.floor_le hX) (Nat.cast_nonneg _) hY
  have hc (d : ℕ) (hd : d ∈ D) :
      |((twinRectColumn N Z Y y d).card:ℝ)-(rectPairs N Z Y y).card/(d.totient:ℝ)| ≤
        value d + (2*W*L/z)*(1/(d.totient:ℝ)) := by
    obtain ⟨hpos,_,hodd,hDH⟩ := hD d hd
    have hcop : (2:ℕ).Coprime d := (Nat.coprime_two_left).mpr hodd
    let _ : NeZero d := ⟨hpos.ne'⟩
    have h := twinRectColumn_error N d hcop Z Y y z hz hzZ hzy
    have hlog := log_le_log (by exact_mod_cast hpos : 0<(d:ℝ)) (by exact_mod_cast hDH : (d:ℝ)≤H)
    have hw := (UpperProduct.primeFactors_card_le d hpos.ne').trans (show 2*log d ≤ L by linarith)
    have hp0 : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hpos
    apply h.trans
    apply add_le_add
    · unfold value; rw [one_div_mul_eq_div]
    · calc
        _ = 2*((⌊Y⌋₊:ℝ)*(⌊X⌋₊:ℝ))*d.primeFactors.card/(z*d.totient) := by ring
        _ ≤ 2*W*L/(z*d.totient) := by
          apply div_le_div_of_nonneg_right _ (mul_pos hz hp0).le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hfloor (by norm_num)) hw (Nat.cast_nonneg _)
            (by positivity)
        _ = _ := by field_simp
  have hsum := sum_le_sum hc
  rw [sum_add_distrib,←mul_sum] at hsum
  apply hsum.trans (add_le_add hp ?_)
  have hsum' := mul_le_mul_of_nonneg_left hh (show 0≤2*W*L/z by positivity)
  apply hsum'.trans
  change (2*W*L/z)*(1.1*log H) ≤ 2*W*L^2/z
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hz.le
  have hw := mul_le_mul_of_nonneg_left (show 1.1*log H ≤ L by linarith) (show 0 ≤ 2*W*L by positivity)
  nlinarith only [hw]


end TwinSections

namespace TwinSections
open Real Finset ChenSections ChenSections.TailConductor ChenSections.UpperBranchRect
open ChenSections.UpperErrorRect ChenSections.UpperBranchLowConductor ChenSections.UpperBranchBlockBudget

/-- Summing the primitive and principal discrepancies of one occupied
rectangle against every actual odd squarefree modulus in the support. -/
theorem twin_block_error_of_small_windows (N : ℕ) {L : ℝ} (hN : 0 < (N:ℝ)) (hlog : log N=L) (hL : 4600 ≤ L)
    (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ∈ Finset.Icc 1 ⌊√N/L^6⌋₊ ∧ Squarefree d ∧ Odd d)
    (hwin : SmallCharacterWindows N L)
    (i : ℕ) (hi : i ∈ occupied N (exp (0.089*L)) (exp (L/3))) :
    twinBlockError N L D i ≤ 72*(√N/L^6)*√(1.0001*N)+26*(1.0001*N)*L^2*exp (-0.089*L/6) := by
  let z := exp (0.089*L)
  let y := exp (L/3)
  let Z := blockStart z i
  let Y := blockEnd z y i
  let X := (N:ℝ)/Z
  let W := X*Y
  let H := ⌊√N/L^6⌋₊
  let R := exp (log Y/6)
  let value := fun s r => primitiveColumnCost (primeColumn N Z Y) (semiprimeColumn N Z y)
        (fun n => (n:ℤ)) (fun n => (n:ℤ)) (fun _ => 1) (fun _ => 1) s r
  have hL0 : 0 < L := by linarith
  have hz : 1 ≤ z := one_le_exp (by positivity)
  obtain ⟨hzZ,hZY,hYy,hYX,ht,ht',hRZ,hW⟩ := UpperBranchGeometry.occupied_geometry N hN hlog hL i hi
  change z ≤ Z at hzZ
  change Z < Y at hZY
  change Y ≤ y at hYy
  change Y ≤ X at hYX
  change 0.089*L ≤ log Y at ht
  change log Y ≤ L at ht'
  change exp (log Y/3) ≤ Z at hRZ
  change W ≤ 1.0001*N at hW
  have hYpos : 0 < Y := (zero_lt_one.trans_le (hz.trans hzZ)).trans hZY
  have hXpos := hYpos.trans_le hYX
  have hWpos : 0 < W := mul_pos hXpos hYpos
  have hHN := UpperBranchGeometry.modulus_level N hN hlog hL
  change 10 ≤ log H ∧ log H ≤ L/2 at hHN
  have hHnn : 0 ≤ log H := by linarith [hHN.1]
  have hR1 : 1 ≤ R := one_le_exp (by linarith)
  have hYN : Y ≤ N := hYy.trans (by rw [←exp_log hN,hlog]; exact exp_le_exp.mpr (by linarith))
  have hrZ (r : ℕ) (hrR : (r:ℝ)<R) : (r:ℝ)^2 ≤ Z := by
    have hr' : (r:ℝ)^2 ≤ exp (log Y/3) := by
      have h : (r:ℝ)^2 ≤ R^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrR.le _
      apply h.trans_eq
      rw [show R^2=exp ((2:ℕ)*(log Y/6)) by rw [exp_nat_mul]]
      congr 1; push_cast; ring
    exact hr'.trans hRZ
  have hlogY := log_nonneg (hz.trans (hzZ.trans hZY.le))
  have hZpos : 0 < Z := zero_lt_one.trans_le (hz.trans hzZ)
  have hratio := log_le_log hYpos (show Y ≤ 1.0001*Z from min_le_left _ _)
  rw [log_mul (by norm_num) hZpos.ne'] at hratio
  have hZlog := log_le_log (exp_pos _) hzZ
  change log (exp (0.089*L)) ≤ log Z at hZlog
  rw [log_exp] at hZlog
  have hsmall (r : ℕ) (hr : 1 < r) (hrR : (r:ℝ) < R) : log r ≤ 0.167*log Z := by
    have hrlog := log_le_log (by exact_mod_cast Nat.zero_lt_of_lt hr : 0 < (r:ℝ)) hrR.le
    change log r ≤ log (exp (log Y/6)) at hrlog
    rw [log_exp] at hrlog
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.0001)]
  have hl := low_conductor_total_of_columns N H (y:=y) (2+10*√Y*log Y) (hz.trans hzZ)
    (zero_le_one.trans hR1) hHN.1 (by positivity) (fun s r hs hr hrR χ hc =>
      hwin Z Y hzZ hZY.le hYN s r hs hr (hrZ r hrR) (hsmall r hr hrR) χ hc)
  have hsqrt : exp (log Y/2)=√Y := by rw [←log_sqrt hYpos.le,exp_log (sqrt_pos.mpr hYpos)]
  have hthird := log_le_log hYpos hYy
  change log Y ≤ log (exp (L/3)) at hthird
  rw [log_exp] at hthird
  have hln := UpperBranchRectError.low_conductor_budget (X:=X) hXpos.le hL ht (by linarith) hHnn hHN.2
  rw [exp_log hYpos,hsqrt] at hln
  have hlow : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),
      value s r) ≤ 6*W*L^2*exp (-0.089*L/6) := hl.trans hln
  have hYY : (1:ℝ) ≤ Y := hz.trans (hzZ.trans hZY.le)
  have hXX : (1:ℝ) ≤ X := hYY.trans hYX
  have hh := total_large_conductor_nat (show 1 ≤ ⌊Y⌋₊ from Nat.le_floor (by simpa using hYY))
    (show 1 ≤ ⌊X⌋₊ from Nat.le_floor (by simpa using hXX)) (Nat.floor_le hYpos.le) (Nat.floor_le hXpos.le)
    hR1 hHN.1 (primeColumn N Z Y) (semiprimeColumn N Z y) (column_supports N Z Y y).1 (column_supports N Z Y y).2
  rw [mul_comm Y X,add_comm (√Y) (√X)] at hh
  have hhigh' := UpperBranchRectError.high_conductor_budget (X:=X) hL ht
    (show exp (log Y) ≤ X by rw [exp_log hYpos]; exact hYX) hHnn hHN.2
  rw [exp_log hYpos] at hhigh'
  have hhigh : (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),
      value s r) ≤ 72*H*√W+18*W*L^2*exp (-0.089*L/6) := by
    apply hh.trans
    dsimp only [W,R]
    linarith only [hhigh']
  have hsplit : (∑ s ∈ cofactors H, ∑ r ∈ conductors H s, value s r) =
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => R≤(r:ℝ)),value s r) +
      (∑ s ∈ cofactors H, ∑ r ∈ (conductors H s).filter (fun r:ℕ => (r:ℝ)<R),value s r) := by
    rw [←sum_add_distrib]; apply sum_congr rfl
    intro s hs
    simpa only [not_le] using (sum_filter_add_sum_filter_not (conductors H s) (fun r:ℕ => R≤(r:ℝ)) (value s)).symm
  have hraw := twin_rect_to_primitive N H D Z Y y z L (exp_pos _) hzZ
    (hzZ.trans (hZY.le.trans hYy)) hYpos.le hHN.1 hHN.2 (fun d hd =>
      ⟨(mem_Icc.mp (hD d hd).1).1,(hD d hd).2.1,(hD d hd).2.2,(mem_Icc.mp (hD d hd).1).2⟩)
  change twinBlockError N L D i ≤ (∑ s ∈ cofactors H, ∑ r ∈ conductors H s,value s r)+2*W*L^2/z at hraw
  rw [hsplit] at hraw
  have hz' : 1/z ≤ exp (-0.089*L/6) := by
    rw [one_div,←exp_neg]; exact exp_le_exp.mpr (by linarith)
  have hdel : 2*W*L^2/z ≤ 2*W*L^2*exp (-0.089*L/6) := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hz' (by positivity)
  have hnum : twinBlockError N L D i ≤ 72*H*√W + 26*W*L^2*exp (-0.089*L/6) := by
    linarith only [hraw,hlow,hhigh,hdel]
  apply hnum.trans; apply add_le_add
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
      (sqrt_le_sqrt hW) (sqrt_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hW (by norm_num)) (sq_nonneg L)) (exp_pos _).le

end TwinSections
