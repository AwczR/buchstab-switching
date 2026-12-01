import ChenRay.Errors.OrdCertValid

/-!
# A rational lower bound for the ordinary net of a segment

Every transcendental factor of `lowerMain - halfMain - sqT - endT - errOrd` at `L1` is a power of
`u = exp(-L1/3024)`:

* `exp(-(j L1/1512)/2) = u^j`, `exp(-((j+1) L1/1512)/2) = u^(j+1)`,
* `e^{a1}/(e^{a1}-1) = 1/(1 - u^(2j))` (`a1 = j L1/1512`),
* `exp(-(1/2 - (j+1)/1512) L1) = u^(1512 - 2(j+1))`, `exp(-L1/2) = u^1512`,
* `exp(Z L1/4536) = 1/u^(2 jlo)` (`Z = 3 jlo`),

and `log((j+1)/j) ≤ 1/j - 1/(2j²) + 1/(3j³)` is checked through `exp`. A list `pw` of rationals with
`pw[0] ≥ 1`, `ub · pw[m] ≤ pw[m+1]` and `u ≤ ub` (`expLowChk` on `1/ub`) bounds `u^m ≤ pw[m]`.
`netChk` evaluates the resulting rational bound; `net_of_chk` is its soundness.
-/

namespace ChenRay.Errors

open ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Labels ChenRay.Pack
  BuchstabSwitchingK2.FiniteSlabs Real

namespace OSegQ

/-! ## The rational bound -/

def P (pw : List ℚ) (m : ℕ) : ℚ := pw.getD m 0

def rdUp (q : ℚ) : ℚ := (⌈q * 2 ^ 80⌉ : ℚ) / 2 ^ 80

def pwChk (ub : ℚ) : List ℚ → Bool
  | a :: b :: l => decide (ub * a ≤ b) && pwChk ub (b :: l)
  | _ => true

def lnUp (j : ℕ) : ℚ := 1 / j - 1 / (2 * j ^ 2) + 1 / (3 * j ^ 3)

def sb (L1 : ℚ) (j : ℕ) (a a1 : ℚ) : ℚ :=
  lnUp j + 1 / 25 * ((j * L1 / 1512) * a + ((j + 1) * L1 / 1512) * a1 +
    (L1 / 1512) * ((j * L1 / 1512) + 1) * a)

/-- The bound of `Hb j (1 + Tp)`, from `a ≥ u^j`, `a1 ≥ u^(j+1)`, `p2 ≥ u^(2j)`. -/
def hT (L1 : ℚ) (b : OBinQ) (a a1 p2 : ℚ) : ℚ := rdUp (sb L1 b.j a a1 / (1 - p2) * (1 + b.Tp))

/-- The bound of `Ebin b`, with `pE ≥ u^(1512 - 2(j+1))`. -/
def eT (L1 vQ : ℚ) (b : OBinQ) (a a1 pE : ℚ) : ℚ :=
  rdUp (2 * sb L1 b.j a a1 * b.Mp / vQ * (pE *
    (max (3127 / 500) (43 / 80 * b.R) + (43 / 80 * (((b.j : ℚ) + 1) / 1512) + 1 / 800) * L1)))

def binOk (b : OBinQ) (p2 : ℚ) : Bool :=
  decide (1 ≤ b.j) && decide (0 ≤ b.Tp) && decide (0 ≤ b.Mp) && decide (p2 < 1) &&
  decide (0 ≤ lnUp b.j) && decide (((b.j : ℚ) + 1) / b.j ≤ taySum (lnUp b.j) 6) &&
  decide (2 * (b.j + 1) ≤ 1512)

/-- The bins in order `j, j+1, …`, with cursors `pw.drop j`, `pw.drop (2j)`,
`pw.reverse.drop (2j+2)`: the sums of the `hT` and of the `eT`. -/
def walk (L1 vQ : ℚ) : ℕ → List ℚ → List ℚ → List ℚ → List OBinQ → Option (ℚ × ℚ)
  | _, _, _, _, [] => some (0, 0)
  | j, pj, p2, pE, b :: bs =>
    if decide (b.j = j) && binOk b (p2.headD 0) then
      match walk L1 vQ (j + 1) (pj.drop 1) (p2.drop 2) (pE.drop 2) bs with
      | some hs => some (hs.1 + hT L1 b (pj.headD 0) ((pj.drop 1).headD 0) (p2.headD 0),
          hs.2 + eT L1 vQ b (pj.headD 0) ((pj.drop 1).headD 0) (pE.headD 0))
      | none => none
    else none

variable (D : OSegQ) (pw : List ℚ)

def vQ : ℚ := D.t0 * D.vs

def eloUp : ℚ := 2 * D.Mlo / D.vQ * (P pw 1512 * (max (3127 / 500) (43 / 80 * D.Rlo) + 1 / 800 * D.L1))

def sqUp : ℚ := D.L1 / (2 * D.vQ * (1 / P pw (2 * D.jlo) - 2))

def endUp : ℚ := 6 * D.L1 / D.vQ * P pw 1512

def netOf (hs : ℚ × ℚ) : ℚ :=
  (1 - D.Tm) - 1 / 2 * hs.1 - D.sqUp pw - D.endUp pw - (D.eloUp pw + 1 / 2 * hs.2)

def netChk (ub ordLo : ℚ) : Bool :=
  decide (0 < ub) && expLowChk (D.L1 / 3024) 16 (1 / ub) && decide (pw.length = 1513) &&
  decide (1 ≤ pw.headD 0) && pwChk ub pw && decide (0 < D.vQ) && decide (0 ≤ D.Mlo) &&
  decide (P pw (2 * D.jlo) < 1 / 2) && decide (0 < D.L1) && decide (2 * D.jlo ≤ 1512) &&
  match walk D.L1 D.vQ D.jlo (pw.drop D.jlo) (pw.drop (2 * D.jlo))
      (pw.reverse.drop (2 * D.jlo + 2)) D.bins with
  | some hs => decide (ordLo ≤ D.netOf pw hs)
  | none => false

/-! ## Soundness -/

lemma le_rdUp (q : ℚ) : q ≤ rdUp q := by
  unfold rdUp
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

lemma pw_sound {u : ℝ} {ub : ℚ} (hu0 : 0 ≤ u) (hub : u ≤ ub) :
    ∀ (l : List ℚ) (c : ℝ), pwChk ub l = true → 0 ≤ c → c ≤ (l.headD 0 : ℝ) →
      ∀ m < l.length, c * u ^ m ≤ (l.getD m 0 : ℝ)
  | [], _, _, _, _, m, hm => by simp at hm
  | [a], c, _, _, hc, m, hm => by
    simp only [List.length_singleton, Nat.lt_one_iff] at hm
    subst hm; simpa using hc
  | a :: b :: l, c, h, hc0, hc, m, hm => by
    unfold pwChk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hab, h⟩ := h
    rcases m with _ | m
    · simpa using hc
    · have ha0 : (0 : ℝ) ≤ a := hc0.trans (by simpa using hc)
      have hcu : c * u ≤ ((b :: l).headD 0 : ℝ) := by
        have h1 : c * u ≤ (a : ℝ) * ub :=
          mul_le_mul (by simpa using hc) hub hu0 ha0
        have h2 : (a : ℝ) * ub ≤ b := by
          have := (Rat.cast_le (K := ℝ)).2 hab; push_cast at this; linarith
        simpa using h1.trans h2
      have := pw_sound hu0 hub (b :: l) (c * u) h (mul_nonneg hc0 hu0) hcu m
        (by simpa using hm)
      simpa [pow_succ, mul_assoc, mul_comm u] using this

lemma exp_neg_nat (m : ℕ) (x : ℝ) : exp (-((m : ℝ) * x)) = exp (-x) ^ m := by
  rw [← Real.exp_nat_mul]; ring_nf

lemma sbin_le {j : ℕ} (hj : 1 ≤ j) {L ℓ p1 p2 : ℝ} (hL : 0 ≤ L)
    (hlog : Real.log (((j : ℝ) + 1) / j) ≤ ℓ)
    (h1 : exp (-(j * L / 1512) / 2) ≤ p1) (h2 : exp (-((j + 1) * L / 1512) / 2) ≤ p2) :
    Sbin j L ≤ ℓ + 1 / 25 * ((j * L / 1512) * p1 + ((j + 1) * L / 1512) * p2 +
      (L / 1512) * ((j * L / 1512) + 1) * p1) := by
  unfold Sbin
  have hA : 0 ≤ (j : ℝ) * L / 1512 := by positivity
  have hB : 0 ≤ ((j : ℝ) + 1) * L / 1512 := by positivity
  have hC : 0 ≤ L / 1512 * ((j : ℝ) * L / 1512 + 1) := by positivity
  have := mul_le_mul_of_nonneg_left h1 hA
  have := mul_le_mul_of_nonneg_left h2 hB
  have := mul_le_mul_of_nonneg_left h1 hC
  nlinarith

lemma headD_drop (l : List ℚ) (n : ℕ) : (l.drop n).headD 0 = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => cases n <;> simp [ih]

lemma getD_reverse (l : List ℚ) (k : ℕ) (hk : k < l.length) :
    l.reverse.getD k 0 = l.getD (l.length - 1 - k) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by omega),
    List.getElem_reverse]

/-- One bin. -/
lemma bin_bound (D : OSegQ) (hL : (0 : ℝ) < D.L1) (hvQ : D.toSeg.v = (D.vQ : ℝ))
    (hv : (0 : ℝ) < D.vQ) (c : OBinQ) {a a1 p2 pE : ℚ}
    (ha : exp (-((c.j : ℝ) * D.L1 / 1512) / 2) ≤ a)
    (ha1 : exp (-(((c.j : ℝ) + 1) * D.L1 / 1512) / 2) ≤ a1)
    (hp2 : exp (-((c.j : ℝ) * D.L1 / 1512)) ≤ p2)
    (hpE : exp (-(1 / 2 - ((c.j : ℝ) + 1) / 1512) * D.L1) ≤ pE) (hok : binOk c p2 = true) :
    D.toSeg.Hb c.j * (1 + (c.Tp : ℝ)) ≤ (hT D.L1 c a a1 p2 : ℝ) ∧
      D.toSeg.Ebin c.toOBin ≤ (eT D.L1 D.vQ c a a1 pE : ℝ) := by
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
  have hSu0 : (0 : ℝ) ≤ (sb D.L1 c.j a a1 : ℝ) := hS0.trans hS
  have hP2R : (p2 : ℝ) < 1 := by exact_mod_cast hP2
  have hHb : D.toSeg.Hb c.j ≤ (sb D.L1 c.j a a1 : ℝ) / (1 - (p2 : ℝ)) := by
    have ha' : exp ((c.j : ℝ) * L / 1512) / (exp ((c.j : ℝ) * L / 1512) - 1) =
        1 / (1 - exp (-((c.j : ℝ) * L / 1512))) := by
      have hpos : 1 < exp ((c.j : ℝ) * L / 1512) := by
        have hjR : (1 : ℝ) ≤ c.j := by exact_mod_cast hj1
        rw [← exp_zero]; apply exp_lt_exp.2; positivity
      rw [exp_neg]
      have h0 : exp ((c.j : ℝ) * L / 1512) - 1 ≠ 0 := by linarith
      have h1 : exp ((c.j : ℝ) * L / 1512) ≠ 0 := (exp_pos _).ne'
      field_simp
    have hHbD : D.toSeg.Hb c.j = exp ((c.j : ℝ) * L / 1512) / (exp ((c.j : ℝ) * L / 1512) - 1) *
        Sbin c.j L := rfl
    rw [hHbD, ha', one_div_mul_eq_div]
    exact div_le_div₀ hSu0 hS (by linarith) (by linarith)
  have hTp0R : (0 : ℝ) ≤ 1 + (c.Tp : ℝ) := by
    have : (0 : ℝ) ≤ c.Tp := by exact_mod_cast hTp0
    linarith
  have hMp0R : (0 : ℝ) ≤ c.Mp := by exact_mod_cast hMp0
  have hv' : (0 : ℝ) < D.toSeg.v := by rw [hvQ]; exact hv
  constructor
  · calc D.toSeg.Hb c.j * (1 + (c.Tp : ℝ)) ≤ (sb D.L1 c.j a a1 : ℝ) / (1 - (p2 : ℝ)) *
          (1 + (c.Tp : ℝ)) := mul_le_mul_of_nonneg_right hHb hTp0R
      _ = ((sb D.L1 c.j a a1 / (1 - p2) * (1 + c.Tp) : ℚ) : ℝ) := by push_cast; ring
      _ ≤ (hT D.L1 c a a1 p2 : ℝ) := by unfold hT; exact_mod_cast le_rdUp _
  · set br : ℝ := max (3127 / 500) (43 / 80 * (c.R : ℝ)) +
      (43 / 80 * (((c.j : ℝ) + 1) / 1512) + 1 / 800) * L with hbr
    have hbr0 : 0 ≤ br := by
      have := le_max_left (3127 / 500 : ℝ) (43 / 80 * (c.R : ℝ))
      have : 0 ≤ (43 / 80 * (((c.j : ℝ) + 1) / 1512) + 1 / 800) * L := by positivity
      linarith
    have hEbD : D.toSeg.Ebin c.toOBin = 2 * Sbin c.j L * (c.Mp : ℝ) / D.toSeg.v *
        (exp (-(1 / 2 - ((c.j : ℝ) + 1) / 1512) * L) * br) := rfl
    have h1 : 2 * Sbin c.j L * (c.Mp : ℝ) / D.toSeg.v ≤
        2 * (sb D.L1 c.j a a1 : ℝ) * (c.Mp : ℝ) / D.toSeg.v :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hMp0R) hv'.le
    have h2 : exp (-(1 / 2 - ((c.j : ℝ) + 1) / 1512) * L) * br ≤ (pE : ℝ) * br :=
      mul_le_mul_of_nonneg_right hpE hbr0
    calc D.toSeg.Ebin c.toOBin ≤ 2 * (sb D.L1 c.j a a1 : ℝ) * (c.Mp : ℝ) / D.toSeg.v *
          ((pE : ℝ) * br) := by
          rw [hEbD]
          exact mul_le_mul h1 h2 (mul_nonneg (exp_pos _).le hbr0) (by positivity)
      _ = ((2 * sb D.L1 c.j a a1 * c.Mp / D.vQ * (pE *
          (max (3127 / 500) (43 / 80 * c.R) + (43 / 80 * (((c.j : ℚ) + 1) / 1512) + 1 / 800) *
            D.L1)) : ℚ) : ℝ) := by
          rw [hvQ, hbr]; push_cast; ring
      _ ≤ (eT D.L1 D.vQ c a a1 pE : ℝ) := by unfold eT; exact_mod_cast le_rdUp _

/-- The walk over the bins. -/
lemma walk_sound (D : OSegQ) (pw : List ℚ) (hlen : pw.length = 1513)
    (hE : ∀ m : ℕ, m ≤ 1512 → ∀ y : ℝ, y = -((m : ℝ) * ((D.L1 : ℝ) / 3024)) →
      exp y ≤ (P pw m : ℝ))
    (hL : (0 : ℝ) < D.L1) (hvQ : D.toSeg.v = (D.vQ : ℝ)) (hv : (0 : ℝ) < D.vQ) :
    ∀ (bins : List OBinQ) (j : ℕ) (hs : ℚ × ℚ),
      walk D.L1 D.vQ j (pw.drop j) (pw.drop (2 * j)) (pw.reverse.drop (2 * j + 2)) bins = some hs →
      (bins.map fun c => D.toSeg.Hb c.j * (1 + (c.Tp : ℝ))).sum ≤ (hs.1 : ℝ) ∧
      (bins.map fun c => D.toSeg.Ebin c.toOBin).sum ≤ (hs.2 : ℝ)
  | [], j, hs, h => by
    simp only [walk, Option.some.injEq] at h
    subst h; simp
  | b :: bs, j, hs, h => by
    unfold walk at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hbj, hok⟩ := hc
    have hok' := hok
    unfold binOk at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok'
    have hj2 : 2 * (b.j + 1) ≤ 1512 := hok'.2
    have e1 : (pw.drop j).drop 1 = pw.drop (j + 1) := by
      rw [List.drop_drop] <;> (try congr 1) <;> omega
    have e2 : (pw.drop (2 * j)).drop 2 = pw.drop (2 * (j + 1)) := by
      rw [List.drop_drop] <;> (try congr 1) <;> omega
    have e3 : (pw.reverse.drop (2 * j + 2)).drop 2 = pw.reverse.drop (2 * (j + 1) + 2) := by
      rw [List.drop_drop] <;> (try congr 1) <;> omega
    rw [e1, e2, e3] at h
    rcases hw : walk D.L1 D.vQ (j + 1) (pw.drop (j + 1)) (pw.drop (2 * (j + 1)))
      (pw.reverse.drop (2 * (j + 1) + 2)) bs with _ | hs'
    · rw [hw] at h; simp at h
    rw [hw] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨ih1, ih2⟩ := walk_sound D pw hlen hE hL hvQ hv bs (j + 1) hs' hw
    subst hbj
    have hA : ((pw.drop b.j).headD 0 : ℚ) = P pw b.j := headD_drop _ _
    have hA1 : ((pw.drop (b.j + 1)).headD 0 : ℚ) = P pw (b.j + 1) := headD_drop _ _
    have hA2 : ((pw.drop (2 * b.j)).headD 0 : ℚ) = P pw (2 * b.j) := headD_drop _ _
    have hAE : ((pw.reverse.drop (2 * b.j + 2)).headD 0 : ℚ) = P pw (1512 - 2 * (b.j + 1)) := by
      rw [headD_drop, getD_reverse _ _ (by omega), hlen]; unfold P; (try congr 1) <;> omega
    rw [hA2] at hok
    have hB := bin_bound D hL hvQ hv b (a := P pw b.j) (a1 := P pw (b.j + 1))
      (p2 := P pw (2 * b.j)) (pE := P pw (1512 - 2 * (b.j + 1)))
      (hE _ (by omega) _ (by ring)) (hE _ (by omega) _ (by push_cast; try ring))
      (hE _ (by omega) _ (by push_cast; try ring))
      (hE _ (by omega) _ (by rw [Nat.cast_sub (by omega)]; push_cast; try ring)) hok
    simp only [List.map_cons, List.sum_cons]
    rw [hA, hA1, hA2, hAE]
    push_cast
    constructor <;> linarith [hB.1, hB.2]

variable {D pw}

theorem net_of_chk (hZ : D.Z = 3 * D.jlo) {ub ordLo : ℚ} (h : D.netChk pw ub ordLo = true) :
    (ordLo : ℝ) ≤ D.toSeg.lowerMain - D.toSeg.halfMain - D.toSeg.sqT - D.toSeg.endT -
      D.toSeg.errOrd := by
  unfold netChk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hub0, hexp⟩, hlen⟩, hhead⟩, hpw⟩, hv0⟩, hMlo0⟩, hPlo⟩, hL0⟩, hjlo⟩,
    hwalk⟩ := h
  rcases hw : walk D.L1 D.vQ D.jlo (pw.drop D.jlo) (pw.drop (2 * D.jlo))
      (pw.reverse.drop (2 * D.jlo + 2)) D.bins with _ | hs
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
  obtain ⟨hH, hEs⟩ := walk_sound D pw hlen hE hLpos hvQ hvR D.bins D.jlo hs hw
  -- the other terms
  have hMlo0R : (0 : ℝ) ≤ D.Mlo := by exact_mod_cast hMlo0
  have hElo : D.toSeg.Elo ≤ (D.eloUp pw : ℝ) := by
    have hex : exp (-(1 / 2) * L) ≤ (P pw 1512 : ℝ) := hE 1512 le_rfl _ (by push_cast; ring)
    set br : ℝ := max (3127 / 500) (43 / 80 * (D.Rlo : ℝ)) + 1 / 800 * L with hbr
    have hbr0 : 0 ≤ br := by
      have := le_max_left (3127 / 500 : ℝ) (43 / 80 * (D.Rlo : ℝ)); positivity
    have hD : D.toSeg.Elo = 2 * (D.Mlo : ℝ) / D.toSeg.v * (exp (-(1 / 2) * L) * br) := rfl
    rw [hD]
    calc 2 * (D.Mlo : ℝ) / D.toSeg.v * (exp (-(1 / 2) * L) * br)
        ≤ 2 * (D.Mlo : ℝ) / D.toSeg.v * ((P pw 1512 : ℝ) * br) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hex hbr0) (by positivity)
      _ = (D.eloUp pw : ℝ) := by unfold eloUp; rw [hvQ, hbr]; push_cast; ring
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
  -- assembly
  have hH' : ((D.toSeg.bins).map fun b => D.toSeg.Hb b.j * (1 + b.Tp)).sum ≤ (hs.1 : ℝ) := by
    rw [toSeg_bins, List.map_map]; exact hH
  have hEs' : ((D.toSeg.bins).map D.toSeg.Ebin).sum ≤ (hs.2 : ℝ) := by
    rw [toSeg_bins, List.map_map]; exact hEs
  have hnet : ((D.netOf pw hs : ℚ) : ℝ) = 1 - (D.Tm : ℝ) - 1 / 2 * (hs.1 : ℝ) -
      (D.sqUp pw : ℝ) - (D.endUp pw : ℝ) - ((D.eloUp pw : ℝ) + 1 / 2 * (hs.2 : ℝ)) := by
    unfold netOf; push_cast; ring
  have hordR : (ordLo : ℝ) ≤ (D.netOf pw hs : ℝ) := by exact_mod_cast hwalk
  have hlow : D.toSeg.lowerMain = 1 - (D.Tm : ℝ) := rfl
  have hhalf : D.toSeg.halfMain =
      1 / 2 * ((D.toSeg.bins).map fun b => D.toSeg.Hb b.j * (1 + b.Tp)).sum := rfl
  have herr : D.toSeg.errOrd = D.toSeg.Elo + 1 / 2 * ((D.toSeg.bins).map D.toSeg.Ebin).sum := rfl
  rw [hlow, hhalf, herr]
  linarith

/-- **The certified ordinary side of a segment**: `X · V_N · ordLo ≤ ordinaryScore`. -/
theorem ordinary_of_cert (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise)
    (hL : LabelPremise) (hP : T0Premise) (D : OSegQ) (hV : D.toSeg.Valid) {ordLo : ℚ}
    (hnet : (ordLo : ℝ) ≤ D.toSeg.lowerMain - D.toSeg.halfMain - D.toSeg.sqT - D.toSeg.endT -
      D.toSeg.errOrd)
    {N : ℕ} (heven : Even N) (hN1 : (D.L1 : ℝ) ≤ Real.log N)
    (hN2 : Real.log N ≤ (D.Λ : ℝ) * D.L1) {Y : ℝ}
    (hY : Y ≤ exp (D.Yc * Real.log N / 1512)) :
    modeVolumeX .linear (N : ℝ) * sieveVolume N (D.toSeg.Zs N) * ordLo ≤
      ordinaryScore .linear N (D.toSeg.Zs N) Y :=
  (mul_le_mul_of_nonneg_left hnet (mul_nonneg (X_nonneg N)
    (sieveVolume_nonneg_of_even heven _))).trans
    (OrdSeg.ord_segment_bound hGRH hL hP D.toSeg hV heven hN1 hN2 hY)

end OSegQ

end ChenRay.Errors
