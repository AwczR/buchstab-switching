import ChenRay.Switched.FixPt

/-!
# Divide-and-conquer Kronecker packing and digit extraction

`pack` (Horner) and `dotx` (digit by digit) cost time quadratic in the list length. `packD` and
`dotD` split the list in halves (`pack_append`, `dotx_append`), so that each level costs one
multiplication or division of the whole number. `packD_eq`, `dotD_eq`: they agree with `pack`, `dotx`.
-/

namespace ChenRay.Switched.Fx

lemma pack_append (X : ℕ) : ∀ (A1 A2 : List ℕ), pack X (A1 ++ A2) = pack X A1 + X ^ A1.length * pack X A2
  | [], A2 => by simp [pack]
  | a :: A1, A2 => by
    simp only [List.cons_append, pack, pack_append X A1 A2, List.length_cons, pow_succ]
    ring

lemma dotx_append (X : ℕ) : ∀ (G1 G2 : List ℕ) (P : ℕ),
    dotx X P (G1 ++ G2) = dotx X (P % X ^ G1.length) G1 + dotx X (P / X ^ G1.length) G2
  | [], G2, P => by simp [dotx]
  | g :: G1, G2, P => by
    simp only [List.cons_append, dotx, List.length_cons, dotx_append X G1 G2 (P / X)]
    rw [pow_succ', Nat.mod_mod_of_dvd _ (Dvd.intro _ rfl), Nat.mod_mul_right_div_self,
      Nat.div_div_eq_div_mul]
    ring

def packD (X : ℕ) : ℕ → List ℕ → ℕ
  | 0, A => pack X A
  | f + 1, A => if A.length ≤ 16 then pack X A else
      packD X f (A.take (A.length / 2)) + X ^ (A.length / 2) * packD X f (A.drop (A.length / 2))

def dotD (X : ℕ) : ℕ → ℕ → List ℕ → ℕ
  | 0, P, G => dotx X P G
  | f + 1, P, G => if G.length ≤ 16 then dotx X P G else
      dotD X f (P % X ^ (G.length / 2)) (G.take (G.length / 2)) +
        dotD X f (P / X ^ (G.length / 2)) (G.drop (G.length / 2))

lemma packD_eq (X : ℕ) : ∀ (f : ℕ) (A : List ℕ), packD X f A = pack X A
  | 0, A => rfl
  | f + 1, A => by
    unfold packD
    split_ifs with h
    · rfl
    · rw [packD_eq X f, packD_eq X f]
      conv_rhs => rw [← List.take_append_drop (A.length / 2) A]
      rw [pack_append, List.length_take, min_eq_left (Nat.div_le_self _ _)]

lemma dotD_eq (X : ℕ) : ∀ (f P : ℕ) (G : List ℕ), dotD X f P G = dotx X P G
  | 0, P, G => rfl
  | f + 1, P, G => by
    unfold dotD
    split_ifs with h
    · rfl
    · rw [dotD_eq X f, dotD_eq X f]
      conv_rhs => rw [← List.take_append_drop (G.length / 2) G]
      rw [dotx_append, List.length_take, min_eq_left (Nat.div_le_self _ _)]

end ChenRay.Switched.Fx
