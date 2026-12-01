import ChenRay.Switched.MassCheck

/-!
# Chunked mass certificates

One kernel evaluation of `specValX` keeps all intermediate terms alive. To bound the memory, a
specification is cut into rectangular blocks of at most `K × K` lattice cells (`chunkSpecs`). By
`specVal_chunks`, `specVal` is the sum over the blocks. `sumOK_of_chunks` proves `SumOK` from per-block
bounds `specValX b ≤ v_b`, each checked in its own declaration.
-/

namespace ChenRay.Switched

open BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Fx

lemma specVal_eq_sum (L0 L1 hg : ℕ) (s : WSpec) :
    specVal L0 L1 hg s = ∑ m ∈ Finset.range s.nq, hN (s.iq0 + m) L0 L1 hg *
      ∑ j ∈ Finset.range s.nr, hN (s.ir0 + j) L0 L1 hg *
        gN L0 L1 s.sp s.sh ((s.iq0 + s.ir0 + m + j) * hg) ((s.iq0 + s.ir0 + m + j + 2) * hg) := by
  unfold specVal Alist Blist Glist
  rw [tri_range' _ _ _ _ _ _ _ _ _ le_rfl]

/-- Splitting the `q`-cells. -/
lemma specVal_splitQ (L0 L1 hg : ℕ) (s : WSpec) {m1 : ℕ} (hm : m1 ≤ s.nq) :
    specVal L0 L1 hg s = specVal L0 L1 hg { s with nq := m1 } +
      specVal L0 L1 hg { s with iq0 := s.iq0 + m1, nq := s.nq - m1 } := by
  simp only [specVal_eq_sum]
  conv_lhs => rw [show s.nq = m1 + (s.nq - m1) by omega, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show s.iq0 + (m1 + x) = s.iq0 + m1 + x by omega]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show s.iq0 + s.ir0 + (m1 + x) + j = s.iq0 + m1 + s.ir0 + x + j by omega]

/-- Splitting the `r`-cells. -/
lemma specVal_splitR (L0 L1 hg : ℕ) (s : WSpec) {m1 : ℕ} (hm : m1 ≤ s.nr) :
    specVal L0 L1 hg s = specVal L0 L1 hg { s with nr := m1 } +
      specVal L0 L1 hg { s with ir0 := s.ir0 + m1, nr := s.nr - m1 } := by
  simp only [specVal_eq_sum, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  conv_lhs => rw [show s.nr = m1 + (s.nr - m1) by omega, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show s.ir0 + (m1 + j) = s.ir0 + m1 + j by omega,
    show s.iq0 + s.ir0 + x + (m1 + j) = s.iq0 + (s.ir0 + m1) + x + j by omega]

/-- Blocks of at most `K` `r`-cells. -/
def chunkR (K : ℕ) : ℕ → WSpec → List WSpec
  | 0, s => [s]
  | f + 1, s => if s.nr ≤ K then [s] else { s with nr := K } :: chunkR K f { s with ir0 := s.ir0 + K, nr := s.nr - K }

/-- Blocks of at most `K × K` cells. -/
def chunkQ (K : ℕ) : ℕ → WSpec → List WSpec
  | 0, s => chunkR K s.nr s
  | f + 1, s => if s.nq ≤ K then chunkR K s.nr s else
      chunkR K s.nr { s with nq := K } ++ chunkQ K f { s with iq0 := s.iq0 + K, nq := s.nq - K }

def chunkSpecs (K : ℕ) (s : WSpec) : List WSpec := chunkQ K s.nq s

lemma chunkR_sum (L0 L1 hg K : ℕ) : ∀ (f : ℕ) (s : WSpec),
    ((chunkR K f s).map (specVal L0 L1 hg)).sum = specVal L0 L1 hg s
  | 0, s => by simp [chunkR]
  | f + 1, s => by
    unfold chunkR
    split_ifs with h
    · simp
    · simp only [List.map_cons, List.sum_cons, chunkR_sum L0 L1 hg K f]
      exact (specVal_splitR L0 L1 hg s (by omega)).symm

lemma chunkQ_sum (L0 L1 hg K : ℕ) : ∀ (f : ℕ) (s : WSpec),
    ((chunkQ K f s).map (specVal L0 L1 hg)).sum = specVal L0 L1 hg s
  | 0, s => by simp only [chunkQ, chunkR_sum]
  | f + 1, s => by
    unfold chunkQ
    split_ifs with h
    · exact chunkR_sum _ _ _ _ _ _
    · simp only [List.map_append, List.sum_append, chunkR_sum, chunkQ_sum L0 L1 hg K f]
      exact (specVal_splitQ L0 L1 hg s (by omega)).symm

lemma specVal_chunks (L0 L1 hg K : ℕ) (s : WSpec) :
    ((chunkSpecs K s).map (specVal L0 L1 hg)).sum = specVal L0 L1 hg s :=
  chunkQ_sum _ _ _ _ _ _

/-- All blocks of a segment, each tagged with its specification's `f`. -/
def segChunks (d : SegData) (K : ℕ) : List WSpec :=
  (segSpecs d.hg d.y d.es).flatMap (chunkSpecs K)

lemma chunk_f (K : ℕ) : ∀ (f : ℕ) (s : WSpec), ∀ c ∈ chunkQ K f s, c.f = s.f := by
  have hR : ∀ (g : ℕ) (s : WSpec), ∀ c ∈ chunkR K g s, c.f = s.f := by
    intro g; induction g with
    | zero => intro s c hc; simp [chunkR] at hc; rw [hc]
    | succ g ih =>
      intro s c hc; unfold chunkR at hc; split_ifs at hc
      · simp at hc; rw [hc]
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · rfl
        · have := ih _ c hc; simpa using this
  intro f; induction f with
  | zero => intro s c hc; exact hR _ s c hc
  | succ f ih =>
    intro s c hc; unfold chunkQ at hc; split_ifs at hc
    · exact hR _ s c hc
    · rcases List.mem_append.mp hc with hc | hc
      · have := hR _ _ c hc; simpa using this
      · have := ih _ c hc; simpa using this

lemma sum_chunks (L0 L1 hg K : ℕ) : ∀ specs : List WSpec,
    (specs.map fun s => (12 / s.f) * specVal L0 L1 hg s).sum =
      ((specs.flatMap (chunkSpecs K)).map fun s => (12 / s.f) * specVal L0 L1 hg s).sum
  | [] => rfl
  | s :: ss => by
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
      sum_chunks L0 L1 hg K ss]
    congr 1
    have hf : ∀ c ∈ chunkSpecs K s, c.f = s.f := chunk_f K _ s
    rw [← specVal_chunks L0 L1 hg K s, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun c hc => by rw [hf c hc]

/-- `SumOK` from per-block values. -/
lemma sumOK_of_chunks {d : SegData} (K : ℕ) (vs : List ℕ)
    (hvs : List.Forall₂ (fun s v => specValX d.L0 d.L1 d.hg s ≤ v) (segChunks d K) vs)
    (h : (List.zipWith (fun s v => (12 / s.f) * v) (segChunks d K) vs).sum ≤ 12 * d.MN) : SumOK d := by
  unfold SumOK
  rw [sum_chunks d.L0 d.L1 d.hg K]
  exact (sum_le_zip _ _ hvs).trans h

/-- `Zo/4536 - e₀/F ≥ 3·10⁻⁵ / L0` and `Yc/1512 - y/F ≥ 2·10⁻⁵ / L0` (as naturals). -/
def ordCheck (d : SegData) (e0 Zo Yc : ℕ) : Bool :=
  decide (4536 * e0 ≤ Zo * F) && decide (3 * 4536 * F * F ≤ (Zo * F - 4536 * e0) * d.L0 * 100000) &&
  decide (1512 * d.y ≤ Yc * F) && decide (2 * 1512 * F * F ≤ (Yc * F - 1512 * d.y) * d.L0 * 100000) &&
  decide (19 * 4536 * F ≤ Zo * d.L0)

end ChenRay.Switched
