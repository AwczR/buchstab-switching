import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertSound

/-!
# Certified gap rows

`GapRowsOK bins18 stepInv zBin cap gr` says that the two rows `gr` have the shape and the upper
bound that `runGapDp18_sound` proves for `runGapDp18 bins18 zBin cap`. The ordinary-cell
certificate only uses this property, so any producer of rows (the list DP or the packed DP of
`PackedGap`) can feed it.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace BuchstabSwitchingK2.FiniteSlabs

/-- Rows `gr = (side 0, side 1)` of length `cap + 1`, nonnegative, and upper-bounding
`rosserExpectedGap (p ↦ 1/(p-1)) (allPrimesOfBins stepInv zBin)` at scale `10^28`,
for valid bins. -/
def GapRowsOK (bins18 : ℕ → PrimeBin18) (stepInv zBin cap : ℕ) (gr : List ℤ × List ℤ) : Prop :=
  0 < stepInv → (∀ j, 1 ≤ j → j ≤ zBin → PrimeBin18Valid stepInv j (bins18 j)) →
    gr.1.length = cap + 1 ∧ gr.2.length = cap + 1 ∧
    (∀ k ≤ cap, 0 ≤ gr.1.getD k (-1) ∧
      (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) (allPrimesOfBins stepInv zBin)).1 k ≤
        (gr.1.getD k (-1) : ℝ) / (S28 : ℝ)) ∧
    (∀ k ≤ cap, 0 ≤ gr.2.getD k (-1) ∧
      (rosserExpectedGap (fun p => 1 / ((p : ℝ) - 1)) (allPrimesOfBins stepInv zBin)).2 k ≤
        (gr.2.getD k (-1) : ℝ) / (S28 : ℝ))

/-- The list DP produces certified rows. -/
theorem gapRowsOK_runGapDp18 {bins18 : ℕ → PrimeBin18} {stepInv zBin cap : ℕ}
    (h2z : 2 * zBin ≤ cap) : GapRowsOK bins18 stepInv zBin cap (runGapDp18 bins18 zBin cap) :=
  fun hsi hb => runGapDp18_sound hsi h2z hb

end BuchstabSwitchingK2.FiniteSlabs
