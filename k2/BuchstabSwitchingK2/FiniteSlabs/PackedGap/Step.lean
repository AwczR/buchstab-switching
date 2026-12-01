import ChenRay.Rosser.PackedDP
import BuchstabSwitchingK2.FiniteSlabs.OrdinaryCertCheck

/-!
# Packed Rosser gap DP (computation)

The two rows of `runGapDp18` (side 0 = `T⁺`, side 1 = `T⁻`) are stored as two packed arrays of
`n = cap + 1` slots of `W` bits, read as `T(side, k) ≤ Y(side, k) / 2^s`. A bin of cost `j` with
coefficients `E i ≥ 2^s · e_{i+1}` (upper bounds for the elementary symmetric sums of
`1/(p-1)` over the bin) and `IP ≥ 2^s / ∏ (1 - 1/(p-1))` maps the state through

  `num(side, k) = Y(side, k) · 2^s + Σ_i E i · [minCap ≤ k] · Y(src, k - (i+1) j)
                   + Σ_{i ≡ side} E i · 2^s · [indLo ≤ k < indHi]`,
  `Y'(side, k) = ⌈IP · ⌈num(side, k) / 2^s⌉ / 2^s⌉`,

the same recurrence as `addGapBin18` with one rounding per bin instead of one per term.
Each bin costs a few big-number operations per coefficient.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedGap

open ChenRay.Rosser.Packed

/-- Data of one active bin: coefficients `E i` for `r = i + 1` and the inverse survival `IP`,
both at scale `2^s`. -/
structure BinP where
  E : List ℕ
  IP : ℕ

/-- Start of the constant-term range of coefficient `i` on `side`. -/
def indLo (side i cost : ℕ) : ℕ := if i = 0 then 0 else minCapOrd side i cost

/-- End (exclusive) of the constant-term range of coefficient `i`. -/
def indHi (i cost : ℕ) : ℕ := (i + 3) * cost + 1

/-- Source row of coefficient `i` on `side`: the other side for odd `r = i + 1`. -/
def srcP (side i Yt Yf : ℕ) : ℕ :=
  if i % 2 = 0 then (if side = 0 then Yf else Yt) else (if side = 0 then Yt else Yf)

/-- The packed contribution of coefficient `i`. -/
def termP (W n s side cost : ℕ) (E : List ℕ) (Yt Yf i : ℕ) : ℕ :=
  E.getD i 0 * maskGE W (minCapOrd side (i + 1) cost) (shiftT W n ((i + 1) * cost) (srcP side i Yt Yf))
    + (if i % 2 = side then (E.getD i 0 * 2 ^ s) * ind W n (indLo side i cost) (indHi i cost) else 0)

/-- The packed numerator on `side`. -/
def numG (W n s cost : ℕ) (E : List ℕ) (Yt Yf side : ℕ) : ℕ :=
  (List.range E.length).foldl (fun acc i => acc + termP W n s side cost E Yt Yf i)
    ((if side = 0 then Yt else Yf) * 2 ^ s)

/-- One packed bin step. -/
def stepG (W n s cost : ℕ) (bp : BinP) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (bp.IP * ceilSlots W n s (numG W n s cost bp.E Y.1 Y.2 0)),
   ceilSlots W n s (bp.IP * ceilSlots W n s (numG W n s cost bp.E Y.1 Y.2 1)))

/-- Slot-size side conditions of a step whose input slots are below `2^b`. -/
def okG (W s b : ℕ) (bp : BinP) : Bool :=
  decide (2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s + 2 ^ s ≤ 2 ^ W) &&
  decide (bp.IP * ((2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s) / 2 ^ s + 1) + 2 ^ s ≤ 2 ^ W)

/-- Run bins `j, j+1, …` (`none` = empty bin, state unchanged), checking the side conditions
and the slot bound `2^b` after each step. -/
def runG (W n s b : ℕ) : ℕ → List (Option BinP) → ℕ × ℕ → Option (ℕ × ℕ)
  | _, [], Y => some Y
  | j, none :: bs, Y => runG W n s b (j + 1) bs Y
  | j, some bp :: bs, Y =>
    let Y' := stepG W n s j bp Y
    if okG W s b bp && fitsB W n b Y'.1 && fitsB W n b Y'.2 then runG W n s b (j + 1) bs Y' else none

/-- The bin data `ob` for bin `j` matches `bins18 j` at capacity `cap`: an empty bin is `none`;
otherwise every coefficient of `binElemCoeffs18` is covered by `E` at scale `2^s` and
`IP · survLo ≥ 10^28 · 2^s`. -/
def binOK (bins18 : ℕ → PrimeBin18) (s cap j : ℕ) : Option BinP → Bool
  | none => (bins18 j).smallPrimes.isEmpty && bleInt (bins18 j).restMassHi 0
  | some bp =>
    let b := bins18 j
    let cs := (binElemCoeffs18 b (cap / j)).tail
    decide (bp.E.length = cs.length) &&
    (List.range cs.length).all (fun i => bleInt (cs.getD i 0 * 2 ^ s) ((bp.E.getD i 0 : ℤ) * S28)) &&
    bleInt (S28 * 2 ^ s) ((bp.IP : ℤ) * b.survLo18)

/-- All bins `j, j+1, …` of a list are valid. -/
def binsOK (bins18 : ℕ → PrimeBin18) (s cap : ℕ) : ℕ → List (Option BinP) → Bool
  | _, [] => true
  | j, ob :: bs => binOK bins18 s cap j ob && binsOK bins18 s cap (j + 1) bs

/-- A big literal assembled from `8192`-bit pieces, low first (fast to elaborate). -/
def ofChunks : List ℕ → ℕ
  | [] => 0
  | a :: as => a + 2 ^ 8192 * ofChunks as

/-- Decode a packed row to `10^28`-scaled integers, rounding up. -/
def rowOf (W n s x : ℕ) : List ℤ :=
  (List.range n).map fun k => ceilDiv ((slot W x k : ℤ) * S28) (2 ^ s)

/-- Decode both rows. -/
def rowsOf (W n s : ℕ) (Y : ℕ × ℕ) : List ℤ × List ℤ := (rowOf W n s Y.1, rowOf W n s Y.2)

end BuchstabSwitchingK2.FiniteSlabs.PackedGap
