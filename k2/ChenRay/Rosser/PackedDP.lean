import ChenRay.Pack.Ops
import ChenRay.Rosser.Thresholds

/-!
# The packed DP step (computation)

State: two packed arrays `Yt`, `Yf` of `n` slots of `W` bits, read as `T(ε, k) ≤ Y(ε, k) / 2^s`.
One step with cost `j`, coefficients `E 0, …, E N` (scale `2^s`) and `IP ≥ 2^s / P` computes

  `numer(ε, k) = E c · 2^s + Σ_{r < c} E r · Y(ε_r, k - r j)`, `c = #{r < N : thr ε r ≤ k}`,
  `Y'(ε, k) = ⌈IP · ⌈numer(ε, k) / 2^s⌉ / 2^s⌉`

with a handful of big-number operations per `r`.
-/

namespace ChenRay.Rosser.Packed

/-- The all-ones pattern on `n` slots. -/
def ones (W n : ℕ) : ℕ := (2 ^ (W * n) - 1) / (2 ^ W - 1)

/-- Keep slots `k ≥ a`. -/
def maskGE (W a x : ℕ) : ℕ := x - x % 2 ^ (W * a)

/-- Shift up by `t` slots, keep `n`. -/
def shiftT (W n t x : ℕ) : ℕ := 2 ^ (W * t) * x % 2 ^ (W * n)

/-- Ones on the slots `a ≤ k < b`. -/
def ind (W n a b : ℕ) : ℕ := maskGE W a (ones W n % 2 ^ (W * b))

/-- One step's data. -/
structure StepData where
  j : ℕ
  N : ℕ
  E : List ℕ
  IP : ℕ

/-- The packed numerator for state `ε`. -/
def numer (W n s : ℕ) (d : StepData) (Yt Yf : ℕ) (ε : Bool) : ℕ :=
  let o := ones W n
  let terms := (List.range d.N).foldl (fun acc r =>
    let src := if stAfter ε r then Yt else Yf
    acc + d.E.getD r 0 * maskGE W (thr d.j ε r) (shiftT W n (r * d.j) src)
      + (if thr d.j ε r < thr d.j ε (r + 1) then
          (d.E.getD (r + 1) 0 * 2 ^ s) * ind W n (thr d.j ε r) (thr d.j ε (r + 1)) else 0)) 0
  let clamp := if !ε && 2 ≤ d.N then d.E.getD 1 0 * (Yt % 2 ^ W) * (o % 2 ^ (W * d.j)) else 0
  terms + clamp

/-- Slotwise `⌈x / 2^q⌉`. -/
def ceilSlots (W n q x : ℕ) : ℕ :=
  let L := (2 ^ q - 1) * ones W n
  let M := x + L
  (M - (M &&& L)) / 2 ^ q

/-- One packed step. -/
def stepP (W n s : ℕ) (d : StepData) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (d.IP * ceilSlots W n s (numer W n s d Y.1 Y.2 true)),
   ceilSlots W n s (d.IP * ceilSlots W n s (numer W n s d Y.1 Y.2 false)))

/-- Every slot below `2^b`. -/
def fitsB (W n b x : ℕ) : Bool := (x &&& (2 ^ W - 2 ^ b) * ones W n) == 0

/-- The side conditions of a step: `N ≥ 1`; the last coefficient vanishes or no slot passes
`N` checks; the numerator and the scaled quotient fit in a slot. -/
def okStep (W n s b : ℕ) (d : StepData) : Bool :=
  decide (1 ≤ d.N) &&
  (decide (d.E.getD d.N 0 = 0) || (decide (n ≤ thr d.j true d.N) && decide (n ≤ thr d.j false d.N))) &&
  decide (d.E.sum * 2 ^ b + d.E.sum * 2 ^ s + 2 ^ s ≤ 2 ^ W) &&
  decide (d.IP * ((d.E.sum * 2 ^ b + d.E.sum * 2 ^ s) / 2 ^ s + 1) + 2 ^ s ≤ 2 ^ W)

/-- Run the steps, checking the side conditions and the slot bound after each. -/
def run (W n s b : ℕ) : List StepData → ℕ × ℕ → Option (ℕ × ℕ)
  | [], Y => some Y
  | d :: ds, Y =>
    let Y' := stepP W n s d Y
    if okStep W n s b d && fitsB W n b Y'.1 && fitsB W n b Y'.2 then run W n s b ds Y' else none

/-- Slot `k`. -/
def slot (W x k : ℕ) : ℕ := x / 2 ^ (W * k) % 2 ^ W

end ChenRay.Rosser.Packed
