import BuchstabSwitchingTwin.Remainder.Basic
import BuchstabSwitchingTwin.Remainder.RemBound
import BuchstabSwitchingTwin.Remainder.MainTerm
import BuchstabSwitchingTwin.Remainder.Squares

/-!
# Twin Shifted-Prime Remainder Layer (`{p + 2}`)

Barrel module re-exporting:
1. `Remainder.Basic`: `twinCoprimePrimes`, `twinShiftedSet`, `twinDivMass`,
   `squareDivisibleTwin`; exact identities `|A_x| = π(x) - 1` and
   `#{p : d ∣ p + 2} = π(x; d, d - 2)` (odd `d ≥ 3`); comparison with the even-N shifted set.
2. `Remainder.RemBound`: `twin_rem_one`, `twin_rem_bound_of_bounds`, `twin_rem_bound`,
   `twin_rem_bound_of_coprime`, `twin_rem_aq_eq`.
3. `Remainder.MainTerm`: `twinShiftedSet_card_gt_div_log`,
   `offsetLogIntegral_div_twinShiftedSet_card_le`.
4. `Remainder.Squares`: `squareDivisibleTwin_card_le_div`, `squareDivisibleTwin_card_le_add_rem`,
   `squareDivisibleTwin_card_le_grh`, `abs_twin_rem_div_card_le_epdNorm`.

No new external premise is introduced: `External.JSLemma51Premise` quantifies over every
residue `a` coprime to `d`, and is applied with `a = d - 2`.
-/
