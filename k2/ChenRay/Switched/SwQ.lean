import ChenRay.Switched.BoxWin
import ChenRay.Switched.BoxEnv

/-!
# The constant tables of the rational switched certificate

`constChk_ok`: the kernel check of the log witnesses `lamN`, `LXq`, `lam2000`, `lam5` (`SwDefs`), used by
`box_sound` (in `SwBoxSound`).
-/

namespace ChenRay.Switched

open ChenRay.Support

theorem constChk_ok : constChk = true := by decide +kernel

end ChenRay.Switched
