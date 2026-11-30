import ChenRay.SieveFunctions.Data.Table200

/-! # Kernel check of the step-1/200 tables (no `native_decide`). -/

namespace ChenRay.SieveFunctions.Data200

theorem up_ok : upCheck M Ahi K up = true := by decide +kernel

theorem lo_ok : loCheck M Alo K lo = true := by decide +kernel

end ChenRay.SieveFunctions.Data200
