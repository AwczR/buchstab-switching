import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PGT16_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PGT16

/-- The packed gap states at the checkpoints dominate the Rosser gap function. -/
theorem ok_0 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 0 P_0 :=
  PackedGap.packedGapOK_zero _ _ _ _ _ _
theorem ok_65 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 65 P_65 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_65 ok_0
theorem ok_66 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 66 P_66 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_66 ok_65
theorem ok_67 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 67 P_67 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_67 ok_66
theorem ok_68 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 68 P_68 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_68 ok_67
theorem ok_69 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 69 P_69 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_69 ok_68
theorem ok_70 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 70 P_70 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_70 ok_69
theorem ok_71 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 71 P_71 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_71 ok_70
theorem ok_72 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 72 P_72 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_72 ok_71
theorem ok_73 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 73 P_73 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_73 ok_72
theorem ok_74 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 74 P_74 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_74 ok_73
theorem ok_75 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 75 P_75 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_75 ok_74
theorem ok_76 : PackedGap.PackedGapOK (bins18For 16) 216 462 96 108 16 76 P_76 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_76 ok_75

end PGT16
end BuchstabSwitchingK2.FiniteSlabs
