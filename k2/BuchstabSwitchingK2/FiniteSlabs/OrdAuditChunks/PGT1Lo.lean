import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PGT1Lo_S0

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PGT1Lo

/-- The packed gap states at the checkpoints dominate the Rosser gap function. -/
theorem ok_0 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 0 P_0 :=
  PackedGap.packedGapOK_zero _ _ _ _ _ _
theorem ok_86 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 86 P_86 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_86 ok_0
theorem ok_87 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 87 P_87 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_87 ok_86
theorem ok_88 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 88 P_88 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_88 ok_87
theorem ok_90 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 90 P_90 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_90 ok_88
theorem ok_91 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 91 P_91 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_91 ok_90
theorem ok_93 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 93 P_93 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_93 ok_91
theorem ok_94 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 94 P_94 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_94 ok_93
theorem ok_96 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 96 P_96 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_96 ok_94
theorem ok_97 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 97 P_97 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_97 ok_96
theorem ok_99 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 99 P_99 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_99 ok_97
theorem ok_100 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 100 P_100 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_100 ok_99
theorem ok_102 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 102 P_102 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_102 ok_100
theorem ok_103 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 103 P_103 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_103 ok_102
theorem ok_105 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 105 P_105 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_105 ok_103
theorem ok_106 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 106 P_106 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_106 ok_105
theorem ok_109 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 109 P_109 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_109 ok_106
theorem ok_111 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 111 P_111 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_111 ok_109
theorem ok_113 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 113 P_113 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_113 ok_111
theorem ok_116 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 116 P_116 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_116 ok_113
theorem ok_118 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 118 P_118 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_118 ok_116
theorem ok_120 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 120 P_120 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_120 ok_118
theorem ok_123 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 123 P_123 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_123 ok_120
theorem ok_125 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 125 P_125 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_125 ok_123
theorem ok_127 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 127 P_127 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_127 ok_125
theorem ok_129 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 129 P_129 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_129 ok_127
theorem ok_132 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 132 P_132 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_132 ok_129
theorem ok_134 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 134 P_134 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_134 ok_132
theorem ok_136 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 136 P_136 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_136 ok_134
theorem ok_139 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 139 P_139 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_139 ok_136
theorem ok_141 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 141 P_141 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_141 ok_139
theorem ok_143 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 143 P_143 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_143 ok_141
theorem ok_146 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 146 P_146 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_146 ok_143
theorem ok_149 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 149 P_149 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_149 ok_146
theorem ok_153 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 153 P_153 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_153 ok_149
theorem ok_156 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 156 P_156 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_156 ok_153
theorem ok_159 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 159 P_159 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_159 ok_156
theorem ok_163 : PackedGap.PackedGapOK (bins18For 1) 216 920 96 108 1 163 P_163 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_163 ok_159

end PGT1Lo
end BuchstabSwitchingK2.FiniteSlabs
