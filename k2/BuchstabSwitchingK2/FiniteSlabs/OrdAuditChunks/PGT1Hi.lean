import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PGT1Hi_S0
import BuchstabSwitchingK2.FiniteSlabs.OrdAuditChunks.PGT1Hi_S1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 100000

namespace BuchstabSwitchingK2.FiniteSlabs
namespace PGT1Hi

/-- The packed gap states at the checkpoints dominate the Rosser gap function. -/
theorem ok_0 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 0 P_0 :=
  PackedGap.packedGapOK_zero _ _ _ _ _ _
theorem ok_24 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 24 P_24 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_24 ok_0
theorem ok_81 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 81 P_81 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_81 ok_24
theorem ok_166 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 166 P_166 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_166 ok_81
theorem ok_170 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 170 P_170 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_170 ok_166
theorem ok_173 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 173 P_173 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_173 ok_170
theorem ok_177 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 177 P_177 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_177 ok_173
theorem ok_180 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 180 P_180 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_180 ok_177
theorem ok_184 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 184 P_184 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_184 ok_180
theorem ok_187 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 187 P_187 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_187 ok_184
theorem ok_191 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 191 P_191 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_191 ok_187
theorem ok_194 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 194 P_194 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_194 ok_191
theorem ok_197 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 197 P_197 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_197 ok_194
theorem ok_201 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 201 P_201 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_201 ok_197
theorem ok_204 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 204 P_204 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_204 ok_201
theorem ok_210 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 210 P_210 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_210 ok_204
theorem ok_215 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 215 P_215 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_215 ok_210
theorem ok_220 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 220 P_220 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_220 ok_215
theorem ok_225 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 225 P_225 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_225 ok_220
theorem ok_230 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 230 P_230 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_230 ok_225
theorem ok_235 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 235 P_235 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_235 ok_230
theorem ok_241 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 241 P_241 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_241 ok_235
theorem ok_246 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 246 P_246 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_246 ok_241
theorem ok_251 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 251 P_251 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_251 ok_246
theorem ok_256 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 256 P_256 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_256 ok_251
theorem ok_261 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 261 P_261 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_261 ok_256
theorem ok_267 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 267 P_267 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_267 ok_261
theorem ok_272 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 272 P_272 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_272 ok_267
theorem ok_279 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 279 P_279 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_279 ok_272
theorem ok_286 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 286 P_286 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_286 ok_279
theorem ok_293 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 293 P_293 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_293 ok_286
theorem ok_301 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 301 P_301 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_301 ok_293
theorem ok_308 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 308 P_308 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_308 ok_301
theorem ok_315 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 315 P_315 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_315 ok_308
theorem ok_322 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 322 P_322 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_322 ok_315
theorem ok_329 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 329 P_329 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_329 ok_322
theorem ok_337 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 337 P_337 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_337 ok_329
theorem ok_344 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 344 P_344 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_344 ok_337
theorem ok_348 : PackedGap.PackedGapOK (bins18For 1) 216 1963 96 108 1 348 P_348 :=
  PackedGap.packedGapOK_slice (by decide) (by decide) (by decide) (by decide) bins_ok
    (by decide) (by decide) (by decide) run_348 ok_344

end PGT1Hi
end BuchstabSwitchingK2.FiniteSlabs
