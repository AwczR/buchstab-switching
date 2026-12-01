# Packed gap-DP trajectories

`gen_packed_gap.py` writes `BuchstabSwitchingK2/FiniteSlabs/OrdAuditChunks/PG<T>*.lean` (bin data
with its check against `bins18For`, packed checkpoints, kernel runs between checkpoints, and the
`PackedGapOK` chain) for the eight ordinary gap trajectories, and points the sweeps of
`OrdCh01..18` at them.

    lake env lean --run scripts/packed_gap/dump_bins.lean /tmp/pgdump
    python3 scripts/packed_gap/gen_packed_gap.py /tmp/pgdump

Parameters: slot width `W = 216`, scale `2^96`, slot bound `2^108`. Soundness is
`FiniteSlabs/PackedGap/Sound.lean`; the decoded rows feed `GapRowsOK`, which is all the
ordinary-cell certificate uses. The decoded values never exceed the old `runGapDp18` rows at the
`10^18` scale used by the row tables, so every table check is unchanged.
