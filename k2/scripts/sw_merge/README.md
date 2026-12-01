# Merged Sw cell checks (`SwTri_*`)

Each cell used to be checked three times, once per family (`checkCellSlice`,
`checkCellF1Slice`, `checkCellF1RoundedSlice`), and each family rebuilt the same
RTable and the same profiles. `SwTri_kk_nn.lean` checks all families for a cell in one
`decide +kernel`, so the kernel evaluates the shared profile once.

* `old_slices.json`: per cell `(chunk, index)`, the `(fsiQ, fsiR, drop, take)` each old
  family used, and whether `CellCheck` used `missIds` (made by `gen_eval.py` from the
  old `SwCellCheck_*`, `SwF1Check_*`, `SwF1Rounded_*` files).
* `fsi_candidates.txt`: interpreter results (`#eval`) of the three checks for every cell
  on a one-cell slice, for each candidate `(fsiQ, fsiR)` from the old families. Line
  format: `R chunk cell fsiQ fsiR cellCheck f1 f1Rounded`.
* `gen_tri.py [cells-per-file]`: picks for each cell the smallest passing common
  `(fsiQ, fsiR)` and writes `SwTri_*.lean` plus `SwCellCheckAll`, `SwF1CheckAll`
  (chunks 1–3 still derive F1 from CellCheck via `SwF1Check_0k_00`), `SwF1RoundedAll`.
