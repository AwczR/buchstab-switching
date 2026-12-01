import BuchstabSwitchingK2.FiniteSlabs.PrimeBins18Data
/-! Dump the `binElemCoeffs18` tails and survival bounds of every ordinary gap trajectory, one
file per trajectory, for `gen_packed_gap.py`. Run from `k2/`:
`lake env lean --run scripts/packed_gap/dump_bins.lean <outdir>` -/
open BuchstabSwitchingK2.FiniteSlabs
def trajs : List (String × Nat × Nat × Nat) :=
  [("T1Hi",1,1962,348),("T1Lo",1,919,163),("T2",2,961,170),("T4",4,745,132),
   ("T8L",8,982,174),("T8LF",8,561,97),("T8Q",8,457,79),("T16",16,461,76)]
def main (args : List String) : IO Unit := do
  let out := args.headD "."
  for (nm, si, cap, zmax) in trajs do
    let h ← IO.FS.Handle.mk s!"{out}/{nm}.txt" .write
    h.putStrLn s!"H {si} {cap} {zmax}"
    for j in List.range' 1 zmax do
      let b := bins18For si j
      let rMax := cap / j
      let skip := rMax == 0 || (b.smallPrimes.isEmpty && bleInt b.restMassHi 0)
      let coeffs := if skip then [] else (binElemCoeffs18 b rMax).tail
      h.putStrLn s!"{j} {if skip then 1 else 0} {b.survLo18} {coeffs}"
