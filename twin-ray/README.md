# Twin ray certificate (L = log x >= 190), float-interval

Files:
- `twin_patch.py`, `twin_rc.py`, `twin_chain.py`, `fmt.py`, `scan.sh`: twin (p+2) adaptation.
- `chain_190.jsonl`: 25 hybrid segments covering L in [190, 318.43]; `gray.jsonl`: G-ray for L >= 310.
- `toolkit/`: vendored copy of the shared Chen ray tools (interval arithmetic `ival.py`, Rosser recurrences,
  ordinary/switched budgets, hybrid mass). Written in this project; see `/mnt/project-files/ray-analysis/` design notes.

Setup (numpy + mpmath only):
```sh
ln -s "$PWD/toolkit" /home/claude/indep        # toolkit modules use this absolute path
mkdir -p toolkit/data && (cd toolkit && python3 mkprimes.py)   # odd primes < e^20 (98 MB, not committed)
(cd toolkit/ray && python3 fftab.py)                            # rigorous F/f tables (31 MB, not committed)
P1=3000 python3 twin_rc.py 190 0.45 0.31 3000 0.106842105 1.0025   # one segment, ~10 s
```
`k2/scripts/twin/certify_twin_grh.py` audits the chain JSON with Decimal parsing (contiguity, net > 0).

Assumptions carried over from the even-N tools, not re-derived in Lean for the twin shift: GRH progression bounds are uniform in the residue class -2 mod d; the Decimal certifier (`k2/scripts/twin/certify_twin_grh.py`) also takes the B-side dispersion remainder rem_b = 9/500 from the even-N case.
