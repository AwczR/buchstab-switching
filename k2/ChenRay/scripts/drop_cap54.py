"""Rewrite generated data files (Ray/Mom/*.lean tops, Ray/OrdCert/OC*.lean) made before the e^54 cap
was dropped from `LabelPremise`/`T0Premise`/`real_mom_le`: removes the `hz3 : z ≤ Real.exp 54`
hypothesis and its uses. Idempotent.

usage: python3 drop_cap54.py FILE...
"""
import sys

REPL = [(' (hz3 : z ≤ Real.exp 54)', ''), ('real_mom_le hL hz1 hz3 ', 'real_mom_le hL hz1 '),
        ('hP hL hz1 hz2 hz3)', 'hP hL hz1 hz2)'), ('fun _ hz1 hz2 hz3 =>', 'fun _ hz1 hz2 =>')]

for f in sys.argv[1:]:
    t = open(f).read(); u = t
    for a, b in REPL: u = u.replace(a, b)
    if u != t:
        open(f, 'w').write(u); print('patched', f)
