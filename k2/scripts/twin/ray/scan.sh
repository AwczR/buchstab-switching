#!/bin/bash
# usage: scan.sh L Lam ; prints one JSON per combo
L=$1; LAM=$2
ZF=$(python3 -c "print(max(0.096,20.3/$L))")
for TH in ${THS:-0.44 0.46 0.48}; do for YF in ${YFS:-0.32 0.33}; do for T in ${TLOS:-0.485}; do
  P1=3000 TLO=$T nice python3 twin_rc.py $L $TH $YF 3000 $ZF $LAM
done; done; done
