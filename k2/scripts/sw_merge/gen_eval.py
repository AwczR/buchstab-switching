import re,glob,json,os
os.chdir('/home/claude/visio-vanitas/bs-kp/k2/BuchstabSwitchingK2/FiniteSlabs/SwAuditChunks')
pat=re.compile(r'(checkCellSlice|checkCellF1Slice|checkCellF1RoundedSlice) inv128Val (\d+) (\d+) (\d+) \(\(chunk(\d+)\.certs\.drop (\d+)\)\.take (\d+)\)( \(\(missIds_\d+\.drop \d+\)\.take \d+\)| \[\])?')
fam={}
for f in glob.glob('SwCellCheck_*.lean')+glob.glob('SwF1Check_*.lean')+glob.glob('SwF1Rounded_*.lean'):
    for m in pat.finditer(open(f).read()):
        fn,k,q,r,ch,d,t,mp=m.groups(); k,q,r,d,t=map(int,(k,q,r,d,t))
        for i in range(d,d+t):
            e=fam.setdefault((k,i),{})
            e[fn]=(q,r,d,t)
            if fn=='checkCellSlice': e['mp']=('miss' if mp and 'missIds' in mp else 'nil')
json.dump({f"{k},{i}":v for (k,i),v in fam.items()},open('/tmp/claude-0/fam.json','w'))
os.makedirs('/tmp/claude-0/swt/ev',exist_ok=True)
for k in range(1,19):
    cells=sorted(i for (kk,i) in fam if kk==k)
    L=[f"import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore",f"import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk{k:02d}",
       "namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks","open BuchstabSwitchingK2.FiniteSlabs"]
    for i in cells:
        e=fam[(k,i)]
        cands=sorted({tuple(v[:2]) for kk,v in e.items() if kk!='mp'})
        sl=f"((chunk{k:02d}.certs.drop {i}).take 1)"
        mp=f"((missIds_{k:02d}.drop {i}).take 1)" if e.get('mp')=='miss' else "[]"
        for q,r in cands:
            L.append(f'#eval IO.println s!"R {k} {i} {q} {r} {{checkCellSlice inv128Val {k} {q} {r} {sl} {mp}}} {{checkCellF1Slice inv128Val {k} {q} {r} {sl}}} {{checkCellF1RoundedSlice inv128Val {k} {q} {r} {sl}}}"')
    L.append("end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks")
    open(f'/tmp/claude-0/swt/ev/E{k:02d}.lean','w').write("\n".join(L)+"\n")
print(len(fam))
