#!/usr/bin/env python3
# Generate merged per-cell Sw checks (CellCheck + F1Check + F1Rounded share one decide).
import json,glob,os,re,sys
HERE=os.path.dirname(os.path.abspath(__file__))
D=os.path.join(HERE,'..','..','BuchstabSwitchingK2','FiniteSlabs','SwAuditChunks')
fam={tuple(map(int,k.split(','))):v for k,v in json.load(open(os.path.join(HERE,'old_slices.json'))).items()}
res={}
for f in [os.path.join(HERE,'fsi_candidates.txt')]:
    for l in open(f):
        p=l.split()
        if len(p)==8 and p[0]=='R':
            k,i,q,r=map(int,p[1:5]); res.setdefault((k,i),[]).append((q,r,p[5]=='true',p[6]=='true',p[7]=='true'))
PER=int(sys.argv[1]) if len(sys.argv)>1 else 6
choice={}; bad=[]
for (k,i),e in fam.items():
    needF1 = k>=4
    ok=[(q,r) for (q,r,a,b,c) in res.get((k,i),[]) if a and c and (b or not needF1)]
    if not ok: bad.append((k,i)); continue
    choice[(k,i)]=min(ok,key=lambda x:(x[0],x[1]))
if bad: print('NO COMMON CANDIDATE',bad); sys.exit(1)
HDR="""set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs
"""
def dv(q): return f"(Nat.zero_lt_succ {q-1}) "
files={}
for k in range(1,19):
    cells=sorted(i for (kk,i) in choice if kk==k)
    assert cells==list(range(len(cells))),(k,cells[:5])
    for fi in range(0,len(cells),PER):
        grp=cells[fi:fi+PER]; name=f"SwTri_{k:02d}_{fi//PER:02d}"
        L=[f"import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore",f"import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk{k:02d}","",HDR]
        for i in grp:
            q,r=choice[(k,i)]; sl=f"((chunk{k:02d}.certs.drop {i}).take 1)"
            mp=f"((missIds_{k:02d}.drop {i}).take 1)" if fam[(k,i)].get('mp')=='miss' else "[]"
            parts=[f"checkCellSlice inv128Val {k} {q} {r} {sl} {mp}"]
            if k>=4: parts.append(f"checkCellF1Slice inv128Val {k} {q} {r} {sl}")
            parts.append(f"checkCellF1RoundedSlice inv128Val {k} {q} {r} {sl}")
            L.append(f"private theorem t_{i} : ({' && '.join(parts)}) = true := by decide +kernel")
            pre=f"{dv(q)}{dv(r)}⟨{128//q}, rfl⟩ ⟨{128//r}, rfl⟩"
            if k>=4:
                L.append(f"theorem swCC_{k:02d}_{i} : ∀ c ∈ {sl}, CellCheckValid inv128Val {k} c :=\n  checkCellSlice_mem_valid {pre} ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_{i}).1).1")
                L.append(f"theorem swF1_{k:02d}_{i} : ∀ c ∈ {sl}, CellSmoothedF1Valid inv128Val {k} c :=\n  checkCellF1Slice_mem_valid {pre} ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_{i}).1).2")
                L.append(f"theorem swF1R_{k:02d}_{i} : ∀ c ∈ {sl}, CellSmoothedF1RoundedValid inv128Val {k} c :=\n  checkCellF1RoundedSlice_mem_valid {pre} ((Bool.and_eq_true _ _).mp t_{i}).2")
            else:
                L.append(f"theorem swCC_{k:02d}_{i} : ∀ c ∈ {sl}, CellCheckValid inv128Val {k} c :=\n  checkCellSlice_mem_valid {pre} ((Bool.and_eq_true _ _).mp t_{i}).1")
                L.append(f"theorem swF1R_{k:02d}_{i} : ∀ c ∈ {sl}, CellSmoothedF1RoundedValid inv128Val {k} c :=\n  checkCellF1RoundedSlice_mem_valid {pre} ((Bool.and_eq_true _ _).mp t_{i}).2")
            L.append("")
        L.append("end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks")
        open(f"{D}/{name}.lean","w").write("\n".join(L)+"\n")
        files.setdefault(k,[]).append(name)
def chain(k,pref,P):
    n=sum(1 for (kk,i) in choice if kk==k)
    s=f"(fun _ hc => by rw [show chunk{k:02d}.certs.drop {n} = [] from rfl] at hc; cases hc)"
    for i in reversed(range(n)): s=f"(list_drop_mem_split {i} 1 {pref}_{k:02d}_{i} {s})"
    return (f"theorem {P[0]}_{k:02d}_ok : ∀ c ∈ chunk{k:02d}.certs, {P[1]} inv128Val {k} c := by\n"
            f"  have h0 : ∀ c ∈ chunk{k:02d}.certs.drop 0, {P[1]} inv128Val {k} c :=\n    {s}\n  simpa only [List.drop_zero] using h0\n")
imps=lambda ks:"\n".join(f"import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.{n}" for k in ks for n in files[k])
H2="set_option autoImplicit false\nset_option relaxedAutoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 200000\n\nnamespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks\nopen BuchstabSwitchingK2.FiniteSlabs\n\n"
E="end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks\n"
open(f"{D}/SwCellCheckAll.lean","w").write("import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckCore\nimport BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwKernelMomentsOk\n"+imps(range(1,19))+"\n\n"+H2+"\n".join(chain(k,'swCC',('swCellCheck','CellCheckValid')) for k in range(1,19))+"\n"+E)
f1=open(f"{D}/SwF1CheckAll.lean").read()
keep=["import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1Check_0%d_00"%k for k in (1,2,3)]
thm13="".join(f"theorem swF1Check_{k:02d}_ok : ∀ c ∈ chunk{k:02d}.certs, CellSmoothedF1Valid inv128Val {k} c :=\n  swF1Check_{k:02d}_00_ok\n\n" for k in (1,2,3))
open(f"{D}/SwF1CheckAll.lean","w").write("import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1CheckCore\nimport BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckAll\n"+"\n".join(keep)+"\n"+imps(range(4,19))+"\n\n"+H2+thm13+"\n".join(chain(k,'swF1',('swF1Check','CellSmoothedF1Valid')) for k in range(4,19))+"\n"+E)
open(f"{D}/SwF1RoundedAll.lean","w").write("import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore\nimport BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwCellCheckAll\n"+imps(range(1,19))+"\n\n"+H2+"\n".join(chain(k,'swF1R',('swF1Rounded','CellSmoothedF1RoundedValid')) for k in range(1,19))+"\n"+E)
print('files',sum(len(v) for v in files.values()),'cells',len(choice))
