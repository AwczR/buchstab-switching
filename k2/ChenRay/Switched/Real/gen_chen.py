"""Generator of `Ray/Chen/Seg<NN>.lean`: Chen's theorem on ray segment NN (`chen_segment`).

  python3 gen_chen.py NN [NN ...]      # run from k2/ChenRay/Switched/Real, after gen_swq.py

Each file builds the scaled switched data `W : SwSegN` of the segment and closes `W.Valid`:
* tables from the packed mass data `Ray/Packed/SegW<NN>` (`seg_tab_bound`, as `gen_real_sw.py`),
* `mom0`/`momH` from the bottom runs `Ray/Mom/W<NN>b0`, `W<NN>bh` and the top runs `W<NN>s0`, `W<NN>sh`
  (`momN`), `mom1` from `W<NN>s1` (`α = 0`),
* the slack at the bottom level `aLo ≤ zb/(Z(1-η))`;
then combines the ordinary certificate `Ray/OrdCert/OC<NN>`, the switched mass certificate
`Switched/SegMass/S<NN>` and the rational pieces `Switched/SwQ/Q<NN>_*` into
`chen : ∃ p m, p.Prime ∧ 0 < m ∧ N = p + m ∧ omegaMult m ≤ 2`."""
import sys, re, glob
from fractions import Fraction as Fr
import gen_real_sw as G
import swhi

ROOT = '../../'


def gen(nn):
    pk = G.rd(f'Ray/Packed/RealSegW{nn}.lean')
    msrc = {s: G.rd(f'Ray/Mom/W{nn}{s}.lean') for s in ('s0', 'sh', 's1', 'b0', 'bh')}
    slot = {s: int(re.search(r'slot (\d+) \(if ε', msrc[s]).group(1)) for s in msrc}
    alpha = {s: G.qval(msrc[s], 'alpha') for s in msrc}
    Z = G.nval(pk, 'Z'); zl = G.qval(pk, 'zl')
    oc = G.rd(f'Ray/OrdCert/OC{nn}.lean')
    L1 = swhi.ratlit(swhi.fld(oc, 'L1'))
    zb = Z * L1 / 4536
    q = G.rd(f'Switched/SwQ/Q{nn}.lean')
    K = int(re.search(r'^  K := (\d+)$', q, re.M).group(1))
    js = [tuple(map(int, t)) for t in re.findall(r'\((\d+), (\d+)\)',
                                               re.search(r'^def js : List \(ℕ × ℕ\) := (\[.*?\])', msrc['s0'], re.M | re.S).group(1))]
    sm = re.search(r'seg_mass_bound n (\d+) (\d+) \(by decide\) \(by norm_num\) \(by norm_num\) H t0 ht0 js _ _ _ _ (\d+)', pk)
    s_, b_, ncell = sm.groups()
    e0 = re.search(r'win_ok : winCheck d (\d+)', G.rd(f'Switched/SegMass/S{nn}.lean')).group(1)
    # slack at the bottom: aLo <= zb/(Z(1-1/2000)), E <= exp(aLo), p <= E^j
    a = zb / (Z * (1 - Fr(1, 2000)))
    aLo = Fr(a.numerator * 2 ** 40 // a.denominator, 2 ** 40)
    E = Fr(G.taysum(aLo, 30).numerator * 2 ** 62 // G.taysum(aLo, 30).denominator, 2 ** 62)
    bad = [jp for jp in js if not jp[1] <= E ** jp[0]]
    if bad:
        print(f'Seg{nn}: slack fails for {bad[:5]}'); return
    # the bottom runs: alpha_b * Z (1-η) <= (1 - k/2) zb, top: (1 - k/2) zl <= alpha_t Z (1-η)
    for s, k in (('b0', 0), ('bh', 1)):
        assert alpha[s] * Z * (1 - Fr(1, 2000)) <= (1 - Fr(k, 2)) * zb, (s, alpha[s])
    for s, k in (('s0', 0), ('sh', 1)):
        assert (1 - Fr(k, 2)) * zl <= alpha[s] * Z * (1 - Fr(1, 2000)), (s, alpha[s])
    assert alpha['s1'] == 0
    chunks = sorted(glob.glob(ROOT + f'Switched/SwQ/Q{nn}_*.lean'), key=lambda p: int(p.rsplit('_', 1)[1][:-5]))
    npc = sum(len(re.findall(r'^def P\d+ : SwPieceQ', open(p).read(), re.M)) for p in chunks)
    P = f'ChenRay.Ray.Packed.SegW{nn}'
    M = {s: f'ChenRay.Ray.Mom.W{nn}{s}' for s in msrc}
    OC = f'ChenRay.Ray.OrdCert.OC{nn}'
    SM = f'ChenRay.Switched.SegMass.S{nn}'
    Q = f'ChenRay.Switched.SwQ.Q{nn}'
    imports = '\n'.join([f'import ChenRay.Switched.SegmentNData', f'import {SM}', f'import {OC}',
                         f'import ChenRay.Ray.Packed.RealSegW{nn}'] + [f'import {M[s]}' for s in msrc] +
                        [f'import ChenRay.Switched.SwQ.{p.rsplit("/", 1)[1][:-5]}' for p in chunks])
    pieces = ', '.join(f'{Q}.P{i}' for i in range(npc))
    okl = ', '.join(f'⟨{Q}.P{i}_ok, {Q}.P{i}_val⟩' for i in range(npc))

    def mom(name, k, bot, top):
        return f"""
theorem {name} (hP : T0Premise) (hL : LabelPremise) : ∀ z y : ℝ, Real.exp 20 ≤ z → Real.log z ≤ y →
    (W.zb : ℝ) ≤ y → y ≤ W.zl → M true W.K ((realPItems z W.Z W.js).map (scale (uw {k}))) ≤
      Real.exp ({'' if k == 0 else '1 / 2 * '}y / (W.Z * (1 - 1 / 2000)) * W.K) * (W.{'m0' if k == 0 else 'mh'} : ℝ) := by
  intro z y h1 h2 h3 h4
  have h := momN hL (Z := W.Z) (by decide) (by decide) W.js (K := W.K) (by decide) (k := {k}) (by norm_num)
    (zb := W.zb) (zl := W.zl) (αb := {M[bot]}.alpha) (αt := {M[top]}.alpha)
    (m := W.{'m0' if k == 0 else 'mh'})
    (sb := (slot {slot[bot]} (if true then {M[bot]}.Yfin.1 else {M[bot]}.Yfin.2) K.toNat : ℝ) / 2 ^ 40)
    (st := (slot {slot[top]} (if true then {M[top]}.Yfin.1 else {M[top]}.Yfin.2) K.toNat : ℝ) / 2 ^ 40)
    (by decide +kernel)
    (by decide +kernel) (slot_le (by decide +kernel)) (slot_le (by decide +kernel))
    (fun z hz1 hz2 => by
      have h := {M[bot]}.mom_bound_z hP hz1 (hz2.trans_eq (by rw [zl_{bot}])) true K (by decide)
      rw [js_{bot}] at h; exact h)
    (fun z hz1 hz2 => {M[top]}.mom_bound_z hP hz1 (hz2.trans_eq (by rw [zl_{top}])) true K (by decide))
    z y h1 h2 h3 h4
  exact h.trans_eq (by norm_num)
"""
    out = f"""{imports}

/-! Chen's theorem on ray segment {nn}: every even `N` with `log N ∈ [L1, Λ L1]` is `p + m`, `p` prime,
`Ω(m) ≤ 2`. The switched side scales with `log N` (`SegmentN`, `chen_segment`); its constant is the
largest piece value `{Q}.hi`. Generated by `Switched/Real/gen_chen.py`. -/

namespace ChenRay.Ray.Seg{nn}

open ChenRay.Switched ChenRay.Rosser ChenRay.Rosser.Packed ChenRay.Support ChenRay.Errors ChenRay.Labels
  ChenRay.Pack BuchstabSwitchingK2 BuchstabSwitchingK2.FiniteSlabs Fx

/-- The capacity: the last level of the moment tables. -/
def K : ℤ := {K}

def W : SwSegN where
  Z := {P}.Z
  js := {M['s0']}.js
  zb := {zb.numerator} / {zb.denominator}
  zl := {P}.zl
  t0 := {P}.t0
  K := K
  Tg := {Q}.C.Tg
  m0 := {Q}.C.m0
  mh := {Q}.C.mh
  m1 := {Q}.C.m1

theorem js_mass : {P}.js = W.js := by decide +kernel

theorem js_b0 : {M['b0']}.js = W.js := by decide +kernel

theorem js_bh : {M['bh']}.js = W.js := by decide +kernel

theorem zl_b0 : {M['b0']}.zl = W.zl := by decide +kernel

theorem zl_bh : {M['bh']}.zl = W.zl := by decide +kernel

theorem zl_s0 : {M['s0']}.zl = W.zl := by decide +kernel

theorem zl_sh : {M['sh']}.zl = W.zl := by decide +kernel

theorem zl_s1 : {M['s1']}.zl = W.zl := by decide +kernel

theorem js_ok : W.js.map Prod.snd = oddP3000 := by decide +kernel

theorem sorted_ok : List.IsChain (fun a b : ℕ × ℕ => a.1 ≤ b.1) W.js := by decide +kernel

theorem jsc_ok : jsChk W.js W.t0 W.Z = true := by decide +kernel

def aLo : ℚ := {aLo.numerator} / {aLo.denominator}

def E : ℚ := {E.numerator} / {E.denominator}

theorem slack_ok : OSegQ.slackChk aLo E W.js = true := by decide +kernel

theorem aLo_ok : aLo ≤ W.zb / (W.Z * (1 - 1 / 2000)) := by decide +kernel

theorem tab (hP : T0Premise) : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ (W.zl : ℝ) →
    tabs (realPItems z W.Z W.js) true W.K.toNat ≤ (W.Tg : ℝ) := by
  intro z hz1 hz2
  have h := seg_tab_bound {P}.n {s_} {b_} (by decide) (by norm_num) (by norm_num)
    (winHyp_primes (primesDesc z) (Z := {P}.Z) (by decide) fun p hp => by
      have := primesDesc_ge z p hp; unfold {P}.Z; omega)
    {P}.t0 (t0_ge_chk hP {P}.t0_ok hz1 hz2) {P}.js _ _ _ _ {ncell}
    {P}.smalls_ok {P}.cells_ok (by unfold {P}.t0 {P}.Z; norm_num)
    (by rw [List.take_append_drop, List.take_append_drop]; exact {P}.metas_ok) {P}.Yfin
    (by rw [List.take_append_drop]; exact {P}.run_all)
  have e : tabs (realPItems z W.Z W.js) = (segItems (endpoint (gOf (primesDesc z))) {P}.Z
      (primesDesc z).length {P}.js).foldr Step (fun _ _ => 0) := by
    rw [js_mass]; exact tabs_real (by decide) (by decide)
  rw [e]; exact (h _ (by decide)).1.trans (slot_le (by decide +kernel))
{mom('mom0', 0, 'b0', 's0')}{mom('momH', 1, 'bh', 'sh')}
theorem mom1 (hP : T0Premise) (hL : LabelPremise) : ∀ z, Real.exp 20 ≤ z → Real.log z ≤ (W.zl : ℝ) →
    M true W.K ((realPItems z W.Z W.js).map (scale (uw 2))) ≤ (W.m1 : ℝ) :=
  fun _ hz1 hz2 => mom1N ({M['s1']}.real_mom_bound hP hL hz1 (hz2.trans_eq (by rw [zl_s1])) true K
    (by decide)) (by decide +kernel) (slot_le (by decide +kernel))

theorem valid (hP : T0Premise) (hL : LabelPremise) : W.Valid where
  Z_pos := by decide
  Z_le := by decide
  js_small := smallJs_of_eq js_ok
  js_sorted := sorted_ok
  js_le := js_le_of_chk jsc_ok
  js_Z := js_Z_of_chk jsc_ok
  t0_ok := {P}.t0_ok
  K_ge := by decide
  slack := slackN aLo_ok slack_ok
  Tg_nonneg := by decide +kernel
  tab := tab hP
  mom0 := mom0 hP hL
  momH := momH hP hL
  mom1 := mom1 hP hL
  m0_nonneg := by decide +kernel
  mh_nonneg := by decide +kernel

theorem num_ok : swNumChkN {OC}.D W.Z W.zb W.zl {SM}.d = true := by decide +kernel

/-- The pieces of `[L1, Λ L1]`. -/
def pieces : List SwPieceQ := [{pieces}]

theorem chain_ok : chainOK {OC}.D.L1 ({OC}.D.Λ * {OC}.D.L1) pieces = true := by decide +kernel

theorem pieces_ok : ∀ P ∈ pieces, P.chk {Q}.C = true ∧ P.val {Q}.C ≤ {Q}.hi := by
  simp only [pieces, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨{okl}⟩

theorem hi_lt : {Q}.hi < {OC}.ordLo := by decide +kernel

/-- **Chen's theorem on ray segment {nn}.** -/
theorem chen (hGRH : CitedPremises.UpstreamGRHPremise) (hU : PSumUp) (hLow : PSumLow)
    (hL : LabelPremise) (hP : T0Premise) {{N : ℕ}} (heven : Even N)
    (hN1 : ({OC}.D.L1 : ℝ) ≤ Real.log N) (hN2 : Real.log N ≤ ({OC}.D.Λ : ℝ) * {OC}.D.L1) :
    ∃ p m : ℕ, p.Prime ∧ 0 < m ∧ N = p + m ∧ omegaMult m ≤ 2 :=
  chen_segment hGRH hU hLow hL hP ({OC}.valid hP hL).toBase (valid hP hL) {SM}.side_ok {SM}.sum_ok
    {SM}.win_ok {SM}.ord_ok num_ok (by decide) (by decide +kernel) (by decide) (by decide) rfl rfl rfl rfl
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) chain_ok pieces_ok hi_lt heven
    hN1 hN2 (fun _ hY => {OC}.ordinary hGRH hL hP heven hN1 hN2 hY)

end ChenRay.Ray.Seg{nn}
"""
    import os
    os.makedirs(ROOT + 'Ray/Chen', exist_ok=True)
    open(ROOT + f'Ray/Chen/Seg{nn}.lean', 'w').write(out)
    print(f'Seg{nn}: K={K} Z={Z} pieces={npc} aLo={float(aLo):.6f}')


if __name__ == '__main__':
    for nn in sys.argv[1:]:
        gen(nn)
