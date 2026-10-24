import JunctionBlowupIFT
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Function Filter Topology
open scoped ContDiff
open ThreeStageSmoothAtlas

/-- A common OPEN smooth graph, with exact coverage of the level set in an
open source neighborhood. Smoothness on the supplied open set, not merely at
one point to infinite order, is used for every inverse derivative. -/
theorem smooth_graph_on_open {f : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} {u : ℂ × ℂ}
    (hU : IsOpen U) (hu : u ∈ U) (hf : ContDiffOn ℝ ∞ f U)
    (hi : (fderiv ℝ f u ∘L ContinuousLinearMap.inr ℝ ℂ ℂ).IsInvertible) :
    ∃ (V : Set (ℂ × ℂ)) (W : Set ℂ) (ψ : ℂ → ℂ),
      IsOpen V ∧ u ∈ V ∧ V ⊆ U ∧ IsOpen W ∧ u.1 ∈ W ∧
      ContDiffOn ℝ ∞ ψ W ∧ ψ u.1 = u.2 ∧
      (∀ z ∈ W, (z,ψ z) ∈ V ∧ f (z,ψ z) = f u) ∧
      (∀ q ∈ V, f q = f u → q.1 ∈ W ∧ ψ q.1 = q.2) := by
  have hc : ContDiffAt ℝ ∞ f u := hf.contDiffAt (hU.mem_nhds hu)
  let φ := (hc.hasStrictFDerivAt (by simp)).implicitFunctionDataOfProdDomain hi
  let H : ℂ × ℂ → ℂ × ℂ := fun q => (f q,q.1)
  let e := φ.toOpenPartialHomeomorph
  have huE : u ∈ e.source := φ.pt_mem_toOpenPartialHomeomorph_source
  have hiH : (fderiv ℝ H u).IsInvertible := φ.isInvertible_fderiv_prodFun
  have hcH : ContDiffAt ℝ ∞ H u := hc.prodMk contDiffAt_fst
  have hnear : ∀ᶠ q in 𝓝 u, (fderiv ℝ H q).IsInvertible :=
    (hcH.continuousAt_fderiv (by simp)) hiH.eventually_nhds
  have hnhds : {q | q ∈ U ∧ q ∈ e.source ∧ (fderiv ℝ H q).IsInvertible} ∈ 𝓝 u :=
    inter_mem (hU.mem_nhds hu) (inter_mem (e.open_source.mem_nhds huE) hnear)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let V := ball u ε
  have huV : u ∈ V := mem_ball_self hε
  have hVU : V ⊆ U := fun q hq => (hball hq).1
  have hVE : V ⊆ e.source := fun q hq => (hball hq).2.1
  have hVinv : ∀ q ∈ V, (fderiv ℝ H q).IsInvertible := fun q hq => (hball hq).2.2
  have hVH : ContDiffOn ℝ ∞ H V := (hf.prodMk contDiffOn_fst).mono hVU
  have hVinj : InjOn H V := e.injOn.mono hVE
  obtain ⟨hopen,hQ⟩ := ift_package_on (show IsOpen V from isOpen_ball) hVH hVinv
  obtain ⟨Q,hQ,hleft⟩ := hQ hVinj
  have himage : IsOpen (H '' V) := hopen V Subset.rfl isOpen_ball
  let W : Set ℂ := (fun z => (f u,z)) ⁻¹' (H '' V)
  let ψ : ℂ → ℂ := fun z => (Q (f u,z)).2
  have hWo : IsOpen W := himage.preimage (continuous_const.prodMk continuous_id)
  have huW : u.1 ∈ W := ⟨u,huV,rfl⟩
  have hψ : ContDiffOn ℝ ∞ ψ W := hQ.snd.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun z hz => hz)
  have hψu : ψ u.1 = u.2 := congrArg Prod.snd (hleft u huV)
  refine ⟨V,W,ψ,isOpen_ball,huV,hVU,hWo,huW,hψ,hψu,?_,?_⟩
  · rintro z ⟨q,hq,heq⟩
    change H q = (f u,z) at heq
    have hfirst : q.1 = z := congrArg Prod.snd heq
    have hphase : f q = f u := congrArg Prod.fst heq
    have hψz : ψ z = q.2 := by
      change (Q (f u,z)).2 = q.2
      rw [←heq,hleft q hq]
    have he : (z,ψ z) = q := by rw [hψz,←hfirst]
    rw [he]
    exact ⟨hq,hphase⟩
  · intro q hq hphase
    have heq : H q = (f u,q.1) := by simp [H,hphase]
    refine ⟨⟨q,hq,heq⟩,?_⟩
    change (Q (f u,q.1)).2 = q.2
    rw [←heq,hleft q hq]

/-- The geometric open set on which both actual collars and the angular
weight are smooth. -/
def blowSmoothDomain (negative j : Bool) (O : Set ℝ) : Set (ℂ × ℂ) :=
  {p | blowSource j p ∈ goodL negative ∧ blowSource j p ∈ goodB j ∧ p.1.im ∈ O}

theorem isOpen_blowSmoothDomain (negative j : Bool) {O : Set ℝ} (hO : IsOpen O) :
    IsOpen (blowSmoothDomain negative j O) :=
  ((isOpen_goodL negative).preimage (contDiff_blowSource j).continuous).inter
    (((isOpen_goodB j).preimage (contDiff_blowSource j).continuous).inter
      (hO.preimage contDiff_im_fst.continuous))

theorem contDiffOn_blowPhase (negative j : Bool) (wgt : ℝ → ℝ) {O : Set ℝ}
    (hO : IsOpen O) (hwgt : ContDiffOn ℝ ∞ wgt O) :
    ContDiffOn ℝ ∞ (blowPhase negative j wgt) (blowSmoothDomain negative j O) := by
  intro p hp
  have hq := (contDiff_blowSource j).contDiffAt (x := p)
  have hL := (cda_jLocal negative j hp.1).comp p hq
  have hB := (cda_jOut negative j hp.2.1).comp p hq
  have hw : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => wgt p.1.im) p :=
    (hwgt.contDiffAt (hO.mem_nhds hp.2.2)).comp p contDiff_im_fst.contDiffAt
  exact (hL.add (hw.smul (hB.sub hL))).snd.contDiffWithinAt

/-- Actual blow-up phase graphs smooth on one open neighborhood. The returned
source V covers every fixed-phase point there, including radius zero. -/
theorem exists_blowPhase_graph_on (negative j : Bool) (wgt : ℝ → ℝ) {O : Set ℝ}
    (hO : IsOpen O) (hwgt : ContDiffOn ℝ ∞ wgt O) (A : ℝ) (hA : A ∈ O) :
    ∃ (V : Set (ℂ × ℂ)) (W : Set ℂ) (ψ : ℂ → ℂ),
      IsOpen V ∧ ((⟨0,A⟩ : ℂ),0) ∈ V ∧ IsOpen W ∧ (⟨0,A⟩ : ℂ) ∈ W ∧
      ContDiffOn ℝ ∞ ψ W ∧ ψ ⟨0,A⟩ = 0 ∧
      (∀ z ∈ W, (z,ψ z) ∈ V ∧ blowPhase negative j wgt (z,ψ z) = (Real.pi/2 : ℂ)) ∧
      (∀ q ∈ V, blowPhase negative j wgt q = (Real.pi/2 : ℂ) → q.1 ∈ W ∧ ψ q.1 = q.2) := by
  have hmem : ((⟨0,A⟩ : ℂ),0) ∈ blowSmoothDomain negative j O := by
    refine ⟨?_,?_,hA⟩ <;> rw [blowSource_zero]
    · exact slice_mem_goodL negative j 0 (by simp)
    · exact slice_mem_goodB j 0 (by simp)
  have hi : (fderiv ℝ (blowPhase negative j wgt) (⟨0,A⟩,0) ∘L ContinuousLinearMap.inr ℝ ℂ ℂ).IsInvertible := by
    rw [blowPhase_partial negative j wgt A (hwgt.contDiffAt (hO.mem_nhds hA))]
    exact phaseScale_invertible j
  obtain ⟨V,W,ψ,hV,hv,_,hW,hw,hψ,hψ0,hlevel,hcover⟩ :=
    smooth_graph_on_open (isOpen_blowSmoothDomain negative j hO) hmem
      (contDiffOn_blowPhase negative j wgt hO hwgt) hi
  exact ⟨V,W,ψ,hV,hv,hW,hw,hψ,hψ0,by simpa [blowPhase_zero] using hlevel,
    by simpa [blowPhase_zero] using hcover⟩

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.exists_blowPhase_graph_on
