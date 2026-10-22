from pathlib import Path
import json,hashlib,datetime
r=Path(__file__).resolve().parent.parent
p=r/'build/MixedTripleCoverTarget-001.json';x=json.loads(p.read_text());assert x['exit_code']==0
f=r/'TARGET_FREEZE.json';assert not f.exists();f.write_text(json.dumps(dict(target='Poincare4D.ActualMixedTripleFiniteCover.mixedTripleFiniteCoverTarget',source_sha256=x['source_sha256'],receipt=str(p),receipt_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),frozen_at=datetime.datetime.now(datetime.timezone.utc).isoformat(),freeze_rule='byte-identical spec; no source edits after Target001'),indent=2)+'\n')
(r/'source/ActualMixedTripleBumps.lean').write_text('''import MixedTripleCoverTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Two movable disk points and one fixed sphere point. There is no third
bump condition on a disk point substituted for the sphere. -/
structure MixedTwoBumpData (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (g : CellBoundary 3 → X) (U : Set ℂ)
    (q : MixedTriple) (ρ η : ℂ → ℝ) (W : Set MixedTriple) : Prop where
  smooth_left : ContDiff ℝ ∞ ρ
  smooth_right : ContDiff ℝ ∞ η
  compact_left : HasCompactSupport ρ
  compact_right : HasCompactSupport η
  bounds : ∀ z, ρ z ∈ Icc (0:ℝ) 1 ∧ η z ∈ Icc (0:ℝ) 1
  disjoint : Disjoint (tsupport ρ) (tsupport η)
  support_left : tsupport ρ ⊆ U ∩ d ⁻¹' e.source
  support_right : tsupport η ⊆ U ∩ d ⁻¹' e.source
  open_region : IsOpen W
  centre : q ∈ W
  local_data : ∀ r ∈ W, ρ r.1=1 ∧ η r.1=0 ∧ ρ r.2.1=0 ∧ η r.2.1=1 ∧
    d r.1∈e.source ∧ d r.2.1∈e.source ∧ g r.2.2∈e.source

/-- The supports are chosen inside the original permitted region and actual
native chart; their disjointness and cross-plateaus are proved internally. -/
theorem exists_two_actual_mixed_bumps
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (U : Set ℂ) (hU : IsOpen U) (q : MixedTriple)
    (hx : q.1 ∈ U) (hy : q.2.1 ∈ U) (hxy : q.1 ≠ q.2.1)
    (hexy : d q.1 = d q.2.1) (hexs : d q.1 = g q.2.2)
    (hint : JFour.IsInteriorPoint (d q.1)) :
    let e := nativeInteriorChart (d q.1)
    ∃ ρ η W, MixedTwoBumpData e d g U q ρ η W := by
  let e := nativeInteriorChart (d q.1)
  have hxc : d q.1 ∈ e.source := mem_nativeInteriorChart_source (d q.1) hint
  have hyc : d q.2.1 ∈ e.source := hexy ▸ hxc
  have hsc : g q.2.2 ∈ e.source := hexs ▸ hxc
  let A : Set ℂ := (U ∩ d ⁻¹' e.source) ∩ {q.2.1}ᶜ
  have hAo : IsOpen A := (hU.inter (e.open_source.preimage hd.continuous)).inter
    isClosed_singleton.isOpen_compl
  have hxA : q.1 ∈ A := ⟨⟨hx,hxc⟩,hxy⟩
  obtain ⟨φ,_,hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) q.1).mem_iff.mp
    (hAo.mem_nhds hxA)
  have hyφ : q.2.1 ∉ tsupport φ := fun h => (hφ h).2 (mem_singleton _)
  let B : Set ℂ := (U ∩ d ⁻¹' e.source) ∩ (tsupport φ)ᶜ
  have hBo : IsOpen B := (hU.inter (e.open_source.preimage hd.continuous)).inter
    (isClosed_tsupport φ).isOpen_compl
  have hyB : q.2.1 ∈ B := ⟨⟨hy,hyc⟩,hyφ⟩
  obtain ⟨ψ,_,hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) q.2.1).mem_iff.mp
    (hBo.mem_nhds hyB)
  have hφx : φ q.1=1 := φ.eventuallyEq_one.self_of_nhds
  have hxφ : q.1 ∈ tsupport φ := by
    by_contra h
    have hh := image_eq_zero_of_notMem_tsupport h
    rw [hφx] at hh
    norm_num at hh
  have hxψ : q.1 ∉ tsupport ψ := fun h => (hψ h).2 hxφ
  have hφy := notMem_tsupport_iff_eventuallyEq.mp hyφ
  have hψx := notMem_tsupport_iff_eventuallyEq.mp hxψ
  have hycont : Continuous (fun r : MixedTriple => r.2.1) := continuous_fst.comp continuous_snd
  have hscont : Continuous (fun r : MixedTriple => r.2.2) := continuous_snd.comp continuous_snd
  have hev : ∀ᶠ r : MixedTriple in 𝓝 q,
      φ r.1=1 ∧ ψ r.1=0 ∧ φ r.2.1=0 ∧ ψ r.2.1=1 ∧
      d r.1∈e.source ∧ d r.2.1∈e.source ∧ g r.2.2∈e.source := by
    filter_upwards [continuous_fst.continuousAt.eventually φ.eventuallyEq_one,
      continuous_fst.continuousAt.eventually hψx,
      hycont.continuousAt.eventually hφy, hycont.continuousAt.eventually ψ.eventuallyEq_one,
      (hd.continuous.comp continuous_fst).continuousAt.eventually (e.open_source.mem_nhds hxc),
      (hd.continuous.comp hycont).continuousAt.eventually (e.open_source.mem_nhds hyc),
      (hg.continuous.comp hscont).continuousAt.eventually (e.open_source.mem_nhds hsc)]
      with r h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1,h2,h3,h4,h5,h6,h7⟩
  obtain ⟨W,hWall,hWo,hqW⟩ := _root_.eventually_nhds_iff.mp hev
  exact ⟨φ,ψ,W,{
    smooth_left := φ.contMDiff.contDiff
    smooth_right := ψ.contMDiff.contDiff
    compact_left := φ.hasCompactSupport
    compact_right := ψ.hasCompactSupport
    bounds := fun _ => ⟨⟨φ.nonneg,φ.le_one⟩,⟨ψ.nonneg,ψ.le_one⟩⟩
    disjoint := disjoint_left.mpr (fun z hzφ hzψ => (hψ hzψ).2 hzφ)
    support_left := fun z hz => (hφ hz).1
    support_right := fun z hz => (hψ hz).1
    open_region := hWo
    centre := hqW
    local_data := hWall }⟩

end Poincare4D.ActualMixedTripleFiniteCover
''')
(r/'source/MixedTripleCoverLocal.lean').write_text('''import ActualMixedTripleBumps

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual original mixed coincidences supply two disjoint bumps, the native
target chart, an actual six-dimensional source chart and whole compact core. -/
theorem exists_original_mixed_triple_data
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (U : Set ℂ) (hU : IsOpen U) (q : MixedTriple)
    (hx : q.1∈U) (hy : q.2.1∈U) (hne : q.1≠q.2.1)
    (hexy : d q.1=d q.2.1) (heqs : d q.1=g q.2.2)
    (hint : JFour.IsInteriorPoint (d q.1)) :
    Nonempty (MixedTripleCoverData d g U q) := by
  obtain ⟨ρ,η,W₀,hW₀⟩ := exists_two_actual_mixed_bumps d g hd hg U hU q
    hx hy hne hexy heqs hint
  let e := nativeInteriorChart (d q.1)
  let a := DifferentialGeometry.PartialDiffeomorph.extChartAt MixedTripleModel ∞ q
  have hqa : q∈a.source := mem_extChartAt_source q
  obtain ⟨V,hV,hqV,hVV₀,hVc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) (hW₀.open_region.inter a.open_source)
    (singleton_subset_iff.mpr ⟨hW₀.centre,hqa⟩)
  obtain ⟨W,hW,hqW,hWV,hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x:=q)) hV (singleton_subset_iff.mpr (hqV (mem_singleton _)))
  let C := tsupport ρ ∪ tsupport η
  have hlocal : ∀ r∈V, ρ r.1=1 ∧ η r.1=0 ∧ ρ r.2.1=0 ∧ η r.2.1=1 ∧
      d r.1∈e.source ∧ d r.2.1∈e.source ∧ g r.2.2∈e.source :=
    fun r hr => hW₀.local_data r (hVV₀ (subset_closure hr)).1
  refine ⟨{
    chart := e, pairChart := a, leftBump := ρ, rightBump := η,
    buffer := V, core := closure W, sourceBuffer := C,
    smooth_left := hW₀.smooth_left, smooth_right := hW₀.smooth_right,
    compact_left := hW₀.compact_left, compact_right := hW₀.compact_right,
    bounds := hW₀.bounds, disjoint := hW₀.disjoint,
    support_left_permitted := fun z hz => (hW₀.support_left hz).1,
    support_right_permitted := fun z hz => (hW₀.support_right hz).1,
    compact_source := hW₀.compact_left.isCompact.union hW₀.compact_right.isCompact,
    support_left_buffer := subset_union_left,
    support_right_buffer := subset_union_right,
    source_safe := ?_, open_buffer := hV, compact_core := hWc,
    center_core := mem_interior.mpr ⟨W,subset_closure,hW,hqW (mem_singleton _)⟩,
    core_buffer := hWV,
    core_chart := fun r hr => (hVV₀ (subset_closure (hWV hr))).2,
    first_buffer := ?_, second_buffer := ?_,
    fixed_sphere_safe := fun r hr => (hlocal r hr).2.2.2.2.2.2,
    plateau := fun r hr => ⟨(hlocal r hr).1,(hlocal r hr).2.1,
      (hlocal r hr).2.2.1,(hlocal r hr).2.2.2.1⟩ }⟩
  · intro z hz
    rcases hz with hz | hz
    · exact (hW₀.support_left hz).2
    · exact (hW₀.support_right hz).2
  · intro r hr
    apply Or.inl
    apply subset_closure
    change ρ r.1≠0
    rw [(hlocal r hr).1]
    norm_num
  · intro r hr
    apply Or.inr
    apply subset_closure
    change η r.2.1≠0
    rw [(hlocal r hr).2.2.2.1]
    norm_num

end Poincare4D.ActualMixedTripleFiniteCover
''')
print('Target freeze recorded; genuine mixed two-bump and local packet sources written.')
