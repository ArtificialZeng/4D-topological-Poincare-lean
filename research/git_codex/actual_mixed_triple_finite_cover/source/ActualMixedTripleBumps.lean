import MixedTripleCoverTarget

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
