import LocalTripleTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
open FiniteNativePatchFamily
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

structure TwoBumpData (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ→X) (U : Set ℂ) (x y z : ℂ) (ρ η : ℂ→ℝ) (W : Set Triple) : Prop where
  smooth_left : ContDiff ℝ ∞ ρ
  smooth_right : ContDiff ℝ ∞ η
  compact_left : HasCompactSupport ρ
  compact_right : HasCompactSupport η
  bounds : ∀t,ρ t∈Icc (0:ℝ) 1 ∧ η t∈Icc (0:ℝ) 1
  disjoint : Disjoint (tsupport ρ) (tsupport η)
  support_left : tsupport ρ⊆U∩d ⁻¹' e.source
  support_right : tsupport η⊆U∩d ⁻¹' e.source
  open_region : IsOpen W
  centre : (x,y,z)∈W
  local_data : ∀q∈W,ρ q.1=1 ∧ η q.1=0 ∧ ρ q.2.1=0 ∧ η q.2.1=1 ∧
    ρ q.2.2=0 ∧ η q.2.2=0 ∧ d q.1∈e.source ∧ d q.2.1∈e.source ∧ d q.2.2∈e.source

/-- Both compact smooth bumps are constructed internally, with only TWO
movable centres. The third source point is never required to belong to U. -/
theorem exists_two_actual_triple_bumps
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (U : Set ℂ) (hU : IsOpen U) (x y z : ℂ) (hx : x∈U) (hy : y∈U)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hexy : d x=d y) (hexz : d x=d z) (hint : JFour.IsInteriorPoint (d x)) :
    let e := nativeInteriorChart (d x)
    ∃ρ η W,TwoBumpData e d U x y z ρ η W := by
  let e := nativeInteriorChart (d x)
  have hxc : d x∈e.source := mem_nativeInteriorChart_source (d x) hint
  have hyc : d y∈e.source := hexy ▸ hxc
  have hzc : d z∈e.source := hexz ▸ hxc
  let A : Set ℂ := ((U∩d ⁻¹' e.source)∩{y}ᶜ)∩{z}ᶜ
  have hAo : IsOpen A := ((hU.inter (e.open_source.preimage hd.continuous)).inter
    isClosed_singleton.isOpen_compl).inter isClosed_singleton.isOpen_compl
  have hxA : x∈A := ⟨⟨⟨hx,hxc⟩,hxy⟩,hxz⟩
  obtain ⟨φ,_,hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) x).mem_iff.mp
    (hAo.mem_nhds hxA)
  have hyφ : y∉tsupport φ := fun h=>(hφ h).1.2 (mem_singleton y)
  have hzφ : z∉tsupport φ := fun h=>(hφ h).2 (mem_singleton z)
  let B : Set ℂ := ((U∩d ⁻¹' e.source)∩(tsupport φ)ᶜ)∩{z}ᶜ
  have hBo : IsOpen B := ((hU.inter (e.open_source.preimage hd.continuous)).inter
    (isClosed_tsupport φ).isOpen_compl).inter isClosed_singleton.isOpen_compl
  have hyB : y∈B := ⟨⟨⟨hy,hyc⟩,hyφ⟩,hyz⟩
  obtain ⟨ψ,_,hψ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) y).mem_iff.mp
    (hBo.mem_nhds hyB)
  have hφx : φ x=1 := φ.eventuallyEq_one.self_of_nhds
  have hxφ : x∈tsupport φ := by
    by_contra h
    have hh := image_eq_zero_of_notMem_tsupport h
    rw [hφx] at hh
    norm_num at hh
  have hxψ : x∉tsupport ψ := fun h=>(hψ h).1.2 hxφ
  have hzψ : z∉tsupport ψ := fun h=>(hψ h).2 (mem_singleton z)
  have hφy := notMem_tsupport_iff_eventuallyEq.mp hyφ
  have hφz := notMem_tsupport_iff_eventuallyEq.mp hzφ
  have hψx := notMem_tsupport_iff_eventuallyEq.mp hxψ
  have hψz := notMem_tsupport_iff_eventuallyEq.mp hzψ
  have hycont : Continuous (fun q : Triple=>q.2.1) := continuous_fst.comp continuous_snd
  have hzcont : Continuous (fun q : Triple=>q.2.2) := continuous_snd.comp continuous_snd
  have hev : ∀ᶠ q : Triple in 𝓝 (x,y,z),
      φ q.1=1 ∧ ψ q.1=0 ∧ φ q.2.1=0 ∧ ψ q.2.1=1 ∧ φ q.2.2=0 ∧ ψ q.2.2=0 ∧
        d q.1∈e.source ∧ d q.2.1∈e.source ∧ d q.2.2∈e.source := by
    filter_upwards [continuous_fst.continuousAt.eventually φ.eventuallyEq_one,
      continuous_fst.continuousAt.eventually hψx,
      hycont.continuousAt.eventually hφy,hycont.continuousAt.eventually ψ.eventuallyEq_one,
      hzcont.continuousAt.eventually hφz,hzcont.continuousAt.eventually hψz,
      (hd.continuous.comp continuous_fst).continuousAt.eventually (e.open_source.mem_nhds hxc),
      (hd.continuous.comp hycont).continuousAt.eventually (e.open_source.mem_nhds hyc),
      (hd.continuous.comp hzcont).continuousAt.eventually (e.open_source.mem_nhds hzc)]
      with q h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  obtain ⟨W,hWall,hWo,hxyz⟩ := _root_.eventually_nhds_iff.mp hev
  refine ⟨φ,ψ,W,{
    smooth_left := φ.contMDiff.contDiff
    smooth_right := ψ.contMDiff.contDiff
    compact_left := φ.hasCompactSupport
    compact_right := ψ.hasCompactSupport
    bounds := fun _=>⟨⟨φ.nonneg,φ.le_one⟩,⟨ψ.nonneg,ψ.le_one⟩⟩
    disjoint := disjoint_left.mpr (fun t htρ htη=>(hψ htη).1.2 htρ)
    support_left := fun t ht=>(hφ ht).1.1
    support_right := fun t ht=>(hψ ht).1.1
    open_region := hWo
    centre := hxyz
    local_data := hWall }⟩
end Poincare4D.ActualLocalTripleExclusion
