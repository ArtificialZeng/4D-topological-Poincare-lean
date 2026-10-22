import ProtectedCurveTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualProtectedCurveAvoidance
open ManifoldRelativeImmersion ManifoldRelativeCompletion CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

structure CurveBumpData (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (d : ℂ → X) (c : ℝ → ℂ) (U : Set ℂ) (t0 : ℝ) (y : ℂ)
    (ρ : ℂ → ℝ) (T : Set ℝ) (W : Set CurvePair) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  bounds : ∀ z,ρ z∈Icc (0:ℝ) 1
  support : tsupport ρ⊆U∩d ⁻¹' e.source
  open_curve : IsOpen T
  curve_center : t0∈T
  curve_zero : ∀ t∈T,ρ (c t)=0
  open_pairs : IsOpen W
  pair_center : (t0,y)∈W
  local_data : ∀ q∈W,q.1∈T ∧ ρ q.2=1 ∧ d (c q.1)∈e.source ∧ d q.2∈e.source

/-- The curve is genuinely fixed on a neighbourhood of its original
protected point: compact bump support lies in U, so its closed support
misses that point and hence an actual open curve parameter neighbourhood. -/
theorem exists_actual_curve_bump_region
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (c : ℝ → ℂ) (hc : Continuous c) (U : Set ℂ) (hU : IsOpen U)
    (t0 : ℝ) (y : ℂ) (hy : y∈U) (hprotected : c t0∉U)
    (heq : d (c t0)=d y) (hint : JFour.IsInteriorPoint (d (c t0))) :
    let e := nativeInteriorChart (d (c t0))
    ∃ ρ T W,CurveBumpData e d c U t0 y ρ T W := by
  let e := nativeInteriorChart (d (c t0))
  have hct : d (c t0)∈e.source := mem_nativeInteriorChart_source _ hint
  have hcy : d y∈e.source := heq ▸ hct
  let A : Set ℂ := U∩d ⁻¹' e.source
  have hAo : IsOpen A := hU.inter (e.open_source.preimage hd.continuous)
  obtain ⟨φ,_,hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I:=IPlane) y).mem_iff.mp
    (hAo.mem_nhds ⟨hy,hcy⟩)
  have hnot : c t0∉tsupport φ := fun h=>hprotected (hφ h).1
  let T : Set ℝ := (c ⁻¹' (tsupport φ)ᶜ) ∩ (d ∘ c) ⁻¹' e.source
  have hTo : IsOpen T := ((isClosed_tsupport φ).isOpen_compl.preimage hc).inter
    (e.open_source.preimage (hd.continuous.comp hc))
  have htT : t0∈T := ⟨hnot,hct⟩
  have hzero : ∀ t∈T,φ (c t)=0 := fun _ ht=>image_eq_zero_of_notMem_tsupport ht.1
  have hev : ∀ᶠ z in 𝓝 y,φ z=1 ∧ d z∈e.source := by
    filter_upwards [φ.eventuallyEq_one,hd.continuous.continuousAt.eventually
      (e.open_source.mem_nhds hcy)] with z h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨B,hB,hBo,hyB⟩ := _root_.eventually_nhds_iff.mp hev
  refine ⟨φ,T,T ×ˢ B,{
    smooth := φ.contMDiff.contDiff
    compact := φ.hasCompactSupport
    bounds := fun _=>⟨φ.nonneg,φ.le_one⟩
    support := hφ
    open_curve := hTo
    curve_center := htT
    curve_zero := hzero
    open_pairs := hTo.prod hBo
    pair_center := ⟨htT,hyB⟩
    local_data := fun q hq=>⟨hq.1,(hB q.2 hq.2).1,hq.1.2,(hB q.2 hq.2).2⟩ }⟩

end Poincare4D.ActualProtectedCurveAvoidance
