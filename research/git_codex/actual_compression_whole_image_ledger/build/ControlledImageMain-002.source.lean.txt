import WholeImageGeometry
import WholeImageSigns
import ControlledRounding

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionCapSign
open ActualIncomingNativeCutNextSpec
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- A SINGLE original rounded sphere supplies full-source image control,
actual signed cap pairing, and every outside-chart incidence. -/
theorem controlledWholeImageTarget_holds : controlledWholeImageTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ ρ hδ hδπ hρ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,hd,_hrank,hcol,ha,hab,hbh,
    _hθ,_hell,_hpos,_hlow,_hhigh,_hclock,_hleft,_hright,houter,_hinner,hm,
    hs,hsi,hlo,hup,_hmid⟩:=controlledRoundedTarget_holds T hT v j β δ ρ hδ hδπ hρ
  let c:=ieMarkedChart T v hT j
  let S:=roundedCompressionMap c d ε β θ ell
  have hb:0<b:=ha.trans hab
  have hε2:ε≤2 := by
    norm_num [TorusNeighborhood.collarWidth] at hεR
    linarith
  have hc:∀ p, p∈lowerCore ε ∪ upperCore ε ∨
      ∃ z : ℂ × ℂ,z∈NativeImmersedCap.annulus ρ ∧
        z∈NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2) ∧
        S p=c.toPartialEquiv z := by
    intro p
    rcases whole_chart_or_cap c d hε (lt_min hερ hεR) hb hbh β θ ell houter hm p with
      hh|⟨z,hz,he⟩
    · exact Or.inl hh
    · exact Or.inr ⟨z,⟨hz.1.trans_le (min_le_left _ _),hz.2.trans_le (min_le_left _ _)⟩,
        ⟨hz.1.trans_le (min_le_right _ _),hz.2.trans_le (min_le_right _ _)⟩,he⟩
  have hpairs:∀ p,p∈lowerCore ε → SignedPair S p := by
    intro p hp
    exact signed_pair_from_original_markings T hT v j β δ ε b d θ ell
      hε hεR hd hcol hbh hlo hup p hp.1 hp.2
  obtain ⟨hln,hun⟩:=cores_nonempty hε2
  refine ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hs,hsi,hln,hun,hc,hpairs,?_⟩
  intro p hp
  have hcore:p∈lowerCore ε ∪ upperCore ε := by
    rcases hc p with hh|⟨z,hz,_hzsrc,he⟩
    · exact hh
    · exfalso
      apply hp
      exact ⟨z,hz,he.symm⟩
  rcases hcore with hl|hu
  · exact ⟨p,hl,Or.inl rfl,reflect_ne_of_mem (Or.inl hl),hpairs p hl⟩
  · have hq:capReflect p∈lowerCore ε :=
      (reflect_lower_iff ε (capReflect p)).mpr (by rwa [reflect_involutive])
    exact ⟨capReflect p,hq,Or.inr (reflect_involutive p).symm,
      reflect_ne_of_mem (Or.inl hq),hpairs _ hq⟩

theorem controlled_exact_consumer : controlledWholeImageTarget :=
  controlledExactRaw controlledWholeImageTarget_holds

end Poincare4D.ActualCompressionWholeImage
#print axioms Poincare4D.ActualCompressionWholeImage.controlledWholeImageTarget_holds
