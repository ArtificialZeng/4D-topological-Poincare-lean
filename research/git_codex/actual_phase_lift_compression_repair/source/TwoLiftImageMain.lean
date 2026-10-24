import TwoLiftCore
import TwoLiftCapSigns
import WholeImageGeometry

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Full-image control for the actual two-lift map: invoke the existing
all-source lemma separately on its two real branches. -/
theorem two_lift_chart_or_cap {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (d : ℂ→X) {ε R b : ℝ} (hε : 0<ε) (hεR : ε<R)
    (hb : 0<b) (hbh : b<1/2) (β : Circle) (θ ell : ℝ→ℝ)
    (hout : ∀ h,b≤|h| → ell h=2/Real.sqrt 3)
    (hm : ∀ p : CellBoundary 3, |CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (p : CellBoundary 3) :
    p∈lowerCore ε ∪ upperCore ε ∨
      ∃ z : ℂ × ℂ,z∈NativeImmersedCap.annulus R ∧
        twoLiftCompressionMap c d ε β θ ell p=c.toPartialEquiv z := by
  unfold twoLiftCompressionMap
  split
  · exact whole_chart_or_cap c d hε hεR hb hbh β θ ell hout hm p
  · exact whole_chart_or_cap c d hε hεR hb hbh β (fun h=>θ h-2*Real.pi) ell hout hm p

/-- A SINGLE original rounded sphere supplies full-source image control,
actual signed cap pairing, and every outside-chart incidence. -/
theorem twoLiftControlledWholeImageTarget_holds : twoLiftControlledWholeImageTarget := by
  intro T hT v
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  intro j β δ ρ hδ hδπ hρ
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,hd,_hrank,hcol,ha,hab,hbh,
    _hθ,_hell,_hpos,_hlow,_hhigh,_hclock,_hleft,_hright,houter,_hinner,hm,
    hs,hsi,hlo,hup,_hmid⟩:=actualTwoLiftCompressionTarget_holds T hT v j β δ ρ hδ hδπ hρ
  let c:=ieMarkedChart T v hT j
  let S:=twoLiftCompressionMap c d ε β θ ell
  have hb:0<b:=ha.trans hab
  have hε2:ε≤2 := by
    norm_num [TorusNeighborhood.collarWidth] at hεR
    linarith
  have hc:∀ p, p∈lowerCore ε ∪ upperCore ε ∨
      ∃ z : ℂ × ℂ,z∈NativeImmersedCap.annulus ρ ∧
        z∈NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2) ∧
        S p=c.toPartialEquiv z := by
    intro p
    rcases two_lift_chart_or_cap c d hε (lt_min hερ hεR) hb hbh β θ ell houter hm p with
      hh|⟨z,hz,he⟩
    · exact Or.inl hh
    · exact Or.inr ⟨z,⟨hz.1.trans_le (min_le_left _ _),hz.2.trans_le (min_le_left _ _)⟩,
        ⟨hz.1.trans_le (min_le_right _ _),hz.2.trans_le (min_le_right _ _)⟩,he⟩
  have hpairs:∀ p,p∈lowerCore ε → SignedPair S p := by
    intro p hp
    exact signed_pair_from_cap_markings T hT v j β δ ε b d S (-δ)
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

theorem twoLiftControlled_exact_consumer : twoLiftControlledWholeImageTarget :=
  twoLiftControlledExactRaw twoLiftControlledWholeImageTarget_holds

end Poincare4D.ActualPhaseLiftCompression
#print axioms Poincare4D.ActualPhaseLiftCompression.twoLiftControlledWholeImageTarget_holds
