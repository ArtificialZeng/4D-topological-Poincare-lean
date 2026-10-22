import SelfPairLedger
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPostInsertionLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualPostInsertionSelfpairSpec ActualTwistIncidenceLedger
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}



theorem tangentTransport_eq_cast {x y : X} (h : x=y) :
    (tangentTransport h).toContinuousLinearMap=(tangentSpaceCast JFour x y : TangentSpace JFour x →L[ℝ] TangentSpace JFour y) := by
  cases h
  rfl

/-- Derivatives are transported only along actual ambient open germs. -/
theorem nativeSelfTransverse_of_pair_germs {f g : ℂ→X} {K : Set ℂ}
    (hpairs : selfPairs g K=selfPairs f K) (ht : NativeSelfTransverse f K)
    (hgerms : ∀ p∈selfPairs f K,g =ᶠ[𝓝 p.1] f ∧ g =ᶠ[𝓝 p.2] f) :
    NativeSelfTransverse g K := by
  intro x hx y hy hne he
  have hp : (x,y)∈selfPairs f K := by rw [←hpairs]; exact ⟨hx,hy,hne,he⟩
  obtain ⟨hgx,hgy⟩ := hgerms (x,y) hp
  have hDx := hgx.mfderiv_eq (I:=IPlane) (I':=JFour)
  have hDy := hgy.mfderiv_eq (I:=IPlane) (I':=JFour)
  change mfderiv IPlane JFour g x=mfderiv IPlane JFour f x at hDx
  change mfderiv IPlane JFour g y=mfderiv IPlane JFour f y at hDy
  have ho := ht x hx y hy hne hp.2.2.2
  dsimp only at ho ⊢
  rw [tangentTransport_eq_cast] at ho ⊢
  change Disjoint (LinearMap.range (mfderiv IPlane JFour g x).toLinearMap)
      (LinearMap.range (mfderiv IPlane JFour g y).toLinearMap) ∧
    LinearMap.range (mfderiv IPlane JFour g x).toLinearMap ⊔
      LinearMap.range (mfderiv IPlane JFour g y).toLinearMap=⊤
  change Disjoint (LinearMap.range (mfderiv IPlane JFour f x).toLinearMap)
      (LinearMap.range (mfderiv IPlane JFour f y).toLinearMap) ∧
    LinearMap.range (mfderiv IPlane JFour f x).toLinearMap ⊔
      LinearMap.range (mfderiv IPlane JFour f y).toLinearMap=⊤ at ho
  rw [hDx,hDy]
  exact ho

theorem no_triples_of_selfPairs {f g : ℂ→X} {K : Set ℂ}
    (hpairs : selfPairs g K=selfPairs f K) (ht : selfTriples f K=∅) : selfTriples g K=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  rcases hq with ⟨hx,hy,hz,hxy,hxz,hyz,hexy,hexz⟩
  have h1 : (q.1,q.2.1)∈selfPairs f K := by rw [←hpairs]; exact ⟨hx,hy,hxy,hexy⟩
  have h2 : (q.1,q.2.2)∈selfPairs f K := by rw [←hpairs]; exact ⟨hx,hz,hxz,hexz⟩
  have hh : q∈selfTriples f K := ⟨hx,hy,hz,hxy,hxz,hyz,h1.2.2.2,h2.2.2.2⟩
  rw [ht] at hh
  exact hh

theorem replacement_genericity (room : NativeRoom A E W F N B) {U : Set X} {τ ε η : ℝ}
    {V D : Set ActualBoundaryTwistStrip.Plane} (hf : fittingData room U τ ε V)
    (hn : nativeLaws room τ ε V) (hg : originalGermLaws room τ ε V)
    (hdis : Disjoint U (B.beta '' (complexLens \ sourcePatch room.delta)))
    (hη : 0<η) (hDV : D⊆V) (hrect : rectangle⊆D) (sg : Bool) :
    NativeSelfTransverse (replacement room τ ε η D sg) complexLens ∧
    selfTriples (replacement room τ ε η D sg) complexLens=∅ ∧
    (selfPairs (replacement room τ ε η D sg) complexLens).Finite ∧
    (∀ z∈planeCoordinates ⁻¹' frontier lens,∀ y∈complexLens,
      replacement room τ ε η D sg z=replacement room τ ε η D sg y → z=y) := by
  have hp := replacement_selfPairs room hf hn hg hdis hη hDV hrect sg
  have hgerms := replacement_old_pair_germs room hf hg hdis hη hDV sg
  refine ⟨nativeSelfTransverse_of_pair_germs hp B.transverse hgerms,
    no_triples_of_selfPairs hp B.no_triples,?_,?_⟩
  · rw [hp]; exact B.pairs_finite
  · intro z hz y hy he
    by_cases hzy : z=y
    · exact hzy
    · have hzL : z∈complexLens := ActualCollarImmersionBridge.isCompact_lens.isClosed.frontier_subset hz
      have hold : (z,y)∈selfPairs B.beta complexLens := by rw [←hp]; exact ⟨hzL,hy,hzy,he⟩
      exact B.boundary_clean z hz y hy hold.2.2.2
end Poincare4D.ActualGlobalPostInsertionLedger
