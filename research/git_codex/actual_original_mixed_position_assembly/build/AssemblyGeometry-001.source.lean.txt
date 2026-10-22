import ProtectedMixedRegion
import MixedTripleConsumer

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalMixedPositionAssembly
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open CollarFillingInsertion ActualNativeDualClearingNext ActualProtectedDiskReplacement
open NormalTubeParallelTransversality ActualWhitneyCircle ActualMixedTripleExclusion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b}
  {C : WholeCollar O T Q S a b A} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}

/-- Both points of every actual mixed triple of the prepared disk lie in the
SAME allowed region. Boundary cleanliness excludes the frontier; on the
protected closed germ the original collar isolation still applies. -/
theorem original_replacement_mixed_triples_movable
    (B : ProtectedGenericDisk C F N) (G V : Set ℂ) (hVG : closure V ⊆ G)
    (havoid : ∀ z ∈ G, planeCoordinates z ∈ interior lens →
      B.beta z ∉ range (normalSlice O T a))
    (β : ℂ → X)
    (hclean : ∀ x ∈ planeCoordinates ⁻¹' frontier lens,
      ∀ y ∈ planeCoordinates ⁻¹' lens, β x = β y → x = y)
    (hrep : RelativeReplacement B.beta β
      ((planeCoordinates ⁻¹' interior lens) \ closure V)) :
    ∀ q ∈ mixedTriples β (normalSlice O T a) (planeCoordinates ⁻¹' lens),
      q.1 ∈ (planeCoordinates ⁻¹' interior lens) \ closure V ∧
      q.2.1 ∈ (planeCoordinates ⁻¹' interior lens) \ closure V := by
  have hfixed : ∀ z, z ∉ (planeCoordinates ⁻¹' interior lens) \ closure V →
      β z = B.beta z := by
    rcases hrep with ⟨_,D,_,_,_,H,hH,hfix⟩
    intro z hz
    exact (hH z).2.symm.trans (hfix 1 z hz)
  have move_point (x y : ℂ) (hx : x ∈ planeCoordinates ⁻¹' lens)
      (hy : y ∈ planeCoordinates ⁻¹' lens) (hne : x ≠ y) (heq : β x = β y)
      (q : CellBoundary 3) (hhit : β x = normalSlice O T a q) :
      x ∈ (planeCoordinates ⁻¹' interior lens) \ closure V := by
    have hxi : planeCoordinates x ∈ interior lens := by
      by_contra hn
      exact hne (hclean x ⟨show planeCoordinates x ∈ closure lens from subset_closure hx,hn⟩
        y hy heq)
    refine ⟨hxi,?_⟩
    intro hcl
    have hβ := hfixed x (fun hU => hU.2 hcl)
    exact havoid x (hVG hcl) hxi ⟨q,hhit.symm.trans hβ⟩
  intro q hq
  rcases hq with ⟨hx,hy,hne,hxy,hxg⟩
  exact ⟨move_point q.1 q.2.1 hx hy hne hxy q.2.2 hxg,
    move_point q.2.1 q.1 hy hx hne.symm hxy.symm q.2.2 (hxy.symm.trans hxg)⟩

end Poincare4D.ActualOriginalMixedPositionAssembly
#print axioms Poincare4D.ActualOriginalMixedPositionAssembly.original_replacement_mixed_triples_movable
