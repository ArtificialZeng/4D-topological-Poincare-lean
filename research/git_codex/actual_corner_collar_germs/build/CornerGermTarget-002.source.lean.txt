import OpenEqOnRestrictions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCornerCollarGerms
abbrev Plane := WholeWhitneyCollar.Plane
open ActualMatchedWhitneyCollar SmoothSignedWhitneyBoundaries PrescribedLocalCornerPatch
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality ActualMorseSphereNormalFraming
open OpenEqOnWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- Exactly the four actual full-source germs, with the original joins and
the SAME whole collar; endpoints t=0,1 are not part of this assertion. -/
structure FourCornerGerms (W : OpenWholeCollar O T Q S a b E) : Prop where
  lower_zero : ∀t:ℝ,0<t→t<E.edges.F.width/8→
    (fun z=>W.collar.map (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)
  lower_one : ∀t:ℝ,0<1-t→1-t<E.edges.F.width/8→
    (fun z=>W.collar.map (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)
  upper_zero : ∀t:ℝ,0<t→t<E.edges.F.width/8→
    (fun z=>W.collar.map (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)
  upper_one : ∀t:ℝ,0<1-t→1-t<E.edges.F.width/8→
    (fun z=>W.collar.map (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
      joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)

/-- Exact raw helper contract. All successful germs are OUTPUTS from the
already produced rich E and W. No extra domain/rank/equality input. -/
def actualCornerCollarGermsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
    (a : NormalBall r) (b : NormalBall s) (A : TubeArcData O T Q S a b)
    (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),FourCornerGerms W

#print actualCornerCollarGermsTarget
end Poincare4D.ActualCornerCollarGerms
