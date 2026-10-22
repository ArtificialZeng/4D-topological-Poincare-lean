import CornerGermMain

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCornerCollarGerms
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
  {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR}

theorem exact_raw_corner_target : actualCornerCollarGermsTarget := actualCornerCollarGermsTarget_holds

/-- Expanded exact SAME-map consumer; no desired neighborhood/equality/rank input. -/
theorem expanded_original_corner_consumer (W : OpenWholeCollar O T Q S a b E) :
    (∀t:ℝ,0<t→t<E.edges.F.width/8→
      (fun z=>W.collar.map (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
        joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)) ∧
    (∀t:ℝ,0<1-t→1-t<E.edges.F.width/8→
      (fun z=>W.collar.map (lowerRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
        joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)) ∧
    (∀t:ℝ,0<t→t<E.edges.F.width/8→
      (fun z=>W.collar.map (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
        joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)) ∧
    (∀t:ℝ,0<1-t→1-t<E.edges.F.width/8→
      (fun z=>W.collar.map (upperRibbonSource z)) =ᶠ[𝓝 ((0,t):Plane)]
        joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)) :=
  ⟨lower_zero_germ W,lower_one_germ W,upper_zero_germ W,upper_one_germ W⟩

/-- Actual native derivative comparison with EXPLICIT base-point equality
and the correct tangent-space transport retained, not an untyped E4 rewrite. -/
def NativeDerivativeAgreement (f g : Plane→X) (p : Plane) : Prop :=
  f p=g p ∧ mfderiv planeModel (𝓡∂ 4) f p=
    (tangentSpaceCast (𝓡∂ 4) (g p) (f p) :
      TangentSpace (𝓡∂ 4) (g p)→L[ℝ]TangentSpace (𝓡∂ 4) (f p)) ∘L
        mfderiv planeModel (𝓡∂ 4) g p

theorem native_derivative_of_eventualEq {f g : Plane→X} {p : Plane}
    (h : f =ᶠ[𝓝 p] g) : NativeDerivativeAgreement f g p :=
  ⟨h.eq_of_nhds,h.mfderiv_eq⟩

theorem four_native_derivative_consumer (W : OpenWholeCollar O T Q S a b E) :
    (∀t:ℝ,0<t→t<E.edges.F.width/8→
      NativeDerivativeAgreement (fun z=>W.collar.map (lowerRibbonSource z))
        (joinExtension E.edges.F.zeroLower (A.arcs.leftExtension 0)) (0,t)) ∧
    (∀t:ℝ,0<1-t→1-t<E.edges.F.width/8→
      NativeDerivativeAgreement (fun z=>W.collar.map (lowerRibbonSource z))
        (joinExtension E.edges.F.oneLower (A.arcs.leftExtension 0)) (0,t)) ∧
    (∀t:ℝ,0<t→t<E.edges.F.width/8→
      NativeDerivativeAgreement (fun z=>W.collar.map (upperRibbonSource z))
        (joinExtension E.edges.F.zeroUpper (A.arcs.leftExtension 0)) (0,t)) ∧
    (∀t:ℝ,0<1-t→1-t<E.edges.F.width/8→
      NativeDerivativeAgreement (fun z=>W.collar.map (upperRibbonSource z))
        (joinExtension E.edges.F.oneUpper (A.arcs.leftExtension 0)) (0,t)) :=
  ⟨fun t ht hs=>native_derivative_of_eventualEq (lower_zero_germ W t ht hs),
   fun t ht hs=>native_derivative_of_eventualEq (lower_one_germ W t ht hs),
   fun t ht hs=>native_derivative_of_eventualEq (upper_zero_germ W t ht hs),
   fun t ht hs=>native_derivative_of_eventualEq (upper_one_germ W t ht hs)⟩

#print axioms exact_raw_corner_target
#print axioms expanded_original_corner_consumer
#print axioms native_derivative_of_eventualEq
#print axioms four_native_derivative_consumer
end Poincare4D.ActualCornerCollarGerms
