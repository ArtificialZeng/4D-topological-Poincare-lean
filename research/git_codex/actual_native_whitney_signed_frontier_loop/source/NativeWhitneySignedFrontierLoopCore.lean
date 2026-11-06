import NativeWhitneySignedFrontierLoopTarget
import BoundaryEdgeCurves

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySignedFrontierLoop
open ManifoldRelativeImmersion (JFour)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier circleFrontier
    circleFrontier_continuous native_cast_continuous native_frontier_quotient_continuous
    pasteFrontierCurves pasteFrontierCurves_continuous pasteFrontierCurves_lower pasteFrontierCurves_upper)
open ActualIntegerFramingObstruction
  (Punctured diskTrivialization diskTrivialization_baseSet diskTrivialization_linear phase)
open ActualWhitneyBoundaryExtension (coordinate_nonzero)

theorem nativeWhitneySignedFrontierLoopTarget_holds : nativeWhitneySignedFrontierLoopTarget := by
  intro X _ _ _ _ β hβ B e he lower upper L U hL hU hZero hOne hLowerNZ hUpperNZ
  let F : Frontier → TangentBundle JFour X := pasteFrontierCurves L U
  have hFCont : Continuous F :=
    pasteFrontierCurves_continuous ⟨L,hL⟩ ⟨U,hU⟩ hZero hOne
  have hFLower (t : unitInterval) : F (lowerFrontier t) = L t :=
    pasteFrontierCurves_lower L U t
  have hFUpper (t : unitInterval) : F (upperFrontier t) = U t :=
    pasteFrontierCurves_upper L U hZero hOne t
  have hBase (p : Frontier) : (F p).proj = β (frontierBase p) := by
    obtain ⟨t,hp | hp⟩ := CollarFillingInsertion.frontier_lens_edges p.property
    · rw [show p = lowerFrontier t from Subtype.ext hp,hFLower]
    · rw [show p = upperFrontier t from Subtype.ext hp,hFUpper]
  let v (p : Frontier) : TangentSpace JFour (β (frontierBase p)) :=
    tangentSpaceCast JFour (F p).proj (β (frontierBase p)) (F p).2
  have hNative : Continuous (fun p : Frontier =>
      (⟨β (frontierBase p),v p⟩ : TangentBundle JFour X)) :=
    native_cast_continuous _ _ hBase _ hFCont
  have hVLower (t : unitInterval) : v (lowerFrontier t) = lower t := by
    unfold v
    rw [hFLower]
    rfl
  have hVUpper (t : unitInterval) : v (upperFrontier t) = upper t := by
    unfold v
    rw [hFUpper]
    rfl
  have hNZ (p : Frontier) : (Submodule.Quotient.mk (v p) :
      DiskNormalQuotient β (frontierBase p)) ≠ 0 := by
    obtain ⟨t,hp | hp⟩ := CollarFillingInsertion.frontier_lens_edges p.property
    · rw [show p = lowerFrontier t from Subtype.ext hp,hVLower]
      exact hLowerNZ t
    · rw [show p = upperFrontier t from Subtype.ext hp,hVUpper]
      exact hUpperNZ t
  let Q (p : Frontier) : NormalTotal β complexLens :=
    ⟨frontierBase p,Submodule.Quotient.mk (v p)⟩
  have hQ : Continuous Q := native_frontier_quotient_continuous β v hNative
  let τ := diskTrivialization B
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B
  have hRead : Continuous (fun p : Frontier => (τ (Q p)).2) :=
    (τ.continuousOn.comp_continuous hQ (fun p => τ.mem_source.mpr (by rw [hτ]; trivial))).snd
  let c : C(Frontier,Punctured) :=
    ⟨fun p => ⟨(τ (Q p)).2,coordinate_nonzero τ hτ _ _ (hNZ p)⟩,hRead.subtype_mk _⟩
  let circle : C(Circle,Frontier) := ⟨circleFrontier e he,circleFrontier_continuous e he⟩
  let loop : C(Circle,Punctured) := c.comp circle
  let unitLoop : C(Circle,Circle) := phase.comp loop
  refine ⟨v,c,loop,unitLoop,hNative,hQ,hNZ,fun t => ⟨hVLower t,hVUpper t⟩,fun _ => rfl,?_,?_⟩
  · intro t
    constructor
    · change (τ ⟨frontierBase (lowerFrontier t),Submodule.Quotient.mk (v (lowerFrontier t))⟩).2 = _
      rw [hVLower]
    · change (τ ⟨frontierBase (upperFrontier t),Submodule.Quotient.mk (v (upperFrontier t))⟩).2 = _
      rw [hVUpper]
  · intro u
    exact ⟨rfl,rfl⟩

end Poincare4D.ActualNativeWhitneySignedFrontierLoop
#print axioms Poincare4D.ActualNativeWhitneySignedFrontierLoop.nativeWhitneySignedFrontierLoopTarget_holds
