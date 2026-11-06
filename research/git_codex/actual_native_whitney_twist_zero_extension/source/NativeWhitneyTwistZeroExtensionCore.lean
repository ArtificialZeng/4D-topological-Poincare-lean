import NativeWhitneyTwistZeroExtensionLiteral
import NativeWhitneySignedBoundaryWindingCore
import WholeBoundaryParameter

noncomputable section
set_option autoImplicit false
open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistZeroExtension
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualNormalQuotientBundle (NormalTotal)
open ActualIntegerFramingObstruction
  (Punctured phase diskTrivialization diskTrivialization_baseSet diskTrivialization_linear integerWinding)
open ActualWhitneyBoundaryFraming (HasNonzeroExtension boundaryBase)
open ActualWhitneyBoundaryExtension (coordinate_nonzero)
open ActualNativeWhitneySignedBoundaryWinding (nativeWhitneySignedBoundaryWindingTarget_holds)
open ActualWholeBoundaryInteger (circleFrontier_surjective)

theorem nativeWhitneyTwistZeroExtensionTarget_holds : nativeWhitneyTwistZeroExtensionTarget := by
  intro X ι _ _ _ _ S g R E i j D Ψ r δ V m hTwist β' v Q e p B' newLoop hQ hNZ hRead
  let τ := diskTrivialization B'
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B'
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B'
  have hCoordinates : Continuous (fun z : Frontier => (τ (Q z)).2) :=
    (τ.continuousOn.comp_continuous hQ (fun z => τ.mem_source.mpr (by rw [hτ]; trivial))).snd
  let c : C(Frontier,Punctured) :=
    ⟨fun z => ⟨(τ (Q z)).2,coordinate_nonzero τ hτ _ _ (hNZ z)⟩,hCoordinates.subtype_mk _⟩
  let unitLoop : C(Circle,Circle) := phase.comp newLoop
  have hLoop (u : Circle) : newLoop u = c (p u) ∧ unitLoop u = phase (newLoop u) :=
    ⟨Subtype.ext (hRead u),rfl⟩
  obtain ⟨σ,W,hExact,hW,hIff⟩ := nativeWhitneySignedBoundaryWindingTarget_holds
    X β' hTwist.smooth B' D.χ D.comparison v c newLoop unitLoop hQ hNZ (fun _ => rfl) hLoop
  have hZeroIff : HasNonzeroExtension σ ↔ integerWinding newLoop = 0 := by
    simpa only [hW] using hIff
  refine ⟨σ,W,fun u => ⟨(hExact u).1,(hExact u).2.1⟩,hW,hZeroIff,?_⟩
  intro hZero
  obtain ⟨w,hw,hn,hBoundary⟩ := hZeroIff.mpr hZero
  refine ⟨w,hw,hn,hBoundary,?_⟩
  intro z
  obtain ⟨u,hu⟩ := circleFrontier_surjective D.χ D.comparison z
  have hEq : p u = z := hu
  have hAtU : (⟨frontierBase (p u),w (frontierBase (p u))⟩ : NormalTotal β' complexLens) = Q (p u) := by
    change (⟨boundaryBase e u,w (boundaryBase e u)⟩ : NormalTotal β' complexLens) = _
    rw [hBoundary u]
    exact (hExact u).1
  exact (congrArg (fun q : Frontier =>
    (⟨frontierBase q,w (frontierBase q)⟩ : NormalTotal β' complexLens) = Q q) hEq).mp hAtU

#print axioms nativeWhitneyTwistZeroExtensionTarget_holds
end Poincare4D.ActualNativeWhitneyTwistZeroExtension
