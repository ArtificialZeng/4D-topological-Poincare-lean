import NativeWhitneySpliceTerminalExtensionTarget
import NativeWhitneySmoothSpliceTransportCore
import NativeWhitneyTwistNormalFrameCore
import BoundaryExtension
import WholeBoundaryParameter
import WindingTwists

noncomputable section
set_option autoImplicit false
open Set Function Topology Bundle
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneySpliceTerminalExtension
open ManifoldRelativeImmersion (JFour)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase circleFrontier_continuous)
open ActualWholeBoundaryInteger (circleFrontier_surjective)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySmoothSpliceTransport
  (correctedSpliceLift nativeWhitneySmoothSpliceTransportFromPairTarget_holds)
open ActualNativeWhitneyTwistNormalFrame (WhitneyContinuousNormalFrame continuousWhitneyNormalFrameTarget_holds)
open ActualWhitneyBoundaryFraming (ActualBoundarySection boundaryBase HasNonzeroExtension)
open ActualWhitneyBoundaryExtension (coordinate_nonzero boundaryExtensionObstructionTarget_holds)
open ActualIntegerFramingObstruction
  (Punctured diskTrivialization diskTrivialization_baseSet diskTrivialization_linear
    integerWinding integerWinding_homotopy integerWinding_null_iff)

theorem nativeWhitneySpliceTerminalExtensionTarget_holds :
    nativeWhitneySpliceTerminalExtensionTarget := by
  intro X ι _ _ _ _ S g R E i j D C v hTransport
  obtain ⟨_,_,hContinuous,hNonzero,hStart,_,_,_,_⟩ := hTransport
  unfold correctedSpliceTerminalExtension
  intro d e p Q
  let lift := correctedSpliceLift C v
  let qTime (q : unitInterval × Frontier) : NormalTotal d complexLens :=
    ⟨frontierBase q.2,Submodule.Quotient.mk (lift q.1 q.2)⟩
  have hTimeContinuous : Continuous qTime := hContinuous
  have hp : Continuous p := circleFrontier_continuous D.χ D.comparison
  let pull (q : unitInterval × Circle) : unitInterval × Frontier := (q.1,p q.2)
  have hPull : Continuous pull := continuous_fst.prodMk (hp.comp continuous_snd)
  let τ := diskTrivialization C.coordinates
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet C.coordinates
  let hLinear : τ.IsLinear ℝ := diskTrivialization_linear C.coordinates
  have hReadContinuous : Continuous (fun q => (τ (qTime (pull q))).2) :=
    (τ.continuousOn.comp_continuous (hTimeContinuous.comp hPull)
      (fun _ => τ.mem_source.mpr (by rw [hτ]; trivial))).snd
  let paths : C(unitInterval × Circle,Punctured) :=
    ⟨fun q => ⟨(τ (qTime (pull q))).2,coordinate_nonzero τ hτ _ _ (hNonzero q.1 (p q.2))⟩,
      hReadContinuous.subtype_mk _⟩
  let loop : C(Circle,Punctured) :=
    ⟨fun u => paths (1,u),paths.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hLoopRead (u : Circle) : (loop u).val = (τ (Q (p u))).2 := rfl
  have hStartBoundary (u : Circle) :
      qTime (0,p u) = (⟨boundaryBase e u,C.boundarySection.value u⟩ : NormalTotal d complexLens) :=
    (hStart (p u)).trans ((C.extension_frontier (p u)).trans (C.boundary_exact u).1.symm)
  have hStartLoop (u : Circle) : paths (0,u) = C.newLoop u := by
    apply Subtype.ext
    change (τ (qTime (0,p u))).2 = (C.newLoop u).val
    rw [hStartBoundary u]
    exact (C.boundary_exact u).2.symm
  let H : C.newLoop.Homotopy loop :=
    { toContinuousMap := paths
      map_zero_left := hStartLoop
      map_one_left := fun _ => rfl }
  have hHomotopic : C.newLoop.Homotopic loop := ⟨H⟩
  have hWinding : integerWinding loop = 0 :=
    (integerWinding_homotopy hHomotopic).symm.trans C.winding_zero
  let terminalBoundary : ActualBoundarySection d complexLens e :=
    { value := fun u => Submodule.Quotient.mk (lift 1 (p u))
      continuous_value := hTimeContinuous.comp (continuous_const.prodMk hp)
      nonzero := fun u => hNonzero 1 (p u) }
  have hBoundaryRead (u : Circle) :
      (⟨boundaryBase e u,terminalBoundary.value u⟩ : NormalTotal d complexLens) = Q (p u) := rfl
  have hTerminalExtends : HasNonzeroExtension terminalBoundary :=
    (boundaryExtensionObstructionTarget_holds d complexLens e τ hτ hLinear terminalBoundary).mpr
      ⟨loop,fun u => (hLoopRead u).trans (congrArg (fun q => (τ q).2) (hBoundaryRead u).symm),
        (integerWinding_null_iff loop).mpr hWinding⟩
  obtain ⟨w,hw,hNonzeroW,hWBoundary⟩ := hTerminalExtends
  have hWFrontier (a : Frontier) :
      (⟨frontierBase a,w (frontierBase a)⟩ : NormalTotal d complexLens) = Q a := by
    obtain ⟨u,hu⟩ := circleFrontier_surjective D.χ D.comparison a
    change p u = a at hu
    subst a
    change (⟨boundaryBase e u,w (boundaryBase e u)⟩ : NormalTotal d complexLens) = Q (p u)
    rw [hWBoundary u]
    exact hBoundaryRead u
  obtain ⟨F⟩ := continuousWhitneyNormalFrameTarget_holds X d C.twist.smooth C.coordinates w hw hNonzeroW
  refine ⟨loop,hLoopRead,hHomotopic,hWinding,terminalBoundary,w,hBoundaryRead,hw,hNonzeroW,
    hWBoundary,hWFrontier,F,F.first_exact,F.change_positive,?_⟩
  intro a
  rw [F.first_exact]
  exact hWFrontier a

theorem nativeWhitneySpliceTerminalExtensionFromPairTarget_holds :
    nativeWhitneySpliceTerminalExtensionFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  obtain ⟨D,C,hZero,hOne,hBlend,v,hOriginal,hTransport⟩ := nativeWhitneySmoothSpliceTransportFromPairTarget_holds
    X ι oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  exact ⟨D,C,hZero,hOne,hBlend,v,hOriginal,hTransport,
    nativeWhitneySpliceTerminalExtensionTarget_holds X ι S g R E i j D C v hTransport⟩

end Poincare4D.ActualNativeWhitneySpliceTerminalExtension
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalExtension.nativeWhitneySpliceTerminalExtensionTarget_holds
#print axioms Poincare4D.ActualNativeWhitneySpliceTerminalExtension.nativeWhitneySpliceTerminalExtensionFromPairTarget_holds
