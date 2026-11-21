import H2FSidedCollarTransportR3

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F.SidedCarrier

open H2R5 Section10Skeleton ProperCobordism NativeComparisonTransport
open DifferentialGeometry.Topology.Handle
open CompactTriadInterface (triadModel CollaredFace)
open TriadContractR5 (EndCollar)
open TriadContractR5.Cylinder (P X)
open TriadContractR51.Cylinder (noHandles51)

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private theorem end_tangent (f : C(P,X))
    (hf : ContMDiff (𝓡∂ 4) triadModel ∞ f) (h : ∀ p, (f p).1 = p) (p : P) :
    Injective (mfderiv (𝓡∂ 4) triadModel f p) := by
  have hfst : ContMDiff triadModel (𝓡∂ 4) ∞ (Prod.fst : X → P) := contMDiff_fst
  have hc := mfderiv_comp p (hfst.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp))
  have hid : (Prod.fst : X → P) ∘ f = id := funext h
  rw [hid,mfderiv_id] at hc
  intro a b hab
  have hh := congrArg (mfderiv triadModel (𝓡∂ 4) (Prod.fst : X → P) (f p)) hab
  change ((mfderiv triadModel (𝓡∂ 4) (Prod.fst : X → P) (f p)).comp
    (mfderiv (𝓡∂ 4) triadModel f p)) a =
    ((mfderiv triadModel (𝓡∂ 4) (Prod.fst : X → P) (f p)).comp
      (mfderiv (𝓡∂ 4) triadModel f p)) b at hh
  rw [← hc] at hh
  exact hh

private theorem transported_tangent {F : Set X} {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanHalfSpace 4) L] (E : EndCollar L F)
    (h : ∀ p, Injective (mfderiv (𝓡∂ 4) triadModel E.face p)) (p : L) :
    Injective (mfderiv (𝓡∂ 4) triadModel (pullEndCollarR3 sidedCarrierDiffeo E).face p) := by
  change Injective (mfderiv (𝓡∂ 4) triadModel (sidedCarrierDiffeo.symm ∘ E.face) p)
  rw [mfderiv_comp p (sidedCarrierDiffeo.symm.contMDiff.mdifferentiableAt (by simp))
    (E.smooth.mdifferentiableAt (by simp))]
  exact (sidedCarrierDiffeo.symm.mfderivToContinuousLinearEquiv (by simp) (E.face p)).injective.comp (h p)

private theorem literal_face_eq (F : Set X) :
    sidedCarrierDiffeo ⁻¹' F = {x : sidedCore.carrier | x.val ∈ sidedFinal '' F} := by
  ext x
  change sidedCarrierDiffeo x ∈ F ↔ x.val ∈ sidedFinal '' F
  rw [show x.val = sidedFinal (sidedCarrierDiffeo x) from congrFun sidedVal_eq x]
  exact sidedFinal_injective.mem_set_image.symm

private def sideEndCollar : let C := noHandles51.sideCollar
    letI := C.charts
    EndCollar noHandles51.sides.side noHandles51.sides.side := by
  let C := noHandles51.sideCollar
  letI := C.charts
  refine { face := ⟨Subtype.val,continuous_subtype_val⟩
           embedding := noHandles51.sides.closed.isClosedEmbedding_subtypeVal
           range_eq := Subtype.range_val
           smooth := C.smooth
           collar := C.collar
           zero_target := C.zero_in
           zero_eq := C.zero_eq
           face_iff := C.face_iff
           forward_smooth := C.forward_smooth
           inverse_smooth := C.inverse_smooth }

def sidedLowerCollar : CollaredFace sidedCore.carrier {x | x.val ∈ sidedCore.imageTriad.lower} := by
  have h := literalEndCollarR3 (pullEndCollarR3 sidedCarrierDiffeo noHandles51.lowerCollar)
    (transported_tangent _ (end_tangent _ noHandles51.lowerCollar.smooth (fun _ => rfl)))
  exact literal_face_eq _ ▸ h

def sidedUpperCollar : CollaredFace sidedCore.carrier {x | x.val ∈ sidedCore.imageTriad.upper} := by
  have h := literalEndCollarR3 (pullEndCollarR3 sidedCarrierDiffeo noHandles51.upperCollar)
    (transported_tangent _ (end_tangent _ noHandles51.upperCollar.smooth (fun _ => rfl)))
  exact literal_face_eq _ ▸ h

def sidedSideCollar : CollaredFace sidedCore.carrier {x | x.val ∈ sidedCore.imageTriad.side} := by
  let C := noHandles51.sideCollar
  letI := C.charts
  letI := C.manifold
  have h := literalEndCollarR3 (pullEndCollarR3 sidedCarrierDiffeo sideEndCollar)
    (transported_tangent _ C.tangent_injective)
  exact literal_face_eq _ ▸ h

end Poincare4D.H2F.SidedCarrier
