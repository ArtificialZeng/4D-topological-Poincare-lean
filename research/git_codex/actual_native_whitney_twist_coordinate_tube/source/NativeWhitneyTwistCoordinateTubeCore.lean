import NativeWhitneyTwistCoordinateTubeTarget
import PrescribedFramedImmersiveCore
import ExteriorIsolation
import SmoothBasisAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistCoordinateTube
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualIntegerFramingObstruction (diskTrivialization diskInclusion)
open ActualSmoothNormalTrivialization (basisCoordinate basisCoordinate_symm_eq)
open ActualOriginalDiskIsolation (compact_complexLens)
open ActualPrescribedFramedNeighborhood (prescribedFramedImmersiveTarget_holds)

theorem nativeWhitneyTwistCoordinateTubeTarget_holds : nativeWhitneyTwistCoordinateTubeTarget := by
  intro X ι _ _ _ _ S g R E i j D C
  let d := lowerTwistActualDisk D.β C.Ψ C.δ C.m
  let B := C.coordinates
  let O : Set ℂ := B.room.omega
  have hO : IsOpen O := B.room.omega.isOpen
  have hSO : complexLens ⊆ O := B.room.contains
  have hind (z : ℂ) (hz : z ∈ complexLens) :
      LinearIndependent ℝ
        (fun i : Fin 2 => (Submodule.Quotient.mk (B.frame i z) : DiskNormalQuotient d z)) := by
    have hb (i : Fin 2) :
        B.basis ⟨z,hSO hz⟩ i = (Submodule.Quotient.mk (B.frame i z) : DiskNormalQuotient d z) :=
      B.basis_eq ⟨z,hSO hz⟩ i
    rw [← funext hb]
    exact (B.basis ⟨z,hSO hz⟩).linearIndependent
  obtain ⟨Ω,hΩ,hSΩ,hΩO,_hRank,_hInterior,r,hr,H,hH,hZero,hJet,_hFull,hLocal⟩ :=
    prescribedFramedImmersiveTarget_holds X d C.twist.smooth complexLens O
      compact_complexLens hO hSO
      (fun z hz => B.room.injective_derivative z (hSO hz))
      (fun z hz => B.room.native_interior z (hSO hz))
      B.frame B.frame_smooth hind
  have hv (z : ℂ) (hz : z ∈ Ω) (w : ℂ) :
      mfderiv (IPlane.prod IPlane) JFour H (z,0) (0,w) =
        w.re • B.frame 0 z + w.im • B.frame 1 z := by
    obtain ⟨L,hL,_hHorizontal,hVertical⟩ := hJet z hz
    rw [hL]
    exact hVertical w
  refine ⟨⟨Ω,hΩ,hSΩ,hΩO,r,hr,H,hH,hZero,hv,hLocal,?_⟩⟩
  intro z w
  let b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z) := B.basis (diskInclusion B z)
  let q : TangentSpace JFour (d z) →ₗ[ℝ] DiskNormalQuotient d z :=
    (mfderiv IPlane JFour d z).range.mkQ
  change basisCoordinate b (q (mfderiv (IPlane.prod IPlane) JFour H (z,0) (0,w))) = w
  have hb (i : Fin 2) : q (B.frame i z) = b i := (B.basis_eq (diskInclusion B z) i).symm
  calc
    _ = basisCoordinate b (q (w.re • B.frame 0 z + w.im • B.frame 1 z)) :=
      congrArg (fun v => basisCoordinate b (q v)) (hv z (hSΩ z.property) w)
    _ = basisCoordinate b (w.re • b 0 + w.im • b 1) := by
      rw [map_add,map_smul,map_smul,hb 0,hb 1]
    _ = w := (congrArg (basisCoordinate b) (basisCoordinate_symm_eq b w)).symm.trans
      ((basisCoordinate b).apply_symm_apply w)

end Poincare4D.ActualNativeWhitneyTwistCoordinateTube
#print axioms Poincare4D.ActualNativeWhitneyTwistCoordinateTube.nativeWhitneyTwistCoordinateTubeTarget_holds
