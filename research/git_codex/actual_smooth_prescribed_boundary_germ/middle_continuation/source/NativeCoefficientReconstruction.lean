import ActualRelativeCoefficient
import PrescribedNormalCompletion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle

variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {K : Set ℂ}

/-- Reconstruct using the SAME actual native frame; junk outside its room is harmless. -/
def nativeFromCoefficient (C : SmoothNormalCoordinateData d hd K) (h : ℂ→ℂ)
    (z : ℂ) : TangentSpace JFour (d z) :=
  (h z).re • C.frame 0 z + (h z).im • C.frame 1 z

theorem nativeFromCoefficient_smoothAt (C : SmoothNormalCoordinateData d hd K)
    (h : ℂ→ℂ) (hh : ContMDiff IPlane IPlane ∞ h) (z : C.room.omega) :
    ContMDiffAt IPlane JFour.tangent ∞
      (fun y => (⟨d y,nativeFromCoefficient C h y⟩ : TangentBundle JFour X)) z := by
  let Ω := C.room.omega
  letI : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  letI : ∀ y : (Ω : Set ℂ), AddCommGroup
      (Bundle.Pullback (fun z : (Ω : Set ℂ) => d z) (TangentSpace JFour) y) :=
    fun y => inferInstanceAs (AddCommGroup (TangentSpace JFour (d y)))
  have hc : ContMDiffAt IPlane IPlane ∞ (fun y : (Ω : Set ℂ) => h y) z :=
    (hh.comp contMDiff_subtype_val).contMDiffAt
  have ha := Complex.reCLM.contMDiff.contMDiffAt.comp_of_eq hc rfl
  have hb := Complex.imCLM.contMDiff.contMDiffAt.comp_of_eq hc rfl
  have h0 := nativeRestricted_contMDiffAt hd Ω (C.frame 0)
    ((C.frame_smooth 0).contMDiffAt (Ω.isOpen.mem_nhds z.property))
  have h1 := nativeRestricted_contMDiffAt hd Ω (C.frame 1)
    ((C.frame_smooth 1).contMDiffAt (Ω.isOpen.mem_nhds z.property))
  have hw := (ha.smul_section h0).add_section (hb.smul_section h1)
  have hn : ContMDiffAt IPlane JFour.tangent ∞
      (fun y : (Ω : Set ℂ) => (⟨d y,nativeFromCoefficient C h y⟩ : TangentBundle JFour X)) z :=
    (nativeLift_contMDiff Ω d hd).contMDiffAt.comp_of_eq hw rfl
  exact (contMDiffAt_subtype_iff (U:=Ω)).mp hn

theorem nativeFromCoefficient_value (C : SmoothNormalCoordinateData d hd K)
    (h : ℂ→ℂ) (z : C.room.omega) :
    basisCoordinate (C.basis z)
      (Submodule.Quotient.mk (nativeFromCoefficient C h z))=h z := by
  change basisCoordinate (C.basis z) ((mfderiv IPlane JFour d z).range.mkQ
    ((h z).re • C.frame 0 z+(h z).im • C.frame 1 z))=_
  rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  change (h z).re • basisCoordinate (C.basis z) (Submodule.Quotient.mk (C.frame 0 z))+
    (h z).im • basisCoordinate (C.basis z) (Submodule.Quotient.mk (C.frame 1 z))=_
  rw [←C.basis_eq z 0,←C.basis_eq z 1,basisCoordinate_zero,basisCoordinate_one]
  apply Complex.ext <;> simp

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
