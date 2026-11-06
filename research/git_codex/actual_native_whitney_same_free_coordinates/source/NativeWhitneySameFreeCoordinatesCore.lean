import NativeWhitneySameFreeCoordinatesLiteral
import SmoothCoordinatesMain
import CapPairingCompletionCharts

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySameFreeCoordinates
open WholeWhitneyCollar ActualCollarImmersionBridge ManifoldRelativeImmersion
open ActualImmersionNormalFrame ActualImmersedNormalThickening ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalTrivialization ActualIntegerFramingObstruction

theorem nativeWhitneySameFreeCoordinatesTarget_holds : nativeWhitneySameFreeCoordinatesTarget := by
  intro X _ _ _ _ d hd Ω v H hS hrank hint hv hZero hJet
  let S : Set ℂ := planeCoordinates ⁻¹' lens
  let R : RegularRoom d S := ⟨Ω,hS,hrank,hint⟩
  let C := roomCharts hd R
  let b : ∀ z : Ω, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z) :=
    fun z => Classical.choose (hJet z z.property)
  have hb (z : Ω) (i : Fin 2) :
      b z i = (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z) :=
    (Classical.choose_spec (hJet z z.property)).1 i
  have hs : smoothBasisCoordinates hd Ω C b := by
    apply smoothBasisCoordinates_of_sections Ω hd C b
    letI : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω
    letI := normalFiberBundle hd (Ω : Set ℂ) C
    letI := normalVectorBundle hd (Ω : Set ℂ) C
    letI := quotient_contMDiffVectorBundle hd Ω C
    intro i z
    have he : (fun y : Ω => (⟨y,b y i⟩ : NormalTotal d (Ω : Set ℂ))) =
        fun y : Ω => (⟨y,Submodule.Quotient.mk (v i y)⟩ : NormalTotal d (Ω : Set ℂ)) := by
      funext y
      rw [hb y i]
    have hQ := quotientSection_contMDiffAt hd Ω C (v i)
      ((hv i).contMDiffAt (Ω.isOpen.mem_nhds z.property))
    exact hQ.congr_of_eventuallyEq (Filter.Eventually.of_forall (congrFun he))
  let B : SmoothNormalCoordinateData d hd S := ⟨R,C,v,hv,b,hb,hs⟩
  have hVertical (z : Ω) (w : ℂ) : (basisCoordinate (b z)).symm w =
      (Submodule.Quotient.mk (mfderiv (IPlane.prod IPlane) JFour H (z,0) (0,w)) :
        DiskNormalQuotient d z) := by
    obtain ⟨L,hL,hVert⟩ := (Classical.choose_spec (hJet z z.property)).2
    have hDeriv : (mfderiv (IPlane.prod IPlane) JFour H (z,0) (0,w) :
        EuclideanSpace ℝ (Fin 4)) = frameColumn (fun i => v i z) w :=
      (congrArg (fun A : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => A (0,w)) hL).trans (hVert w)
    rw [hDeriv,basisCoordinate_symm_eq,frameColumn_re_im,Submodule.Quotient.mk_add,
      Submodule.Quotient.mk_smul,Submodule.Quotient.mk_smul,hb z 0,hb z 1]
  refine ⟨b,hb,hs,globalTrivialization_baseSet B,globalTrivialization_linear B,
    globalTrivialization_smooth B,?_,?_,?_,diskTrivialization_baseSet B,
    diskTrivialization_linear B,diskTrivialization_restrict B,?_,?_⟩
  · intro z q
    exact globalTrivialization_apply B ⟨z,q⟩
  · intro z i
    rw [← hb z i, basisCoordinate_basis]
  · intro z w
    exact (globalTrivialization_symm_apply B (z,w)).trans
      (congrArg (fun q : DiskNormalQuotient d z => (⟨z,q⟩ : NormalTotal d (Ω : Set ℂ))) (hVertical z w))
  · intro z w
    let zΩ : Ω := ⟨z,hS z.property⟩
    change basisCoordinate (b zΩ)
      (Submodule.Quotient.mk (mfderiv (IPlane.prod IPlane) JFour H (z,0) (0,w))) = w
    rw [← hVertical zΩ w,LinearEquiv.apply_symm_apply]
  · intro z
    exact hZero z (hS z.property)

end Poincare4D.ActualNativeWhitneySameFreeCoordinates
#print axioms Poincare4D.ActualNativeWhitneySameFreeCoordinates.nativeWhitneySameFreeCoordinatesTarget_holds
