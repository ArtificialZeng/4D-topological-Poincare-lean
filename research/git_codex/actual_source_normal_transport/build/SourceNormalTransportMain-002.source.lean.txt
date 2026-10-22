import SourceNormalChange
import NativeSourceAdapter
import FrameThickeningColumns
import FrameThickeningQuotient

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSourceNormalTransport
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualSupportedPlumbingIsotopy ActualSelectedPrescribedSigns
open ActualRelativeGermFinite ActualGlobalSourceNormalization ActualDoublePointPlumbing


open ActualSourceNormalTransportSpec ActualFrameFromThickening ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ActualImmersedNormalThickening
set_option linter.style.haveILetI false

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ→X} {S : Set ℂ}

/-- Both frozen domain and radius are retained; the displayed columns are
actual derivatives of H composed with K, and their whole frontier germ is unchanged. -/
theorem sourceNormalTransportTarget_holds : sourceNormalTransportTarget := by
  intro X _ _ _ _ d S F K Q hQ hsub hout haxis
  obtain ⟨hsmooth,hzero,hrank⟩ := source_change_native F K Q (fun _ hp=>(hsub hp).1) hout haxis
  obtain ⟨F',hH,hΩ,hρ,hcols⟩ := actual_columns_on_open_source X d S F.Omega F.open_Omega
    F.source_sub F.rho F.rho_pos (F.H ∘ K) hsmooth hzero hrank F.source_rank F.source_interior
  have hc : ∀ j:Fin 2,∀ z∈F.Omega,
      F'.v j z=mfderiv (IPlane.prod IPlane) JFour (F.H ∘ K) (z,0) (0,Complex.basisOneI j) := by
    intro j z hz
    rw [hcols j z hz,transport_apply]
  obtain ⟨V,hV,hfront,hVF,hid⟩ := support_frontier_room F K Q hQ (fun _ hp=>(hsub hp).2) hout
  have heq : ∀ z∈V,∀ w:ℂ,(F.H ∘ K) (z,w)=F.H (z,w) := by
    intro z hz w
    change F.H (K (z,w))=F.H (z,w)
    rw [(hid z hz w).1]
  refine ⟨F',hΩ,hρ,hH,?_,V,hV,hfront,hVF,hid,?_,?_⟩
  · intro z hz
    constructor
    · simpa using hc 0 z hz
    · simpa using hc 1 z hz
  · intro z hz w
    rw [hH]
    exact heq z hz w
  · intro j z hz
    have hnear : (F.H ∘ K)=ᶠ[𝓝 (z,(0:ℂ))] F.H := by
      apply Filter.eventuallyEq_of_mem ((hV.prod isOpen_univ).mem_nhds ⟨hz,mem_univ _⟩)
      intro p hp
      exact heq p.1 hp.1 p.2
    obtain ⟨b,hb,L,hL,ha,hw⟩ := F.jets z (hVF hz)
    have heval := congrArg
      (fun B : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => B (0,Complex.basisOneI j))
      (hnear.mfderiv_eq (I:=IPlane.prod IPlane) (I':=JFour))
    change (mfderiv (IPlane.prod IPlane) JFour (F.H ∘ K) (z,0)) (0,Complex.basisOneI j)=
      (mfderiv (IPlane.prod IPlane) JFour F.H (z,0)) (0,Complex.basisOneI j) at heval
    rw [hc j z (hVF hz),heval]
    have hjet := congrArg
      (fun B : (ℂ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) => B (0,Complex.basisOneI j)) hL
    exact hjet.trans ((hw _).trans (frameColumn_apply_basis (fun i=>F.v i z) j))

end Poincare4D.ActualSourceNormalTransport
#print axioms Poincare4D.ActualSourceNormalTransport.sourceNormalTransportTarget_holds
