import SmoothBasisCoordinates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalTrivialization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalFrameApproximation
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} (hd : ContMDiff IPlane JFour ∞ d) (Ω : Opens ℂ)
local instance : ChartedSpace ℂ (Ω : Set ℂ) := openRoomChartedSpace Ω

/-- Smooth native sections restrict to their genuine pullback bundle, pointwise. -/
theorem nativeRestricted_contMDiffAt (v : ∀ z : ℂ,TangentSpace JFour (d z)) {z : Ω}
    (hv : ContMDiffAt IPlane JFour.tangent ∞ (fun y=>(⟨d y,v y⟩ : TangentBundle JFour X)) z) :
    letI := nativeFiberBundle Ω d hd
    letI := nativeVectorBundle Ω d hd
    letI := nativeSmoothVectorBundle Ω d hd
    ContMDiffAt IPlane (IPlane.prod 𝓘(ℝ,EuclideanSpace ℝ (Fin 4))) ∞
      (fun y : (Ω : Set ℂ)=>(⟨y,v y⟩ : NativePullback d (Ω : Set ℂ))) z := by
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  have hvΩ := (contMDiffAt_subtype_iff (U:=Ω)).mpr hv
  apply Bundle.contMDiffAt_totalSpace.mpr
  exact ⟨contMDiffAt_id,(Bundle.contMDiffAt_totalSpace.mp hvΩ).2⟩

/-- Actual smooth quotient section; coordinates are obtained through nativeQuotient. -/
theorem quotientSection_contMDiffAt (C : ∀ z : Ω,ImmersionChart d z)
    (v : ∀ z : ℂ,TangentSpace JFour (d z)) {z : Ω}
    (hv : ContMDiffAt IPlane JFour.tangent ∞ (fun y=>(⟨d y,v y⟩ : TangentBundle JFour X)) z) :
    letI := normalFiberBundle hd (Ω : Set ℂ) C
    letI := normalVectorBundle hd (Ω : Set ℂ) C
    letI := quotient_contMDiffVectorBundle hd Ω C
    ContMDiffAt IPlane (IPlane.prod IPlane) ∞
      (fun y : (Ω : Set ℂ)=>(⟨y,Submodule.Quotient.mk (v y)⟩ : NormalTotal d (Ω : Set ℂ))) z := by
  letI := nativeFiberBundle Ω d hd
  letI := nativeVectorBundle Ω d hd
  letI := nativeSmoothVectorBundle Ω d hd
  letI := normalFiberBundle hd (Ω : Set ℂ) C
  letI := normalVectorBundle hd (Ω : Set ℂ) C
  letI := quotient_contMDiffVectorBundle hd Ω C
  exact (nativeQuotient_contMDiff Ω d hd C).contMDiffAt.comp_of_eq
    (nativeRestricted_contMDiffAt hd Ω v hv) rfl

/-- CP1 from the original raw compact/contractible native immersion data. -/
theorem actualSmoothNormalCoordinatesTarget_holds : actualSmoothNormalCoordinatesTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨U,hU,hSU,hr,hi,v,hv,hbasis⟩ := actualSmoothNormalFrameTarget_holds X d hd S hS himm hint
  let Ω : Opens ℂ := ⟨U,hU⟩
  let R : RegularRoom d S := ⟨Ω,hSU,hr,hi⟩
  let C := roomCharts hd R
  let b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z) :=
    fun z=>Classical.choose (hbasis z z.property)
  have heq : ∀ z : Ω,∀ i,b z i=(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z) :=
    fun z=>Classical.choose_spec (hbasis z z.property)
  refine ⟨{room:=R,charts:=C,frame:=v,frame_smooth:=hv,basis:=b,basis_eq:=heq,smooth:=?_}⟩
  apply smoothBasisCoordinates_of_sections Ω hd C b
  letI := normalFiberBundle hd (Ω : Set ℂ) C
  letI := normalVectorBundle hd (Ω : Set ℂ) C
  letI := quotient_contMDiffVectorBundle hd Ω C
  intro i z
  have he : (fun y : (Ω : Set ℂ)=>(⟨y,b y i⟩ : NormalTotal d (Ω : Set ℂ)))=
      (fun y : (Ω : Set ℂ)=>(⟨y,Submodule.Quotient.mk (v i y)⟩ : NormalTotal d (Ω : Set ℂ))) := by
    funext y
    rw [heq y i]
  rw [he]
  exact quotientSection_contMDiffAt hd Ω C (v i) ((hv i).contMDiffAt (hU.mem_nhds z.property))

end Poincare4D.ActualSmoothNormalTrivialization
