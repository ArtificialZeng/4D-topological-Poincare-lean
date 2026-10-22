import RelativeNativeFrame
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalCoordinates
open ActualNativeTwistFitting ActualPrescribedFramingConsumerSpec
open ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}



def matrixEquiv (M : NormalMatrix) (hM : Bijective M) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofBijective M (LinearMap.ker_eq_bot.mpr hM.1)
    (LinearMap.range_eq_top.mpr hM.2)

theorem matrixEquiv_coe (M : NormalMatrix) (hM : Bijective M) :
    (matrixEquiv M hM : NormalMatrix)=M := rfl

def reframeBasis {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (b : Module.Basis (Fin 2) ℝ Q) (L : ℂ ≃L[ℝ] ℂ) : Module.Basis (Fin 2) ℝ Q :=
  Complex.basisOneI.map (L.symm.toLinearEquiv.trans (basisCoordinate b).symm)

theorem reframeBasis_coordinate {Q : Type*} [AddCommGroup Q] [Module ℝ Q]
    (b : Module.Basis (Fin 2) ℝ Q) (L : ℂ ≃L[ℝ] ℂ) (q : Q) :
    basisCoordinate (reframeBasis b L) q=L (basisCoordinate b q) := by
  simp [reframeBasis,basisCoordinate]

variable {d : ℂ→X} {hd : ContMDiff IPlane JFour ∞ d} {S0 : Set ℂ}

/-- Genuine smooth coordinate re-framing on the SAME disk and quotient.
ALL SmoothNormalCoordinateData fields are constructed, including native
smooth lifts, actual quotient basis and jointly smooth forward/inverse. -/
theorem reframe_smooth_normal_coordinates
    (C : SmoothNormalCoordinateData d hd S0)
    (M : ℂ→NormalMatrix) (W : Set ℂ) (hW : IsOpen W) (hSW : S0⊆W)
    (hM : ∀ z∈W,Bijective (M z))
    (hInv : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞
      (fun z=>ContinuousLinearMap.inverse (M z)) W) :
    ∃ C' : SmoothNormalCoordinateData d hd S0,
      (∀ i z,C'.frame i z=correctedNativeFrame C M i z) ∧
      ∀ (z : S0) (q : DiskNormalQuotient d z),
        (diskTrivialization C' ⟨z,q⟩).2=M z ((diskTrivialization C ⟨z,q⟩).2) := by
  let Ω : Opens ℂ := ⟨(C.room.omega:Set ℂ)∩W,C.room.omega.isOpen.inter hW⟩
  let R : RegularRoom d S0 := {
    omega := Ω
    contains := fun z hz=>⟨C.room.contains hz,hSW hz⟩
    injective_derivative := fun z hz=>C.room.injective_derivative z hz.1
    native_interior := fun z hz=>C.room.native_interior z hz.1
  }
  let L : ∀ z : Ω,ℂ ≃L[ℝ] ℂ := fun z=>matrixEquiv (M z) (hM z z.property.2)
  let old : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z) :=
    fun z=>C.basis ⟨z,z.property.1⟩
  let b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z) :=
    fun z=>reframeBasis (old z) (L z)
  have heq : ∀ z : Ω,∀ i,b z i=Submodule.Quotient.mk (correctedNativeFrame C M i z) := by
    intro z i
    have hi : ContinuousLinearMap.inverse (M z)=(L z).symm := by
      change ContinuousLinearMap.inverse (matrixEquiv (M z) (hM z z.property.2) : NormalMatrix)=_
      exact ContinuousLinearMap.inverse_equiv _
    change (basisCoordinate (old z)).symm ((L z).symm (Complex.basisOneI i))=_
    rw [basisCoordinate_symm_eq]
    change _=Submodule.Quotient.mk
      ((ContinuousLinearMap.inverse (M z) (Complex.basisOneI i)).re • C.frame 0 z+
       (ContinuousLinearMap.inverse (M z) (Complex.basisOneI i)).im • C.frame 1 z)
    rw [hi]
    rw [C.basis_eq,C.basis_eq]
    rfl
  have hv := correctedNativeFrame_smooth C M W hW hInv
  let charts := roomCharts hd R
  have hsmooth : smoothBasisCoordinates hd Ω charts b := by
    apply smoothBasisCoordinates_of_sections Ω hd charts b
    letI := normalFiberBundle hd (Ω:Set ℂ) charts
    letI := normalVectorBundle hd (Ω:Set ℂ) charts
    letI := quotient_contMDiffVectorBundle hd Ω charts
    intro i z
    have hb : (fun y : (Ω:Set ℂ)=>(⟨y,b y i⟩ : NormalTotal d (Ω:Set ℂ)))=
      (fun y : (Ω:Set ℂ)=>(⟨y,Submodule.Quotient.mk (correctedNativeFrame C M i y)⟩ :
        NormalTotal d (Ω:Set ℂ))) := by
      funext y
      rw [heq y i]
    have hh := quotientSection_contMDiffAt hd Ω charts (correctedNativeFrame C M i)
      ((hv i).contMDiffAt (Ω.isOpen.mem_nhds z.property))
    convert hh using 1
  let C' : SmoothNormalCoordinateData d hd S0 := {
    room := R
    charts := charts
    frame := correctedNativeFrame C M
    frame_smooth := hv
    basis := b
    basis_eq := heq
    smooth := hsmooth
  }
  refine ⟨C',fun _ _=>rfl,?_⟩
  intro z q
  exact reframeBasis_coordinate (old ⟨z,R.contains z.property⟩) (L ⟨z,R.contains z.property⟩) q

end Poincare4D.ActualRelativeNormalCoordinates
