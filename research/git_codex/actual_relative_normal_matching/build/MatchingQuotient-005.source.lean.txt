import MatchingSource
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualRelativeNormalMatching
open ActualRelativeNormalCoordinates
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



variable {d0 d1 : ℂ→X}

def germQuotientEquiv (z : ℂ) (hg : d1 =ᶠ[𝓝 z] d0) :
    DiskNormalQuotient d1 z ≃ₗ[ℝ] DiskNormalQuotient d0 z := by
  have hd := hg.mfderiv_eq (I:=IPlane) (I':=JFour)
  change mfderiv IPlane JFour d1 z=mfderiv IPlane JFour d0 z at hd
  exact Submodule.quotEquivOfEq _ _ (congrArg (fun D : ℂ→L[ℝ]TangentSpace JFour (d1 z)=>D.range) hd)

theorem germQuotientEquiv_mk (z : ℂ) (hg : d1 =ᶠ[𝓝 z] d0)
    (v : TangentSpace JFour (d1 z)) :
    germQuotientEquiv z hg (Submodule.Quotient.mk v)=
      Submodule.Quotient.mk (tangentSpaceCast JFour (d1 z) (d0 z) v) := by
  rfl

variable {hd0 : ContMDiff IPlane JFour ∞ d0} {hd1 : ContMDiff IPlane JFour ∞ d1} {K : Set ℂ}

def comparisonColumn (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (i : Fin 2) (z : ℂ) : ℂ :=
  if hz : z∈C0.room.omega then
    basisCoordinate (C0.basis ⟨z,hz⟩) (Submodule.Quotient.mk
      (tangentSpaceCast JFour (d1 z) (d0 z) (C1.frame i z))) else 0

def comparisonMatrix (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (z : ℂ) : NormalMatrix :=
  Complex.reCLM.smulRight (comparisonColumn C0 C1 0 z)+
    Complex.imCLM.smulRight (comparisonColumn C0 C1 1 z)

def comparisonEquiv (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (z : ℂ) (hz : z∈equalityRoom C0 C1) :
    ℂ ≃ₗ[ℝ] ℂ :=
  (basisCoordinate (C1.basis ⟨z,hz.1.2⟩)).symm.trans
    ((germQuotientEquiv z (equalityRoom_eventually C0 C1 hz)).trans
      (basisCoordinate (C0.basis ⟨z,hz.1.1⟩)))

theorem comparisonMatrix_apply (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (z : ℂ) (hz : z∈equalityRoom C0 C1) (c : ℂ) :
    comparisonMatrix C0 C1 z c=comparisonEquiv C0 C1 z hz c := by
  change c.re • comparisonColumn C0 C1 0 z+c.im • comparisonColumn C0 C1 1 z=
    basisCoordinate (C0.basis ⟨z,hz.1.1⟩)
      (germQuotientEquiv z (equalityRoom_eventually C0 C1 hz)
        ((basisCoordinate (C1.basis ⟨z,hz.1.2⟩)).symm c))
  rw [basisCoordinate_symm_eq,map_add,map_smul,map_smul,map_add,map_smul,map_smul]
  rw [C1.basis_eq,C1.basis_eq,germQuotientEquiv_mk,germQuotientEquiv_mk]
  have hmem : z∈C0.room.omega := hz.1.1
  simp [comparisonColumn,hmem]

theorem comparisonMatrix_bijective (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (z : ℂ) (hz : z∈equalityRoom C0 C1) :
    Bijective (comparisonMatrix C0 C1 z) := by
  have he : (comparisonMatrix C0 C1 z : ℂ→ℂ)=comparisonEquiv C0 C1 z hz :=
    funext (comparisonMatrix_apply C0 C1 z hz)
  rw [he]
  exact (comparisonEquiv C0 C1 z hz).bijective

theorem comparisonMatrix_coordinate (C0 : SmoothNormalCoordinateData d0 hd0 K)
    (C1 : SmoothNormalCoordinateData d1 hd1 K) (z : ℂ) (hz : z∈equalityRoom C0 C1)
    (v : TangentSpace JFour (d0 z)) :
    comparisonMatrix C0 C1 z
      (basisCoordinate (C1.basis ⟨z,hz.1.2⟩) (Submodule.Quotient.mk
        (tangentSpaceCast JFour (d0 z) (d1 z) v)))=
      basisCoordinate (C0.basis ⟨z,hz.1.1⟩) (Submodule.Quotient.mk v) := by
  rw [comparisonMatrix_apply C0 C1 z hz]
  change basisCoordinate (C0.basis ⟨z,hz.1.1⟩)
    (germQuotientEquiv z (equalityRoom_eventually C0 C1 hz)
      ((basisCoordinate (C1.basis ⟨z,hz.1.2⟩)).symm
        (basisCoordinate (C1.basis ⟨z,hz.1.2⟩) _)))=_
  rw [LinearEquiv.symm_apply_apply,germQuotientEquiv_mk]
  rfl

end Poincare4D.ActualRelativeNormalMatching
