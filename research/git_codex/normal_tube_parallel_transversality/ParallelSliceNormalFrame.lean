import ParallelSliceDifferentials

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming OriginalSmoothSphereTubes

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)

/-- Literal normal quotient of the ACTUAL parallel sphere derivative. -/
abbrev SliceNormalQuotient (a : NormalBall r) (u : CellBoundary 3) :=
  TangentSpace (𝓡∂ 4) (normalSlice O T a u)⧸
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u).range

def sliceNormalQuotientEquiv (a : NormalBall r) (u : CellBoundary 3) :
    SliceNormalQuotient O T a u≃ₗ[ℝ] E2 :=
  (Submodule.quotEquivOfEq _ _
    (congrArg (fun L : E2→L[ℝ] TangentSpace (𝓡∂ 4) (normalSlice O T a u)=>L.range)
      (normalSlice_derivative O T a u))).trans
    (normalQuotientEquiv (wholeTubeDerivativeAt O T (a,u)))

def sliceNormalVector (a : NormalBall r) (u : CellBoundary 3) (i : Fin 2) :
    TangentSpace (𝓡∂ 4) (normalSlice O T a u) :=
  normalFrameVector (wholeTubeDerivativeAt O T (a,u)) i

def sliceNormalBasis (a : NormalBall r) (u : CellBoundary 3) :
    Module.Basis (Fin 2) ℝ (SliceNormalQuotient O T a u) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (sliceNormalQuotientEquiv O T a u).symm

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem sliceNormalBasis_apply (a : NormalBall r) (u : CellBoundary 3) (i : Fin 2) :
    sliceNormalBasis O T a u i=Submodule.Quotient.mk (sliceNormalVector O T a u i) := by
  apply (sliceNormalQuotientEquiv O T a u).injective
  change (sliceNormalQuotientEquiv O T a u)
    ((sliceNormalQuotientEquiv O T a u).symm ((EuclideanSpace.basisFun (Fin 2) ℝ) i))=_
  rw [LinearEquiv.apply_symm_apply]
  exact (normalProjection_normalPart (wholeTubeDerivativeAt O T (a,u))
    ((EuclideanSpace.basisFun (Fin 2) ℝ) i)).symm

/-- Actual normal directions of the SAME product at a, not assumed vectors. -/
def sourceNormalSectionAt (a : NormalBall r) (i : Fin 2) (u : CellBoundary 3) :
    TangentBundle NormalProductModel (NormalSphereProduct r) :=
  ⟨(a,u),((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)⟩

theorem sourceNormalSectionAt_continuous (a : NormalBall r) (i : Fin 2) :
    Continuous (sourceNormalSectionAt a i) := by
  have hp : Continuous (fun u : CellBoundary 3=>
    ((⟨a,(EuclideanSpace.basisFun (Fin 2) ℝ) i⟩ : TangentBundle 𝓘(ℝ,E2) (NormalBall r)),
     Bundle.zeroSection E2 (TangentSpace 𝓘(ℝ,E2)) u)) :=
    continuous_const.prodMk (Bundle.Trivialization.continuous_zeroSection ℝ)
  exact (contMDiff_equivTangentBundleProd_symm
    (I:=𝓘(ℝ,E2)) (M:=NormalBall r) (I':=𝓘(ℝ,E2)) (M':=CellBoundary 3) (n:=∞)).continuous.comp hp

omit [IsManifold (𝓡∂ 4) ∞ X] in
theorem sliceNormalVector_eq_derivative (a : NormalBall r) (u : CellBoundary 3) (i : Fin 2) :
    sliceNormalVector O T a u i=
      mfderiv NormalProductModel (𝓡∂ 4) (wholeTube O T) (a,u)
        ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0) := by
  change (wholeTubeDerivativeAt O T (a,u)).toContinuousLinearMap _=_
  rw [wholeTubeDerivativeAt_eq]
  rfl

theorem sliceNormalVectors_continuous (a : NormalBall r) (i : Fin 2) :
    Continuous (fun u : CellBoundary 3=>
      (⟨normalSlice O T a u,sliceNormalVector O T a u i⟩ : TangentBundle (𝓡∂ 4) X)) := by
  have hc := ((wholeTube_smooth O T).continuous_tangentMap (by simp)).comp
    (sourceNormalSectionAt_continuous a i)
  convert hc using 1
  funext u
  exact congrArg (fun v : TangentSpace (𝓡∂ 4) (normalSlice O T a u)=>
    (⟨normalSlice O T a u,v⟩ : TangentBundle (𝓡∂ 4) X))
    (sliceNormalVector_eq_derivative O T a u i)

/-- Actual parallel sphere frame from its genuine tube derivative. This is
C0 normal sections plus true fiberwise quotient bases, not a full quotient
normal bundle or a Whitney boundary-framing extension theorem. -/
def parallelSliceFrame (a : NormalBall r) : ContinuousNormalFrame (normalSlice O T a) where
  injective_derivative := normalSlice_derivative_injective O T a
  vector := sliceNormalVector O T a
  continuous_vector := sliceNormalVectors_continuous O T a
  basis := sliceNormalBasis O T a
  basis_eq := sliceNormalBasis_apply O T a

end Poincare4D.NormalTubeParallelTransversality
