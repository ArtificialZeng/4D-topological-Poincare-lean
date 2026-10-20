import DiffeomorphismNormalTransport
import OpenInclusionDerivative

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.OpenSubsetNormalFrames
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming OriginalSmoothSphereTubes

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y]
  (F : OpenPartialHomeomorph X Y)
  (hF : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ F F.source)
  (hG : ContMDiffOn (𝓡∂ 4) (𝓡∂ 4) ∞ F.symm F.target)

include hF hG in
omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] in
/-- The derivative equivalence comes from the actual partial map and inverse. -/
theorem partialDifferentiable : F.MDifferentiable (𝓡∂ 4) (𝓡∂ 4) := by
  constructor
  · intro x hx
    exact (hF x hx).mdifferentiableWithinAt (by simp)
  · intro y hy
    exact (hG y hy).mdifferentiableWithinAt (by simp)

def partialDerivative (x : X) (hx : x∈F.source) :
    TangentSpace (𝓡∂ 4) x ≃L[ℝ] TangentSpace (𝓡∂ 4) (F x) :=
  (partialDifferentiable F hF hG).mfderiv hx

variable (e : CellBoundary 3→X)
  (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
  (hsource : ∀u,e u∈F.source)

include hF he hsource in
omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] in
theorem partialSphere_smooth : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (F∘e) := by
  intro u
  exact ((hF (e u) (hsource u)).contMDiffAt
    (F.open_source.mem_nhds (hsource u))).comp u (he u)

include he in
omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] in
theorem partialSphere_derivative (u : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F∘e) u=
      (partialDerivative F hF hG (e u) (hsource u)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u) := by
  exact mfderiv_comp u
    (((hF (e u) (hsource u)).contMDiffAt
      (F.open_source.mem_nhds (hsource u))).mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))

include he in
omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] in
theorem partialSphere_range (u : CellBoundary 3) :
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range.map
      (partialDerivative F hF hG (e u) (hsource u)).toLinearEquiv.toLinearMap=
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F∘e) u).range := by
  ext v
  constructor
  · rintro ⟨w,⟨z,rfl⟩,rfl⟩
    refine ⟨z,?_⟩
    exact congrArg (fun L=>L z) (partialSphere_derivative F hF hG e he hsource u)
  · rintro ⟨z,rfl⟩
    refine ⟨mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u z,⟨z,rfl⟩,?_⟩
    exact (congrArg (fun L=>L z) (partialSphere_derivative F hF hG e he hsource u)).symm

def partialNormalQuotientEquiv (u : CellBoundary 3) :
    (TangentSpace (𝓡∂ 4) (e u) ⧸ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range) ≃ₗ[ℝ]
    (TangentSpace (𝓡∂ 4) ((F∘e) u) ⧸
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F∘e) u).range) :=
  Submodule.Quotient.equiv _ _
    (partialDerivative F hF hG (e u) (hsource u)).toLinearEquiv
    (partialSphere_range F hF hG e he hsource u)

def partialNormalVector (C : ContinuousNormalFrame e)
    (u : CellBoundary 3) (i : Fin 2) : TangentSpace (𝓡∂ 4) ((F∘e) u) :=
  mfderiv (𝓡∂ 4) (𝓡∂ 4) F (e u) (C.vector u i)

include hF hsource in
/-- Only local smoothness at the actual vector's base is required. -/
theorem partialNormalVector_continuous (C : ContinuousNormalFrame e) (i : Fin 2) :
    Continuous (fun u : CellBoundary 3=>
      (⟨(F∘e) u,partialNormalVector F e C u i⟩ : TangentBundle (𝓡∂ 4) Y)) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hs : ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ F (e u) :=
    (hF (e u) (hsource u)).contMDiffAt (F.open_source.mem_nhds (hsource u))
  have ht : ContinuousAt (tangentMap (𝓡∂ 4) (𝓡∂ 4) F)
      (⟨e u,C.vector u i⟩ : TangentBundle (𝓡∂ 4) X) :=
    hs.continuousAt_tangentMap (by simp)
  have hc : ContinuousAt (fun v : CellBoundary 3=>
      (⟨e v,C.vector v i⟩ : TangentBundle (𝓡∂ 4) X)) u :=
    (C.continuous_vector i).continuousAt
  exact ht.comp (f:=fun v : CellBoundary 3=>
    (⟨e v,C.vector v i⟩ : TangentBundle (𝓡∂ 4) X)) hc

def partialNormalBasis (C : ContinuousNormalFrame e) (u : CellBoundary 3) :
    Module.Basis (Fin 2) ℝ
      (TangentSpace (𝓡∂ 4) ((F∘e) u) ⧸
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F∘e) u).range) :=
  (C.basis u).map (partialNormalQuotientEquiv F hF hG e he hsource u)

omit [IsManifold (𝓡∂ 4) ∞ Y] in
theorem partialNormalBasis_apply (C : ContinuousNormalFrame e)
    (u : CellBoundary 3) (i : Fin 2) :
    partialNormalBasis F hF hG e he hsource C u i=
      Submodule.Quotient.mk (partialNormalVector F e C u i) := by
  change partialNormalQuotientEquiv F hF hG e he hsource u (C.basis u i)=_
  rw [C.basis_eq]
  rfl

/-- An actual local diffeomorphism transports the literal normal quotient
frame along a sphere contained in its source. No target frame is assumed. -/
def partialTransportContinuousNormalFrame (C : ContinuousNormalFrame e) :
    ContinuousNormalFrame (F∘e) where
  injective_derivative := by
    intro u v w hvw
    apply C.injective_derivative u
    apply (partialDerivative F hF hG (e u) (hsource u)).injective
    have h := partialSphere_derivative F hF hG e he hsource u
    exact (congrArg (fun L=>L v) h).symm.trans
      (hvw.trans (congrArg (fun L=>L w) h))
  vector := partialNormalVector F e C
  continuous_vector := partialNormalVector_continuous F hF e hsource C
  basis := partialNormalBasis F hF hG e he hsource C
  basis_eq := partialNormalBasis_apply F hF hG e he hsource C

end Poincare4D.OpenSubsetNormalFrames
