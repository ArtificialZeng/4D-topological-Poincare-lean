import ActualOriginalNormalFrameGeometry
import ActualSmoothLevelTransport

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.FramedSphereTransport
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualMorseSphereNormalFraming OriginalSmoothSphereTubes

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace (EuclideanHalfSpace 4) X] [ChartedSpace (EuclideanHalfSpace 4) Y]
  [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y]
  (F : X ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y) (e : CellBoundary 3→X)
  (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)

include he in
omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] in
/-- The actual chain rule for the literal transported sphere F ∘ e. -/
theorem transportedSphere_derivative (u : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F ∘ e) u=
      (diffeomorphDerivative F (e u)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u) :=
  mfderiv_comp u (F.contMDiff.mdifferentiableAt (by simp))
    (he.mdifferentiableAt (by simp))

include he in
omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] in
/-- The TRUE derivative range is mapped to the TRUE target derivative range;
there is no quotient-space or rank certificate input. -/
theorem transportedSphere_derivative_range (u : CellBoundary 3) :
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range.map
      (diffeomorphDerivative F (e u)).toLinearEquiv.toLinearMap=
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F ∘ e) u).range := by
  ext v
  constructor
  · rintro ⟨w,⟨z,rfl⟩,rfl⟩
    refine ⟨z,?_⟩
    exact congrArg (fun L => L z) (transportedSphere_derivative F e he u)
  · rintro ⟨z,rfl⟩
    refine ⟨mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u z,⟨z,rfl⟩,?_⟩
    exact (congrArg (fun L => L z) (transportedSphere_derivative F e he u)).symm

/-- Literal tangent-space quotients on source and transported spheres. -/
def transportedNormalQuotientEquiv (u : CellBoundary 3) :
    (TangentSpace (𝓡∂ 4) (e u) ⧸ (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range) ≃ₗ[ℝ]
    (TangentSpace (𝓡∂ 4) ((F ∘ e) u) ⧸
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F ∘ e) u).range) :=
  Submodule.Quotient.equiv _ _ (diffeomorphDerivative F (e u)).toLinearEquiv
    (transportedSphere_derivative_range F e he u)

omit [IsManifold (𝓡∂ 4) ∞ X] [IsManifold (𝓡∂ 4) ∞ Y] in
@[simp] theorem transportedNormalQuotientEquiv_mk (u : CellBoundary 3)
    (v : TangentSpace (𝓡∂ 4) (e u)) :
    transportedNormalQuotientEquiv F e he u (Submodule.Quotient.mk v)=
      Submodule.Quotient.mk (mfderiv (𝓡∂ 4) (𝓡∂ 4) F (e u) v) := rfl

/-- The transported frame vector is the actual derivative of F on the
original vector; its target base point is literally F(e(u)). -/
def transportedNormalVector (C : ContinuousNormalFrame e)
    (u : CellBoundary 3) (i : Fin 2) : TangentSpace (𝓡∂ 4) ((F ∘ e) u) :=
  mfderiv (𝓡∂ 4) (𝓡∂ 4) F (e u) (C.vector u i)

/-- Continuity in the genuine target tangent bundle, via the actual tangent
map, rather than unrelated coordinate-wise continuity statements. -/
theorem transportedNormalVector_continuous (C : ContinuousNormalFrame e) (i : Fin 2) :
    Continuous (fun u : CellBoundary 3 =>
      (⟨(F ∘ e) u,transportedNormalVector F e C u i⟩ : TangentBundle (𝓡∂ 4) Y)) := by
  exact (F.contMDiff.continuous_tangentMap (by simp)).comp (C.continuous_vector i)

/-- Genuine transported normal basis in the literal new derivative quotient. -/
def transportedNormalBasis (C : ContinuousNormalFrame e) (u : CellBoundary 3) :
    Module.Basis (Fin 2) ℝ
      (TangentSpace (𝓡∂ 4) ((F ∘ e) u) ⧸
        (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (F ∘ e) u).range) :=
  (C.basis u).map (transportedNormalQuotientEquiv F e he u)

omit [IsManifold (𝓡∂ 4) ∞ Y] in
theorem transportedNormalBasis_apply (C : ContinuousNormalFrame e)
    (u : CellBoundary 3) (i : Fin 2) :
    transportedNormalBasis F e he C u i=
      Submodule.Quotient.mk (transportedNormalVector F e C u i) := by
  change transportedNormalQuotientEquiv F e he u (C.basis u i)=_
  rw [C.basis_eq,transportedNormalQuotientEquiv_mk]
  rfl

/-- No target frame or desired rank input: a genuine diffeomorphism and the
original proven frame produce the actual target ContinuousNormalFrame. -/
def transportContinuousNormalFrame (C : ContinuousNormalFrame e) :
    ContinuousNormalFrame (F ∘ e) where
  injective_derivative := by
    intro u v w hvw
    apply C.injective_derivative u
    apply (diffeomorphDerivative F (e u)).injective
    have h := transportedSphere_derivative F e he u
    exact (congrArg (fun L => L v) h).symm.trans
      (hvw.trans (congrArg (fun L => L w) h))
  vector := transportedNormalVector F e C
  continuous_vector := transportedNormalVector_continuous F e C
  basis := transportedNormalBasis F e he C
  basis_eq := transportedNormalBasis_apply F e he C

end Poincare4D.FramedSphereTransport
