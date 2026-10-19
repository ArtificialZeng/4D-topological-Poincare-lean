import ExplicitNormalBasis
import OpenInclusionDerivative

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMorseSphereNormalFraming
open DifferentialGeometry.Topology
open ActualSmoothMorseNormalProducts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (hr : 0<r) (O : Opens M)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,J⟯ O)

def zeroNormal (u : CellBoundary 3) : NormalSphereProduct r :=
  (⟨0,by simpa using hr⟩,u)

def wholeTube : NormalSphereProduct r→M := fun z => (T z).val

def tubeZeroSphere : CellBoundary 3→M := fun u => wholeTube O T (zeroNormal hr u)

/-- Genuine tube derivative into the WHOLE ambient level: derivative of the
actual product diffeomorphism followed by actual open inclusion derivative. -/
def wholeTubeDerivative (u : CellBoundary 3) :
    (NormalPlane × E2) ≃L[ℝ] TangentSpace J (tubeZeroSphere hr O T u) :=
  (diffeomorphDerivative T (zeroNormal hr u)).trans
    (openInclusionDerivative (I:=J) O (T (zeroNormal hr u)))

theorem wholeTube_smooth : ContMDiff NormalProductModel J ∞ (wholeTube O T) :=
  (contMDiff_subtype_val (I:=J) (U:=O)).comp T.contMDiff

theorem wholeTubeDerivative_eq (u : CellBoundary 3) :
    (wholeTubeDerivative hr O T u).toContinuousLinearMap=
      mfderiv NormalProductModel J (wholeTube O T) (zeroNormal hr u) := by
  have hc := mfderiv_comp (zeroNormal hr u)
    ((contMDiff_subtype_val (I:=J) (U:=O) (n:=∞)).mdifferentiableAt (by simp))
    (T.contMDiff.mdifferentiableAt (by simp))
  exact hc.symm

/-- Chain rule for the ACTUAL zero section; its derivative is t -> dT(0,t). -/
theorem tubeZeroSphere_derivative (u : CellBoundary 3) :
    mfderiv 𝓘(ℝ,E2) J (tubeZeroSphere hr O T) u=
      tangentPart (wholeTubeDerivative hr O T u) := by
  have hc := mfderiv_comp u
    ((wholeTube_smooth O T).mdifferentiableAt (by simp))
    ((contMDiff_const.prodMk contMDiff_id :
      ContMDiff 𝓘(ℝ,E2) NormalProductModel ∞ (zeroNormal hr)).mdifferentiableAt (by simp))
  change mfderiv 𝓘(ℝ,E2) J (tubeZeroSphere hr O T) u=_ at hc
  have hz : mfderiv 𝓘(ℝ,E2) NormalProductModel (zeroNormal hr) u=
      ContinuousLinearMap.inr ℝ E2 E2 := by
    exact mfderiv_prod_right
  change (mfderiv 𝓘(ℝ,E2) J (tubeZeroSphere hr O T) u : E2 →L[ℝ] E)=
      (mfderiv NormalProductModel J (wholeTube O T) (zeroNormal hr u) :
        (E2 × E2) →L[ℝ] E).comp
          (mfderiv 𝓘(ℝ,E2) NormalProductModel (zeroNormal hr) u : E2 →L[ℝ] (E2 × E2)) at hc
  rw [hz] at hc
  ext v
  have hv := congrArg (fun L : E2 →L[ℝ] E => L v) hc
  have hA := congrArg (fun L : (NormalPlane × E2) →L[ℝ] E => L (0,v))
    (wholeTubeDerivative_eq hr O T u)
  exact hv.trans hA.symm

theorem tubeZeroSphere_derivative_injective (u : CellBoundary 3) :
    Injective (mfderiv 𝓘(ℝ,E2) J (tubeZeroSphere hr O T) u) := by
  change Injective (fun v : E2 => (mfderiv 𝓘(ℝ,E2) J (tubeZeroSphere hr O T) u : E2 →L[ℝ] E) v)
  have hd : (mfderiv 𝓘(ℝ,E2) J (tubeZeroSphere hr O T) u : E2 →L[ℝ] E)=
      tangentPart (wholeTubeDerivative hr O T u) := tubeZeroSphere_derivative hr O T u
  intro v w hvw
  apply tangentPart_injective (wholeTubeDerivative hr O T u)
  exact (congrArg (fun L : E2 →L[ℝ] E => L v) hd).symm.trans
    (hvw.trans (congrArg (fun L : E2 →L[ℝ] E => L w) hd))

/-- Literal tangent-space quotient by the ACTUAL sphere derivative range.
This is fiberwise normal data, not a definition of a full normal bundle. -/
abbrev TubeNormalQuotient (u : CellBoundary 3) :=
  TangentSpace J (tubeZeroSphere hr O T u) ⧸
    (mfderiv 𝓘(ℝ,E2) J (tubeZeroSphere hr O T) u).range

def tubeNormalQuotientEquiv (u : CellBoundary 3) :
    TubeNormalQuotient hr O T u ≃ₗ[ℝ] NormalPlane :=
  (Submodule.quotEquivOfEq _ _ (congrArg (fun L : E2 →L[ℝ] TangentSpace J (tubeZeroSphere hr O T u) => L.range)
    (tubeZeroSphere_derivative hr O T u))).trans
    (normalQuotientEquiv (wholeTubeDerivative hr O T u))

@[simp] theorem tubeNormalQuotientEquiv_mk (u : CellBoundary 3)
    (v : TangentSpace J (tubeZeroSphere hr O T u)) :
    tubeNormalQuotientEquiv hr O T u (Submodule.Quotient.mk v)=
      normalProjection (wholeTubeDerivative hr O T u) v := rfl

/-- Explicit normal vector is the derivative of the actual whole tube in
the first factor's i-th Euclidean direction. -/
def tubeNormalVector (u : CellBoundary 3) (i : Fin 2) :
    TangentSpace J (tubeZeroSphere hr O T u) :=
  normalFrameVector (wholeTubeDerivative hr O T u) i

theorem tubeNormalVector_eq_derivative (u : CellBoundary 3) (i : Fin 2) :
    tubeNormalVector hr O T u i=
      mfderiv NormalProductModel J (wholeTube O T) (zeroNormal hr u)
        ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0) := by
  change (wholeTubeDerivative hr O T u).toContinuousLinearMap _=_
  rw [wholeTubeDerivative_eq hr O T u]
  rfl

def tubeNormalBasis (u : CellBoundary 3) :
    Module.Basis (Fin 2) ℝ (TubeNormalQuotient hr O T u) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (tubeNormalQuotientEquiv hr O T u).symm

theorem tubeNormalBasis_apply (u : CellBoundary 3) (i : Fin 2) :
    tubeNormalBasis hr O T u i=
      Submodule.Quotient.mk (tubeNormalVector hr O T u i) := by
  apply (tubeNormalQuotientEquiv hr O T u).injective
  change (tubeNormalQuotientEquiv hr O T u)
      ((tubeNormalQuotientEquiv hr O T u).symm ((EuclideanSpace.basisFun (Fin 2) ℝ) i))=_
  rw [LinearEquiv.apply_symm_apply,tubeNormalQuotientEquiv_mk]
  exact (normalProjection_normalPart (wholeTubeDerivative hr O T u)
    ((EuclideanSpace.basisFun (Fin 2) ℝ) i)).symm

theorem tubeNormalVectors_linearIndependent (u : CellBoundary 3) :
    LinearIndependent ℝ (fun i : Fin 2 =>
      (Submodule.Quotient.mk (tubeNormalVector hr O T u i) : TubeNormalQuotient hr O T u)) := by
  simpa only [←tubeNormalBasis_apply hr O T u] using (tubeNormalBasis hr O T u).linearIndependent

theorem tubeNormalVectors_span (u : CellBoundary 3) :
    Submodule.span ℝ (range (fun i : Fin 2 =>
      (Submodule.Quotient.mk (tubeNormalVector hr O T u i) : TubeNormalQuotient hr O T u)))=⊤ := by
  simpa only [←tubeNormalBasis_apply hr O T u] using (tubeNormalBasis hr O T u).span_eq

end Poincare4D.ActualMorseSphereNormalFraming
