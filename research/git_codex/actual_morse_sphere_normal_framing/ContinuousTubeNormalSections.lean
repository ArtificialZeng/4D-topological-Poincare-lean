import ActualBeltNormalFraming
import ActualAttachingNormalFraming
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMorseSphereNormalFraming
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

variable {r : ℝ} (hr : 0<r)

/-- The normal-coordinate vector is fixed in the ordinary ball factor and
ZERO in the true sphere tangent factor, so it defines a genuine section. -/
def sourceNormalSection (i : Fin 2) (u : CellBoundary 3) :
    TangentBundle NormalProductModel (NormalSphereProduct r) :=
  ⟨zeroNormal hr u,((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)⟩

theorem sourceNormalSection_continuous (i : Fin 2) : Continuous (sourceNormalSection hr i) := by
  have hprod : Continuous (fun u : CellBoundary 3 =>
      ((⟨⟨0,by simpa using hr⟩,(EuclideanSpace.basisFun (Fin 2) ℝ) i⟩ :
        TangentBundle 𝓘(ℝ,E2) (NormalBall r)),
       (Bundle.zeroSection E2 (TangentSpace 𝓘(ℝ,E2)) u))) :=
    continuous_const.prodMk (Bundle.Trivialization.continuous_zeroSection ℝ)
  have hs := (contMDiff_equivTangentBundleProd_symm
    (I:=𝓘(ℝ,E2)) (M:=NormalBall r) (I':=𝓘(ℝ,E2)) (M':=CellBoundary 3) (n:=∞)).continuous
  exact hs.comp hprod

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J 1 M]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (O : Opens M) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,J⟯ O)

/-- Continuity is in the ACTUAL full tangent bundle, not just unbundled
model-coordinate functions. This does not define a full normal quotient bundle. -/
theorem tubeNormalVectors_continuous (i : Fin 2) :
    Continuous (fun u : CellBoundary 3 =>
      (⟨tubeZeroSphere hr O T u,tubeNormalVector hr O T u i⟩ : TangentBundle J M)) := by
  have ht := (wholeTube_smooth O T).continuous_tangentMap (by simp)
  have hc := ht.comp (sourceNormalSection_continuous hr i)
  convert hc using 1
  funext u
  change (⟨tubeZeroSphere hr O T u,tubeNormalVector hr O T u i⟩ : TangentBundle J M)=
    ⟨tubeZeroSphere hr O T u,
      mfderiv NormalProductModel J (wholeTube O T) (zeroNormal hr u)
        ((EuclideanSpace.basisFun (Fin 2) ℝ) i,0)⟩
  exact congrArg (fun v : TangentSpace J (tubeZeroSphere hr O T u) =>
    (⟨tubeZeroSphere hr O T u,v⟩ : TangentBundle J M))
      (tubeNormalVector_eq_derivative hr O T u i)

end Poincare4D.ActualMorseSphereNormalFraming
