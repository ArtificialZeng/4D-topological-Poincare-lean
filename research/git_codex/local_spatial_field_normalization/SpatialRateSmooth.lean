import NativeEndFamilyFields
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Algebra.LieGroup

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace Function Manifold
open scoped Manifold ContDiff Classical

namespace Poincare4D.LocalSpatialFieldNormalization

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]

def spatialRate (F : X×ℝ→ℝ) (V : (z:X×ℝ)→TangentSpace I z.1)
    (z : X×ℝ) : ℝ :=
  mfderiv I 𝓘(ℝ,ℝ) (fun x => F (x,z.2)) z.1 (V z)

/-- A genuinely parameter-dependent spatial seed lifts through the actual
tangent-bundle product equivalence with exactly zero parameter component. -/
theorem horizontal_lift_smoothOn
    (V : (z:X×ℝ)→TangentSpace I z.1) (O : Set (X×ℝ))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle I X)) O) :
    ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z => (⟨z,(V z,0)⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ))) O := by
  have hzero : ContMDiff (I.prod 𝓘(ℝ,ℝ)) (𝓘(ℝ,ℝ)).tangent ∞
      (fun z : X×ℝ => (⟨z.2,0⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)) :=
    (Bundle.contMDiff_zeroSection (IB:=𝓘(ℝ,ℝ)) ℝ
      (TangentSpace 𝓘(ℝ,ℝ))).comp contMDiff_snd
  intro z hz
  exact ((contMDiff_equivTangentBundleProd_symm (I:=I) (I':=𝓘(ℝ,ℝ))
    (n:=∞)).contMDiffAt.comp_contMDiffWithinAt z
      ((hV z hz).prodMk (hzero z).contMDiffWithinAt))

/-- Smoothness of a genuine product tangent section implies smoothness of
its spatial projection, without an interior-point or boundaryless hypothesis. -/
theorem spatial_projection_smoothOn
    (Z : (z:X×ℝ)→TangentSpace (I.prod 𝓘(ℝ,ℝ)) z) (O : Set (X×ℝ))
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) (I.prod 𝓘(ℝ,ℝ)).tangent ∞
      (fun z => (⟨z,Z z⟩ : TangentBundle (I.prod 𝓘(ℝ,ℝ)) (X×ℝ))) O) :
    ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z => (⟨z.1,(Z z).1⟩ : TangentBundle I X)) O := by
  have he := contMDiff_equivTangentBundleProd (I:=I) (M:=X) (I':=𝓘(ℝ,ℝ)) (M':=ℝ) (n:=∞)
  intro z hz
  exact contMDiffAt_fst.comp_contMDiffWithinAt z
    (he.contMDiffAt.comp_contMDiffWithinAt z (hZ z hz))

/-- The actual spatial slice differential evaluated on a joint-smooth seed
is joint smooth. This is proved through Mathlib's tangent-map derivative API,
not supplied as a separate regularity assumption. -/
theorem spatialRate_smoothOn
    (F : X×ℝ→ℝ)
    (hF : ContMDiff (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ F)
    (V : (z:X×ℝ)→TangentSpace I z.1) (O : Set (X×ℝ))
    (hV : ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) I.tangent ∞
      (fun z => (⟨z.1,V z⟩ : TangentBundle I X)) O) :
    ContMDiffOn (I.prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ (spatialRate I F V) O := by
  have hL := horizontal_lift_smoothOn I V O hV
  have hD := hF.contMDiff_tangentMap (m:=∞) (by simp)
  have hS := contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ,ℝ) (n:=∞)
  intro z hz
  have he := hS.contMDiffAt.comp_contMDiffWithinAt z
    (hD.contMDiffAt.comp_contMDiffWithinAt z (hL z hz))
  apply he.congr_of_eventuallyEq
  · exact Filter.Eventually.of_forall (fun y =>
      (NativeComparisonTransport.spatial_rate I F hF y (V y)).symm)
  · exact (NativeComparisonTransport.spatial_rate I F hF z (V z)).symm

end Poincare4D.LocalSpatialFieldNormalization
