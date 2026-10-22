import ConvexSectionApproximation
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualSmoothNormalFrameApproximation
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

abbrev diskMap (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) :
    C^∞⟮IPlane, ℂ; JFour, X⟯ := ⟨d,hd⟩

abbrev diskTangent (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) :=
  (diskMap d hd) *ᵖ (TangentSpace JFour)

omit [T2Space X] in
/-- Smoothness in the actual pullback bundle gives smoothness in the native
tangent bundle, with base point exactly d z. The chart coordinates coincide. -/
theorem native_smooth_of_pullback_section
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (s : Cₛ^∞⟮IPlane; EuclideanSpace ℝ (Fin 4), diskTangent d hd⟯) :
    ContMDiff IPlane (JFour.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) ∞
      (fun z => (⟨d z,s z⟩ : TangentBundle JFour X)) := by
  intro z
  let e := trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) (d z)
  let ep := trivializationAt (EuclideanSpace ℝ (Fin 4)) (diskTangent d hd) z
  have he : d z ∈ e.baseSet := mem_baseSet_trivializationAt _ _ _
  have hep : z ∈ ep.baseSet := mem_baseSet_trivializationAt _ _ _
  apply (e.contMDiffAt_iff (e.mem_source.mpr he)).mpr
  refine ⟨hd.contMDiffAt,?_⟩
  exact (ep.contMDiffAt_section_iff hep).mp s.contMDiff.contMDiffAt

omit [T2Space X] in
/-- Restriction keeps the actual native pullback topology on S. -/
theorem native_restricted_section_continuous
    (d : ℂ → X) (S : Set ℂ) (v : ∀ z, TangentSpace JFour (d z))
    (hv : Continuous (fun z => (⟨d z,v z⟩ : TangentBundle JFour X))) :
    Continuous (fun z : S => (⟨z,v z⟩ : NativePullback d S)) := by
  rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
    (TangentSpace JFour) (fun z : S => d z)).continuous_iff]
  exact continuous_id.prodMk (hv.comp continuous_subtype_val)

end Poincare4D.ActualSmoothNormalFrameApproximation
