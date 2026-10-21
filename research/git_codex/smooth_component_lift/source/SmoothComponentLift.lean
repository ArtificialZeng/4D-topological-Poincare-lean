import SmoothComponentLiftTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.SmoothComponentLift
open ActualDETLevelComponent

section Generic
variable {E H M F G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  (J : ModelWithCorners ℝ F G) [TopologicalSpace X] [ChartedSpace G X]
  (x₀ : M) (ho : IsOpen (connectedComponent x₀))
  (f : X → connectedComponent x₀)

/-- A direct use of the pinned library's canonical Opens factor criterion. -/
theorem component_contMDiff_iff :
    let _ := componentChartedSpace (H := H) x₀ ho
    ContMDiff J I ∞ f ↔ ContMDiff J I ∞ (Subtype.val ∘ f) := by
  let O := componentOpens x₀ ho
  let _ := componentChartedSpace (H := H) x₀ ho
  exact (ContMDiff.subtypeVal_comp_iff (I := J) (I' := I) O f).symm

/-- Same local factor criterion; useful for chartwise sheet/tube proofs. -/
theorem component_contMDiffAt_iff (x : X) :
    let _ := componentChartedSpace (H := H) x₀ ho
    ContMDiffAt J I ∞ f x ↔ ContMDiffAt J I ∞ (Subtype.val ∘ f) x := by
  let O := componentOpens x₀ ho
  let _ := componentChartedSpace (H := H) x₀ ho
  exact (ContMDiffAt.subtypeVal_comp_iff (I := J) (I' := I) O f x).symm

/-- The canonical component restriction has EXACTLY the old derivative, in
identical model tangent coordinates; no tangent-space comparison is assumed. -/
theorem mfderiv_component_eq (hf : ContMDiff J I ∞ (Subtype.val ∘ f)) (x : X) :
    let _ := componentChartedSpace (H := H) x₀ ho
    mfderiv J I f x = mfderiv J I (Subtype.val ∘ f) x := by
  let O := componentOpens x₀ ho
  let _ := componentChartedSpace (H := H) x₀ ho
  have hfs : ContMDiff J I ∞ f := (component_contMDiff_iff I J x₀ ho f).mpr hf
  have hc := mfderiv_comp (I := J) (I' := I) (I'' := I) x
    (DifferentialGeometry.hasMFDerivAt_subtype_val (I := I) O (f x)).mdifferentiableAt
    ((hfs x).mdifferentiableAt (by decide : (∞ : WithTop ℕ∞) ≠ 0))
  rw [DifferentialGeometry.mfderiv_subtype_val (I := I) O (f x)] at hc
  exact hc.symm

/-- In particular, immersion rank is retained without an extra certificate. -/
theorem injective_mfderiv_component
    (hf : ContMDiff J I ∞ (Subtype.val ∘ f)) (x : X)
    (hi : Function.Injective (mfderiv J I (Subtype.val ∘ f) x)) :
    let _ := componentChartedSpace (H := H) x₀ ho
    Function.Injective (mfderiv J I f x) := by
  let _ := componentChartedSpace (H := H) x₀ ho
  change Function.Injective (mfderiv J I f x)
  rw [mfderiv_component_eq I J x₀ ho f hf x]
  exact hi

/-- Restriction changes only the codomain, so closed embeddings persist. -/
theorem component_isClosedEmbedding (hf : IsClosedEmbedding (Subtype.val ∘ f)) :
    IsClosedEmbedding f :=
  Topology.IsClosedEmbedding.of_comp Topology.IsEmbedding.subtypeVal hf

variable [PreconnectedSpace X] (a : C(X,M)) (z₀ : X)
  (hoa : IsOpen (connectedComponent (a z₀)))

/-- The old continuous lift becomes genuinely smooth in the specified atlas. -/
theorem componentLift_contMDiff_iff :
    let _ := componentChartedSpace (H := H) (a z₀) hoa
    ContMDiff J I ∞ (componentLift a z₀) ↔ ContMDiff J I ∞ a :=
  component_contMDiff_iff I J (a z₀) hoa (componentLift a z₀)

/-- Actual canonical component lift, with exact model derivative equality. -/
theorem componentLift_mfderiv_eq (ha : ContMDiff J I ∞ a) (z : X) :
    let _ := componentChartedSpace (H := H) (a z₀) hoa
    mfderiv J I (componentLift a z₀) z = mfderiv J I a z :=
  mfderiv_component_eq I J (a z₀) hoa (componentLift a z₀) ha z
end Generic

/-- Exact frozen generic target. -/
theorem smoothComponentLiftTarget_holds : smoothComponentLiftTarget := by
  intro E H M F G X _ _ _ I _ _ _ _ _ J _ _ _ f x₀ ho
  exact componentLift_contMDiff_iff I J f x₀ ho

end Poincare4D.SmoothComponentLift
