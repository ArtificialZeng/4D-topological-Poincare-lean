import InteriorEuclideanAtlas
import DifferentialGeometry.Topology.Manifold.OpenSubtype

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.InteriorEuclideanAtlas

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual open subset of original interior points. -/
@[reducible] def interiorOpen : Opens M :=
  ⟨I.interior M, I.isOpen_interior (n:=∞) (by simp)⟩

/-- The original native atlas on its actual interior has no boundary points.
This is proved for the restriction, not asserted for the whole manifold. -/
theorem interiorOpen_boundaryless : BoundarylessManifold I (interiorOpen (M:=M) I) :=
  ⟨fun x => I.isInteriorPoint_iff_isInteriorPoint_val.mpr x.property⟩

/-- A real Euclidean atlas on the original interior, with its inherited topology. -/
@[reducible] def interiorChartedSpace : ChartedSpace E (interiorOpen (M:=M) I) := by
  letI := interiorOpen_boundaryless (M:=M) I
  exact euclideanChartedSpace (M:=interiorOpen (M:=M) I) I

theorem interior_isManifold :
    letI := interiorChartedSpace (M:=M) I
    IsManifold 𝓘(ℝ,E) ∞ (interiorOpen (M:=M) I) := by
  let := interiorOpen_boundaryless (M:=M) I
  exact euclidean_isManifold (M:=interiorOpen (M:=M) I) I

theorem contMDiff_interior_inclusion :
    letI := interiorChartedSpace (M:=M) I
    ContMDiff 𝓘(ℝ,E) I ∞ (Subtype.val : interiorOpen (M:=M) I → M) := by
  let := interiorOpen_boundaryless (M:=M) I
  exact contMDiff_euclidean I (contMDiff_subtype_val (I:=I))

theorem contMDiff_interior_restriction {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g) :
    letI := interiorChartedSpace (M:=M) I
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun x : interiorOpen (M:=M) I => g x) := by
  let := interiorOpen_boundaryless (M:=M) I
  exact contMDiff_euclidean I (hg.comp (contMDiff_subtype_val (I:=I)))

/-- The derivative of the restricted function is the ORIGINAL derivative,
using canonical real/Euclidean tangent identifications. -/
theorem mfderiv_interior_restriction {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ,ℝ) ∞ g)
    (x : interiorOpen (M:=M) I) :
    letI := interiorChartedSpace (M:=M) I
    @Eq (E →L[ℝ] ℝ)
      (by exact mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun y : interiorOpen (M:=M) I => g y) x)
      (by exact mfderiv I 𝓘(ℝ,ℝ) g (x : M)) := by
  let := interiorOpen_boundaryless (M:=M) I
  have h := mfderiv_euclidean I (hg.comp (contMDiff_subtype_val (I:=I))) x
  exact h.trans (DifferentialGeometry.mfderiv_restrict_open g (interiorOpen (M:=M) I) x)

end Poincare4D.InteriorEuclideanAtlas
