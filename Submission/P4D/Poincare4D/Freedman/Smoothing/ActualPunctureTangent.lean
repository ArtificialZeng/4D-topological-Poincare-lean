import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.MicrobundleGerms
import Submission.P4D.Poincare4D.PunctureContractibility
import Mathlib.Geometry.Manifold.HasGroupoid

noncomputable section

/-! The actual puncture, with its existing subtype topology and the open
submanifold atlas induced from the original topological manifold atlas. -/
noncomputable section
set_option autoImplicit false

namespace PunctureSmoothing
open Set Topology Poincare4D
open scoped ContinuousMap
universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]

/-- The actual tangent microbundle of the literal puncture `{p}ᶜ`.
This is the same open-submanifold atlas constructor used by the existing
`ActualProperCobordism` source; no new topology is installed. -/
def actualPunctureTangent (p : M) :
    Microbundle Euclidean4 ({p}ᶜ : Set M) (({p}ᶜ : Set M) × ({p}ᶜ : Set M)) := by
  letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
  exact tangentMicrobundle (E := Euclidean4) (M := ({p}ᶜ : Set M))

@[simp] theorem actualPunctureTangent_section (p : M) (x : ({p}ᶜ : Set M)) :
    (actualPunctureTangent p).sectionMap x = (x, x) := rfl

@[simp] theorem actualPunctureTangent_projection (p : M)
    (z : ({p}ᶜ : Set M) × ({p}ᶜ : Set M)) :
    (actualPunctureTangent p).projection z = z.1 := rfl

/-- A later choice of smooth atlas on the same puncture topology refers to
this very same tangent microbundle representative. -/
theorem actualPunctureTangent_eq_for_any_atlas (p : M)
    (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)) :
    actualPunctureTangent p =
      (letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c;
        tangentMicrobundle (E := Euclidean4) (M := ({p}ᶜ : Set M))) := rfl

/-- The puncture charts really come by restricting the original charts.
The displayed equality is with the library's induced open-submanifold atlas. -/
theorem actualPuncture_chartAt (p : M) (x : ({p}ᶜ : Set M)) :
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
      TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩)
    chartAt Euclidean4 x =
      (chartAt Euclidean4 x.val).subtypeRestr (s := ⟨{p}ᶜ, isOpen_compl_singleton⟩) (by exact ⟨x⟩) := rfl

/-- Verification at the exact four-dimensional model used by the consumer. -/
theorem euclidean4_tangent_isTrivial :
    (tangentMicrobundle (E := Euclidean4) (M := Euclidean4)).IsTrivial :=
  model_tangent_isTrivial Euclidean4

end PunctureSmoothing
