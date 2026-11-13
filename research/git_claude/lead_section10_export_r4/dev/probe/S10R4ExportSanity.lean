import S10R4ExportTarget
import Instances4
import CornerSanity4

/-!
LEAD-CL-S10-EXPORT-R4. Sanity only. Original theorem INCOMPLETE.

The no-handle triad `noHandles4` with the trivial realization (the identity of
`Sphere4 × [0,1]` into `W ⊤`) inhabits `CanonicalPresentationR4`. This is one chunk
export of the INTRINSIC layer. `PresentationExportR4` and `BlueprintR4` are not
instantiated: they need a legacy `Relative23` (with a smooth four-piece) and an
`OriginalRealization`.
-/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.S10R4.Sanity
open Section10Skeleton TriadContractR4 TriadContractR3

/-- The spaces of the no-handle product triad. -/
def spaces : TriadSpaces where
  A := NoHandles.X
  B := NoHandles.X
  X := NoHandles.X
  L := Sphere4
  V := Sphere4
  topA := inferInstance
  topB := inferInstance
  topX := inferInstance
  topL := inferInstance
  topV := inferInstance
  chartsX := inferInstance
  chartsL := inferInstance
  chartsV := inferInstance

/-- Trivial realization: `Sphere4 × [0,1]` is the whole capped cylinder over `⊤`. -/
def trivialFinal : C(NoHandles.X, W (⊤ : Opens Sphere4)) :=
  ⟨fun z => ⟨z, Or.inr trivial⟩, Continuous.subtype_mk continuous_id _⟩

theorem trivialFinal_embedding : IsClosedEmbedding trivialFinal := by
  have : CompactSpace NoHandles.X := noHandles4.compact
  exact trivialFinal.continuous.isClosedEmbedding
    (fun x y h => congrArg (fun w : W (⊤ : Opens Sphere4) => w.val) h)

/-- The honest no-handle chunk export. -/
def noHandlesExport : CanonicalPresentationR4 (⊤ : Opens Sphere4) where
  spaces := spaces
  triad := noHandles4
  final := trivialFinal
  final_embedding := trivialFinal_embedding

theorem noHandlesExport_carrier : noHandlesExport.carrier = univ :=
  eq_univ_of_forall fun w => ⟨w.val, Subtype.ext rfl⟩

theorem noHandlesExport_no_three : IsEmpty (Fin noHandlesExport.triad.filtration.three) := by
  have h : noHandlesExport.triad.filtration.three = 0 := rfl
  rw [h]; infer_instance

theorem canonicalPresentationR4_nonempty :
    Nonempty (CanonicalPresentationR4 (⊤ : Opens Sphere4)) := ⟨noHandlesExport⟩

open TriadContractR3.OnePair.CornerObstruction in
/-- A DELIBERATELY FALSE variant: "the revised export may keep the OLD all-point demand",
in the local corner model: smoothness and off-corner injectivity would force an
injective derivative at the corner. -/
def allPointTangentVariant : Prop :=
  ∀ G : E → E, ContDiff ℝ ∞ G → LocalOffCornerTangent G → Injective (fderiv ℝ G 0)

/-- COMPILED REFUTATION, from the supplier's corner model. -/
theorem allPointTangentVariant_false : ¬ allPointTangentVariant := by
  intro h
  obtain ⟨G,hs,ho,hn⟩ := off_corner_does_not_force_corner_tangent
  exact hn (h G hs ho)

end Poincare4D.S10R4.Sanity
