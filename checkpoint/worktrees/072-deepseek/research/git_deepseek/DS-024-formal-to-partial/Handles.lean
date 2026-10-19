import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Normed.Module.Basic
open Set

namespace DS024

/-- One low-index handle of the Lashof chart step, in the model chart of `χ`
(Lashof p. 305, step 3): index `< 4`, a compact model core with a compact attaching region, and a
nonempty new interior. -/
structure HandleData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  index : ℕ
  hindex : index < 4
  core : Set E
  attaching : Set E
  hcore : IsCompact core
  hatt : attaching ⊆ core
  hatt_compact : IsCompact attaching
  hinterior : (core \ attaching).Nonempty

/-- A finite list of pairwise disjoint low-index handles (the handles of one chart step). -/
structure HandleList (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  handles : Finset (HandleData E)
  hdisj : ∀ h₁ ∈ handles, ∀ h₂ ∈ handles, h₁ ≠ h₂ → Disjoint h₁.core h₂.core

namespace HandleData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The new part of a handle (its interior minus the attaching region). -/
def newPart (h : HandleData E) : Set E := h.core \ h.attaching

theorem newPart_subset_core (h : HandleData E) : h.newPart ⊆ h.core := diff_subset

theorem newPart_nonempty (h : HandleData E) : h.newPart.Nonempty := h.hinterior

end HandleData

namespace HandleList

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The union of the new parts of a handle list. -/
def newParts (L : HandleList E) : Set E := {x | ∃ h ∈ L.handles, x ∈ h.newPart}

/-- The union of the cores of a handle list. -/
def cores (L : HandleList E) : Set E := {x | ∃ h ∈ L.handles, x ∈ h.core}

theorem newParts_subset_cores (L : HandleList E) : L.newParts ⊆ L.cores := by
  rintro x ⟨h, hmem, hx⟩
  exact ⟨h, hmem, hx.1⟩

/-- The new parts of the handles in a list are pairwise disjoint. -/
theorem pairwiseDisjoint_newParts (L : HandleList E) :
    ∀ h₁ ∈ L.handles, ∀ h₂ ∈ L.handles, h₁ ≠ h₂ → Disjoint h₁.newPart h₂.newPart := by
  intro h₁ hm₁ h₂ hm₂ hne
  exact (L.hdisj h₁ hm₁ h₂ hm₂ hne).mono diff_subset diff_subset

/-- A list of low-index handles has every index below the ambient dimension. -/
theorem index_lt_four (L : HandleList E) : ∀ h ∈ L.handles, h.index < 4 :=
  fun h _ => h.hindex

end HandleList

end DS024
