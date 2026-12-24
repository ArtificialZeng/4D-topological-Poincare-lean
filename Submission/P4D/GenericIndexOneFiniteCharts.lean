import Submission.P4D.Port436
import Submission.P4D.GenericFiniteFactorizationCover
import Submission.P4D.SampleCollarRegions

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D LashofHandleContract LashofInitialPatch

namespace LashofGenericIndexOneFiniteCharts

/-- The original compact attaching set is fixed before any future front/germ. -/
abbrev attachingWindow : Set Euclidean4 := attaching

theorem attaching_subset_window : attaching ⊆ attachingWindow := subset_rfl

variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] [T2Space Q]

/-- Exactly the actual generic chart record; no target coordinate chart chosen. -/
abbrev FixedChart (g : RegularFamily P collar Q) :=
  LashofGenericRegularAmbient.FixedChart g attachingWindow

/-- All V/R/inverses/τ/L are produced from the SAME original g, before later D/A. -/
theorem exists_finite_attaching_factorization_cover [T2Space P] [CompactSpace P]
    (g : RegularFamily P collar Q) :
    ∃ (s : Finset P) (c : s → FixedChart g),
      (∀ j, (c j).center = j.val) ∧ (∀ p : P, ∃ j : s, p ∈ (c j).V) :=
  LashofGenericRegularAmbient.exists_finite_fixed_factorization_cover
    (by simp : Module.finrank ℝ Euclidean4 = 4) g attachingWindow
    isCompact_attaching attaching_subset_collar

end LashofGenericIndexOneFiniteCharts
