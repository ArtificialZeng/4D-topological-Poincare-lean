import Submission.P4D.Port436
import Submission.P4D.EmptySpatialGermExt

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The zero stage of spatial exhaustion: actual regular and formal
representatives on the empty OPEN spatial domain, with the full parameter
spaces retained. No global regular family is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Topology Poincare4D
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms

namespace LashofEmptySpatialInitialization

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q]

/-- This family has the actual empty spatial domain; P is arbitrary. -/
def emptyRegularFamily :
    LashofHandleContract.RegularFamily P (⊥ : TopologicalSpace.Opens M) Q where
  eval := ⟨fun z => False.elim z.2.property,
    continuous_iff_continuousAt.mpr (fun z => False.elim z.2.property)⟩
  regular := fun z => False.elim z.2.property

def emptyRegularRepresentative : LashofRegularGerms.Representative P M Q ∅ :=
  ⟨⊥, empty_subset _, emptyRegularFamily⟩

@[simp] theorem emptyRegularRepresentative_domain :
    (emptyRegularRepresentative (P := P) (M := M) (Q := Q)).domain = ⊥ := rfl

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [ChartedSpace E M] [ChartedSpace E Q] [TopologicalSpace.MetrizableSpace M]

/-- An actual ambient tangent bundle-map representative for the WHOLE interval. -/
def emptyIntervalFormalRepresentative :
    FormalRepresentative (E := E) unitInterval M Q ∅ :=
  regularDifferentialRepresentative (E := E)
    (emptyRegularRepresentative (P := unitInterval))

@[simp] theorem emptyIntervalFormalRepresentative_domain :
    (emptyIntervalFormalRepresentative (E := E) (M := M) (Q := Q)).domain = ⊥ := rfl

/-- Initialization for the original finite extension consumer. Equality at
the empty carrier is germ equality, not equality of global representatives. -/
theorem exists_empty_spatial_initialization
    (φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q univ) :
    ∃ (f₀ : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q ∅)
      (H₀ : FormalRepresentative (E := E) unitInterval M Q ∅),
      f₀.domain = ⊥ ∧ H₀.domain = ⊥ ∧
      germ (H₀.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
        germ (regularDifferentialRepresentative (E := E) f₀) ∧
      germ (H₀.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
        germ (restrictRepresentative (empty_subset univ) φ) := by
  refine ⟨emptyRegularRepresentative, emptyIntervalFormalRepresentative, rfl, rfl, ?_, ?_⟩
  · exact LashofEmptySpatialGermExt.formal_germ_empty_ext _ _
  · exact LashofEmptySpatialGermExt.formal_germ_empty_ext _ _

end LashofEmptySpatialInitialization

#print axioms LashofEmptySpatialInitialization.emptyRegularFamily
#print axioms LashofEmptySpatialInitialization.emptyRegularRepresentative
#print axioms LashofEmptySpatialInitialization.emptyRegularRepresentative_domain
#print axioms LashofEmptySpatialInitialization.emptyIntervalFormalRepresentative
#print axioms LashofEmptySpatialInitialization.emptyIntervalFormalRepresentative_domain
#print axioms LashofEmptySpatialInitialization.exists_empty_spatial_initialization
