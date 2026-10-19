import Poincare4D.FiniteTowerOpenChild
import DifferentialGeometry.Topology.DirectLimit.Basic

/-! The actual infinite linear signed plumbing tower.  Removing only the
next attaching trace makes the successive pieces open in the following
piece. Every complete compact stage still enters the next open piece.
The resulting limit is the genuine sequential quotient, not a space with
a manifold, contraction or standardness assertion supplied as a field.
General branching and Casson-handle standardness are separate obligations. -/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.InfiniteActualTower

open Set Topology GlobalSelfPlumbing
open DifferentialGeometry.Topology

abbrev OpenStage (sign : ℕ → Bool) (n : ℕ) :=
  AdjunctionOffTrace.ParentAway (FiniteActualTower.Linear.attachingMap sign n)

theorem isOpen_openStage (sign : ℕ → Bool) (n : ℕ) :
    IsOpen (OpenStage sign n : Set (FiniteActualTower.Linear.Stage sign n)) :=
  (FiniteActualTower.Linear.isClosedEmbedding_attachingMap sign n).isClosed_range.isOpen_compl

theorem stage_step_mem_open (sign : ℕ → Bool) (n : ℕ)
    (x : FiniteActualTower.Linear.Stage sign n) :
    FiniteActualTower.Linear.step sign n x ∈
      (OpenStage sign (n + 1) : Set (FiniteActualTower.Linear.Stage sign (n + 1))) := by
  intro hx
  exact (disjoint_left.mp
    (FiniteActualTower.Linear.disjoint_next_attachment_previous_stage sign n)) hx ⟨x, rfl⟩

/-- The entire compact stage, including its current attaching locus,
lands in the following open piece. -/
def stageToOpen (sign : ℕ → Bool) (n : ℕ) :
    C(FiniteActualTower.Linear.Stage sign n, OpenStage sign (n + 1)) :=
  ⟨fun x => ⟨FiniteActualTower.Linear.step sign n x, stage_step_mem_open sign n x⟩,
    (FiniteActualTower.Linear.step sign n).continuous.subtype_mk _⟩

theorem stageToOpen_val (sign : ℕ → Bool) (n : ℕ)
    (x : FiniteActualTower.Linear.Stage sign n) :
    (stageToOpen sign n x).val = FiniteActualTower.Linear.step sign n x := rfl

def step (sign : ℕ → Bool) (n : ℕ) :
    C(OpenStage sign n, OpenStage sign (n + 1)) :=
  (stageToOpen sign n).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem step_val (sign : ℕ → Bool) (n : ℕ) (x : OpenStage sign n) :
    (step sign n x).val = FiniteActualTower.Linear.step sign n x.val := rfl

/-- Openness follows from the complete off-trace parent branch of the
actual quotient, and then restriction to the next open subspace. -/
theorem isOpenEmbedding_step (sign : ℕ → Bool) (n : ℕ) :
    IsOpenEmbedding (step sign n) := by
  apply IsOpenEmbedding.of_comp (step sign n)
    (isOpen_openStage sign (n + 1)).isOpenEmbedding_subtypeVal
  exact AdjunctionOffTrace.isOpenEmbedding_parentAwayMap
    (outerMark (sign (n + 1))) (FiniteActualTower.Linear.attachingMap sign n)
    (isClosedEmbedding_outerMark (sign (n + 1))).injective
    (FiniteActualTower.Linear.isClosedEmbedding_attachingMap sign n).isClosed_range

def system (sign : ℕ → Bool) : DifferentialGeometry.SeqSystem (fun n => ↥(OpenStage sign n)) :=
  DifferentialGeometry.SeqSystem.ofSucc (fun n => step sign n)
    (isOpenEmbedding_step sign)

theorem system_map_succ (sign : ℕ → Bool) (n : ℕ) (x : OpenStage sign n) :
    (system sign).map (Nat.le_succ n) x = step sign n x := by
  change DifferentialGeometry.SeqSystem.succMap (fun k => step sign k)
    (Nat.le_succ n) x = _
  rw [DifferentialGeometry.SeqSystem.succMap, Nat.leRecOn_succ (Nat.le_refl n), Nat.leRecOn_self]

abbrev Limit (sign : ℕ → Bool) := (system sign).Lim

instance instT2SpaceLimit (sign : ℕ → Bool) : T2Space (Limit sign) :=
  (system sign).t2Space

theorem incl_step (sign : ℕ → Bool) (n : ℕ) (x : OpenStage sign n) :
    (system sign).incl (n + 1) (step sign n x) = (system sign).incl n x := by
  rw [← system_map_succ]
  exact (system sign).incl_comp (Nat.le_succ n) x

/-- Actual inclusion of every complete compact stage in the infinite
space, using its proved inclusion in the following open piece. -/
def wholeInclusion (sign : ℕ → Bool) (n : ℕ) :
    C(FiniteActualTower.Linear.Stage sign n, Limit sign) :=
  (⟨(system sign).incl (n + 1), (system sign).continuous_incl (n + 1)⟩ :
    C(OpenStage sign (n + 1), Limit sign)).comp
    (stageToOpen sign n)

theorem wholeInclusion_restrict (sign : ℕ → Bool) (n : ℕ) (x : OpenStage sign n) :
    wholeInclusion sign n x.val = (system sign).incl n x :=
  incl_step sign n x

theorem wholeInclusion_step (sign : ℕ → Bool) (n : ℕ)
    (x : FiniteActualTower.Linear.Stage sign n) :
    wholeInclusion sign (n + 1) (FiniteActualTower.Linear.step sign n x) =
      wholeInclusion sign n x :=
  incl_step sign (n + 1) (stageToOpen sign n x)

theorem injective_wholeInclusion (sign : ℕ → Bool) (n : ℕ) :
    Function.Injective (wholeInclusion sign n) := by
  intro x y hxy
  have he := (system sign).incl_injective (n + 1) hxy
  exact (FiniteActualTower.Linear.isClosedEmbedding_step sign n).injective
    (congrArg Subtype.val he)

theorem isClosedEmbedding_wholeInclusion (sign : ℕ → Bool) (n : ℕ) :
    IsClosedEmbedding (wholeInclusion sign n) :=
  (wholeInclusion sign n).continuous.isClosedEmbedding (injective_wholeInclusion sign n)

theorem range_wholeInclusion_mono (sign : ℕ → Bool) (n : ℕ) :
    range (wholeInclusion sign n) ⊆ range (wholeInclusion sign (n + 1)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨FiniteActualTower.Linear.step sign n x, wholeInclusion_step sign n x⟩

theorem iUnion_range_wholeInclusion (sign : ℕ → Bool) :
    ⋃ n, range (wholeInclusion sign n) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨n, x, rfl⟩ := (system sign).exists_incl_eq z
  exact mem_iUnion.mpr ⟨n, x.val, wholeInclusion_restrict sign n x⟩

/-- Every compact subset really lies in one complete compact stage.
No compact exhaustion or finite-stage factorization is an input field. -/
theorem compact_subset_wholeInclusion (sign : ℕ → Bool)
    {K : Set (Limit sign)} (hK : IsCompact K) :
    ∃ n, K ⊆ range (wholeInclusion sign n) := by
  obtain ⟨n, hn⟩ := (system sign).compact_subset_range hK
  refine ⟨n, ?_⟩
  intro z hz
  obtain ⟨x, rfl⟩ := hn hz
  exact ⟨x.val, wholeInclusion_restrict sign n x⟩

end Poincare4D.InfiniteActualTower
