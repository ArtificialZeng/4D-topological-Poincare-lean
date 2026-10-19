import Poincare4D.BranchingAtlas
import DifferentialGeometry.Topology.DirectLimit.Basic

/-! The actual infinite finite-level branching plumbing tower.  Removing only the
next attaching trace makes the successive pieces open in the following
piece. Every complete compact stage still enters the next open piece.
The resulting limit is the genuine sequential quotient, not a space with
a manifold, contraction or standardness assertion supplied as a field.
Casson-handle framing and standardness remain separate obligations. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.InfiniteBranchingPlumbingTower

open Set Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree)
open DifferentialGeometry.Topology

theorem isClosedEmbedding_markedAttachingMap (T:LevelTree) (n:ℕ) :
    IsClosedEmbedding (FiniteBranchingPlumbingTower.markedAttachingMap T n) :=
  (FiniteBranchingPlumbingTower.markedAttachingMap T n).continuous.isClosedEmbedding
    (FiniteBranchingPlumbingTower.injective_markedAttachingMap T n)

abbrev OpenStage (T:LevelTree) (n : ℕ) :=
  AdjunctionOffTrace.ParentAway (FiniteBranchingPlumbingTower.markedAttachingMap T n)

theorem isOpen_openStage (T:LevelTree) (n : ℕ) :
    IsOpen (OpenStage T n : Set (FiniteBranchingPlumbingTower.Stage T n)) :=
  (isClosedEmbedding_markedAttachingMap T n).isClosed_range.isOpen_compl

theorem stage_step_mem_open (T:LevelTree) (n : ℕ)
    (x : FiniteBranchingPlumbingTower.Stage T n) :
    FiniteBranchingPlumbingTower.step T n x ∈
      (OpenStage T (n + 1) : Set (FiniteBranchingPlumbingTower.Stage T (n + 1))) := by
  intro hx
  exact (disjoint_left.mp
    (FiniteBranchingPlumbingTower.disjoint_next_attachment_previous_stage T n)) hx ⟨x, rfl⟩

/-- The entire compact stage, including its current attaching locus,
lands in the following open piece. -/
def stageToOpen (T:LevelTree) (n : ℕ) :
    C(FiniteBranchingPlumbingTower.Stage T n, OpenStage T (n + 1)) :=
  ⟨fun x => ⟨FiniteBranchingPlumbingTower.step T n x, stage_step_mem_open T n x⟩,
    (FiniteBranchingPlumbingTower.step T n).continuous.subtype_mk _⟩

theorem stageToOpen_val (T:LevelTree) (n : ℕ)
    (x : FiniteBranchingPlumbingTower.Stage T n) :
    (stageToOpen T n x).val = FiniteBranchingPlumbingTower.step T n x := rfl

def step (T:LevelTree) (n : ℕ) :
    C(OpenStage T n, OpenStage T (n + 1)) :=
  (stageToOpen T n).comp ⟨Subtype.val, continuous_subtype_val⟩

theorem step_val (T:LevelTree) (n : ℕ) (x : OpenStage T n) :
    (step T n x).val = FiniteBranchingPlumbingTower.step T n x.val := rfl

/-- Openness follows from the complete off-trace parent branch of the
actual quotient, and then restriction to the next open subspace. -/
theorem isOpenEmbedding_step (T:LevelTree) (n : ℕ) :
    IsOpenEmbedding (step T n) := by
  apply IsOpenEmbedding.of_comp (step T n)
    (isOpen_openStage T (n + 1)).isOpenEmbedding_subtypeVal
  exact AdjunctionOffTrace.isOpenEmbedding_parentAwayMap
    (FiniteKinkMarkedAttachment.childMark (FiniteBranchingPlumbingTower.childSign T n)) (FiniteBranchingPlumbingTower.markedAttachingMap T n)
    (FiniteKinkMarkedAttachment.injective_childMark (FiniteBranchingPlumbingTower.childSign T n))
    (isClosedEmbedding_markedAttachingMap T n).isClosed_range

def system (T:LevelTree) : DifferentialGeometry.SeqSystem (fun n => ↥(OpenStage T n)) :=
  DifferentialGeometry.SeqSystem.ofSucc (fun n => step T n)
    (isOpenEmbedding_step T)

theorem system_map_succ (T:LevelTree) (n : ℕ) (x : OpenStage T n) :
    (system T).map (Nat.le_succ n) x = step T n x := by
  change DifferentialGeometry.SeqSystem.succMap (fun k => step T k)
    (Nat.le_succ n) x = _
  rw [DifferentialGeometry.SeqSystem.succMap, Nat.leRecOn_succ (Nat.le_refl n), Nat.leRecOn_self]

abbrev Limit (T:LevelTree) := (system T).Lim

instance instT2SpaceLimit (T:LevelTree) : T2Space (Limit T) :=
  (system T).t2Space

theorem incl_step (T:LevelTree) (n : ℕ) (x : OpenStage T n) :
    (system T).incl (n + 1) (step T n x) = (system T).incl n x := by
  rw [← system_map_succ]
  exact (system T).incl_comp (Nat.le_succ n) x

/-- Actual inclusion of every complete compact stage in the infinite
space, using its proved inclusion in the following open piece. -/
def wholeInclusion (T:LevelTree) (n : ℕ) :
    C(FiniteBranchingPlumbingTower.Stage T n, Limit T) :=
  (⟨(system T).incl (n + 1), (system T).continuous_incl (n + 1)⟩ :
    C(OpenStage T (n + 1), Limit T)).comp
    (stageToOpen T n)

theorem wholeInclusion_restrict (T:LevelTree) (n : ℕ) (x : OpenStage T n) :
    wholeInclusion T n x.val = (system T).incl n x :=
  incl_step T n x

theorem wholeInclusion_step (T:LevelTree) (n : ℕ)
    (x : FiniteBranchingPlumbingTower.Stage T n) :
    wholeInclusion T (n + 1) (FiniteBranchingPlumbingTower.step T n x) =
      wholeInclusion T n x :=
  incl_step T (n + 1) (stageToOpen T n x)

theorem injective_wholeInclusion (T:LevelTree) (n : ℕ) :
    Function.Injective (wholeInclusion T n) := by
  intro x y hxy
  have he := (system T).incl_injective (n + 1) hxy
  exact (FiniteBranchingPlumbingTower.isClosedEmbedding_step T n).injective
    (congrArg Subtype.val he)

theorem isClosedEmbedding_wholeInclusion (T:LevelTree) (n : ℕ) :
    IsClosedEmbedding (wholeInclusion T n) :=
  (wholeInclusion T n).continuous.isClosedEmbedding (injective_wholeInclusion T n)

theorem range_wholeInclusion_mono (T:LevelTree) (n : ℕ) :
    range (wholeInclusion T n) ⊆ range (wholeInclusion T (n + 1)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨FiniteBranchingPlumbingTower.step T n x, wholeInclusion_step T n x⟩

theorem iUnion_range_wholeInclusion (T:LevelTree) :
    ⋃ n, range (wholeInclusion T n) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨n, x, rfl⟩ := (system T).exists_incl_eq z
  exact mem_iUnion.mpr ⟨n, x.val, wholeInclusion_restrict T n x⟩

/-- Every compact subset really lies in one complete compact stage.
No compact exhaustion or finite-stage factorization is an input field. -/
theorem compact_subset_wholeInclusion (T:LevelTree)
    {K : Set (Limit T)} (hK : IsCompact K) :
    ∃ n, K ⊆ range (wholeInclusion T n) := by
  obtain ⟨n, hn⟩ := (system T).compact_subset_range hK
  refine ⟨n, ?_⟩
  intro z hz
  obtain ⟨x, rfl⟩ := hn hz
  exact ⟨x.val, wholeInclusion_restrict T n x⟩

end Poincare4D.InfiniteBranchingPlumbingTower
