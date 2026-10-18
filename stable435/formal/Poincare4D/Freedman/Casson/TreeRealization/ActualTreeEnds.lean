import Poincare4D.Freedman.Casson.TreeRealization.ControlledEndExtension
import Poincare4D.BranchingData

/-! Apply geometric-control limits to the existing general finite-branching
signed LevelTree. A no-terminal-vertices tree has an actual infinite branch.
The geometric regions and complement map remain explicit obligations. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonGeometricControl
open Set Metric Topology
open FiniteBranchingPlumbingTower
universe u v

def parent (T : LevelTree) (n : ℕ) (i : Fin (T.width (n+1))) : Fin (T.width n) :=
  (T.children n i).1

abbrev End (T : LevelTree) := ShrinkingEnds.Branch (parent T)

def firstChildPath (T : LevelTree) (hT : ∀ n i, 0 < T.kinkCount n i) :
    ∀ n, Fin (T.width n)
  | 0 => rootVertex T
  | n+1 => (T.children n).symm ⟨firstChildPath T hT n,⟨0,hT n _⟩⟩

theorem firstChildPath_compatible (T : LevelTree)
    (hT : ∀ n i, 0 < T.kinkCount n i) (n : ℕ) :
    parent T n (firstChildPath T hT (n+1)) = firstChildPath T hT n := by
  simp only [firstChildPath,parent,Equiv.apply_symm_apply]

/-- Nonvacuity is constructed from the actual child incidence bijections. -/
def firstEnd (T : LevelTree) (hT : ∀ n i, 0 < T.kinkCount n i) : End T :=
  ⟨firstChildPath T hT,firstChildPath_compatible T hT⟩

variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]

abbrev ControlledRegions (T : LevelTree) (X : Type*) [MetricSpace X] :=
  ShrinkingEnds.Scheme X (parent T)

def realizeEnds (T : LevelTree) (S : ControlledRegions T X) : End T ≃ₜ S.limitSet :=
  S.homeomorph

theorem realized_cylinder (T : LevelTree) (S : ControlledRegions T X)
    (n : ℕ) (i : Fin (T.width n)) :
    (fun b : End T => (realizeEnds T S b : X)) ⁻¹' S.region n i =
      {b | b.val n = i} := by
  ext b
  exact S.point_mem_iff b n i

theorem limitSet_nonempty (T : LevelTree) (hT : ∀ n i, 0 < T.kinkCount n i)
    (S : ControlledRegions T X) : S.limitSet.Nonempty :=
  ⟨(realizeEnds T S (firstEnd T hT)).val,(realizeEnds T S (firstEnd T hT)).property⟩

/-- The whole-space conclusion needed after geometric control and the
compatible finite-stage comparison have actually been constructed.
The target tree is the original LevelTree; no linear-branch restriction occurs. -/
theorem exists_controlled_compactification [CompactSpace X]
    (T : LevelTree) (S : ControlledRegions T X) (R : ControlledRegions T Y)
    (hstrict : ∀ n i, S.region (n+1) i ⊆ interior (S.region n (parent T n i)))
    (d : (S.limitSetᶜ : Set X) ≃ₜ (R.limitSetᶜ : Set Y))
    (hmatch : ∀ (x : (S.limitSetᶜ : Set X)) n i,
      (d x : Y) ∈ R.region n i ↔ (x : X) ∈ S.region n i) :
    ∃ H : X ≃ₜ Y,
      (∀ x : (S.limitSetᶜ : Set X), H x = d x) ∧
      (∀ b : End T, H (S.point b) = R.point b) :=
  ⟨S.extensionHomeomorph R hstrict d hmatch,
    S.extensionHomeomorph_complement R hstrict d hmatch,
    S.extensionHomeomorph_end R hstrict d hmatch⟩

end Poincare4D.CassonGeometricControl
