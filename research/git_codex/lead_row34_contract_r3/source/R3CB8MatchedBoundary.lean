import R3CInhabit

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 400000
open Set Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (AnnulusCircle)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row34R3 (CollarChain)

variable {Q : LevelTree} {G : GeometricTower Q 3} {w : ℕ} (C : CollarChain G w)

/-- The bottom edge of the last old annulus is read on the boundary of the
last tower, transported by its literal composite embedding. -/
theorem lastBottom_mem (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    C.annulus (Fin.last w) a (z,0) ∈
      (C.stage (Fin.last w)).into.into '' physicalBoundary (C.stage (Fin.last w)).tree 3 := by
  cases w with
  | zero =>
    have e : Fin.last 0 = 0 := rfl
    rw [e,C.annulus_zero,((C.first_collar.annuli a).boundary_eq z).1]
    exact (C.first_collar.shadows.annuli a).bottom_mem z
  | succ j =>
    rw [← Fin.succ_last j,C.annulus_succ]
    obtain ⟨x,hx,he⟩ := (C.later (Fin.last j)).bottom_mem a z
    exact ⟨x,hx,(C.step_comp (Fin.last j) x).trans
      (congrArg (fun y => (C.stage (Fin.last j).castSucc).into.into y) he)⟩

/-- Canonical continuous lift of each bottom curve to its own last boundary.
The resulting marked curves are the only possible tops of a matched successor. -/
def lastBottom (a : PortIndex Q 3) :
    C(AnnulusCircle Q a,Stage (C.stage (Fin.last w)).tree 3) :=
  let I := (C.stage (Fin.last w)).into
  let E := I.embedding.toHomeomorph
  let A := (C.annulus (Fin.last w) a).comp ⟨fun z => (z,0),continuous_id.prodMk continuous_const⟩
  let L : C(AnnulusCircle Q a,range I.into) :=
    ⟨fun z => ⟨A z,(image_subset_range _ _) (lastBottom_mem C a z)⟩, A.continuous.subtype_mk _⟩
  (⟨E.symm,E.symm.continuous⟩ : C(range I.into, Stage (C.stage (Fin.last w)).tree 3)).comp L

theorem lastBottom_into (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    (C.stage (Fin.last w)).into.into (lastBottom C a z) = C.annulus (Fin.last w) a (z,0) := by
  let I := (C.stage (Fin.last w)).into
  let E := I.embedding.toHomeomorph
  let v : range I.into :=
    ⟨C.annulus (Fin.last w) a (z,0),(image_subset_range _ _) (lastBottom_mem C a z)⟩
  exact congrArg (fun y : range I.into => y.val) (E.apply_symm_apply v)

theorem lastBottom_boundary (a : PortIndex Q 3) (z : AnnulusCircle Q a) :
    lastBottom C a z ∈ physicalBoundary (C.stage (Fin.last w)).tree 3 := by
  obtain ⟨x,hx,he⟩ := lastBottom_mem C a z
  have h := (C.stage (Fin.last w)).into.embedding.injective ((lastBottom_into C a z).trans he.symm)
  exact h.symm ▸ hx

theorem matched_top_iff (a : PortIndex Q 3) (z : AnnulusCircle Q a)
    (y : Stage (C.stage (Fin.last w)).tree 3) :
    (C.stage (Fin.last w)).into.into y = C.annulus (Fin.last w) a (z,0) ↔ y = lastBottom C a z := by
  rw [← lastBottom_into C a z]
  exact (C.stage (Fin.last w)).into.embedding.injective.eq_iff

end Poincare4D.Row34R31
