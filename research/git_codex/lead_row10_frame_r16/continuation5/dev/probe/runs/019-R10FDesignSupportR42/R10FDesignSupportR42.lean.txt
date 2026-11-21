import R10FClosedDesignR42
import IdealStepThree

/-! The accepted ideal model bounds the representatives of the disks and
hole frontiers away from the protected collar. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.R10F.R42

open IdealDesign IdealHandleModel ActualAlphaDesign JointAssociation JointAssociationR4
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (SBDefiningData)

def innerCore : Set Handle := {z | ‖z.val.1‖ ≤ 3}

theorem innerCore_closed : IsClosed innerCore :=
  isClosed_le (continuous_subtype_val.fst.norm) continuous_const

theorem protected_not_inner {z : Handle} (h : z ∈ protectedCollar) : z ∉ innerCore := by
  intro hc
  change 7/2 ≤ ‖z.val.1‖ at h
  change ‖z.val.1‖ ≤ 3 at hc
  linarith

theorem modelHole_in_core (S : CantorTreeCode) (j : HoleIndex S) :
    modelHole S j ⊆ innerCore := by
  cases j with
  | none => exact fun _ hx => hx.1
  | some j =>
    rintro z ⟨X,hX,rfl⟩
    exact (closedHole_subset_coreU j.1 j.2.val hX).2.le

theorem modelHole_frontier_in_core (S : CantorTreeCode) (j : HoleIndex S) :
    frontier (modelHole S j) ⊆ innerCore :=
  frontier_subset_closure.trans (closure_minimal (modelHole_in_core S j) innerCore_closed)

theorem modelDisk_in_core {S : CantorTreeCode}
    {θ : Word → List Step → ℝ × ℝ → ℝ} (hA : AdmissibleDesign (pathDesignOf S) θ)
    (j : DiskIndex S) : modelDisk θ j ⊆ innerCore := by
  obtain ⟨_,hne,ρ,ε,κ,W,hρ,hF,_⟩ := hA
  rintro z ⟨X,hX,rfl⟩
  exact (placedDisk_subset_coreU hne hρ hF j.2.property hX).2.le

theorem designWhGen_core {S : CantorTreeCode} {a b : designCarrier S}
    (h : designWhGen S a b) : a.val ∈ innerCore ∧ b.val ∈ innerCore := by
  obtain ⟨X,Y,hXY,hX,hY⟩ := h
  obtain ⟨e,p,_,_,hx,hy⟩ := hXY 0
  rw [hX,hY]
  exact ⟨(piece4_subset_coreU e p hx).2.le, (piece4_subset_coreU e p hy).2.le⟩

theorem protected_design_singleton {S : CantorTreeCode} {a b : designCarrier S}
    (ha : a.val ∈ protectedCollar) (h : designProjection S a = designProjection S b) : a = b := by
  have hgen := Quot.eqvGen_exact h
  have step : ∀ x y : designCarrier S, designWhGen S x y → (x = a ↔ y = a) := by
    intro x y hxy
    obtain ⟨hx,hy⟩ := designWhGen_core hxy
    exact ⟨fun e => (protected_not_inner ha (e ▸ hx)).elim,
      fun e => (protected_not_inner ha (e ▸ hy)).elim⟩
  have propagate : ∀ x y : designCarrier S,
      Relation.EqvGen (designWhGen S) x y → (x = a ↔ y = a) := by
    intro x y hxy
    induction hxy with
    | rel _ _ h => exact step _ _ h
    | refl _ => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h h' => exact h.trans h'
  exact ((propagate _ _ hgen).mp rfl).symm

section OnMeeting

variable {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

theorem collar_avoids_core_image (u : ThreadingContract.OpenCollar T M.B.cut)
    (U : Set Handle) (hU : U ⊆ innerCore) :
    M.B.collar u ∉ M.g '' designSubset O.readout U := by
  rintro ⟨_, ⟨a,ha,rfl⟩,he⟩
  have hp := M.g_embedding.injective ((M.collar_lift u).trans he.symm)
  have hsame := protected_design_singleton (M.collar_protected u) hp
  exact protected_not_inner (M.collar_protected u) (hsame.symm ▸ hU ha)

theorem collar_avoids_gapFrontier (u : ThreadingContract.OpenCollar T M.B.cut)
    (j : ConnectedComponents M.B.Unexplored) :
    M.B.collar u ∉ frontier (gapForR4 M.B j) := by
  obtain ⟨i,rfl⟩ := M.gapIndex.surjective j
  rw [← M.gap_frontier]
  exact collar_avoids_core_image M u _ (modelHole_frontier_in_core O.readout i)

theorem collar_avoids_disk (u : ThreadingContract.OpenCollar T M.B.cut) (n : ℕ) :
    M.B.collar u ∉ range (M.B.disk n) := by
  rintro ⟨z,hz⟩
  have hr : M.diskParam n z ∈ designSubset O.readout (modelDisk M.θ (M.diskIndex n)) := by
    rw [← M.diskParam_range]
    exact mem_range_self z
  apply collar_avoids_core_image M u _ (modelDisk_in_core M.admissible (M.diskIndex n))
  exact ⟨_,hr,(M.disk_transport n z).trans hz⟩

end OnMeeting
end Poincare4D.R10F.R42
