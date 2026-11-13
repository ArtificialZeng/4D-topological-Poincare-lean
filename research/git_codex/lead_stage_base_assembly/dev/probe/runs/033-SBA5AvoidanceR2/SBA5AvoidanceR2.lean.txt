import SBA5IncidenceR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (blockIn)
open SmoothStageLead SSLeafCarrier
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (H : Halves s)

theorem child_off_seams {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε) (hi : 0 < q.1.im) :
    blockIn T m (s.d+1) s.hd s.w (H.C.G q) ∉ seamLocus T m := by
  apply block_off_seams s.hd s.w (H.C.G q)
  · exact child_ne_mark _ H.C (model_child s H hq hi) hi
  · exact child_ne_attach _ H.C (model_child s H hq hi)

theorem parent_off_seams {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε) (hi : q.1.im ≤ 0)
    (hc : q ∉ seamModelCore s.delta) :
    blockIn T m s.d (le_of_lt s.hd) s.parent (H.P.G q) ∉ seamLocus T m := by
  apply block_off_seams (le_of_lt s.hd) s.parent (H.P.G q)
  · exact H.P.off_outer q ⟨hq,hi⟩
  · intro count k a he
    exact hc (H.P.off_tubes q ⟨hq,hi⟩ count k a he).2

theorem glued_off_seams {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε)
    (hs : glued s H q ∈ seamLocus T m) : q ∈ seamModelCore s.delta := by
  by_contra hc
  by_cases hi : q.1.im ≤ 0
  · rw [glued_parent_eq s H hi] at hs
    exact parent_off_seams s H hq hi hc hs
  · have hs' : blockIn T m (s.d+1) s.hd s.w (H.C.G q) ∈ seamLocus T m := by
      simpa only [glued,ite_eq_right hi] using hs
    exact child_off_seams s H hq (lt_of_not_ge hi) hs'

theorem glued_off_others {q : Ambient} (hq : q ∈ seamModel s.delta H.P.ε)
    (t : SeamIndex T m) (ht : t ≠ s) : glued s H q ∉ closedSeam T m t := by
  intro hx
  have hc := glued_off_seams s H hq (mem_iUnion.mpr ⟨t,hx⟩)
  obtain ⟨a,_,_,ha⟩ := glued_seam s H hq hc.1 hc.2
  exact disjoint_left.mp (disjoint_closedSeam T m s t (Ne.symm ht)) ⟨a,ha.symm⟩ hx
end Poincare4D.SBA5.R2
