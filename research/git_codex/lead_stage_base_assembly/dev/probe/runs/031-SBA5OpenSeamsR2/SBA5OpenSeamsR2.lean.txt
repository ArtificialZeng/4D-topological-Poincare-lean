import SBA5BaseR2
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
namespace Poincare4D.SBA5.R2
open GlobalSelfPlumbing (normalRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex childCount)
open PlacementContractR3 (Stage blockIn openSeams physicalBoundary)
open SmoothStageLead SSLeafCarrier

theorem dependent_apply {α : Sort*} {β : α → Sort*} {γ : Sort*}
    (F : ∀ a, β a → γ) {a b : α} (h : a = b) (x : β a) : F a x = F b (h ▸ x) := by
  cases h
  rfl

theorem dependent_cast_cancel {α : Sort*} {β : α → Sort*} {a b : α}
    (h : a = b) (x : β b) : h ▸ (h.symm ▸ x) = x := by
  cases h
  rfl

theorem openSeams_iff {T : LevelTree} {m : ℕ} (x : Stage T m) :
    x ∈ openSeams T m ↔ ∃ (s : SeamIndex T m) (a : FiniteKinkPorts.OuterTorus s.count),
      ‖(a.2 : ℂ)‖ < normalRadius ∧ x = s.childMark a := by
  constructor
  · intro hx
    obtain ⟨d,hx⟩ := mem_iUnion.mp hx
    obtain ⟨a,b,rfl⟩ := mem_iUnion.mp hx
    obtain ⟨w,rfl⟩ := (T.children d.val).surjective a
    let s : SeamIndex T m := ⟨d.val,d.isLt,w⟩
    have hb : childCount T d.val (T.children d.val w) = s.count := by
      simp [childCount,s,SeamIndex.count]
    let b' : PlacementContractR3.OpenTorus s.count := hb ▸ b
    refine ⟨s,PlacementContractR3.fullParameter _ b',mem_ball_zero_iff.mp b'.2.property,?_⟩
    rw [childMark_eq_parentMark T m]
    let F : (N : ℕ) → PlacementContractR3.OpenTorus N → Stage T m := fun N z =>
      blockIn T m d.val (le_of_lt d.isLt) (T.children d.val w).1
        (CoreFramedTubeBridge.explicitAttachMap (T.sign d.val (T.children d.val w).1)
          (fun _ => N) (T.children d.val w).2 (PlacementContractR3.fullParameter N z))
    exact dependent_apply F hb b
  · rintro ⟨s,a,hn,rfl⟩
    let b : PlacementContractR3.OpenTorus s.count := (a.1,⟨a.2.val,mem_ball_zero_iff.mpr hn⟩)
    have hab : PlacementContractR3.fullParameter s.count b = a := rfl
    rw [← hab,childMark_eq_parentMark T m]
    let port := T.children s.d s.w
    have hN : childCount T s.d port = s.count := by simp [childCount,port,SeamIndex.count]
    let b' : PlacementContractR3.OpenTorus (childCount T s.d port) := hN.symm ▸ b
    refine mem_iUnion.mpr ⟨⟨s.d,s.hd⟩,mem_iUnion.mpr ⟨port,b',?_⟩⟩
    let F : (N : ℕ) → PlacementContractR3.OpenTorus N → Stage T m := fun N z =>
      blockIn T m s.d (le_of_lt s.hd) s.parent
        (CoreFramedTubeBridge.explicitAttachMap (T.sign s.d s.parent)
          (fun _ => N) s.port (PlacementContractR3.fullParameter N z))
    have hcast : hN ▸ b' = b := dependent_cast_cancel (β := fun N => PlacementContractR3.OpenTorus N) hN b
    change F (childCount T s.d port) b' = F s.count b
    exact (dependent_apply F hN b').trans (congrArg (F s.count) hcast)

theorem childMark_injective {T : LevelTree} {m : ℕ} (s : SeamIndex T m) : Function.Injective s.childMark :=
  (blockIn_injective T m (s.d+1) s.hd s.w).comp
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark (T.sign (s.d+1) s.w)).injective

theorem childMark_openSeam_iff {T : LevelTree} {m : ℕ} (s : SeamIndex T m)
    (a : FiniteKinkPorts.OuterTorus s.count) :
    s.childMark a ∈ openSeams T m ↔ ‖(a.2 : ℂ)‖ < normalRadius := by
  rw [openSeams_iff]
  constructor
  · rintro ⟨t,b,hb,he⟩
    have hst : s = t := by
      by_contra hst
      exact disjoint_left.mp (disjoint_closedSeam T m s t hst) ⟨a,rfl⟩ ⟨b,he.symm⟩
    subst t
    have hab := childMark_injective s he
    subst b
    exact hb
  · intro ha
    exact ⟨s,a,ha,rfl⟩

theorem childMark_boundary_iff {T : LevelTree} {m : ℕ} (s : SeamIndex T m)
    (a : FiniteKinkPorts.OuterTorus s.count) :
    s.childMark a ∈ physicalBoundary T m ↔ ‖(a.2 : ℂ)‖ = normalRadius := by
  have hb : s.childMark a ∈ PlacementContractR3.blockBoundary T m :=
    BaseR2.seam_subset_boundary T m (mem_iUnion.mpr ⟨s,a,rfl⟩)
  have hle : ‖(a.2 : ℂ)‖ ≤ normalRadius := mem_closedBall_zero_iff.mp a.2.property
  change (_ ∧ _) ↔ _
  rw [and_iff_right hb,childMark_openSeam_iff]
  exact ⟨fun h => le_antisymm hle (not_lt.mp h),fun h => not_lt_of_ge h.ge⟩
end Poincare4D.SBA5.R2
