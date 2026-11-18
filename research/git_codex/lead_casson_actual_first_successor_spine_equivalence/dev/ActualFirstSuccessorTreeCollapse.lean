import ActualFirstSuccessorComposite
import Poincare4D.ParametricAdjunction

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualMitosis
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex)

section Intervals
variable {W X : Type*} [TopologicalSpace W] [TopologicalSpace X]
  (f : C(W,X))

abbrev IntervalAttachment :=
  AdjunctionSpace (fun w : W => (w,(1 : I))) f

def attachedIntervalTime (u r : I) : I :=
  ⟨(1-(u:ℝ))*(r:ℝ)+(u:ℝ),
    add_nonneg (mul_nonneg (sub_nonneg.mpr u.2.2) r.2.1) u.2.1, by
      have h := mul_le_of_le_one_right (sub_nonneg.mpr u.2.2) r.2.2
      linarith⟩

theorem continuous_attachedIntervalTime :
    Continuous (fun p : I × I => attachedIntervalTime p.1 p.2) := by
  apply Continuous.subtype_mk
  fun_prop

@[simp] theorem attachedIntervalTime_tip (u : I) : attachedIntervalTime u 1 = 1 := by
  apply Subtype.ext
  change (1-(u:ℝ))*1+u = 1
  ring

@[simp] theorem attachedIntervalTime_zero (r : I) : attachedIntervalTime 0 r = r := by
  apply Subtype.ext
  change (1-0)*(r:ℝ)+0 = r
  ring

@[simp] theorem attachedIntervalTime_one (r : I) : attachedIntervalTime 1 r = 1 := by
  apply Subtype.ext
  change (1-1)*(r:ℝ)+1 = 1
  ring

def intervalAttachmentIn : C(X,IntervalAttachment f) :=
  ⟨adjunctionLower (i := fun w : W => (w,(1:I))) f,continuous_adjunctionLower _ _⟩

def intervalAttachmentRetract : C(IntervalAttachment f,X) :=
  ⟨Quot.lift (Sum.elim (fun p : W × I => f p.1) id) (by
      rintro _ _ ⟨a,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> rfl),
    continuous_adjunction_lift _ _ _ ((f.continuous.comp continuous_fst).sumElim continuous_id)⟩

def intervalAttachmentMotion : C(I × IntervalAttachment f,IntervalAttachment f) :=
  ParametricAdjunction.desc (fun w : W => (w,(1 : I))) f
    ⟨fun p => adjunctionCell (fun w : W => (w,(1 : I))) f
      (p.2.1,attachedIntervalTime p.1 p.2.2),
      (continuous_adjunctionCell _ _).comp ((continuous_fst.comp continuous_snd).prodMk
        (continuous_attachedIntervalTime.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
    ((intervalAttachmentIn f).comp ContinuousMap.snd)
    (fun u w => by
      change adjunctionCell (fun w : W => (w,(1 : I))) f (w,attachedIntervalTime u 1) =
        intervalAttachmentIn f (f w)
      rw [attachedIntervalTime_tip]
      exact adjunction_coherence (fun w : W => (w,(1 : I))) f w)

def intervalAttachmentCollapse :
    (ContinuousMap.id (IntervalAttachment f)).Homotopy
      ((intervalAttachmentIn f).comp (intervalAttachmentRetract f)) where
  toFun := intervalAttachmentMotion f
  continuous_toFun := (intervalAttachmentMotion f).continuous
  map_zero_left p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with ⟨w,t⟩ | p
      · change adjunctionCell (fun w : W => (w,(1 : I))) f (w,attachedIntervalTime 0 t) = _
        rw [attachedIntervalTime_zero]
        rfl
      · rfl
  map_one_left p := by
    induction p using Quot.ind with
    | mk p =>
      rcases p with ⟨w,t⟩ | p
      · change adjunctionCell (fun w : W => (w,(1 : I))) f (w,attachedIntervalTime 1 t) =
          intervalAttachmentIn f (f w)
        rw [attachedIntervalTime_one]
        exact adjunction_coherence (fun w : W => (w,(1 : I))) f w
      · rfl

theorem intervalAttachmentCollapse_fixed (u : I) (p : X) :
    intervalAttachmentCollapse f (u,intervalAttachmentIn f p) =
      intervalAttachmentIn f p := rfl

def intervalAttachmentEquiv : IntervalAttachment f ≃ₕ X where
  toFun := intervalAttachmentRetract f
  invFun := intervalAttachmentIn f
  left_inv := ⟨(intervalAttachmentCollapse f).symm⟩
  right_inv := by
    have he : (intervalAttachmentRetract f).comp (intervalAttachmentIn f) =
        ContinuousMap.id X := ContinuousMap.ext fun _ => rfl
    rw [he]

end Intervals

variable (T : LevelTree) (v : Vertex T 6)

theorem firstParentBackbone_contractible : ContractibleSpace (ParentBackbone T v) :=
  (convex_Icc (𝕜 := ℝ) 0 (4 * (T.kinkCount 6 v : ℝ) + 1)).contractibleSpace
    ⟨0,le_rfl,by positivity⟩

theorem firstParentTree_contractible : ContractibleSpace (FirstParentTree T v) := by
  let _ := firstParentBackbone_contractible T v
  let foot : C(BranchVertex T v 1,ParentBackbone T v) :=
    ⟨firstBranchFoot T v,continuous_of_discreteTopology⟩
  let exit : C(BranchVertex T v 1,FirstParentComb T v) :=
    ⟨firstCombExit T v,continuous_of_discreteTopology⟩
  exact ((intervalAttachmentEquiv exit).trans (intervalAttachmentEquiv foot)).contractibleSpace

def firstTreeLeaves : C(BranchVertex T v 1,FirstParentTree T v) :=
  ⟨firstParentTreeLeaf T v,continuous_of_discreteTopology⟩

/-- The actual connecting tree, including every physical child collar,
with its free graph-end points still distinct. -/
abbrev FirstConnectingTree :=
  IntervalAttachment (firstTreeLeaves T v)

def firstConnectingTreeTip (w : BranchVertex T v 1) : FirstConnectingTree T v :=
  adjunctionCell (fun w : BranchVertex T v 1 => (w,(1 : I))) (firstTreeLeaves T v) (w,0)

theorem firstConnectingTree_contractible : ContractibleSpace (FirstConnectingTree T v) := by
  let _ := firstParentTree_contractible T v
  exact (intervalAttachmentEquiv (firstTreeLeaves T v)).contractibleSpace

end Poincare4D.ActualMitosis
