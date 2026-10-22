import PlumbingCollisionTarget
import LocalDiffeomorphRoom
import GlobalPlumbingConsumers

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPlumbingCollisionClassification
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

variable {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}

def branchRelative (x : ℂ) (p : Ambient) : Ambient := (p.1-x,p.2)

theorem plumbing_step_equal (G : CompatiblePlumbingData d S P) {p q : Ambient}
    (hp : p.2∈ball (0:ℂ) G.rho) (hq : q.2∈ball (0:ℂ) G.rho)
    (hstep : originalPlumbingStep G p q) : G.H p=G.H q := by
  obtain ⟨i,hu,hv,he⟩ := hstep
  have hl := G.left_matches i (p.1-i.val.val.1) hu p.2 hp
  have hr := G.right_matches i (q.1-i.val.val.2) hv q.2 hq
  have hlc : i.val.val.1+(p.1-i.val.val.1)=p.1 := by abel
  have hrc : i.val.val.2+(q.1-i.val.val.2)=q.1 := by abel
  simpa only [hlc,hrc,Prod.mk.eta] using
    hl.trans ((G.actual_transition i _).trans ((congrArg
      (fun a : Ambient=>H1 (P.normal_form i) ((G.jets.right i).change.Lambda a)) he).symm.trans hr.symm))

def leftCollisionRoom (G : CompatiblePlumbingData d S P) (i : P.representatives) : Set Ambient :=
  {p | p.1-i.val.val.1∈ball (0:ℂ) G.delta ∧ p.2∈ball (0:ℂ) G.rho ∧
    (G.jets.left i).change.Lambda (branchRelative i.val.val.1 p)∈(P.normal_form i).chart.target}
def rightCollisionRoom (G : CompatiblePlumbingData d S P) (i : P.representatives) : Set Ambient :=
  {p | p.1-i.val.val.2∈ball (0:ℂ) G.delta ∧ p.2∈ball (0:ℂ) G.rho ∧
    ((G.jets.right i).change.Lambda (branchRelative i.val.val.2 p)).swap∈(P.normal_form i).chart.target}

theorem left_collision_room_open (G : CompatiblePlumbingData d S P) (i : P.representatives) :
    IsOpen (leftCollisionRoom G i) := by
  apply IsOpen.inter (isOpen_ball.preimage (by fun_prop))
  apply IsOpen.inter (isOpen_ball.preimage continuous_snd)
  exact (P.normal_form i).chart.open_target.preimage
    ((G.jets.left i).change.Lambda.continuous.comp (by unfold branchRelative; fun_prop))

theorem right_collision_room_open (G : CompatiblePlumbingData d S P) (i : P.representatives) :
    IsOpen (rightCollisionRoom G i) := by
  apply IsOpen.inter (isOpen_ball.preimage (by fun_prop))
  apply IsOpen.inter (isOpen_ball.preimage continuous_snd)
  exact (P.normal_form i).chart.open_target.preimage
    (continuous_swap.comp ((G.jets.right i).change.Lambda.continuous.comp (by unfold branchRelative; fun_prop)))

theorem left_collision_room_center (G : CompatiblePlumbingData d S P) (i : P.representatives) :
    (i.val.val.1,0)∈leftCollisionRoom G i := by
  refine ⟨by simpa using (mem_ball_self G.delta_pos : (0:ℂ)∈ball (0:ℂ) G.delta),mem_ball_self G.rho_pos,?_⟩
  have h0 := (P.normal_form i).left_target 0 (mem_ball_self (P.normal_form i).radius_pos)
  simp only [branchRelative,sub_self]
  change (G.jets.left i).change.Lambda (0:Ambient)∈(P.normal_form i).chart.target
  rw [map_zero]
  exact h0

theorem right_collision_room_center (G : CompatiblePlumbingData d S P) (i : P.representatives) :
    (i.val.val.2,0)∈rightCollisionRoom G i := by
  refine ⟨by simpa using (mem_ball_self G.delta_pos : (0:ℂ)∈ball (0:ℂ) G.delta),mem_ball_self G.rho_pos,?_⟩
  have h0 := (P.normal_form i).left_target 0 (mem_ball_self (P.normal_form i).radius_pos)
  simp only [branchRelative,sub_self]
  change ((G.jets.right i).change.Lambda (0:Ambient)).swap∈(P.normal_form i).chart.target
  rw [map_zero]
  exact h0

/-- Injection is used ONLY with both actual transformed coordinates in target. -/
theorem local_collision_iff (G : CompatiblePlumbingData d S P) (i : P.representatives)
    {p q : Ambient} (hp : p∈leftCollisionRoom G i) (hq : q∈rightCollisionRoom G i) :
    G.H p=G.H q ↔ originalPlumbingStep G p q := by
  refine ⟨?_,plumbing_step_equal G hp.2.1 hq.2.1⟩
  intro he
  refine ⟨i,hp.1,hq.1,?_⟩
  have hl := G.left_matches i (p.1-i.val.val.1) hp.1 p.2 hp.2.1
  have hr := G.right_matches i (q.1-i.val.val.2) hq.1 q.2 hq.2.1
  have hlc : i.val.val.1+(p.1-i.val.val.1)=p.1 := by abel
  have hrc : i.val.val.2+(q.1-i.val.val.2)=q.1 := by abel
  have hv : (P.normal_form i).chart.symm ((G.jets.left i).change.Lambda (branchRelative i.val.val.1 p))=
      (P.normal_form i).chart.symm (((G.jets.right i).change.Lambda (branchRelative i.val.val.2 q)).swap) := by
    have hll : G.H p=H0 (P.normal_form i) ((G.jets.left i).change.Lambda (branchRelative i.val.val.1 p)) := by
      simpa only [hlc,Prod.mk.eta,branchRelative] using! hl
    have hrr : G.H q=H1 (P.normal_form i) ((G.jets.right i).change.Lambda (branchRelative i.val.val.2 q)) := by
      simpa only [hrc,Prod.mk.eta,branchRelative] using! hr
    exact hll.symm.trans (he.trans hrr)
  have hc := (P.normal_form i).chart.toOpenPartialHomeomorph.symm.injOn hp.2.2 hq.2.2 hv
  change branchRelative i.val.val.2 q=(G.jets.right i).change.Lambda.symm
    (((G.jets.left i).change.Lambda (branchRelative i.val.val.1 p)).swap)
  rw [hc,Prod.swap_swap,(G.jets.right i).change.Lambda.symm_apply_apply]

end Poincare4D.ActualPlumbingCollisionClassification
