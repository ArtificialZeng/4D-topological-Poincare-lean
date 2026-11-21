import R3CB8MatchedBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 2048
set_option maxHeartbeats 500000
open Set Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.Row34R31
open Thm51Rows34 PlacementContractR3
open Thm51Rows34.R2 (AnnulusCircle BlockPin BasedImageContainment)
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open Row4Design (Reembedding compInternal)
open Row34R3 (CollarChain PortCollar)

/-- Selected next embedding and corrected collar, with the exact old
bottom curve lifted to the last tower as its marked upper curve. -/
structure MatchedSuccessor {Q : LevelTree} {G : GeometricTower Q 3} {w : ℕ}
    (C : CollarChain G w) where
  next : Reembedding (C.stage (Fin.last w)).tower 3
  agrees : next.AgreesUpTo 2 (by decide) (by decide)
  negligible : next.into.Negligible (C.stage (Fin.last w)).tower.spines
  based : BasedImageContainment next.into (C.stage (Fin.last w)).tower.spines
  port : PortIndex Q 3 → PortIndex (C.stage (Fin.last w)).tree 3
  port_inj : Function.Injective port
  collar : PortCollar (C.stage (Fin.last w)).tower.smoothStage next.into Q port
  top_eq : ∀ a z, collar.annulus a (z,1) = lastBottom C a z

private def compReembedding {Q : LevelTree} {G : GeometricTower Q 3}
    (A : Reembedding G 3) (B : Reembedding A.tower 3) : Reembedding G 3 where
  tree := B.tree
  tower := B.tower
  pin := B.pin
  into := compInternal A.into B.into
  smooth := by
    let _ := G.smoothStage.charts
    let _ := A.tower.smoothStage.charts
    let _ := B.tower.smoothStage.charts
    let _ := G.smoothStage.manifold
    let _ := A.tower.smoothStage.manifold
    let _ := B.tower.smoothStage.manifold
    let a := A.into.into
    let b := B.into.into
    change PlacementContractR2.SmoothEmbedding4 (a ∘ b)
    have ha : PlacementContractR2.SmoothEmbedding4 a := A.smooth
    have hb : PlacementContractR2.SmoothEmbedding4 b := B.smooth
    refine ⟨ha.1.comp hb.1,ha.2.1.comp hb.2.1,fun x => ?_⟩
    rw [mfderiv_comp x (ha.1.contMDiffAt.mdifferentiableAt (by simp))
      (hb.1.contMDiffAt.mdifferentiableAt (by simp))]
    exact (ha.2.2 (b x)).comp (hb.2.2 x)

/-- All reads on a pair of adjacent entries, bundled so the dependent stage
and port types are transported together when a new entry is appended. -/
private structure ChainLink {Q : LevelTree} {G : GeometricTower Q 3}
    (A B : Reembedding G 3)
    (old new : ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × unitInterval,Stage Q 3)) where
  step : InternalTower A.tree 3 B.tree 3
  comp : ∀ x, B.into.into x = A.into.into (step.into x)
  smooth : step.IsSmooth A.tower.smoothStage B.tower.smoothStage
  agrees : ∀ (i : ℕ) (hi : i ≤ 2), step.Agreement A.tower.spines B.tower.spines i
    (hi.trans (by decide)) (hi.trans (by decide))
  negligible : step.Negligible A.tower.spines
  based : BasedImageContainment step A.tower.spines
  port : PortIndex Q 3 → PortIndex A.tree 3
  port_inj : Function.Injective port
  collar : PortCollar A.tower.smoothStage step Q port
  annulus_eq : ∀ a p, new a p = A.into.into (collar.annulus a p)
  matched : ∀ a z, new a (z,1) = old a (z,0)

private structure ChainFirst {Q : LevelTree} {G : GeometricTower Q 3}
    (A : Reembedding G 3)
    (ann : ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × unitInterval,Stage Q 3)) where
  agrees : A.AgreesUpTo 2 (by decide) (by decide)
  negligible : A.into.Negligible G.spines
  based : BasedImageContainment A.into G.spines
  collar : Row34R3.ImmersedCleanCollar G.smoothStage A.into
  annulus_eq : ∀ a, ann a = (collar.annuli a).annulus

namespace MatchedSuccessor
variable {Q : LevelTree} {G : GeometricTower Q 3} {w : ℕ} {C : CollarChain G w}
  (N : MatchedSuccessor C)

private def addedAnnuli (a : PortIndex Q 3) :
    C(AnnulusCircle Q a × unitInterval,Stage Q 3) :=
  (C.stage (Fin.last w)).into.into.comp (N.collar.annulus a)

private def stages : Fin (w+2) → Reembedding G 3 :=
  Fin.snoc C.stage (compReembedding (C.stage (Fin.last w)) N.next)

private def annuli : Fin (w+2) → ∀ a : PortIndex Q 3, C(AnnulusCircle Q a × unitInterval,Stage Q 3) :=
  Fin.snoc C.annulus N.addedAnnuli

private def oldLink (j : Fin w) :
    ChainLink (C.stage j.castSucc) (C.stage j.succ) (C.annulus j.castSucc) (C.annulus j.succ) :=
  ⟨C.step j,C.step_comp j,C.step_smooth j,C.step_agrees j,C.step_negligible j,C.step_based j,
    C.port j,C.port_injective j,C.later j,C.annulus_succ j,C.matched j⟩

private def newLink :
    ChainLink (C.stage (Fin.last w)) (compReembedding (C.stage (Fin.last w)) N.next)
      (C.annulus (Fin.last w)) N.addedAnnuli :=
  ⟨N.next.into,fun _ => rfl,N.next.smooth,N.agrees,N.negligible,N.based,N.port,N.port_inj,N.collar,
   fun _ _ => rfl,fun a z => (congrArg (C.stage (Fin.last w)).into.into (N.top_eq a z)).trans
     (lastBottom_into C a z)⟩

private def link (j : Fin (w+1)) :
    ChainLink (N.stages j.castSucc) (N.stages j.succ) (N.annuli j.castSucc) (N.annuli j.succ) := by
  refine Fin.lastCases (motive := fun j =>
    ChainLink (N.stages j.castSucc) (N.stages j.succ) (N.annuli j.castSucc) (N.annuli j.succ)) ?_ ?_ j
  · simpa only [stages,annuli,Fin.succ_last,Fin.snoc_castSucc,Fin.snoc_last] using N.newLink
  · intro j
    simpa only [stages,annuli,Fin.succ_castSucc,Fin.snoc_castSucc] using (oldLink (C := C) j)

private theorem stages_zero : N.stages 0 = C.stage 0 := by
  simp only [stages,Fin.snoc_apply_zero]

private theorem annuli_zero : N.annuli 0 = C.annulus 0 := by
  simp only [annuli,Fin.snoc_apply_zero]

private def first : ChainFirst (N.stages 0) (N.annuli 0) := by
  have H : ChainFirst (C.stage 0) (C.annulus 0) :=
    ⟨C.first_agrees,C.first_negligible,C.first_based,C.first_collar,C.annulus_zero⟩
  exact N.stages_zero.symm ▸ N.annuli_zero.symm ▸ H

def append : CollarChain G (w+1) where
  stage := N.stages
  first_agrees := N.first.agrees
  first_negligible := N.first.negligible
  first_based := N.first.based
  first_collar := N.first.collar
  step j := (N.link j).step
  step_comp j := (N.link j).comp
  step_smooth j := (N.link j).smooth
  step_agrees j := (N.link j).agrees
  step_negligible j := (N.link j).negligible
  step_based j := (N.link j).based
  port j := (N.link j).port
  port_injective j := (N.link j).port_inj
  later j := (N.link j).collar
  annulus := N.annuli
  annulus_zero := N.first.annulus_eq
  annulus_succ j := (N.link j).annulus_eq
  matched j := (N.link j).matched

theorem append_old_stage (j : Fin (w+1)) : N.append.stage j.castSucc = C.stage j := by
  simp only [append,stages,Fin.snoc_castSucc]

theorem append_old_annulus (j : Fin (w+1)) : N.append.annulus j.castSucc = C.annulus j := by
  simp only [append,annuli,Fin.snoc_castSucc]

end MatchedSuccessor

def matchedSuccessorTarget : Prop :=
  ∀ (Q : LevelTree) (G : GeometricTower Q 3), BlockPin G → ∀ (w : ℕ) (C : CollarChain G w),
    Nonempty (MatchedSuccessor C)

theorem collarChainStepTarget_of_matched (h : matchedSuccessorTarget) : Row34R3.collarChainStepTarget := by
  intro Q G pin w hC
  obtain ⟨C⟩ := hC
  obtain ⟨N⟩ := h Q G pin w C
  exact ⟨N.append⟩

theorem collarChainTarget_of_matched (h0 : Row34R3.cleanCollarStrong) (hs : matchedSuccessorTarget) :
    Row34R3.collarChainTarget :=
  Row34R3.collarChainTarget_of h0 (collarChainStepTarget_of_matched hs)

end Poincare4D.Row34R31
