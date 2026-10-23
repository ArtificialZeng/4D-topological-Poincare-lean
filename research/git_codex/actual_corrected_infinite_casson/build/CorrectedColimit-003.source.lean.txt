import CorrectedStageSystem

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
namespace Poincare4D.ActualCorrectedInfiniteCasson
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

variable {T : LevelTree} {Y : Type} [TopologicalSpace Y]
  (f : (n : ℕ) → C(Stage T n,Y))
  (hf : ∀ n x, f (n+1) (stageMap T (Nat.le_succ n) x)=f n x)

include hf

theorem compatible_stageMap {n m : ℕ} (h : n ≤ m) (x : Stage T n) :
    f m (stageMap T h x)=f n x := by
  induction m,h using Nat.le_induction with
  | base => rw [stageMap_refl]
  | succ m h ih =>
    rw [←stageMap_trans T h (Nat.le_succ m) x,hf,ih]

def onBlocks (x : InfiniteCorrected.BlockSum T) : Y :=
  f x.1.1 (stageQuotient T x.1.1 ⟨x,le_refl _⟩)

theorem onBlocks_at_stage (n : ℕ) (x : PrefixBlocks T n) :
    onBlocks f x.val=f n (stageQuotient T n x) :=
  (compatible_stageMap f hf x.property (stageQuotient T x.val.1.1 ⟨x.val,le_refl _⟩)).symm

theorem onBlocks_edge {x y : InfiniteCorrected.BlockSum T} (h : InfiniteCorrected.Edge T x y) :
    onBlocks f x=onBlocks f y := by
  cases h with
  | seam d w a =>
    let xp : PrefixBlocks T (d+1) :=
      ⟨InfiniteCorrected.blockPoint T d (T.children d w).1
        (CoreFramedTubeBridge.explicitAttachMap (T.sign d (T.children d w).1)
          (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a),Nat.le_succ d⟩
    let yp : PrefixBlocks T (d+1) :=
      ⟨InfiniteCorrected.blockPoint T (d+1) w
        (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a),le_refl _⟩
    have he : stageQuotient T (d+1) xp=stageQuotient T (d+1) yp :=
      Quotient.sound (.rel _ _ (.seam d w a))
    exact (onBlocks_at_stage f hf (d+1) xp).trans
      ((congrArg (f (d+1)) he).trans (onBlocks_at_stage f hf (d+1) yp).symm)

theorem onBlocks_generated {x y : InfiniteCorrected.BlockSum T} (h : InfiniteCorrected.Generated T x y) :
    onBlocks f x=onBlocks f y := by
  induction h with
  | rel x y h => exact onBlocks_edge f hf h
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ij => exact ih.trans ij

def colimitLift : C(InfiniteCorrected.BlockUnion T,Y) where
  toFun := Quotient.lift (onBlocks f) (fun _ _ h => onBlocks_generated f hf h)
  continuous_toFun := by
    apply continuous_quot_lift
    apply continuous_sigma
    rintro ⟨d,v⟩
    exact (f d).continuous.comp (stageBlock T d d le_rfl v).continuous

theorem colimitLift_inclusion (n : ℕ) (x : Stage T n) :
    colimitLift f hf (inclusion T n x)=f n x := by
  induction x using Quotient.inductionOn with
  | h x => exact onBlocks_at_stage f hf n x

omit f hf in
theorem correctedColimitTarget_holds : correctedColimitTarget := by
  intro T Y _ f hf
  refine ⟨colimitLift f hf,colimitLift_inclusion f hf,?_⟩
  intro F hF
  apply ContinuousMap.ext
  intro x
  induction x using Quotient.inductionOn with
  | h x =>
    exact (hF x.1.1 (stageQuotient T x.1.1 ⟨x,le_refl _⟩)).trans
      (colimitLift_inclusion f hf x.1.1 (stageQuotient T x.1.1 ⟨x,le_refl _⟩)).symm

end Poincare4D.ActualCorrectedInfiniteCasson
#print axioms Poincare4D.ActualCorrectedInfiniteCasson.correctedColimitTarget_holds
