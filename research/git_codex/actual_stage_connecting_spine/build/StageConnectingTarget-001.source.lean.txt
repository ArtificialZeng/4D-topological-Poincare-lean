import StageConnectingGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageConnectingSpine
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius)
open ActualReembeddingContract ActualCorrectedInfiniteCasson
open CoreFramedTubeBridge FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

abbrev edgeProjection (T : LevelTree) (d : ℕ) (w : Vertex T (d+1)) :=
  connectorProjection (T.sign d (T.children d w).1) (T.kinkCount (d+1) w) (T.children d w).2
abbrev EdgeConnector (T : LevelTree) (d : ℕ) (w : Vertex T (d+1)) :=
  MappingCylinder (edgeProjection T d w)

/-- Actual child core glued to the free end of its actual parent connecting cylinder.
The lower includes the complete original parent core, not a disk model replacing it. -/
abbrev TwoCoreSpine (T : LevelTree) (d : ℕ) (w : Vertex T (d+1)) :=
  AdjunctionSpace (childCoreBoundary (T.sign (d+1) w))
    (MappingCylinderHomotopy.freeEnd (edgeProjection T d w))

def stageConnector (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : C(EdgeConnector T d w,Stage T N) :=
  (stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1).comp
    (connectorIn (T.sign d (T.children d w).1) (T.kinkCount (d+1) w) (T.children d w).2)

def stageChildCore (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : C(ActualCore (T.sign (d+1) w),Stage T N) :=
  (stageBlock T N (d+1) hd w).comp ⟨Subtype.val,continuous_subtype_val⟩

theorem stageConnector_seam (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) (z : CoreCircle (T.kinkCount (d+1) w)) :
    stageChildCore T N d hd w (childCoreBoundary (T.sign (d+1) w) z) =
      stageConnector T N d hd w (MappingCylinderHomotopy.freeEnd (edgeProjection T d w) z) := by
  change stageBlock T N (d+1) hd w _ = stageBlock T N d _ _ (connectorIn _ _ _ _)
  rw [connectorIn_freeEnd]
  exact (complete_corrected_seam T N d hd w (z,GlobalPlumbingCore.normalZero)).symm

def stageTwoCoreIn (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : C(TwoCoreSpine T d w,Stage T N) := by
  let f : ActualCore (T.sign (d+1) w) ⊕ EdgeConnector T d w → Stage T N :=
    Sum.elim (stageChildCore T N d hd w) (stageConnector T N d hd w)
  have hr : ∀ a b, adjunctionRel (childCoreBoundary (T.sign (d+1) w))
      (MappingCylinderHomotopy.freeEnd (edgeProjection T d w)) a b → f a = f b := by
    rintro a b ⟨z,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact stageConnector_seam T N d hd w z
    · exact (stageConnector_seam T N d hd w z).symm
  exact ⟨Quot.lift f hr,continuous_adjunction_lift _ _ hr
    ((stageChildCore T N d hd w).continuous.sumElim (stageConnector T N d hd w).continuous)⟩

/-- Every original core and every original connecting ray, no capped terminal. -/
def connectingSpine (T : LevelTree) (N : ℕ) : Set (Stage T N) :=
  (⋃ (d : ℕ) (hd : d ≤ N) (v : Vertex T d),
    stageBlock T N d hd v '' range (FiniteKinkCore.coreDisk (T.sign d v))) ∪
  (⋃ (d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1)),
    range (stageConnector T N d hd w))

/-- Unproved until Main: a genuine two-block quotient embedding for EVERY actual edge. -/
def stageConnectingSpineTarget : Prop :=
  ∀ (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N) (w : Vertex T (d+1)),
    IsClosedEmbedding (stageConnector T N d hd w) ∧
    IsClosedEmbedding (stageTwoCoreIn T N d hd w) ∧
    (∀ c : ActualCore (T.sign d (T.children d w).1),
      stageTwoCoreIn T N d hd w (adjunctionLower
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w))
        (mappingCylinderOriginal (edgeProjection T d w) c)) =
          stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1 c.val) ∧
    (∀ c : ActualCore (T.sign (d+1) w),
      stageTwoCoreIn T N d hd w (adjunctionCell (childCoreBoundary (T.sign (d+1) w))
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w)) c) =
          stageBlock T N (d+1) hd w c.val) ∧
    (∀ (z : CoreCircle (T.kinkCount (d+1) w)) (t : I),
      stageTwoCoreIn T N d hd w (adjunctionLower
        (MappingCylinderHomotopy.freeEnd (edgeProjection T d w))
        (mappingCylinderProduct (edgeProjection T d w) (z,t))) =
      stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1
        (FiniteKinkRetraction.homotopyFun (T.sign d (T.children d w).1)
          (unitInterval.symm t,explicitAttachMap (T.sign d (T.children d w).1)
            (fun _ => T.kinkCount (d+1) w) (T.children d w).2 (z,GlobalPlumbingCore.normalZero)))) ∧
    (∀ a : FiniteKinkPorts.OuterTorus (T.kinkCount (d+1) w),
      stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1
        (explicitAttachMap (T.sign d (T.children d w).1)
          (fun _ => T.kinkCount (d+1) w) (T.children d w).2 a) =
      stageBlock T N (d+1) hd w (FiniteCorrectedOuterMark.correctedMark (T.sign (d+1) w) a)) ∧
    range (stageTwoCoreIn T N d hd w) =
      range (stageConnector T N d hd w) ∪ range (stageChildCore T N d hd w) ∧
    range (stageTwoCoreIn T N d hd w) ⊆ connectingSpine T N

end Poincare4D.ActualStageConnectingSpine
