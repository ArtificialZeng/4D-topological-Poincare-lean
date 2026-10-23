import StagePositiveBlockCover
import GlobalPortRelative
import StageMappingCylinderRays

/-! Literal block pieces and their actual continuous rays for the full finite Stage.
Admissible radii are constructed internally. No global compatibility is assumed here. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageRays
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder
open ActualStagePositiveBlockCoverNext ActualStagePositiveBlockCoverProof
open ActualGlobalPortRay ActualMultiportAnnularProof ActualStageSpineRelativeCollapse

structure Radii {n : ℕ} (sign : Fin n → Bool) where
  W : Fin n → ℝ
  R : Fin n → ℝ
  scope : ∀ k, univ ×ˢ closedBall (0:Plane) (W k) ⊆ originalOpenCoordinates sign k
  inner : ∀ k, ExplicitFiniteGeneratorTubes.radius sign k < R k
  outer : ∀ k, R k < W k

def radii {n : ℕ} (sign : Fin n → Bool) : Radii sign :=
  Classical.choice (by
    obtain ⟨W,R,hr,hRW,hscope⟩ := admissible_radii sign
    exact ⟨⟨W,R,hscope,hr,hRW⟩⟩)

abbrev LocalBoundary (T : LevelTree) (N d : ℕ) (v : Vertex T d) := localPositivePiece T N d v
abbrev BlockIndex (T : LevelTree) (N : ℕ) := Σ d : Fin (N+1), Vertex T d

variable (T : LevelTree) (N d : ℕ) (v : Vertex T d)

def cutLift (h : d < N) (p : LocalBoundary T N d v) : Cut (T.sign d v) := by
  have hp : p.val ∈ Subtype.val '' ActualMultiportAnnularNext.cut (T.sign d v) := by
    simpa only [localPositivePiece,ite_eq_left h] using p.property
  have hpos : p.val ∈ ActualReembeddingContract.positiveBoundary (T.sign d v) := by
    obtain ⟨b,_hb,he⟩ := hp
    exact he ▸ b.property
  refine ⟨⟨p.val,hpos⟩,?_⟩
  obtain ⟨b,hb,he⟩ := hp
  have heq : (⟨p.val,hpos⟩ : ActualReembeddingContract.PositiveBoundary (T.sign d v)) = b :=
    Subtype.ext he.symm
  exact heq ▸ hb

def positiveLift (h : ¬ d < N) (p : LocalBoundary T N d v) :
    ActualReembeddingContract.PositiveBoundary (T.sign d v) :=
  ⟨p.val,by simpa only [localPositivePiece,ite_eq_right h] using p.property⟩

@[simp] theorem cutLift_val (h : d < N) (p : LocalBoundary T N d v) :
    (cutLift T N d v h p).val.val = p.val := rfl

@[simp] theorem positiveLift_val (h : ¬ d < N) (p : LocalBoundary T N d v) :
    (positiveLift T N d v h p).val = p.val := rfl

theorem continuous_cutLift (h : d < N) : Continuous (cutLift T N d v h) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  simpa only [cutLift_val] using (continuous_subtype_val : Continuous (fun p : LocalBoundary T N d v => p.val))

theorem continuous_positiveLift (h : ¬ d < N) : Continuous (positiveLift T N d v h) :=
  continuous_subtype_val.subtype_mk _

/-- Nonterminal pieces use the expanded original all-port ray; terminal pieces
use the original block ray. Every value still lies in the SAME original block. -/
def localRay : C(LocalBoundary T N d v × I,FiniteKinkPlumbing.Space (T.sign d v)) := by
  classical
  exact if h : d < N then
    (globalRay (T.sign d v) (radii (T.sign d v)).W (radii (T.sign d v)).R
      (radii (T.sign d v)).scope (radii (T.sign d v)).inner (radii (T.sign d v)).outer).comp
        ⟨fun p => (cutLift T N d v h p.1,p.2),
          ((continuous_cutLift T N d v h).comp continuous_fst).prodMk continuous_snd⟩
  else
    (ActualKinkyBlockMappingCylinder.blockRay (T.sign d v)).comp
      ⟨fun p => (positiveLift T N d v h p.1,p.2),
        ((continuous_positiveLift T N d v h).comp continuous_fst).prodMk continuous_snd⟩

theorem localRay_one (p : LocalBoundary T N d v) : localRay T N d v (p,1) = p.val := by
  classical
  by_cases h : d < N
  · simp only [localRay,dite_eq_left h,ContinuousMap.comp_apply,ContinuousMap.coe_mk,globalRay_one,cutLift_val]
  · simp only [localRay,dite_eq_right h,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
      ActualKinkyBlockMappingCylinder.blockRay_one,positiveLift_val]

def localIn (hd : d ≤ N) : C(LocalBoundary T N d v,PositiveBoundary T N) :=
  ⟨fun p => ⟨stageBlock T N d hd v p.val, mapsTo_localPiece T N d hd v p.property⟩,
    ((stageBlock T N d hd v).continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem isClosedEmbedding_localIn (hd : d ≤ N) : IsClosedEmbedding (localIn T N d v hd) :=
  ((stagePositiveBlockCoverTarget_holds T N).2.2 d hd v).2.2.choose_spec

def piece (i : BlockIndex T N) : Set (PositiveBoundary T N) :=
  range (localIn T N i.1 (i.2) (Nat.le_of_lt_succ i.1.isLt))

theorem isClosed_piece (i : BlockIndex T N) : IsClosed (piece T N i) :=
  (isClosedEmbedding_localIn T N i.1 i.2 (Nat.le_of_lt_succ i.1.isLt)).isClosed_range

theorem piece_cover : ⋃ i : BlockIndex T N, piece T N i = univ := by
  apply eq_univ_of_forall
  intro x
  have hx : x.val ∈ positiveBoundary T N := x.property
  rw [ActualStagePositiveBlockCoverProof.cover T N] at hx
  obtain ⟨d,hx⟩ := mem_iUnion.mp hx
  obtain ⟨v,p,hp,he⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨⟨d,v⟩,⟨⟨p,hp⟩,Subtype.ext he⟩⟩

end Poincare4D.ActualFiniteStageRays
