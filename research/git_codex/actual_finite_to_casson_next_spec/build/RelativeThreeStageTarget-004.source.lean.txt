import ThreeStageMeridianTarget
import CandidateTargets

/-!
Necessary topological core of Freedman 1982 Theorem 4.1, printed p.385.
This is an UNPROVED TARGET, not Theorem 5.1 and not a smooth reembedding theorem.
Both spaces are literal UNFILLED prefixes of the corrected BlockUnion. In
particular Windows.Window (which includes zero-kink terminal caps) is not used.
-/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualFiniteToCassonNext
open Set Metric Topology Function
open FiniteBranchingPlumbingTower
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
open ThreeStageMeridian
open GlobalSelfPlumbing (normalRadius)

abbrev Prefix (T : LevelTree) := ↥(threeStagePrefix T)

def prefixBlock (T : LevelTree) (d : Fin 3) (v : Vertex T d.val)
    (p : FiniteKinkPlumbing.Space (T.sign d.val v)) : Prefix T :=
  ⟨blockIn T d.val v p, mem_iUnion.mpr ⟨d,
    mem_iUnion.mpr ⟨v, mem_range_self p⟩⟩⟩

/-- A common parameter type retains every closed normal parameter, including
the rim. This uses the ACTUAL corrected marking, not merely its central loop. -/
abbrev RootParameters := DifferentialGeometry.Topology.loopCircle ×
  closedBall (0 : ℂ) normalRadius

def rootMark (T : LevelTree) (a : RootParameters) : Prefix T :=
  prefixBlock T 0 (rootVertex T)
    (FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T))
      ((FiniteOuterCoordinates.circleCoordinate (T.kinkCount 0 (rootVertex T))).symm a.1,a.2))

def rootCore (T : LevelTree) : Set (BlockUnion T) :=
  coreImage T 0 (rootVertex T)

def imageSet {Q T : LevelTree} (f : C(Prefix Q,Prefix T)) : Set (BlockUnion T) :=
  range (fun x => (f x).val)

/-- The inclusion is the identity on the original quotient point. Its
well-definedness is supplied by an OUTPUT root-core containment, not a raw
successful-negligibility input. -/
def complementInclusion {Q T : LevelTree} (f : C(Prefix Q,Prefix T))
    (hc : rootCore T ⊆ imageSet f) :
    C(↥(threeStagePrefix T \ imageSet f), ↥(threeStagePrefix T \ rootCore T)) :=
  ⟨fun x => ⟨x.val,x.property.1,fun h => x.property.2 (hc h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- OPEN. The first geometric reembedding interface; the terminal source
blocks are not filled by disks. No embedding, nullhomotopy, normal framing,
successful new tower, or complement-isomorphism is a premise. Smoothness and
whole physical-boundary collar certification are later obligations, not
silently asserted by this topological necessary target. -/
def relativeThreeStagePi1Target : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∃ (Q : LevelTree) (f : C(Prefix Q,Prefix T)),
        IsClosedEmbedding f ∧
        (∀ a : RootParameters, f (rootMark Q a) = rootMark T a) ∧
        (fun x : Prefix Q => (f x).val) ''
          {x | x.val ∈ rootCore Q} = rootCore T ∧
        (fun x : Prefix Q => (f x).val) ''
          {x | x.val ∈ lowSpine Q} = lowSpine T ∧
        ∃ hc : rootCore T ⊆ imageSet f,
          (threeStagePrefix T \ imageSet f).Nonempty ∧
          ∀ x : ↥(threeStagePrefix T \ imageSet f),
            Bijective (FundamentalGroup.map (complementInclusion f hc) x)

end Poincare4D.ActualFiniteToCassonNext
