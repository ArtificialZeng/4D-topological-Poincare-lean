import Poincare4D.BranchingTower
import Poincare4D.FiniteKinkCore
import Poincare4D.Freedman.Casson.TreeRealization.ActualTreeRegions

/-! Typed OPEN goals only. The original raw tower and capped quotient are
kept distinct. No theorem of Mitosis or geometric control is asserted here. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualGeometricControlContract
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex Stage)
open CassonDesignRealization.ArbitraryTree (RootHandle nodeBlock actualRegions rootOuter)

/-- Unfilled original raw quotient with six layers, not a recognized arbitrary smooth T6. -/
abbrev RawSixStage (T : LevelTree) := Stage T 5

/-- Only composition of the existing original raw stage inclusions. -/
noncomputable def rawStageMap (T : LevelTree) (d r : ℕ) : C(Stage T d, Stage T (d+r)) :=
  Nat.rec (motive := fun r => C(Stage T d, Stage T (d+r))) (ContinuousMap.id _)
    (fun r f => (FiniteBranchingPlumbingTower.step T (d+r)).comp f) r

def rawCoreAt (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    C(FiniteKinkCore.SourceDisk (T.kinkCount d v), Stage T d) :=
  (FiniteBranchingPlumbingTower.frontierInclusion T d).comp
    ((⟨fun p => ⟨v,p⟩, by
      exact @continuous_sigmaMk (Vertex T d)
        (fun w => FiniteKinkPlumbing.Space (T.sign d w)) (fun _ => inferInstance) v⟩ :
      C(FiniteKinkPlumbing.Space (T.sign d v), FiniteBranchingPlumbingTower.Frontier T d)).comp
        (FiniteKinkCore.coreDisk (T.sign d v)))

/-- Literal union of all original core disks through the indicated raw stage. -/
noncomputable def rawSpineSet (T : LevelTree) (D : ℕ) : Set (Stage T D) :=
  Nat.rec (motive := fun D => Set (Stage T D)) (⋃ v, range (rawCoreAt T 0 v))
    (fun D S => (FiniteBranchingPlumbingTower.step T D) '' S ∪
      ⋃ v, range (rawCoreAt T (D+1) v)) D

def rawFirstFourCoreSet (T : LevelTree) : Set (RawSixStage T) :=
  rawStageMap T 3 2 '' rawSpineSet T 3

def rawRootAttaching (T : LevelTree) :
    C(FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T)), RawSixStage T) :=
  (rawStageMap T 0 5).comp
    ((FiniteBranchingPlumbingTower.frontierInclusion T 0).comp
      ⟨fun a => ⟨rootVertex T, FiniteKinkPlumbing.outerMark (T.sign 0 (rootVertex T)) a⟩,
        continuous_sigmaMk.comp (FiniteKinkPlumbing.isClosedEmbedding_outerMark _).continuous⟩)

def actualFirstFourCoreSet (Q : LevelTree) : Set (RootHandle Q) :=
  ⋃ d, ⋃ (_ : d < 4), ⋃ v, range
    ((nodeBlock Q d v).comp (FiniteKinkCore.coreDisk (Q.sign d v)))

def rootTraceRescale (Q T : LevelTree) :
    FiniteKinkPorts.OuterTorus (Q.kinkCount 0 (rootVertex Q)) ≃ₜ
      FiniteKinkPorts.OuterTorus (T.kinkCount 0 (rootVertex T)) :=
  (CassonMarkedFamily.Arbitrary.traceRescale _).trans
    (CassonMarkedFamily.Arbitrary.traceRescale _).symm

/-- OPEN topological model target. All desired maps and properties are OUTPUTS.
This deliberately does not claim arbitrary smooth T6 or paper-KQ recognition. -/
structure MarkedSBCandidateTarget (T : LevelTree) where
  index : LevelTree
  no_terminal : ∀ d v, 0 < index.kinkCount d v
  embedding : C((actualRegions index).Space, RawSixStage T)
  isEmbedding : IsEmbedding embedding
  attaching : ∀ a, embedding ((actualRegions index).quotientMap (rootOuter index a)) =
    rawRootAttaching T (rootTraceRescale index T a)
  first_four_cores : embedding ''
      ((actualRegions index).quotientMap '' actualFirstFourCoreSet index) = rawFirstFourCoreSet T

/-- The unproved existence claim, not a theorem or hypothesis of a producer. -/
def MarkedSBCandidateExists (T : LevelTree) : Prop := Nonempty (MarkedSBCandidateTarget T)

/-- OPEN first local raw/corrected comparison question, retaining every original
trace and both genuine legs. Existence is not assumed or proved. A topological
solution would still require smooth/zero-framing recognition for paper Thm5.1. -/
def RawCorrectedFullTraceQuestion {n : ℕ} (s : Fin n → Bool) (m : Fin n → ℕ)
    (t : ∀ k, Fin (m k) → Bool) : Prop :=
  ∃ P : FiniteKinkPlumbing.Space s ≃ₜ FiniteKinkPlumbing.Space s,
  ∃ C : ∀ k, FiniteKinkPlumbing.Space (t k) ≃ₜ FiniteKinkPlumbing.Space (t k),
  ∃ a : ∀ k, FiniteKinkPorts.OuterTorus (m k) ≃ₜ FiniteKinkPorts.OuterTorus (m k),
    (∀ z, P (FiniteKinkPlumbing.outerMark s z) = FiniteCorrectedOuterMark.correctedMark s z) ∧
    (∀ k z, C k (FiniteKinkPlumbing.outerMark (t k) z) =
      FiniteCorrectedOuterMark.correctedMark (t k) (a k z)) ∧
    (∀ k z, P (FiniteKinkActualChildren.attachMap s m k z) =
      CoreFramedTubeBridge.explicitAttachMap s m k (a k z))

end Poincare4D.ActualGeometricControlContract
