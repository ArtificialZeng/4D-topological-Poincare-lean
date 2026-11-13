import EdgeCalibrationCorrected
import BlockSpineInstances
import Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockQuotient

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.PlacementContractR3
open FiniteBranchingPlumbingTower GlobalSelfPlumbing
open CassonDesignRealization.ArbitraryTree
abbrev Handle (T : LevelTree) := RootHandle T
abbrev Block {n : ℕ} (s : Fin n → Bool) := FiniteKinkPlumbing.Space s

def stageSet (T : LevelTree) (m : ℕ) : Set (Handle T) :=
  ⋃ d : Fin (m+1), ⋃ v : Vertex T d.val, range (nodeBlock T d.val v)
abbrev Stage (T : LevelTree) (m : ℕ) := stageSet T m

def blockIn (T : LevelTree) (m d : ℕ) (h : d ≤ m) (v : Vertex T d) :
    C(Block (T.sign d v),Stage T m) :=
  ⟨fun p => ⟨nodeBlock T d v p,mem_iUnion.mpr ⟨⟨d,by omega⟩,
    mem_iUnion.mpr ⟨v,mem_range_self p⟩⟩⟩,
    (nodeBlock T d v).continuous.subtype_mk _⟩

theorem stageSet_mono (T : LevelTree) {n m : ℕ} (h : n ≤ m) : stageSet T n ⊆ stageSet T m := by
  intro x hx
  obtain ⟨d,hd⟩ := mem_iUnion.mp hx
  obtain ⟨v,p,rfl⟩ := mem_iUnion.mp hd
  exact mem_iUnion.mpr ⟨⟨d.val,by omega⟩,mem_iUnion.mpr ⟨v,⟨p,rfl⟩⟩⟩

def stageMap (T : LevelTree) {n m : ℕ} (h : n ≤ m) : C(Stage T n,Stage T m) :=
  ⟨Set.inclusion (stageSet_mono T h),continuous_subtype_val.subtype_mk _⟩

theorem compact_stageSet (T : LevelTree) (m : ℕ) : IsCompact (stageSet T m) :=
  isCompact_iUnion (fun d => isCompact_iUnion (fun v => isCompact_range (nodeBlock T d.val v).continuous))
instance (T : LevelTree) (m : ℕ) : CompactSpace (Stage T m) :=
  isCompact_iff_compactSpace.mp (compact_stageSet T m)

abbrev RootTorus (T : LevelTree) := FiniteKinkPorts.OuterTorus (CoreCassonTarget.rootKinks T)
def rootMark (T : LevelTree) (m : ℕ) : C(RootTorus T,Stage T m) :=
  (blockIn T m 0 (Nat.zero_le _) (rootVertex T)).comp
    ⟨FiniteCorrectedOuterMark.correctedMark (T.sign 0 (rootVertex T)),
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark _).continuous⟩

abbrev OpenTorus (n : ℕ) :=
  sphere (0 : ℂ) (FiniteKinkPorts.outerRadius n) × ball (0 : ℂ) normalRadius

def fullParameter (n : ℕ) : C(OpenTorus n,FiniteKinkPorts.OuterTorus n) :=
  ⟨fun a => (a.1,⟨a.2.val,ball_subset_closedBall a.2.property⟩),by fun_prop⟩

def rootOpen (T : LevelTree) (m : ℕ) : C(OpenTorus (CoreCassonTarget.rootKinks T),Stage T m) :=
  (rootMark T m).comp (fullParameter _)

def blockBoundary (T : LevelTree) (m : ℕ) : Set (Stage T m) :=
  ⋃ d : Fin (m+1), ⋃ v : Vertex T d.val,
    blockIn T m d.val (by omega) v '' FiniteKinkBoundary.boundarySet (T.sign d.val v)

def openSeams (T : LevelTree) (m : ℕ) : Set (Stage T m) :=
  ⋃ d : Fin m, ⋃ a : PortIndex T d.val,
    range ((blockIn T m d.val (by omega) a.1).comp
      ((CoreFramedTubeBridge.explicitAttachMap (T.sign d.val a.1)
        (fun k => childCount T d.val ⟨a.1,k⟩) a.2).comp (fullParameter (childCount T d.val a))))

def physicalBoundary (T : LevelTree) (m : ℕ) : Set (Stage T m) :=
  blockBoundary T m \ openSeams T m

def generatorCircle (T : LevelTree) (d : ℕ) (a : PortIndex T d) :
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d a)),Block (T.sign d a.1)) :=
  (CoreFramedTubeBridge.explicitAttachMap (T.sign d a.1)
    (fun k => childCount T d ⟨a.1,k⟩) a.2).comp
    ⟨fun z => (z,GlobalPlumbingCore.normalZero),by fun_prop⟩

structure Spines (T : LevelTree) (m : ℕ) where
  block : ∀ d : Fin (m+1), ∀ v, PlacementContract.BlockSpine (T.sign d.val v)
  edge : ∀ d : Fin m, ∀ a : PortIndex T d.val,
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a)),
      PlacementContract.PositiveBoundary (T.sign d.val a.1))
  edge_eq : ∀ d a z, (edge d a z).val = generatorCircle T d.val a z

def connecting {T : LevelTree} {m : ℕ} (D : Spines T m) (d : Fin m) (a : PortIndex T d.val) :
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a)) × unitInterval,
      Block (T.sign d.val a.1)) :=
  ⟨fun z => (D.block ⟨d.val,by omega⟩ a.1).cylinder
    (DifferentialGeometry.Topology.mappingCylinderProduct
      (D.block ⟨d.val,by omega⟩ a.1).collapse (D.edge d a z.1,z.2)),by fun_prop⟩

def lowerSpine {T : LevelTree} {m : ℕ} (D : Spines T m) (j : Fin (m+1)) : Set (Stage T m) :=
  (⋃ d : Fin (j.val+1), ⋃ v : Vertex T d.val,
    range ((blockIn T m d.val (by omega) v).comp (FiniteKinkCore.coreDisk (T.sign d.val v)))) ∪
  (⋃ d : Fin j.val, ⋃ a : PortIndex T d.val,
    range ((blockIn T m d.val (by omega) a.1).comp (connecting D ⟨d.val,by omega⟩ a)))

end Poincare4D.PlacementContractR3
