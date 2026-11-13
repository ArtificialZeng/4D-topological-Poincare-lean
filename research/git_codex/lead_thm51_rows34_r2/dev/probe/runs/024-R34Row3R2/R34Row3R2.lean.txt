import R34IntersectionDefs
import SpinesR3Instances

/-! Revision 2, statements only. Freedman pp. 387–388, F1273–1327.
The official spine record is used throughout. The nullhomotopy output remains auxiliary.
Algebraic duality is a separate signed group-ring conclusion for extended core surfaces. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount)
open PlacementContractR3

/-- Accepted block presentations, pinned at every geometric consumer. -/
def BlockPin {T : LevelTree} {m : ℕ} (G : GeometricTower T m) : Prop :=
  ∀ d v, G.spines.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)

abbrev Complement (T : LevelTree) := SpineComplement (SpinesR3Assembly.finiteSpines T 2) 1

/-- Lemma 4.1, last clause. Visible nonterminal input coverage remains an open bridge. -/
def secondMeridianNullTarget : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 → ∀ v : Vertex T 1,
    Nonempty (CircleFilling (SpinesR3Assembly.finiteSpines T 2) 1
      (linkingCircle T 2 1 one_le_two v))

def lowSpinePi1Target : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 →
    (lowerSpine (SpinesR3Assembly.finiteSpines T 2) 1)ᶜ.Nonempty ∧
    ∀ x : Complement T, Function.Bijective (FundamentalGroup.map
      (spineInclusion (SpinesR3Assembly.finiteSpines T 2) (j := 0) (k := 1) (by decide)) x)

/-- Auxiliary avoidance target, supplied by the accepted review theorem. -/
def torusOffTarget : Prop :=
  ∀ (T : LevelTree) (v : Vertex T 1) (k : Fin (T.kinkCount 1 v)) (p : S1 × S1),
    distinguishedTorus T 2 1 one_le_two v k p ∉
      lowerSpine (SpinesR3Assembly.finiteSpines T 2) 1

/-- Auxiliary nullhomotopy-data output. This is the revision-1 record on official spines. -/
def row3OutputTarget : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 →
    Nonempty (Row3Output (SpinesR3Assembly.finiteSpines T 2))

/-- A third-stage core together with its particular connecting cylinder, extended
through the preceding block, with the lower spine deleted. -/
def extendedCoreSet (T : LevelTree) (a : PortIndex T 1) : Set (Stage T 2) :=
  (coreIn T 2 2 le_rfl ((T.children 1).symm a) ∪
    range ((blockIn T 2 1 one_le_two a.1).comp
      (connecting (SpinesR3Assembly.finiteSpines T 2) ⟨1,by decide⟩ a))) \
    lowerSpine (SpinesR3Assembly.finiteSpines T 2) 1

/-- The geometric input to Lemma 4.2. Extended cores are parametrized oriented
immersed open disks with their exact geometric image. All tori have their prescribed
maps, and each meets its own core transversely once and misses every other core. -/
structure Row3Geometry (T : LevelTree) where
  charts : OrientedCharts FourSpace (Handle T)
  base : Complement T
  core : PortIndex T 1 → C(Plane,Complement T)
  core_proper : ∀ a, IsProperMap (core a)
  core_image : ∀ a, Subtype.val '' range (core a) = extendedCoreSet T a
  core_immersion : ∀ a, ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1 charts) (core a)
  core_regular : ∀ a, (core_immersion a).source.regular = univ
  core_based : ∀ a, BasedSurface (core a) base
  torus : PortIndex T 1 → C(S1 × S1,Complement T)
  torus_eq : ∀ a p, (torus a p).val = distinguishedTorus T 2 1 one_le_two a.1 a.2 p
  torus_immersion : ∀ a, ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1 charts) (torus a)
  torus_regular : ∀ a, (torus_immersion a).source.regular = univ
  single : ∀ a, TransverseSingle (torus_immersion a) (core_immersion a)
  other_core : ∀ a b, a ≠ b → Disjoint (range (torus a)) (range (core b))

/-- Replaces the revision-1 set-theoretic parameter-count assertion. -/
def torusTransverseOnceTarget : Prop :=
  ∀ T : LevelTree, Nonempty (Row3Geometry T)

/-- Algebraic-dual output of Lemma 4.2 for ALL extended core components. The
immersed sphere is homotopic to the defined continuous surgery sphere. This makes
smoothing at the surgery seams an explicit obligation. -/
structure Row3AlgebraicDualOutput {T : LevelTree}
    (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3Geometry T) where
  sphere : PortIndex T 1 → C(CylinderSphere,Complement T)
  from_compression : ∀ a, ((R.compression a.1 a.2).sphere).Homotopic (sphere a)
  immersion : ∀ a, ImmersedSurface (complementAmbient (SpinesR3Assembly.finiteSpines T 2) 1 E.charts) (sphere a)
  regular : ∀ a, (immersion a).source.regular = univ
  based : ∀ a, BasedSurface (sphere a) E.base
  intersections : ∀ a b, FiniteIntersections (immersion a) (E.core_immersion b)
  pairing : ∀ a b, groupRingPairing (intersections a b) (based a) (E.core_based b) =
    if a = b then (1 : MonoidAlgebra ℤ (FundamentalGroup (Complement T) E.base)) else 0

/-- Stated bridge from the actual `TorusCompression.sphere` and its dual-generator cap.
No surgery, regularization or algebraic-duality proof is supplied in this revision. -/
def torusCompressionBridgeTarget : Prop :=
  ∀ (T : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines T 2))
    (E : Row3Geometry T), Nonempty (Row3AlgebraicDualOutput R E)

def row3AlgebraicDualTarget : Prop :=
  ∀ T : LevelTree, LowNonterminal T 2 →
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3Geometry T),
      Nonempty (Row3AlgebraicDualOutput R E)

/-- OPEN finite-prefix extension bridge, sufficient to transport the meridian supplier.
The same finite carrier and all low spines must be preserved, together with the actual
linking circles at every visible level. A producer is still required. -/
def visibleInfiniteBridgeTarget : Prop :=
  ∀ (T : LevelTree) (m : ℕ), LowNonterminal T m →
    ∃ (Q : LevelTree) (_ : CoreCassonTarget.NoTerminalVertices Q)
      (e : Stage T m ≃ₜ Stage Q m) (vertices : ∀ d, d ≤ m → Vertex T d ≃ Vertex Q d),
      (∀ j : Fin (m+1), e '' lowerSpine (SpinesR3Assembly.finiteSpines T m) j =
        lowerSpine (SpinesR3Assembly.finiteSpines Q m) j) ∧
      ∀ d hd v z, e (linkingCircle T m d hd v z) =
        linkingCircle Q m d hd (vertices d hd v) z

/-- OPEN terminal-branch reduction on the row-3 side. The visible-positive results
must extend to arbitrary finite prefixes, including terminal vertices. The row-4
terminal input interface remains a separate specification obligation. -/
def terminalReductionTarget : Prop :=
  (secondMeridianNullTarget ∧ lowSpinePi1Target ∧ row3OutputTarget ∧
    torusTransverseOnceTarget ∧ row3AlgebraicDualTarget) →
  ∀ T : LevelTree,
    (∀ v : Vertex T 1, Nonempty (CircleFilling (SpinesR3Assembly.finiteSpines T 2) 1
      (linkingCircle T 2 1 one_le_two v))) ∧
    ((lowerSpine (SpinesR3Assembly.finiteSpines T 2) 1)ᶜ.Nonempty ∧
      ∀ x : Complement T, Function.Bijective (FundamentalGroup.map
        (spineInclusion (SpinesR3Assembly.finiteSpines T 2) (j := 0) (k := 1) (by decide)) x)) ∧
    ∃ (R : Row3Output (SpinesR3Assembly.finiteSpines T 2)) (E : Row3Geometry T),
      Nonempty (Row3AlgebraicDualOutput R E)

end Poincare4D.Thm51Rows34.R2
