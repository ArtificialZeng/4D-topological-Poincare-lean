import R11FLocal

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap unitInterval
open OriginalCountableMorseDecomposition FiniteBranchingPlumbingTower
open Section10Skeleton H2R5Port H2R5PortBridge
open Poincare4D.H2R5 (BlueprintR21)
open Poincare4D.H3 Poincare4D.H45 Poincare4D.H456

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}
  {Q : JointExportR4 B} (Pk : PackageR4 B Q) (Ho : H4OutputR4 Pk)

/-- The R4 initial row supplies no B tower on which to run a K⁺ Whitney move. -/
theorem bZeroIndex_isEmpty : IsEmpty (Fin (Pk.toR3.T.Bconstructed 0).count) :=
  ⟨no_B0_towerR4 Q.cellular Pk.toR3.a⟩

section B
variable (i : ℕ) (j : Fin (Pk.toR3.T.Bconstructed (i+1)).count)

abbrev bPair := (Pk.toR3.a.bsys (i+1)).cover.pair j

def bRead : AttachmentRead (Pk.toR3.T.N (i+1) 7) ((Pk.toR3.T.Bconstructed (i+1)).tree j) :=
  let att := Pk.toR3.d.base.minus_attachment i j
  ⟨att.root, att.loop, att.shadow⟩

def BDisk := MarkedDisk (Ho.Hm.chosen i j) (bRead Pk i j)
  (range ((Pk.toR3.a.bsys (i+1)).d (bPair Pk i j).k))
  (range ((Pk.toR3.a.bsys (i+1)).a (bPair Pk i j).j))
  (sheetUnion (Pk.toR3.a.bsys (i+1)).d (Pk.toR3.a.bsys (i+1)).a)
  ((Pk.toR3.a.bsys (i+1)).d (bPair Pk i j).k (bPair Pk i j).first.x)
  ((Pk.toR3.a.bsys (i+1)).d (bPair Pk i j).k (bPair Pk i j).second.x)

/-- OPEN for each actual minus-returned tower. The type retains the original
pair, shadow, handle and full marking. -/
def bMarkedDiskLeaf : Prop := Nonempty (BDisk Pk Ho i j)

end B

section X
variable (i : ℕ) (j : Fin (Pk.toR3.X.XT i).count)

abbrev xPair := Pk.toR3.X.pair i j

def xRead : AttachmentRead (Pk.toR3.T.M2 i) ((Pk.toR3.X.XT i).tree j) :=
  let att := Pk.toR3.X.attachment i j
  ⟨att.root, att.loop, att.shadow⟩

def XDisk := MarkedDisk (Ho.H.Xchosen i j) (xRead Pk i j)
  (range (Pk.toR3.N.descending i (xPair Pk i j).k))
  (range (ascending Pk.toR3.T i (xPair Pk i j).a))
  ((⋃ k, range (Pk.toR3.N.descending i k)) ∪ (⋃ a, range (ascending Pk.toR3.T i a)))
  (Pk.toR3.N.descending i (xPair Pk i j).k (xPair Pk i j).first.d)
  (Pk.toR3.N.descending i (xPair Pk i j).k (xPair Pk i j).second.d)

/-- OPEN at each actual X tower, in its original M² level. The indexed pair
comes from the excess events in the selected post-pass normalization. -/
def xMarkedDiskLeaf : Prop := Nonempty (XDisk Pk Ho i j)

end X

abbrev BDisks := ∀ i j, BDisk Pk Ho i j
abbrev XDisks := ∀ i j, XDisk Pk Ho i j

abbrev BMoves (d : BDisks Pk Ho) := ∀ i j, PairMove (d i j).adapted
abbrev XMoves (d : XDisks Pk Ho) := ∀ i j, PairMove (d i j).adapted

def makeBMoves (d : BDisks Pk Ho) : BMoves Pk Ho d :=
  fun i j => (pairMove_nonempty (d i j).adapted).some

def makeXMoves (d : XDisks Pk Ho) : XMoves Pk Ho d :=
  fun i j => (pairMove_nonempty (d i j).adapted).some

/-- A quantitative choice of marked chart must allow composing the selected
local moves in the same level. These are open simultaneous choices. -/
def BSeparated (d : BDisks Pk Ho) : Prop :=
  ∀ i j k, j ≠ k →
    Disjoint ((d i j).adapted.chart '' ReferenceWhitneyIsotopy.whitneyDom 4 (d i j).adapted.η)
      ((d i k).adapted.chart '' ReferenceWhitneyIsotopy.whitneyDom 4 (d i k).adapted.η)

def XSeparated (d : XDisks Pk Ho) : Prop :=
  ∀ i j k, j ≠ k →
    Disjoint ((d i j).adapted.chart '' ReferenceWhitneyIsotopy.whitneyDom 4 (d i j).adapted.η)
      ((d i k).adapted.chart '' ReferenceWhitneyIsotopy.whitneyDom 4 (d i k).adapted.η)

/-- Joint selection of the marked disks, retaining the actual H4 choices.
The open solver may choose the charts and separation simultaneously. -/
structure SelectedDisks where
  b : BDisks Pk Ho
  x : XDisks Pk Ho
  b_separated : BSeparated Pk Ho b
  x_separated : XSeparated Pk Ho x

def simultaneousDisksLeaf : Prop := Nonempty (SelectedDisks Pk Ho)

/-- Global extension must use these very local moves, at the Whitney half of
the B action, while satisfying the frozen Casson/support/returned-formula laws. -/
structure BJoined {d : BDisks Pk Ho} (m : BMoves Pk Ho d) where
  side : BSideR4 Pk.toR3 Ho
  at_zero : ∀ t (x : Pk.toR3.T.N 0 7), (side.whitney 0).map t x.val = x.val
  agree : ∀ i j t (x : Pk.toR3.T.N (i+1) 7), x ∈ (m i j).support →
    (side.whitney (i+1)).map t x.val = ((m i j).motion t x).val
  off : ∀ i t (x : Pk.toR3.T.N (i+1) 7), x ∉ ⋃ j, (m i j).support →
    (side.whitney (i+1)).map t x.val = x.val

/-- X extension with the prescribed supports, relative to a chosen B motion.
The frozen delta compares with the K complexes after their B transport. -/
structure XJoined (b : BSideR4 Pk.toR3 Ho) {d : XDisks Pk Ho} (m : XMoves Pk Ho d) where
  side : XSide Pk.toR3 Ho b.Bmove
  transported_sheet : ∀ i j (z : Pk.toR3.T.M2 i), z ∈ (d i j).adapted.chart.target →
    z.val ∈ movedA Pk.toR3 b.Bmove i (xPair Pk i j).a ↔
      z ∈ range (ascending Pk.toR3.T i (xPair Pk i j).a)
  agree : ∀ i j t (x : Pk.toR3.T.M2 i), x ∈ (m i j).support →
    (side.Xmove i).map t x.val = ((m i j).motion t x).val
  off : ∀ i t (x : Pk.toR3.T.M2 i), x ∉ ⋃ j, (m i j).support →
    (side.Xmove i).map t x.val = x.val

/-- Lift the constructed level moves, with their exact supports, to W.
The X extension must read the transported K sheet in its original disk chart. -/
structure CompatibleExtensions (d : SelectedDisks Pk Ho) where
  b : BJoined Pk Ho (makeBMoves Pk Ho d.b)
  x : XJoined Pk Ho b.side (makeXMoves Pk Ho d.x)

def compatibleExtensionsLeaf (d : SelectedDisks Pk Ho) : Prop :=
  Nonempty (CompatibleExtensions Pk Ho d)

/-- OPEN. The final honest belts and standard transverse points, for the
actions actually selected by the extension. -/
def finalBeltsLeaf (b : BSideR4 Pk.toR3 Ho) (x : XSide Pk.toR3 Ho b.Bmove) : Prop :=
  ∃ belts : FinalBeltDataR4 Q.flowExport.flow Pk.toR3.a b.Bmove b.whitney,
    (∀ i α, IsEmbedding (belts.belt i α)) ∧
    (∀ i α, range (belts.belt i α) ⊆ Pk.toR3.T.M2 i) ∧
    FinalPairingR4 Pk.toR3.X b.Bmove b.whitney x.Xmove belts

end Poincare4D.R11F
