import R11FSanity
import R11FPort
import R10FH4Port

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge
open H1.Handle.H1F (anchoredOriginalRealization)
open H2R5 (BlueprintR21)
open H3

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

abbrev CanonicalAnchor (seed : OriginalRealization U) := anchoredOriginalRealization seed

/-- All six leaves use this one anchored H3 output and these exact R4 returns.
The placement evidence comes from the canonical retained-space H4 wrapper. -/
structure CanonicalReturns (seed : OriginalRealization U) where
  h1 : H1.H1Output (CanonicalAnchor seed)
  blueprint : BlueprintR21 h1
  joint : JointExportR4 blueprint
  h3 : PackageR4 blueprint joint
  h4 : R10F.H4R4.H4Output h3.toR3

variable {seed : OriginalRealization U} (C : CanonicalReturns seed)

abbrev CanonicalReturns.BIndex (i : ℕ) := Fin (C.h3.toR3.T.Bconstructed (i+1)).count
abbrev CanonicalReturns.XIndex (i : ℕ) := Fin (C.h3.toR3.X.XT i).count

/-- A witness classified as active has an actual successor B index. -/
structure ActiveCanonicalReturns (seed : OriginalRealization U) where
  returns : CanonicalReturns seed
  i : ℕ
  j : returns.BIndex i

def actualActiveReturns (seed : OriginalRealization U) : Prop :=
  Nonempty (ActiveCanonicalReturns seed)

/-- The proof of existence is kept explicit. Its chosen output is shared. -/
def canonicalReturns (h : actualActiveReturns seed) : ActiveCanonicalReturns seed := h.some

/-- Exact upstream proof obligation for a nonvacuous anchored choice. -/
theorem actualActiveReturns_iff :
    actualActiveReturns seed ↔
      ∃ (o : H1.H1Output (CanonicalAnchor seed)) (b : BlueprintR21 o)
        (q : JointExportR4 b) (p : PackageR4 b q),
        (∃ i, 0 < (p.toR3.T.Bconstructed (i+1)).count) ∧
        R10F.H4R4.H4TargetAt p.toR3 := by
  constructor
  · rintro ⟨a⟩
    exact ⟨a.returns.h1, a.returns.blueprint, a.returns.joint, a.returns.h3,
      ⟨a.i, Nat.zero_lt_of_lt a.j.isLt⟩, ⟨a.returns.h4⟩⟩
  · rintro ⟨o,b,q,p,⟨i,hi⟩,⟨h4⟩⟩
    exact ⟨⟨⟨o,b,q,p,h4⟩,i,⟨0,hi⟩⟩⟩

abbrev CanonicalReturns.bReturn (i : ℕ) (j : C.BIndex i) := C.h4.Hm.chosen i j
abbrev CanonicalReturns.xReturn (i : ℕ) (j : C.XIndex i) := C.h4.H.Xchosen i j
abbrev CanonicalReturns.bRead (i : ℕ) (j : C.BIndex i) := R11F.bRead C.h3 i j
abbrev CanonicalReturns.xRead (i : ℕ) (j : C.XIndex i) := R11F.xRead C.h3 i j
abbrev CanonicalReturns.bPair (i : ℕ) (j : C.BIndex i) := R11F.bPair C.h3 i j
abbrev CanonicalReturns.xPair (i : ℕ) (j : C.XIndex i) := R11F.xPair C.h3 i j

abbrev CanonicalReturns.bSystem (i : ℕ) := C.h3.toR3.a.bsys (i+1)
abbrev CanonicalReturns.bD (i : ℕ) (j : C.BIndex i) := (C.bSystem i).d (C.bPair i j).k
abbrev CanonicalReturns.bA (i : ℕ) (j : C.BIndex i) := (C.bSystem i).a (C.bPair i j).j
abbrev CanonicalReturns.bSheets (i : ℕ) := sheetUnion (C.bSystem i).d (C.bSystem i).a
abbrev CanonicalReturns.bFirst (i : ℕ) (j : C.BIndex i) := C.bD i j (C.bPair i j).first.x
abbrev CanonicalReturns.bSecond (i : ℕ) (j : C.BIndex i) := C.bD i j (C.bPair i j).second.x

abbrev CanonicalReturns.xD (i : ℕ) (j : C.XIndex i) := C.h3.toR3.N.descending i (C.xPair i j).k
abbrev CanonicalReturns.xA (i : ℕ) (j : C.XIndex i) := ascending C.h3.toR3.T i (C.xPair i j).a
abbrev CanonicalReturns.xSheets (i : ℕ) :=
  (⋃ k, range (C.h3.toR3.N.descending i k)) ∪ (⋃ a, range (ascending C.h3.toR3.T i a))
abbrev CanonicalReturns.xFirst (i : ℕ) (j : C.XIndex i) := C.xD i j (C.xPair i j).first.d
abbrev CanonicalReturns.xSecond (i : ℕ) (j : C.XIndex i) := C.xD i j (C.xPair i j).second.d

abbrev CanonicalReturns.BDisk (i : ℕ) (j : C.BIndex i) :=
  MarkedDisk (C.bReturn i j) (C.bRead i j) (range (C.bD i j)) (range (C.bA i j)) (C.bSheets i)
    (C.bFirst i j) (C.bSecond i j)

abbrev CanonicalReturns.XDisk (i : ℕ) (j : C.XIndex i) :=
  MarkedDisk (C.xReturn i j) (C.xRead i j) (range (C.xD i j)) (range (C.xA i j)) (C.xSheets i)
    (C.xFirst i j) (C.xSecond i j)

def canonicalBMarkedDiskLeaf (i : ℕ) (j : C.BIndex i) : Prop := Nonempty (C.BDisk i j)
def canonicalXMarkedDiskLeaf (i : ℕ) (j : C.XIndex i) : Prop := Nonempty (C.XDisk i j)

/-- The choice is joint. The ambient and belt leaves take disks by projection
from this same atlas and retain all chosen returned handles. -/
structure CanonicalChartFamily where
  b : ∀ i j, C.BDisk i j
  x : ∀ i j, C.XDisk i j

def canonicalCharts (h : Nonempty (CanonicalChartFamily C)) : CanonicalChartFamily C := h.some

def CanonicalChartFamily.bMove (D : CanonicalChartFamily C) (i : ℕ) (j : C.BIndex i) :
    PairMove (D.b i j).adapted := (pairMove_nonempty (D.b i j).adapted).some

def CanonicalChartFamily.xMove (D : CanonicalChartFamily C) (i : ℕ) (j : C.XIndex i) :
    PairMove (D.x i j).adapted := (pairMove_nonempty (D.x i j).adapted).some

theorem canonical_first_hit_distinct (a : ActiveCanonicalReturns seed) :
    a.returns.bFirst a.i a.j ≠ a.returns.bSecond a.i a.j :=
  bPair_physical_distinct a.returns.h3 a.i a.j

end Poincare4D.R11F
