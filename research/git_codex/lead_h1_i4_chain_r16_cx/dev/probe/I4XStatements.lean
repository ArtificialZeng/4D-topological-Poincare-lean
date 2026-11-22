import H1HandleReduceR21
import HNFCFinal

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I4X
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

structure TailInput (R : OriginalRealization U) (d m n h : ℕ) (X : Set (W U)) : Prop where
  positive : 0 < n
  closed : IsClosed X
  invariants : InvUpTo 3 n X
  meets : ComponentsMeetFrontier U (minusSide n) X
  above : X ⊆ {x | R.inputs.level (m + d) < R.function x}
  deep : originalTail R h ⊆ X

def minusBoundary (n : ℕ) (X : Set (W U)) : Set X :=
  {x | x.val ∈ frontier X ∪ (X ∩ sideSet U (minusSide n))}

def compactSide (X : Set (W U)) : Set (W U) := (interior X)ᶜ

def ambientBase (n : ℕ) (X : Set (W U)) : Set (W U) :=
  sideSet U (minusSide n) ∪ compactSide X

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem minusBoundary_maps (n : ℕ) (X : Set (W U)) :
    MapsTo (singularSubspaceInclusion X) (minusBoundary n X) (ambientBase n X) := by
  rintro x (hx | hx)
  · exact Or.inr hx.2
  · exact Or.inl hx.2

omit [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem compactSide_maps (n : ℕ) (X : Set (W U)) :
    MapsTo (inc (compactSide X) (ambientBase n X) subset_union_right)
      ({x | x.val ∈ sideSet U (minusSide n)} : Set (compactSide X))
      ({x | x.val ∈ sideSet U (minusSide n)} : Set (ambientBase n X)) :=
  fun _ hx => hx

/-- The actual minus-side comparison. The inclusion includes the thin frontier. -/
def CollarExcisionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    Bijective (integralRelativeHomologyMap 2 (singularSubspaceInclusion X)
      (minusBoundary_maps n X))

/-- Compact-side comparison in degree one, on the same ambient base. -/
def CompactSideExcisionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    Bijective (integralRelativeHomologyMap 1
      (inc (compactSide X) (ambientBase n X) subset_union_right) (compactSide_maps n X))

def CompactPairFiniteLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    Module.Finite ℤ (integralRelativeHomology 1
      ({x | x.val ∈ sideSet U (minusSide n)} : Set (compactSide X)))

def FiniteGenerationLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    Module.Finite ℤ (integralRelativeHomology 2 (minusBoundary n X))

abbrev DiskTwo := closedBall (0 : Disk 2) 1
def diskTwoBoundary : Set DiskTwo := {x | x.val ∈ sphere 0 1}

def diskClasses (n : ℕ) (X : Set (W U)) :
    Set (integralRelativeHomology 2 (minusBoundary n X)) :=
  {z | ∃ (f : C(DiskTwo, X)) (hf : MapsTo f diskTwoBoundary (minusBoundary n X)),
    z ∈ LinearMap.range (integralRelativeHomologyMap 2 f hf)}

def DiskGenerationLeaf (R : OriginalRealization U) : Prop :=
  ∀ (d m n h : ℕ) (X : Set (W U)) (_ : NeatFrontier U X), TailInput R d m n h X →
    Submodule.span ℤ (diskClasses n X) = ⊤

def FiniteDiskSpan (n : ℕ) (X : Set (W U)) : Prop :=
  ∃ T : Finset (integralRelativeHomology 2 (minusBoundary n X)),
    (↑T : Set (integralRelativeHomology 2 (minusBoundary n X))) ⊆ diskClasses n X ∧
      Submodule.span ℤ (↑T : Set (integralRelativeHomology 2 (minusBoundary n X))) = ⊤

def MinusPlacement (n : ℕ) (p : Placement) : Prop := p = .interior ∨ p = .mixed (minusSide n)

structure Batch (R : OriginalRealization U) (m n b : ℕ)
    (X : Set (W U)) (N : NeatFrontier U X) where
  j : ℕ
  sites : Fin j → HandleSiteR2 X N .subtract
  index_two : ∀ i, (sites i).k = 2
  minus_placement : ∀ i, MinusPlacement n (sites i).placement
  disjoint : Pairwise (fun i i' => Disjoint (sites i).disk (sites i').disk)
  support : Set (W U)
  open_support : IsOpen support
  cores_in_support : ∀ i, (sites i).disk ⊆ support
  support_in_band : support ⊆ band R m b

def coreBoundary (p : Placement) (k : ℕ) : Set (coreDom p k) :=
  {x | x.val ∈ attachArc p k ∪ coreFace p k}

def coreClasses {X : Set (W U)} {N : NeatFrontier U X} (n : ℕ)
    (S : HandleSiteR2 X N .subtract) :
    Set (integralRelativeHomology 2 (minusBoundary n X)) :=
  {z | ∃ (f : C(coreDom S.placement S.k, X))
    (hf : MapsTo f (coreBoundary S.placement S.k) (minusBoundary n X)),
    (∀ x, (f x).val = S.core x.val) ∧ z ∈ LinearMap.range (integralRelativeHomologyMap 2 f hf)}

def BatchGenerates {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N) : Prop :=
  Submodule.span ℤ (⋃ i, coreClasses n (B.sites i)) = ⊤

/-- Representation, smooth general position, finger moves and support control. -/
def BatchRealizationLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ (m n h : ℕ) (X : Set (W U)) (N : NeatFrontier U X), TailInput R d m n h X →
    FiniteDiskSpan n X →
    ∃ b, h ≤ b ∧ ∃ B : Batch R m n b X N, BatchGenerates B

def coreBase {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N) : Set X :=
  minusBoundary n X ∪ {x : X | x.val ∈ ⋃ i, (B.sites i).disk}

abbrev BatchResult {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N) :=
  HandleResultR2 X N .subtract B.sites B.support

def traceBase {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B) : Set X :=
  minusBoundary n X ∪ {x : X | x.val ∈ trace .subtract X res.tail}

theorem coreBase_subset_traceBase {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B) : coreBase B ⊆ traceBase res := by
  rintro x (hx | hx)
  · exact Or.inl hx
  · exact Or.inr (res.retract_core.1 (Or.inr hx))

theorem result_maps_traceBase {R : OriginalRealization U} {m n b : ℕ}
    {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B) :
    MapsTo (inc res.tail X res.nested) (minusBoundary n res.tail) (traceBase res) := by
  rintro x (hx | hx)
  · exact Or.inr ⟨res.nested x.property, hx.2⟩
  · exact Or.inl (Or.inr ⟨res.nested x.property, hx.2⟩)

/-- The first relative group of the enlargement by actual embedded disks. -/
def CorePairH1Leaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} (B : Batch R m n b X N),
    IsClosed X → Subsingleton (integralRelativeHomology 1
      ({x | x.val ∈ minusBoundary n X} : Set (coreBase B)))

/-- The trace enlargements are compared by the identity of the actual tail. -/
def TracePushLeaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B), IsClosed X →
    Bijective (integralRelativeHomologyMap 2 (ContinuousMap.id X)
      (show MapsTo (ContinuousMap.id X) (coreBase B) (traceBase res) from
        fun _ hx => coreBase_subset_traceBase res hx))

/-- The new tail is compared to the actual old tail with its trace as relative base. -/
def SurgeryExcisionLeaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B), IsClosed X →
    Bijective (integralRelativeHomologyMap 2 (inc res.tail X res.nested)
      (result_maps_traceBase res))

/-- Preservation for every result, as required by AfterBatchW. -/
def PreserveLeaf (R : OriginalRealization U) : Prop :=
  ∀ {m n b : ℕ} {X : Set (W U)} {N : NeatFrontier U X} {B : Batch R m n b X N}
    (res : BatchResult B), IsClosed X → InvUpTo 3 n X → InvUpTo 3 n res.tail

end Poincare4D.H1.Handle.I4X
