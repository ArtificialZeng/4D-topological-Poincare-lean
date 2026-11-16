import H1I2Status

/-! Frozen I2 substatements. Definitions only; no assertion of leaf existence. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Only whole arcs in the interior or in a boundary stratum are requested. -/
def arcStratum (U : Opens P) : Placement → Set (W U)
  | .interior => interiorStratum U
  | .half s => sideSet U s
  | .mixed _ => ∅

/-- A continuous joining path with the geometric boundary and support constraints. -/
structure ArcRequest (X : Set (W U)) where
  placement : Placement
  not_mixed : ∀ s, placement ≠ .mixed s
  support : Set (W U)
  open_support : IsOpen support
  source : W U
  target : W U
  distinct : source ≠ target
  path : Path source target
  in_support : range path ⊆ support
  in_stratum : range path ⊆ arcStratum U placement
  source_frontier : source ∈ frontier X
  target_frontier : target ∈ frontier X
  outside : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → path t ∉ X

/-- Endpoint sets suffice for component comparisons; orientation is immaterial. -/
def Realizes {X : Set (W U)} {N : NeatFrontier U X}
    (A : ArcRequest X) (S : HandleSiteR2 X N .attach) : Prop :=
  S.k = 1 ∧ S.placement = A.placement ∧ S.disk ⊆ A.support ∧
    S.core '' attachArc S.placement S.k = {A.source, A.target}

/-- Highest-risk leaf: relative embedded smooth approximation with transverse ends. -/
def ArcSiteLeaf (U : Opens P) : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (A : ArcRequest X),
    ∃ S : HandleSiteR2 X N .attach, Realizes A S

/-- The path graph before regular neighborhoods are taken. -/
def networkGraph (X : Set (W U)) {j : ℕ} (A : Fin j → ArcRequest X) : Set (W U) :=
  X ∪ ⋃ i, range (A i).path

/-- Controlled finite graph selection, for the literal arbitrary-X input of I2. -/
def NetworkLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    IsClosed X → InvUpTo 1 n X → X ⊆ {x | R.inputs.level (m+d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b : ℕ, h ≤ b ∧ ∃ (j : ℕ) (A : Fin j → ArcRequest X),
        Pairwise (fun i i' => Disjoint (A i).support (A i').support) ∧
        (∀ i, (A i).support ⊆ band R m b) ∧ InvUpTo 2 n (networkGraph X A)

/-- Graph replacement and strata-preserving core-retraction transfer, including Inv1. -/
def ComponentTransferLeaf (U : Opens P) : Prop :=
  ∀ (n : ℕ) (X : Set (W U)) (N : NeatFrontier U X), IsClosed X →
    ∀ (j : ℕ) (A : Fin j → ArcRequest X) (S : Fin j → HandleSiteR2 X N .attach),
      Pairwise (fun i i' => Disjoint (A i).support (A i').support) →
      (∀ i, Realizes (A i) (S i)) → InvUpTo 2 n (networkGraph X A) →
      ∀ (O : Set (W U)) (Res : HandleResultR2 X N .attach S O), InvUpTo 2 n Res.tail

end Poincare4D.H1.Handle.H1I2
