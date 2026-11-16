import H1I2NetAugment
import H1I2NetGraph
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Only simultaneous end-injectivity remains in finite controlled routing.
Inv1 and both end-surjectivity clauses are theorems, not routing hypotheses. -/
def NetInjectiveRouting (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (N : NeatFrontier U X),
    IsClosed X → InvUpTo 1 n X → X ⊆ {x | R.inputs.level (m+d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X →
      ∃ b : ℕ, h ≤ b ∧ ∃ (j : ℕ) (A : Fin j → ArcRequest X),
        Pairwise (fun i k => Disjoint (A i).support (A k).support) ∧
        (∀ i, (A i).support ⊆ band R m b) ∧
        ∀ s : Side, ∀ x y : {w : networkGraph X A | w.val ∈ sideSet U s},
          Joined x.val y.val → Joined x y

/-- No compact components and end-surjectivity have been discharged. -/
theorem networkLeaf_of_injectiveRouting (R : OriginalRealization U)
    (hroute : NetInjectiveRouting R) : NetworkLeaf R := by
  obtain ⟨d,hd⟩ := hroute
  refine ⟨d,?_⟩
  intro m n hn X N hX hInv hdeep h htail
  obtain ⟨b,hb,j,A,hdisj,hsupp,hinj⟩ := hd m n hn X N hX hInv hdeep h htail
  refine ⟨b,hb,j,A,hdisj,hsupp,?_⟩
  rw [invUpTo_two_iff]
  have hInv1 : Inv1 X := hInv.1 (by omega)
  exact ⟨network_inv1 N hInv1 A,
    ⟨⟨network_end_surjective R N hInv1 h htail A .bottom, hinj .bottom⟩,
      ⟨network_end_surjective R N hInv1 h htail A .top, hinj .top⟩⟩⟩

/-- Current precise I2 boundary: the other worker's arc leaf and finite routing. -/
theorem i2GeometryW_of_arc_and_injectiveRouting (R : OriginalRealization U)
    (hArc : ArcSiteLeaf U) (hroute : NetInjectiveRouting R) : i2GeometryW R :=
  i2GeometryW_of_arc_network R hArc (networkLeaf_of_injectiveRouting R hroute)
end Poincare4D.H1.Handle.H1I2
