import H1I2NetSurjective
import H1I2Noncompact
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

/-- Every point of a finite path network reaches the old tail. -/
theorem network_reaches_old {X : Set (W U)} (N : NeatFrontier U X) {j : ℕ}
    (A : Fin j → ArcRequest X) :
    ∀ y : networkGraph X A, ∃ z : X, JoinedIn (networkGraph X A) y.val z.val := by
  letI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,by simp⟩)
  intro y
  rcases y.property with hy | hy
  · exact ⟨⟨y.val,hy⟩, Path.refl y.val, fun _ => y.property⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    let z : X := ⟨(A i).source,(neat_isClosed N).frontier_subset (A i).source_frontier⟩
    refine ⟨z, ?_⟩
    exact ((isPathConnected_range (A i).path.continuous).joinedIn _ hi _
      ⟨0,(A i).path.source⟩).mono (fun _ hw => Or.inr (mem_iUnion.mpr ⟨i,hw⟩))

theorem network_inv1 {X : Set (W U)} (N : NeatFrontier U X) (hInv : Inv1 X)
    {j : ℕ} (A : Fin j → ArcRequest X) : Inv1 (networkGraph X A) :=
  inv1_of_closed_reachable_subset (neat_isClosed N) subset_union_left hInv
    (network_reaches_old N A)

/-- A finite path network preserves the already automatic end-surjectivity. -/
theorem network_end_surjective (R : OriginalRealization U) {X : Set (W U)}
    (N : NeatFrontier U X) (hInv : Inv1 X) (h : ℕ)
    (htail : {w | R.inputs.level h ≤ R.function w} ⊆ X)
    {j : ℕ} (A : Fin j → ArcRequest X) (s : Side) :
    ∀ y : networkGraph X A,
      ∃ x : {w : networkGraph X A | w.val ∈ sideSet U s}, Joined x.val y := by
  let i : X → networkGraph X A := fun x => ⟨x.val,Or.inl x.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  intro y
  obtain ⟨z,hz⟩ := network_reaches_old N A y
  obtain ⟨x,hx⟩ := neat_end_surjective R N hInv h htail s z
  exact ⟨⟨i x.val,x.property⟩,(hx.map hi).trans hz.joined_subtype.symm⟩
end Poincare4D.H1.Handle.H1I2
