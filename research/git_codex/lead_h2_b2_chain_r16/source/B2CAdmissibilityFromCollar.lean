import B2CCollarRegularR2

noncomputable section
set_option autoImplicit false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P} {Z : RelTriad U}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Before fixing the actual input, A3 can shrink an open descending collar
around the whole frontier and all marked faces. The reference height and field
are unchanged, and the chosen fixed open set has compact closure in the old one. -/
theorem exists_buffered_admissible_boundary (D₀ : BoundaryData Z)
    (hFront : frontier Z.carrier ⊆ D₀.N)
    (hLow : Z.lower.Nonempty) (hHigh : Z.upper.Nonempty) :
    ∃ D : BoundaryData Z, AdmissibleInput Z D ∧ D.base = D₀.base ∧
      (∀ x, D.Vref x = D₀.Vref x) ∧ frontier Z.carrier ⊆ D.N ∧
      IsCompact (closure D.N) ∧ closure D.N ⊆ D₀.N := by
  let F := frontier Z.carrier ∪ Z.boundary
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  have hFrontCarrier : frontier Z.carrier ⊆ Z.carrier := by
    simpa only [Z.compact.isClosed.closure_eq] using (frontier_subset_closure (s := Z.carrier))
  have hFacesCompact : IsCompact Z.boundary := by
    rw [Z.boundary_eq]
    exact (Z.lower_compact.union Z.side_compact).union Z.upper_compact
  have hF : IsCompact F :=
    (Z.compact.of_isClosed_subset isClosed_frontier hFrontCarrier).union hFacesCompact
  obtain ⟨N,hN,hFN,hNsub,hNc⟩ := exists_open_between_and_isCompact_closure hF D₀.open_N
    (union_subset hFront D₀.faces_in)
  have hsub : N ⊆ D₀.N := subset_closure.trans hNsub
  let D : BoundaryData Z :=
    { D₀ with
      N := N
      open_N := hN
      faces_in := fun _ hx => hFN (Or.inr hx)
      regular := fun x hx => D₀.regular x ⟨hsub hx.1,hx.2⟩
      Vref_negative := fun x hx => D₀.Vref_negative x ⟨hsub hx.1,hx.2⟩ }
  refine ⟨D, ⟨hLow,hHigh,?_,?_⟩,rfl,fun _ => rfl,fun _ hx => hFN (Or.inl hx),hNc,hNsub⟩
  · intro x hx
    exact D₀.Vref_negative x ⟨hFront hx,hFrontCarrier hx⟩
  · intro x hx
    exact D₀.Vref_negative x ⟨hNsub hx.1,hx.2⟩

/-- When an anticipated working set is closed and misses the actual
frontier and marks, the initial collar choice can avoid it by a closed buffer. -/
theorem exists_buffered_admissible_boundary_avoiding (D₀ : BoundaryData Z)
    (hFront : frontier Z.carrier ⊆ D₀.N)
    (hLow : Z.lower.Nonempty) (hHigh : Z.upper.Nonempty)
    {K : Set (W U)} (hK : IsClosed K)
    (hClear : Disjoint (frontier Z.carrier ∪ Z.boundary) K) :
    ∃ D : BoundaryData Z, AdmissibleInput Z D ∧ D.base = D₀.base ∧
      (∀ x, D.Vref x = D₀.Vref x) ∧ frontier Z.carrier ⊆ D.N ∧
      IsCompact (closure D.N) ∧ closure D.N ⊆ D₀.N ∧ Disjoint (closure D.N) K := by
  have hFront' : frontier Z.carrier ⊆ D₀.N \ K := fun _ hx =>
    ⟨hFront hx,fun hk => disjoint_left.mp hClear (Or.inl hx) hk⟩
  let D₁ : BoundaryData Z := {
    D₀ with
    N := D₀.N \ K
    open_N := D₀.open_N.sdiff hK
    faces_in := fun _ hx => ⟨D₀.faces_in hx,fun hk => disjoint_left.mp hClear (Or.inr hx) hk⟩
    regular := fun x hx => D₀.regular x ⟨hx.1.1,hx.2⟩
    Vref_negative := fun x hx => D₀.Vref_negative x ⟨hx.1.1,hx.2⟩ }
  obtain ⟨D,hA,hbase,hfield,hfront,hcompact,hN⟩ :=
    exists_buffered_admissible_boundary D₁ hFront' hLow hHigh
  exact ⟨D,hA,hbase,hfield,hfront,hcompact,hN.trans sdiff_subset,
    disjoint_left.mpr (fun _ hx => (hN hx).2)⟩

/-- The R2 frontier slope is forced by the original seed output on a compact
carrier. Both coordinates of its joint support vanish near this frontier. -/
theorem seed_forces_frontier_descent (D : BoundaryData Z) (hS : B2S1 D)
    {x : W U} (hx : x ∈ frontier Z.carrier) : dfV fiveModel D.base D.Vref x < 0 := by
  have hxZ : x ∈ Z.carrier := by
    simpa only [Z.compact.isClosed.closure_eq] using (frontier_subset_closure hx)
  have hxI : x ∉ interior Z.carrier := hx.2
  obtain ⟨S⟩ := hS
  obtain ⟨K,hK,hf,hV⟩ := S.joint_support
  have hxK : x ∉ K := fun h => hxI (hK.2 h).1
  have hgerm : S.f =ᶠ[𝓝 x] D.base :=
    eventuallyEq_of_mem (hK.1.isClosed.isOpen_compl.mem_nhds hxK) hf
  have hcrit : ¬ IsCriticalPointAt nativeModel S.f x :=
    fun h => hxI (S.critical_interior x hxZ h).1
  have hn := S.negative x hxZ hcrit
  have hd := hgerm.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ))
  change dfV fiveModel S.f S.V x < 0 at hn
  unfold dfV at hn ⊢
  rw [hd, hgerm.eq_of_nhds, hV x hxK] at hn
  exact hn

end Poincare4D.B2S
