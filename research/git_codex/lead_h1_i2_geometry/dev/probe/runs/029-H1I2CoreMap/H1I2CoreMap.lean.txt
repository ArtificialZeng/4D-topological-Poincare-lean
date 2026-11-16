import H1I2TracePaths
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

/-- Glue a trace core retraction to the identity on the old closed tail.
The resulting map and joining paths preserve both boundary strata. -/
theorem global_core_map {X Y D : Set (W U)} (hX : IsClosed X) (hY : IsClosed Y)
    (hXY : X ⊆ Y) (hret : StratRetract U (Y \ interior X) (frontier X ∪ D)) :
    ∃ f : Y → W U, Continuous f ∧ (∀ y, f y ∈ X ∪ D) ∧
      (∀ y : Y, JoinedIn Y y.val (f y)) ∧
      (∀ (s : Side) (y : Y), y.val ∈ sideSet U s →
        JoinedIn (Y ∩ sideSet U s) y.val (f y)) := by
  classical
  obtain ⟨hKT, H, hzero, hstay, hone, hfix, hbottom, htop⟩ := hret
  let f : Y → W U := fun y => if hx : y.val ∈ X then y.val else
    H (1, ⟨y.val, y.property, fun hi => hx (interior_subset hi)⟩)
  let A : Set Y := Subtype.val ⁻¹' X
  let T : Set Y := Subtype.val ⁻¹' (Y \ interior X)
  have f_old (y : Y) (hy : y.val ∈ X) : f y = y.val := by simp [f, hy]
  have f_trace (y : Y) (hy : y.val ∈ Y \ interior X) :
      f y = H (1, ⟨y.val, hy⟩) := by
    dsimp [f]
    split_ifs with hx
    · exact (hfix 1 ⟨y.val, hy⟩ (Or.inl ⟨subset_closure hx, hy.2⟩)).symm
    · rfl
  have hA : IsClosed A := hX.preimage continuous_subtype_val
  have hT : IsClosed T := (hY.inter isOpen_interior.isClosed_compl).preimage continuous_subtype_val
  have hcover : A ∪ T = univ := by
    ext y
    simp only [mem_union, mem_univ, iff_true]
    by_cases hy : y.val ∈ X
    · exact Or.inl hy
    · exact Or.inr ⟨y.property, fun hi => hy (interior_subset hi)⟩
  have hfa : ContinuousOn f A :=
    continuous_subtype_val.continuousOn.congr (fun y hy => f_old y hy)
  have hft : ContinuousOn f T := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun y : T => H (1, ⟨y.val.val, y.property⟩)) :=
      H.continuous.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
    exact hc.congr (fun y => (f_trace y.val y.property).symm)
  have hf : Continuous f := by
    have hc := hfa.union_of_isClosed hft hA hT
    rw [hcover, continuousOn_univ] at hc
    exact hc
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y.val ∈ X
    · rw [f_old y hy]; exact Or.inl hy
    · have ht : y.val ∈ Y \ interior X :=
        ⟨y.property, fun hi => hy (interior_subset hi)⟩
      rw [f_trace y ht]
      rcases hone ⟨y.val, ht⟩ with hfront | hD
      · exact Or.inl (hX.frontier_subset hfront)
      · exact Or.inr hD
  · intro y
    by_cases hy : y.val ∈ X
    · rw [f_old y hy]
      exact ⟨Path.refl y.val, fun _ => y.property⟩
    · let z : (Y \ interior X : Set (W U)) :=
        ⟨y.val, y.property, fun hi => hy (interior_subset hi)⟩
      let γ : Path y.val (f y) :=
        ⟨⟨fun t => H (t, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          hzero z, (f_trace y z.property).symm⟩
      exact ⟨γ, fun t => (hstay t z).1⟩
  · intro s y hs
    by_cases hy : y.val ∈ X
    · rw [f_old y hy]
      exact ⟨Path.refl y.val, fun _ => ⟨y.property, hs⟩⟩
    · let z : (Y \ interior X : Set (W U)) :=
        ⟨y.val, y.property, fun hi => hy (interior_subset hi)⟩
      let γ : Path y.val (f y) :=
        ⟨⟨fun t => H (t, z), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
          hzero z, (f_trace y z.property).symm⟩
      refine ⟨γ, ?_⟩
      intro t
      refine ⟨(hstay t z).1, ?_⟩
      cases s with
      | bottom => exact hbottom t z hs
      | top => exact htop t z hs
end Poincare4D.H1.Handle.H1I2
