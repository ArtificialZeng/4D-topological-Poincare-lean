import NativeFiniteWorkingTarget

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeInteriorWorkingRegion

/-- Finite genuine chart sources have second-countable open union, with no
countability hypothesis on their original ambient manifold. -/
theorem finite_chart_union_secondCountable
    {M : Type} [TopologicalSpace M] [ChartedSpace EFour M] (s : Finset M) :
    SecondCountableTopology (⋃ i ∈ s, (chartAt EFour i).source : Set M) := by
  let W : Set M := ⋃ i ∈ s, (chartAt EFour i).source
  let U : s → Set W := fun i => Subtype.val ⁻¹' (chartAt EFour i.val).source
  haveI (i : s) : SecondCountableTopology (U i) := by
    haveI := (chartAt EFour i.val).secondCountableTopology_source
    let f : U i → (chartAt EFour i.val).source := fun p => ⟨p.val.val, p.property⟩
    have hc : IsEmbedding ((Subtype.val : W → M) ∘
        (Subtype.val : U i → W)) :=
      IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have he : IsEmbedding f :=
      (IsEmbedding.of_comp_iff (f := f)
        (g := (Subtype.val : (chartAt EFour i.val).source → M))
        IsEmbedding.subtypeVal).mp hc
    exact he.secondCountableTopology
  have ho (i : s) : IsOpen (U i) :=
    (chartAt EFour i.val).open_source.preimage continuous_subtype_val
  have hc : ⋃ i, U i = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp p.property
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩
  exact secondCountableTopology_of_countable_cover ho hc

/-- The real finite chart cover is selected by compactness; its manifold,
metric, coherence and original native inclusion are then actually derived. -/
theorem nativeFiniteWorkingRegionTarget_holds : nativeFiniteWorkingRegionTarget := by
  intro X _ _ _ _
  letI := nativeInteriorAtlas X
  letI := nativeInteriorIsManifold X
  intro K hK
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : nativeInteriorOpen X => (chartAt EFour x).source)
    (fun x => (chartAt EFour x).open_source)
    (by intro x _; exact mem_iUnion.mpr ⟨x, mem_chart_source EFour x⟩)
  let V : Opens (nativeInteriorOpen X) :=
    ⟨⋃ x ∈ s, (chartAt EFour x).source,
      isOpen_biUnion fun x _ => (chartAt EFour x).open_source⟩
  haveI : SecondCountableTopology V := finite_chart_union_secondCountable s
  haveI : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace EFour _
  haveI : SigmaCompactSpace V := inferInstance
  refine ⟨V, hs, inferInstance,
    DifferentialGeometry.Geometry.nonempty_smoothRiemannianMetric, inferInstance, ?_⟩
  exact DifferentialGeometry.isLocalDiffeomorph_comp
    (native_interior_inclusion_localDiffeomorph X)
    (DifferentialGeometry.isLocalDiffeomorph_subtype_val (I := IFour) V)

#print axioms finite_chart_union_secondCountable
#print axioms nativeFiniteWorkingRegionTarget_holds
end Poincare4D.NativeInteriorWorkingRegion
