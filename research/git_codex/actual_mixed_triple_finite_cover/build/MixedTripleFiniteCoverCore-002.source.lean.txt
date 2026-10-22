import OriginalMixedTripleGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMixedTripleFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualMixedTripleExclusion ActualFixedSheetTransverseStep
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Compactness supplies a true finite subcover. No enumeration of all mixed
triples, discreteness of fixed-sphere fibres, or nonempty set is assumed. -/
theorem exists_indexed_original_mixed_triple_data
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (ht : NativeSelfTransverse d S)
    (hmove : ∀ q∈mixedTriples d g S, q.1∈U ∧ q.2.1∈U) :
    ∃ (n : ℕ) (center : Fin n → MixedTriple)
      (data : ∀ i, MixedTripleCoverData d g U (center i)),
      (∀ i, center i∈mixedTriples d g S) ∧
      mixedTriples d g S ⊆ ⋃ i, interior (data i).core := by
  classical
  have hfin := (finiteTransverseSelfPairsTarget_holds X d hd S hS himm hint ht).2.1
  let M := mixedTriples d g S
  have hM : IsCompact M := originalMixedTriples_compact d g hd.continuous hg.continuous S hfin
  have hlocal (p : M) : Nonempty (MixedTripleCoverData d g U p) :=
    exists_original_mixed_triple_data d g hd hg U hU p
      (hmove p p.property).1 (hmove p p.property).2
      p.property.2.2.1 p.property.2.2.2.1 p.property.2.2.2.2
      (hint _ p.property.1)
  let data : ∀ p : M, MixedTripleCoverData d g U p := fun p => Classical.choice (hlocal p)
  obtain ⟨t,htcover⟩ := hM.elim_finite_subcover (fun p => interior (data p).core)
    (fun _ => isOpen_interior)
    (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,(data ⟨q,hq⟩).center_core⟩)
  let T := {p : M // p ∈ t}
  let E : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let center : Fin (Fintype.card T) → MixedTriple := fun i => (E.symm i).val.val
  let a : ∀ i, MixedTripleCoverData d g U (center i) := fun i => data (E.symm i).val
  refine ⟨Fintype.card T,center,a,?_,?_⟩
  · intro i
    exact (E.symm i).val.property
  · intro q hq
    obtain ⟨p,hp,hqA⟩ := mem_iUnion₂.mp (htcover hq)
    refine mem_iUnion.mpr ⟨E ⟨p,hp⟩,?_⟩
    change q∈interior (data (E.symm (E ⟨p,hp⟩)).val).core
    rw [E.symm_apply_apply]
    exact hqA

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- An actually empty mixed-triple set admits the genuine zero-index family;
there is no selected dummy coincidence or nonempty-index premise. -/
theorem empty_original_mixed_triple_cover
    (d : ℂ → X) (g : CellBoundary 3 → X) (S U : Set ℂ)
    (hempty : mixedTriples d g S = ∅) :
    ∃ (center : Fin 0 → MixedTriple)
      (data : ∀ i, MixedTripleCoverData d g U (center i)),
      (∀ i, center i∈mixedTriples d g S) ∧
      mixedTriples d g S ⊆ ⋃ i, interior (data i).core := by
  refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, ?_⟩
  · intro i
    exact Fin.elim0 i
  · rw [hempty]
    exact empty_subset _

/-- The unchanged full raw cover producer. The separation scale can be chosen
later: the same finite packets work for every positive epsilon. -/
theorem mixedTripleFiniteCoverTarget_holds : mixedTripleFiniteCoverTarget := by
  intro X _ _ _ _ d g hd hg S U hS hU himm hint ht hmove
  obtain ⟨n,center,data,hcenters,hcover⟩ :=
    exists_indexed_original_mixed_triple_data d g hd hg S U hS hU himm hint ht hmove
  refine ⟨n,center,data,hcenters,hcover,?_⟩
  intro ε hε
  exact ⟨mixedTripleResidual_compact S hS ε (fun i => (data i).core),
    mixedTripleResidual_no_original_triples d g S (fun i => (data i).core) hcover ε hε⟩

#print axioms mixedTripleFiniteCoverTarget_holds
end Poincare4D.ActualMixedTripleFiniteCover
