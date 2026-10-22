import FixedSheetCoverLocal

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFixedSheetFiniteCover
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open ActualFixedSheetTransverseStep CoreReembedding.WhitneyGeneralPosition
open DifferentialGeometry.Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Compactness is derived for the whole original coincidence set. No
finiteness or mixed transversality is required. -/
theorem originalMixedCoincidences_compact
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : Continuous d) (hg : Continuous g) (C : Set ℂ) (hC : IsCompact C) :
    IsCompact (originalMixedCoincidences d g C) := by
  exact (hC.prod (isCompact_univ : IsCompact (univ : Set (CellBoundary 3)))).inter_right
    (isClosed_eq (hd.comp continuous_fst) (hg.comp continuous_snd))

/-- An actual finite subcover, reindexed by Fin n; the zero-index case is
permitted and no arbitrary dummy coincidence is selected. -/
theorem exists_indexed_fixed_sheet_cover
    (d : ℂ → X) (g : CellBoundary 3 → X)
    (hd : ContMDiff IPlane JFour ∞ d) (hg : ContMDiff SphereModel JFour ∞ g)
    (C U : Set ℂ) (hC : IsCompact C) (hU : IsOpen U)
    (hmove : ∀ q ∈ originalMixedCoincidences d g C,
      q.1 ∈ U ∧ JFour.IsInteriorPoint (d q.1)) :
    ∃ (n : ℕ) (center : Fin n → MixedSpace)
      (data : ∀ i, FixedSheetCoverData d g U (center i)),
      (∀ i, center i ∈ originalMixedCoincidences d g C) ∧
      originalMixedCoincidences d g C ⊆ ⋃ i, interior (data i).pairCore := by
  classical
  let M := originalMixedCoincidences d g C
  have hM : IsCompact M := originalMixedCoincidences_compact d g hd.continuous hg.continuous C hC
  have hlocal (p : M) : Nonempty (FixedSheetCoverData d g U p) :=
    exists_fixed_sheet_cover_data d g hd hg U hU p
      (hmove p p.property).1 p.property.2 (hmove p p.property).2
  let data : ∀ p : M, FixedSheetCoverData d g U p := fun p => Classical.choice (hlocal p)
  obtain ⟨t,ht⟩ := hM.elim_finite_subcover (fun i => interior (data i).pairCore)
    (fun _ => isOpen_interior)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,(data ⟨p,hp⟩).center_in_core⟩)
  let T := {i : M // i ∈ t}
  let E : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let center : Fin (Fintype.card T) → MixedSpace := fun i => (E.symm i).val.val
  let a : ∀ i, FixedSheetCoverData d g U (center i) := fun i => data (E.symm i).val
  refine ⟨Fintype.card T,center,a,?_,?_⟩
  · intro i
    exact (E.symm i).val.property
  · intro p hp
    obtain ⟨i,hi,hpA⟩ := mem_iUnion₂.mp (ht hp)
    refine mem_iUnion.mpr ⟨E ⟨i,hi⟩,?_⟩
    change p ∈ interior (data (E.symm (E ⟨i,hi⟩)).val).pairCore
    rw [E.symm_apply_apply]
    exact hpA

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X] in
/-- Residual compactness does not rely on any coincidence being transverse. -/
theorem mixedResidual_compact {n : ℕ} (C : Set ℂ) (hC : IsCompact C)
    (K : Fin n → Set MixedSpace) : IsCompact (mixedResidual C K) := by
  exact (hC.prod (isCompact_univ : IsCompact (univ : Set (CellBoundary 3)))).diff
    (isOpen_iUnion (fun _ => isOpen_interior))

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X] in
/-- Every original zero was genuinely covered, so the compact residual has
none. This is the initial vacuous condition for the finite Sard chooser. -/
theorem mixedResidual_no_original_coincidences {n : ℕ}
    (d : ℂ → X) (g : CellBoundary 3 → X) (C : Set ℂ)
    (K : Fin n → Set MixedSpace)
    (hcover : originalMixedCoincidences d g C ⊆ ⋃ i, interior (K i)) :
    ∀ q ∈ mixedResidual C K, d q.1 ≠ g q.2 := by
  intro q hq heq
  exact hq.2 (hcover ⟨hq.1,heq⟩)

theorem fixedSheetFiniteCoverTarget_holds : fixedSheetFiniteCoverTarget := by
  intro X _ _ _ _ d g hd hg C U hC hU hmove
  obtain ⟨n,center,data,hcenters,hcover⟩ :=
    exists_indexed_fixed_sheet_cover d g hd hg C U hC hU hmove
  have hno := mixedResidual_no_original_coincidences d g C
    (fun i => (data i).pairCore) hcover
  exact ⟨n,center,data,hcenters,hcover,
    mixedResidual_compact C hC (fun i => (data i).pairCore),hno,
    fun q hq heq => (hno q hq heq).elim⟩

/-- A nonempty original coincidence set forces a genuinely positive finite
cover size, rather than a vacuous empty-family output. -/
theorem cover_size_pos_of_coincidence {n : ℕ}
    (d : ℂ → X) (g : CellBoundary 3 → X) (C U : Set ℂ)
    (center : Fin n → MixedSpace) (data : ∀ i, FixedSheetCoverData d g U (center i))
    (hcover : originalMixedCoincidences d g C ⊆ ⋃ i, interior (data i).pairCore)
    (hne : (originalMixedCoincidences d g C).Nonempty) : 0 < n := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨i,_⟩ := mem_iUnion.mp (hcover hq)
  exact Nat.zero_lt_of_lt i.isLt

#print axioms fixedSheetFiniteCoverTarget_holds
end Poincare4D.ActualFixedSheetFiniteCover
