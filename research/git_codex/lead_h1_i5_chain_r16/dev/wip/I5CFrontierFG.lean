import I5CFrontierCover
import I5CFrontierFGCore

/-!
# §10 H1 Improvement 5 (`I5C`) — Unconditional Proof of L1 (`FrontierPi1FGLeaf`)

Proves `frontierPi1FGLeaf_holds : FrontierPi1FGLeaf U` with NO open hypotheses by decomposing
the compact neat frontier into finitely many compact path components, applying
`groupFG_of_semilocally_sc_metric` to each, and uniting the resulting finite loop lists.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric CategoryTheory
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I5C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem frontierPi1FGLeaf_holds : FrontierPi1FGLeaf U := by
  classical
  intro X ⟨N⟩ hcomp
  have : CompactSpace (frontier X) := isCompact_iff_compactSpace.mp hcomp
  have : LocallyPathConnectedSpace (frontier X) := frontier_locallyPathConnected N
  have : MetrizableSpace (frontier X) := frontier_metrizable hcomp
  letI : MetricSpace (frontier X) := TopologicalSpace.metrizableSpaceMetric (frontier X)
  have hsc := frontier_semilocally_sc N
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun a : frontier X => pathComponent a)
    (fun a => isOpen_pathComponent) (fun a _ => mem_iUnion.mpr ⟨a, mem_pathComponent_self a⟩)
  have hcomp_fg : ∀ a : t, ∃ (k : ℕ) (γ : Fin k → _root_.Path a.val a.val),
      Subgroup.closure (range fun i => (CategoryTheory.End.of ⟦γ i⟧ : FundamentalGroup (frontier X) a.val)) = ⊤ := by
    intro a
    let C : Set (frontier X) := pathComponent a.val
    have hC_closed : IsClosed C := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro z hz
      refine ⟨pathComponent z, ?_, isOpen_pathComponent, mem_pathComponent_self z⟩
      intro w hw hwC
      exact hz (hwC.trans hw.symm)
    have : CompactSpace C := isCompact_iff_compactSpace.mp hC_closed.isCompact
    have : LocallyPathConnectedSpace C := (isOpen_pathComponent (x := a.val)).locallyPathConnectedSpace
    have : PathConnectedSpace C := isPathConnected_iff_pathConnectedSpace.mp isPathConnected_pathComponent
    have hscC : ∀ z : C, ∃ A : Set C, A ∈ 𝓝 z ∧
        ∀ {x y : C} (p q : _root_.Path x y), range p ⊆ A → range q ⊆ A → p.Homotopic q := by
      intro z
      obtain ⟨A, hA_nhds, hA_triv⟩ := hsc z.val
      refine ⟨(Subtype.val : C → frontier X) ⁻¹' A,
        continuous_subtype_val.continuousAt.preimage_mem_nhds hA_nhds, ?_⟩
      intro x y p q hp hq
      have hhom := hA_triv (p.map continuous_subtype_val) (q.map continuous_subtype_val)
        (by rintro _ ⟨s, rfl⟩; exact hp ⟨s, rfl⟩) (by rintro _ ⟨s, rfl⟩; exact hq ⟨s, rfl⟩)
      obtain ⟨H⟩ := hhom
      have hHmem : ∀ st : unitInterval × unitInterval, H st ∈ C := fun st => by
        have hpth : _root_.Path x.val (H st) :=
          ⟨⟨fun u => H (⟨u * st.1, mul_nonneg u.2.1 st.1.2.1, mul_le_one₀ u.2.2 st.1.2.1 st.1.2.2⟩,
            ⟨u * st.2, mul_nonneg u.2.1 st.2.1, mul_le_one₀ u.2.2 st.2.1 st.2.2⟩),
            H.continuous.comp ((continuous_id.mul continuous_const).subtype_mk _ |>.prodMk
              ((continuous_id.mul continuous_const).subtype_mk _))⟩,
            by simpa using (H.map_zero_left 0).trans p.source, by simp⟩
        exact x.property.trans ⟨hpth⟩
      exact ⟨{
        toFun := fun st => ⟨H st, hHmem st⟩
        continuous_toFun := H.continuous.subtype_mk hHmem
        map_zero_left := fun s => Subtype.ext (H.map_zero_left s)
        map_one_left := fun s => Subtype.ext (H.map_one_left s)
        prop' := fun u s hs => Subtype.ext (H.prop' u s hs) }⟩
    let aC : C := ⟨a.val, mem_pathComponent_self a.val⟩
    obtain ⟨S, hS_top⟩ := Group.fg_iff'.mp (groupFG_of_semilocally_sc_metric hscC aC)
    let eS := S.equivFin
    let loopC : Fin S.card → _root_.Path aC aC := fun i => (eS.symm i).val.asHom.out
    refine ⟨S.card, fun i => (loopC i).map continuous_subtype_val, top_unique fun g _ => ?_⟩
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
    have hpC : ∀ s, p s ∈ C := fun s => ⟨p.truncate s⟩
    let pC : _root_.Path aC aC :=
      ⟨⟨fun s => ⟨p s, hpC s⟩, p.continuous.subtype_mk hpC⟩, Subtype.ext p.source, Subtype.ext p.target⟩
    have hpC_mem : (CategoryTheory.End.of ⟦pC⟧ : FundamentalGroup C aC) ∈ Subgroup.closure (S : Set _) := by
      rw [hS_top]; trivial
    let f : FundamentalGroup C aC →* FundamentalGroup (frontier X) a.val :=
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ aC
    have hmap : f (CategoryTheory.End.of ⟦pC⟧) = CategoryTheory.End.of ⟦p⟧ := by
      apply CategoryTheory.End.ext; rfl
    rw [← hmap]
    refine Subgroup.closure_induction (p := fun h _ => f h ∈ Subgroup.closure _) ?_ ?_ ?_ ?_ hpC_mem
    · intro h hh
      refine Subgroup.subset_closure ⟨eS ⟨h, hh⟩, ?_⟩
      apply CategoryTheory.End.ext
      change Path.Homotopic.Quotient.map _ _ = _
      have h1 : (⟦loopC (eS ⟨h, hh⟩)⟧ : Path.Homotopic.Quotient aC aC) = h.asHom := by
        dsimp [loopC]; rw [Equiv.symm_apply_apply]; exact Quotient.out_eq h.asHom
      rw [← h1]; rfl
    · rw [map_one]; exact Subgroup.one_mem _
    · intro x y _ _ hx hy; rw [map_mul]; exact Subgroup.mul_mem _ hx hy
    · intro x _ hx; rw [map_inv]; exact Subgroup.inv_mem _ hx
  choose k γ hγ using hcomp_fg
  let idxT := Σ a : t, Fin (k a)
  let eIdx : idxT ≃ Fin (Fintype.card idxT) := Fintype.equivFin idxT
  let base : Fin (Fintype.card idxT) → frontier X := fun i => (eIdx.symm i).1.val
  let loop : ∀ i, _root_.Path (base i) (base i) := fun i => γ (eIdx.symm i).1 (eIdx.symm i).2
  refine ⟨Fintype.card idxT, base, loop, fun x => top_unique fun g _ => ?_⟩
  obtain ⟨a, hat, hxa⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  obtain ⟨β⟩ := hxa.symm
  let φ := fundamentalGroupChangeBasepoint β
  have hmem_a : φ.symm g ∈ Subgroup.closure (range fun j =>
      (CategoryTheory.End.of ⟦γ ⟨a, hat⟩ j⟧ : FundamentalGroup (frontier X) a)) := by
    rw [hγ ⟨a, hat⟩]; trivial
  have hsub : Subgroup.closure (range fun j => φ (CategoryTheory.End.of ⟦γ ⟨a, hat⟩ j⟧)) ≤
      Subgroup.normalClosure {h | ∃ (i : Fin (Fintype.card idxT)) (β' : _root_.Path x (base i)),
        h = fundamentalGroupChangeBasepoint β' (CategoryTheory.End.of ⟦loop i⟧)} := by
    refine Subgroup.closure_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine Subgroup.subset_normalClosure ⟨eIdx ⟨⟨a, hat⟩, j⟩, ?_⟩
    have hbase : base (eIdx ⟨⟨a, hat⟩, j⟩) = a := by simp [base]
    refine ⟨β.cast rfl hbase.symm, ?_⟩
    apply CategoryTheory.End.ext
    have hEq : (⟨⟨a, hat⟩, j⟩ : idxT) = eIdx.symm (eIdx ⟨⟨a, hat⟩, j⟩) := (eIdx.symm_apply_apply _).symm
    cases hEq
    rfl
  have hφg : φ (φ.symm g) ∈ Subgroup.closure (range fun j => φ (CategoryTheory.End.of ⟦γ ⟨a, hat⟩ j⟧)) := by
    refine Subgroup.closure_induction (p := fun h _ => φ h ∈ Subgroup.closure _) ?_ ?_ ?_ ?_ hmem_a
    · rintro _ ⟨j, rfl⟩; exact Subgroup.subset_closure ⟨j, rfl⟩
    · rw [map_one]; exact Subgroup.one_mem _
    · intro u v _ _ hu hv; rw [map_mul]; exact Subgroup.mul_mem _ hu hv
    · intro u _ hu; rw [map_inv]; exact Subgroup.inv_mem _ hu
  simpa only [MulEquiv.apply_symm_apply] using hsub hφg

end Poincare4D.H1.Handle.I5C
