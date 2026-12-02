import B2SManifoldRankPatch

noncomputable section
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S.ManifoldRank
open DifferentialGeometry.Topology.PartialDiffeomorph (extendedChart)

variable {L : Type} [TopologicalSpace L] [ChartedSpace E4 L]

/-- Process finitely many compact rim cores with their original charts.
The chart preimage used for the support is chosen again for the current map. -/
theorem finite_rank_patches {ι : Type} (D : DiskInput L) {R : Set ℂ}
    (hR : IsOpen R) (hRs : sphere (0 : ℂ) 1 ⊆ R)
    (p : ι → NativeChart L) (K : ι → Set ℂ)
    (hp : ∀ i, (p i).source ⊆ D.V \ D.A) (hK : ∀ i, IsCompact (K i))
    (hKs : ∀ i, K i ⊆ sphere (0 : ℂ) 1) (hKmap : ∀ i, MapsTo D.F (K i) (p i).source)
    (s : Finset ι) :
    ∃ (G : ℂ → L) (C : Set ℂ), Smooth G ∧
      EqOn G D.F (sphere (0 : ℂ) 1) ∧ G '' closedBall (0 : ℂ) 1 ⊆ D.V ∧
      IsCompact C ∧ C ⊆ R ∧ (∀ z ∉ C, G =ᶠ[𝓝 z] D.F) ∧
      (∀ z ∈ ⋃ i ∈ s, K i, RankAt G z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨D.F, ∅, D.smooth, (fun _ _ => rfl), D.track_in, isCompact_empty,
      empty_subset _, fun _ _ => Filter.EventuallyEq.rfl, ?_⟩
    simp
  | insert i s hi ih =>
    obtain ⟨f,C,hf,hbd,htrack,hC,hCR,hfixed,hrank⟩ := ih
    let A := ⋃ j ∈ s, K j
    have hA : IsCompact A := s.isCompact_biUnion (fun j _ => hK j)
    have hMap : MapsTo f (K i) (p i).source := by
      intro z hz
      rw [hbd (hKs i hz)]
      exact hKmap i hz
    obtain ⟨P⟩ := exists_rank_patch D (p i) (hp i) hf hbd htrack hR
      ((hKs i).trans hRs) (hK i) (hKs i) hMap hA hrank zero_lt_one
    refine ⟨P.core, C ∪ tsupport P.cutoff, P.smooth, P.boundary, P.track,
      hC.union P.compact, union_subset hCR (P.support_inside.trans inter_subset_left), ?_, ?_⟩
    · intro z hz
      exact (P.fixed z (fun ht => hz (Or.inr ht))).trans (hfixed z (fun ht => hz (Or.inl ht)))
    · intro z hz
      rw [Finset.set_biUnion_insert] at hz
      exact P.rank z (Or.comm.mp hz)

private theorem original_boundary_in_avoidance (D : DiskInput L) {z : ℂ}
    (hz : z ∈ sphere (0 : ℂ) 1) : D.F z ∈ D.V \ D.A :=
  ⟨D.track_in (mem_image_of_mem D.F (sphere_subset_closedBall hz)),
    (disjoint_left.mp D.boundary_avoids) (mem_image_of_mem D.F hz)⟩

/-- The frozen arbitrary-manifold preparation with its original topology,
smoothness, boundary values, support, avoidance and full-rank neighborhood. -/
theorem boundaryRankTarget_holds : BoundaryRankTarget := by
  intro L _ _ _ _ _ D R hR hRs
  classical
  let W := D.V \ D.A
  have hW : IsOpen W := D.open_V.sdiff D.closed
  let p : Circle → NativeChart L := fun i =>
    DifferentialGeometry.Topology.PartialDiffeomorph.restrict
      (extendedChart (I := 𝓘(ℝ,E4)) (D.F i.val)) W hW
  have hp (i : Circle) : (p i).source ⊆ W := fun _ hx => hx.2
  let O : Circle → Set ℂ := fun i => D.F ⁻¹' (p i).source
  have hO (i : Circle) : IsOpen (O i) := (p i).open_source.preimage D.smooth.continuous
  have hsO : sphere (0 : ℂ) 1 ⊆ ⋃ i, O i := by
    intro z hz
    refine mem_iUnion.mpr ⟨⟨z,hz⟩,?_⟩
    exact ⟨mem_extChartAt_source (D.F z), original_boundary_in_avoidance D hz⟩
  have hs : IsCompact (sphere (0 : ℂ) 1) := isCompact_sphere _ _
  obtain ⟨s,hsO⟩ := hs.elim_finite_subcover O hO hsO
  obtain ⟨Ks,hKs,hKsO,hcover⟩ := hs.finite_compact_cover s O (fun i _ => hO i) hsO
  let K : Circle → Set ℂ := fun i => Ks i ∩ sphere (0 : ℂ) 1
  have hK (i : Circle) : IsCompact (K i) := (hKs i).inter_right isClosed_sphere
  have hKcircle (i : Circle) : K i ⊆ sphere (0 : ℂ) 1 := inter_subset_right
  have hKmap (i : Circle) : MapsTo D.F (K i) (p i).source := fun _ hz => hKsO i hz.1
  have htotal : sphere (0 : ℂ) 1 ⊆ ⋃ i ∈ s, K i := by
    intro z hz
    have hz' : z ∈ ⋃ i ∈ s, Ks i := hcover ▸ hz
    simp only [mem_iUnion] at hz' ⊢
    obtain ⟨i,hi,hzi⟩ := hz'
    exact ⟨i,hi,hzi,hz⟩
  obtain ⟨G,C,hG,hbd,htrack,hC,hCR,hfixed,hrank⟩ :=
    finite_rank_patches D hR hRs p K hp hK hKcircle hKmap s
  let U := (R ∩ {z | RankAt G z}) ∩ G ⁻¹' W
  have hU : IsOpen U := (hR.inter (isOpen_rank hG)).inter (hW.preimage hG.continuous)
  have hcircle : sphere (0 : ℂ) 1 ⊆ U := by
    intro z hz
    refine ⟨⟨hRs hz, hrank z (htotal hz)⟩,?_⟩
    change G z ∈ W
    rw [hbd hz]
    exact original_boundary_in_avoidance D hz
  refine ⟨G,U,C,hG,hU,hcircle,fun _ hz => hz.1.1,hC,hCR,fun z => hbd z.property,
    hfixed,htrack,?_,fun _ hz => hz.1.2⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hz.2

end Poincare4D.B2S.ManifoldRank
