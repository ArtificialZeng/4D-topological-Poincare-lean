import GPLCompactIncidenceCores
import GPLPreparedTileProduct

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {T : ImmersedSurface M g} {P : Problem D S T}

/-- A compact set in an original chart has a closed metric band inside
the same chart, for the stored metric. -/
private def closedBand (D : Geometry M) (e : ℝ) (s : Set M.Space) : Set M.Space :=
  let : MetricSpace M.Space := D.metric
  Metric.cthickening e s

private theorem band_closed (D : Geometry M) (e : ℝ) (s : Set M.Space) :
    IsClosed (closedBand D e s) := by
  have h : @IsClosed M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (closedBand D e s) := by
    let : MetricSpace M.Space := D.metric
    exact Metric.isClosed_cthickening
  rwa [D.compatible] at h

/-- Prepared tiles for the compact component retained from the original
prepared open, including the portion near the original fixed set. -/
theorem protectedCoreTiles_holds (P : Problem D S T) (K : OriginalIncidenceCover P)
    (cores : OriginalIncidenceCores K) : protectedCoreTilesTarget K cores := by
  let p₁ : A → M.Space := M.into ∘ f
  let p₂ : B → M.Space := M.into ∘ g
  have hp₁ : Continuous p₁ := M.into.continuous.comp f.continuous
  have hp₂ : Continuous p₂ := M.into.continuous.comp g.continuous
  let Y := p₂ '' (P.second.window ∩ p₂ ⁻¹' cores.protectedCore)
  have hY : IsCompact Y :=
    (P.second.compact.inter_right (cores.protected_closed.preimage hp₂)).image hp₂
  let ι := Fin D.atlas.count
  let chart (i : ι) := M.charts.chart (D.atlas.anchor i)
  have hCover : Y ⊆ ⋃ i : ι, (chart i).source := by
    rintro _ ⟨b, hb, rfl⟩
    have hreg : p₂ b ∈ M.charts.regular := T.image_regular b (P.second.regular hb.1)
    obtain ⟨i, hi⟩ := D.atlas.cover (p₂ b) hreg
    exact mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨V, hc, hsub, hcover⟩ := compact_cores_subcover D hY
    (fun i : ι => (chart i).source) (fun i => (chart i).open_source) hCover
  have margin (i : ι) : ∃ e > 0, closedBand D e (V i) ⊆ (chart i).source := by
    let : MetricSpace M.Space := D.metric
    have hc' : @IsCompact M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (V i) := by
      rw [D.compatible]
      exact hc i
    have ho : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (chart i).source := by
      rw [D.compatible]
      exact (chart i).open_source
    exact hc'.exists_cthickening_subset_open ho (hsub i)
  choose e he heV using margin
  let A₀ (i : ι) (j : Fin P.first.count) :=
    (P.first.piece j).compactSet ∩ p₁ ⁻¹' closedBand D (e i) (V i)
  let B₀ (i : ι) (j : Fin P.second.count) :=
    (P.second.piece j).compactSet ∩ p₂ ⁻¹' (V i ∩ cores.protectedCore)
  let : T2Space M.Space := D.ambient_t2
  have hA (i : ι) (j : Fin P.first.count) : IsCompact (A₀ i j) :=
    (P.first.piece j).compact.inter_right ((band_closed D (e i) (V i)).preimage hp₁)
  have hB (i : ι) (j : Fin P.second.count) : IsCompact (B₀ i j) :=
    (P.second.piece j).compact.inter_right
      (((hc i).isClosed.inter cores.protected_closed).preimage hp₂)
  choose first _ hFslot hFK using fun i : ι => fun j : Fin P.first.count =>
    rechart_compact_piece (P.first.piece j) i (hA i j) inter_subset_left
      (fun _ ha => heV i ha.2)
  choose second _ hGslot hGK using fun i : ι => fun j : Fin P.second.count =>
    rechart_compact_piece (P.second.piece j) i (hB i j) inter_subset_left
      (fun _ hb => hsub i hb.2.1)
  have htr (i : ι) (j : Fin P.first.count) (k : Fin P.second.count)
      (a : A) (_ : a ∈ (first i j).compactSet) (b : B) (hb : b ∈ (second i k).compactSet)
      (hab : f a = g b) : TransverseAt S T a b := by
    rw [hGK i k] at hb
    apply K.prepared a b _ hab
    rw [hab]
    exact cores.protected_inside hb.2.2
  let τ := ι × Fin P.first.count × Fin P.second.count
  let J (t : τ) := preparedTileProduct (first t.1 t.2.1) (second t.1 t.2.2)
    ((hGslot t.1 t.2.2).trans (hFslot t.1 t.2.1).symm)
    (second t.1 t.2.2).compactSet (second t.1 t.2.2).compact Subset.rfl
    (htr t.1 t.2.1 t.2.2)
  let q := Fintype.equivFin τ
  have hmin (t : Finset ι) : ∃ r > 0, ∀ i ∈ t, r ≤ e i := by
    induction t using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i t _ ih =>
      obtain ⟨r, hr, hδ⟩ := ih
      refine ⟨min (e i) r, lt_min (he i) hr, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hδ j hj)
  obtain ⟨r, hr, hall⟩ := hmin Finset.univ
  let δ := min r P.buffer
  refine ⟨⟨_, fun t => J (q.symm t), δ, lt_min hr P.buffer_pos, ?_⟩⟩
  intro a b hb hd
  have hw := original_near_windows P a b (hd.trans_le (min_le_right _ _))
  have hy : p₂ b ∈ Y := ⟨b, ⟨hw.2, hb⟩, rfl⟩
  obtain ⟨i, hVi⟩ := mem_iUnion.mp (hcover hy)
  have hVi' : p₂ b ∈ V i := interior_subset hVi
  obtain ⟨j, hj⟩ := mem_iUnion.mp (P.first.cover hw.1)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (P.second.cover hw.2)
  have haBand : p₁ a ∈ closedBand D (e i) (V i) := by
    let : MetricSpace M.Space := D.metric
    exact Metric.mem_cthickening_of_dist_le (p₁ a) (p₂ b) _ _ hVi'
      (hd.le.trans ((min_le_left _ _).trans (hall i (Finset.mem_univ _))))
  have haJ : a ∈ (first i j).compactSet := by
    rw [hFK i j]
    exact ⟨interior_subset hj, haBand⟩
  have hbJ : b ∈ (second i k).compactSet := by
    rw [hGK i k]
    exact ⟨interior_subset hk, hVi', hb⟩
  refine ⟨q (i,j,k), ?_⟩
  rw [q.symm_apply_apply]
  exact preparedTileProduct_carries _ _ _ _ _ _ _ haJ hbJ

end Poincare4D.GPL.Global
