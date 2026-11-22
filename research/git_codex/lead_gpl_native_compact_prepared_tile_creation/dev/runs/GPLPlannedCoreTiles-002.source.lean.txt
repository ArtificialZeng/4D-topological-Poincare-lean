import GPLCompactIncidenceCores
import GPLPreparedTileProduct

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {x : M.Space} {C : CommonCapture P x}
  {L : FixedChartPlan C} {R : CumulativeWindowState P Q}

/-- The literal terminal map of a completed planned step prepares all
compact pairs on the original core, including the off-incidence pairs
needed for future small moves. -/
theorem plannedCoreTiles_holds {n : ℕ} {I : Fin n → PreparedTile S' T D} {b ε : ℝ}
    (W : PlannedSardStep L R I b ε) (K : Set M.Space) : plannedCoreTilesTarget W K := by
  intro hclosed hinside
  have hmove (y : M.Space) : D.metric.dist (W.cumulative.mark.H y) y < L.δ :=
    (W.cumulative_small y).trans_le W.cumulative_budget
  obtain ⟨F⟩ := fixedWindowRefresh_holds P x C L W.refreshed.problem W.cumulative.mark hmove
  let ι := ↥(P.first.captureIndices x)
  let κ := ↥(P.second.captureIndices x)
  let B₀ (j : κ) := (C.second.piece j).compactSet ∩ (M.into ∘ g) ⁻¹' K
  have hB (j : κ) : IsCompact (B₀ j) := (C.second.piece j).compact.inter_right
    (hclosed.preimage (M.into.continuous.comp g.continuous))
  have hBq (j : κ) : B₀ j ⊆ (C.second.piece j).compactSet := inter_subset_left
  have hslot (i : ι) (j : κ) : (C.second.piece j).slot = (F.first i).slot :=
    (C.second.common_slot j).trans (F.first_slot i).symm
  have htrans (i : ι) (j : κ) (a : A) (_ : a ∈ (F.first i).compactSet) (b : B)
      (hb : b ∈ B₀ j) (he : moved (W.family.lift W.v 1) f' a = g b) :
      TransverseAt W.immersion T a b := W.native_inner a b he (hinside hb.2)
  let J (ij : ι × κ) := preparedTileProduct (F.first ij.1) (C.second.piece ij.2)
    (hslot ij.1 ij.2) (B₀ ij.2) (hB ij.2) (hBq ij.2) (htrans ij.1 ij.2)
  let e := Fintype.equivFin (ι × κ)
  refine ⟨⟨_, fun i => J (e.symm i), L.δ, L.δ_pos, ?_⟩, rfl⟩
  intro a b hb hd
  let : MetricSpace M.Space := D.metric
  have hw := original_near_windows P a b (hd.trans_le (by linarith [L.δ_buffer, P.buffer_pos]))
  have hy : dist (M.into (g b)) x < C.η / 2 :=
    L.support_inner (L.middle_outer (L.inner_middle (hinside hb)))
  have hd' : dist (M.into (f a)) (M.into (g b)) < L.δ := hd
  have haLarge : M.into (f a) ∈ D.captureBall x (2 * C.η) := by
    change dist (M.into (f a)) x ≤ 2 * C.η
    linarith [dist_triangle (M.into (f a)) (M.into (g b)) x, L.δ_half, C.positive]
  have hbLarge : M.into (g b) ∈ D.captureBall x (2 * C.η) := by
    change dist (M.into (g b)) x ≤ 2 * C.η
    linarith [C.positive]
  obtain ⟨i, _, hi⟩ := C.first.covers a hw.1 haLarge
  obtain ⟨j, _, hj⟩ := C.second.covers b hw.2 hbLarge
  have ha : a ∈ (F.first i).compactSet := by rwa [F.first_compact i]
  refine ⟨e (i,j), ?_⟩
  rw [e.symm_apply_apply]
  exact preparedTileProduct_carries _ _ _ _ _ _ _ ha ⟨hj, hb⟩

/-- The exact closed component of the immutable original cover is an
instance of the terminal tile producer. -/
theorem OriginalIncidenceCores.tiles_after_plan {K : OriginalIncidenceCover P}
    (cores : OriginalIncidenceCores K) (i : Fin K.n)
    (R₀ : CumulativeWindowState P Q) {n : ℕ} {I : Fin n → PreparedTile S' T D}
    {b ε : ℝ} (W : PlannedSardStep (K.plan i) R₀ I b ε) :
    ∃ F : PreparedCoreFamily P W.refreshed.problem (cores.core i), F.δ = (K.plan i).δ :=
  plannedCoreTiles_holds W (cores.core i) (cores.closed i) (cores.inside i)

end Poincare4D.GPL.Global
