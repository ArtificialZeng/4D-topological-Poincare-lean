import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B2_OnePassCorridorEngine4D

set_option maxSynthPendingDepth 3

noncomputable section


noncomputable section
namespace Poincare4DModern.Core.CdxAstraV3B
open Set Metric Topology Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M]

/-- Compactness of the unit circle gives a radius on which every outer meridian
continues to miss a closed obstacle. -/
private theorem rim_buffer (T : Euc 2 → Euc4) (hT : Continuous T) (f : Euc4 → M)
    {V : Set Euc4} (hV : IsOpen V) (hf : ContinuousOn f V)
    {C : Set M} (hC : IsClosed C)
    (h0 : ∀ z : BoundaryS1, T z.1 ∈ V ∧ f (T z.1) ∉ C) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ z : BoundaryS1, f (T ((1+ε) • z.1)) ∉ C := by
  obtain ⟨ρ, hρ, hbuf⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_thickening_subset_open
    ((hf.isOpen_inter_preimage hV hC.isOpen_compl).preimage hT) (fun z hz => h0 ⟨z, hz⟩)
  refine ⟨ρ/2, by positivity, fun ε hε hle z => ?_⟩
  apply (hbuf ?_).2
  refine Metric.mem_thickening_iff.mpr ⟨z.1, z.2, ?_⟩
  rw [dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hε.le, norm_eq_one_of_boundaryS1, mul_one]
  linarith

variable [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K' : Set M} {b : FramedDiskBoundary M K'}

/-- Uniform exterior base clearance at a chosen retained base point. -/
theorem base_rim_avoids_closed (st : SmoothModelSurfaceStage4D b)
    {C : Set M} (hC : IsClosed C) (ha : Disjoint st.toThickened.thickening C)
    (u : Euc 2) (hu : ‖u‖ < 1) (hret : ∀ j,
      punctureRadius st.toThickened.genus < ‖u - punctureCenter st.toThickened.genus j‖) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ z : BoundaryS1,
      st.baseMap (euc2ProdToEuc4 (u, (1+ε) • z.1)) ∉ C := by
  apply rim_buffer (fun v => euc2ProdToEuc4 (u, v))
    (euc2ProdToEuc4CLM.continuous.comp (continuous_const.prodMk continuous_id))
    st.baseMap st.isOpen_baseOpenDom st.contMDiffOn_baseMap.continuousOn hC
  intro z
  have hm : euc2ProdToEuc4 (u, z.1) ∈ handleToEuc4 '' puncturedDiscBase st.toThickened.genus st.genus_pos :=
    ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, boundaryS1ToD2 z), fun j => (hret j).le, rfl⟩
  refine ⟨st.base_subset_dom hm, Set.disjoint_left.mp ha ?_⟩
  rw [st.thickening_eq]
  exact Or.inl ⟨_, hm, rfl⟩

/-- Uniform exterior torus clearance at a chosen punctured-torus point. -/
theorem torus_rim_avoids_closed (st : SmoothModelSurfaceStage4D b)
    {C : Set M} (hC : IsClosed C) (ha : Disjoint st.toThickened.thickening C)
    (j : Fin st.toThickened.genus) (θ φ : BoundaryS1) (hθφ : (θ, φ) ∈ torusPunctured2D) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ z : BoundaryS1,
      st.torusMap j (torusThickMap θ.1 φ.1 ((1+ε) • z.1)) ∉ C := by
  apply rim_buffer (fun v => torusThickMap θ.1 φ.1 v)
    (s32c_torusThickMap_continuous.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
    (st.torusMap j) (st.isOpen_torusOpenDom j) (st.contMDiffOn_torusMap j).continuousOn hC
  intro z
  have hm : torusThickMap θ.1 φ.1 z.1 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), boundaryS1ToD2 z), ⟨hθφ, trivial⟩, rfl⟩
  refine ⟨st.torus_subset_dom j hm, Set.disjoint_left.mp ha ?_⟩
  rw [st.thickening_eq]
  exact Or.inr (Set.mem_iUnion.mpr ⟨j, _, hm, rfl⟩)

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- A wall-clear filling with a meridian clear of the second obstacle yields
a constant-in-time corridor meeting the vertical-corridor specification. -/
theorem constant_cap_corridor {C W K U : Set M} (bd : ℝ → BoundaryS1 → M)
    (hRim : ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ → ∀ z, bd ε z ∉ C)
    (hCap : ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ D : C(ClosedD2, M), (∀ z, D (boundaryS1ToD2 z) = bd ε z) ∧
        Disjoint (Set.range D) K ∧ Set.range D ⊆ U ∧ Disjoint (Set.range D) W) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ (H : C(unitInterval × BoundaryS1, M)) (D : C(ClosedD2, M)) (θ d : ℝ), 0 < d ∧
        (∀ z, H (0,z) = bd ε z) ∧ (∀ z, H (1,z) = D (boundaryS1ToD2 z)) ∧
        Disjoint (Set.range H ∪ Set.range D) K ∧ (Set.range H ∪ Set.range D ⊆ U) ∧
        Disjoint (Set.range H) C ∧ Disjoint (Set.range D) W ∧
        (∀ a : ℝ, |a - θ| ≤ d → ∀ s : unitInterval, H (s, r2bUnitCircle a) ∉ W) := by
  obtain ⟨ρ, hρ, hR⟩ := hRim
  obtain ⟨σ, hσ, hD⟩ := hCap
  refine ⟨min ρ σ, lt_min hρ hσ, fun ε hε hle => ?_⟩
  obtain ⟨D, hb, hK, hU, hW⟩ := hD ε hε (hle.trans (min_le_right _ _))
  let H : C(unitInterval × BoundaryS1, M) :=
    ⟨fun q => D (boundaryS1ToD2 q.2),
      D.continuous.comp (continuous_boundaryS1ToD2.comp continuous_snd)⟩
  have hsub : Set.range H ⊆ Set.range D := by
    rintro _ ⟨q, rfl⟩
    exact ⟨boundaryS1ToD2 q.2, rfl⟩
  have hu : Set.range H ∪ Set.range D = Set.range D := Set.union_eq_right.mpr hsub
  refine ⟨H, D, 0, 1, zero_lt_one, hb, fun _ => rfl, by rwa [hu], by rwa [hu], ?_, hW, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨q, rfl⟩
    change D (boundaryS1ToD2 q.2) ∉ C
    rw [hb]
    exact hR ε hε (hle.trans (min_le_left _ _)) q.2
  · exact fun a _ s => Set.disjoint_left.mp hW (hsub ⟨(s, r2bUnitCircle a), rfl⟩)

#print axioms base_rim_avoids_closed
#print axioms torus_rim_avoids_closed
#print axioms constant_cap_corridor
end Poincare4DModern.Core.CdxAstraV3B
