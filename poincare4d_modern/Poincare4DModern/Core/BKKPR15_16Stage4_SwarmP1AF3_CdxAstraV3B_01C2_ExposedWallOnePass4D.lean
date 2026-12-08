import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B2_OnePassCorridorEngine4D

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff InnerProductSpace Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Part of the wall outside the interior of the sets cleared by the final pass. -/
def cdxAstraV3B_exposedStageWall {N : ℕ} {K' : Fin N → Set M}
    {b : ∀ a, FramedDiskBoundary M (K' a)}
    (st : ∀ a, SmoothModelSurfaceStage4D (b a)) (K_keep K_bB : Set M) : Set M :=
  K_bB \ interior (K_keep ∪ ⋃ a, (st a).toThickened.thickening)

/-- The one-pass corridor engine only needs the exposed part of the wall.
The final map misses the keep-set and every stage; every point of its
vertical guiding arcs therefore misses their union as well. -/
theorem cdxAstraV3B_onePass_of_frontier_clearance
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {φ_F : Euc 2 ≃ₜ Euc 2}
    {δ_strip : ℝ} (hδs0 : 0 < δ_strip) (hδs_lt : δ_strip < ρ_c / 4)
    {N_B : ℕ} {B_surf : Fin N_B → Euc 2 → M} (k_self : Fin N_B)
    (hB_cd : ∀ k, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (B_surf k))
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) = B_surf k_self (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      B_surf k v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ k (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 → B_surf k v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    {N : ℕ} {K' : Fin N → Set M} {b : ∀ a : Fin N, FramedDiskBoundary M (K' a)}
    (st : ∀ a : Fin N, SmoothModelSurfaceStage4D (b a))
    (hSt_pw : Pairwise fun a c_a : Fin N =>
      Disjoint (st a).toThickened.thickening (st c_a).toThickened.thickening)
    {K_keep K_bB : Set M} (hKkeep_cl : IsClosed K_keep) (hKbB_cl : IsClosed K_bB)
    (hBdry_sub_keep : ∀ a : Fin N, Set.range (b a).map ⊆ K_keep)
    (hOpen_disj_keep : ∀ a : Fin N, Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) K_keep)
    (hFrontier : ∀ a : Fin N,
      Disjoint (((st a).toThickened.thickening \ Set.range (b a).map) ∩
        frontier (K_keep ∪ ⋃ i, (st i).toThickened.thickening)) K_bB)
    (hSt_disj_MB : ∀ a : Fin N, Disjoint (st a).toThickened.thickening
      (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1))
    (hSt_shell : ∀ a : Fin N, ∀ y ∈ (st a).toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_keep : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_keep ∪ K_bB))
    (hΦ_disj_st : ∀ a : Fin N, Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
      (st a).toThickened.thickening)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_keep ∪ K_bB))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBaseCor : ∀ (a : Fin N) (u₀ : Euc 2), ‖u₀‖ < 1 →
      (∀ j₂ : Fin (st a).toThickened.genus,
        punctureRadius (st a).toThickened.genus < ‖u₀ - punctureCenter (st a).toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ₀ δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) = (st a).baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_keep ∪ ⋃ b : Fin N, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1) ∧
          Disjoint (Set.range D_outer) (cdxAstraV3B_exposedStageWall st K_keep K_bB) ∧
          (∀ θ : ℝ, |θ - θ₀| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ (cdxAstraV3B_exposedStageWall st K_keep K_bB)))
    (hTorCor : ∀ (a : Fin N) (j₂ : Fin (st a).toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ (H_all : C(unitInterval × BoundaryS1, M)) (D_outer : C(ClosedD2, M)) (θ_c δ_arc : ℝ),
          0 < δ_arc ∧
          (∀ z : BoundaryS1, H_all (0, z) =
            (st a).torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          (∀ z : BoundaryS1, H_all (1, z) = D_outer (boundaryS1ToD2 z)) ∧
          Disjoint (Set.range H_all ∪ Set.range D_outer)
            (K_keep ∪ ⋃ b : Fin N, (st b).toThickened.thickening) ∧
          (∀ y ∈ Set.range H_all ∪ Set.range D_outer, dist (r p₀) (r y) < c * η_r2W (r p₀)) ∧
          Disjoint (Set.range H_all) (⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1) ∧
          Disjoint (Set.range D_outer) (cdxAstraV3B_exposedStageWall st K_keep K_bB) ∧
          (∀ θ : ℝ, |θ - θ_c| ≤ δ_arc → ∀ s : unitInterval, H_all (s, r2bUnitCircle θ) ∉ (cdxAstraV3B_exposedStageWall st K_keep K_bB))) :
    let K_MB_near : Set M := ⋃ k : Fin N_B, B_surf k '' Metric.closedBall (0 : Euc 2) 1
    ∃ f_core : Euc 2 → M,
      ContinuousOn f_core parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f_core p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f_core '' parabLens2D) (K_keep ∪ ⋃ a : Fin N, (st a).toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f_core p)) < c * η_r2W (r p₀)) ∧
      (∀ p ∈ parabLens2D, f_core p ∈ K_MB_near →
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          f_core (parabGuidingArcDiffeo (p 0) (p 1) 0 (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉ K_bB) := by
  let S := K_keep ∪ ⋃ a, (st a).toThickened.thickening
  let W := cdxAstraV3B_exposedStageWall st K_keep K_bB
  have hWcl : IsClosed W := hKbB_cl.sdiff isOpen_interior
  have hWsub : K_keep ∪ W ⊆ K_keep ∪ K_bB :=
    Set.union_subset_union_right K_keep Set.sdiff_subset
  have hExposed : ∀ a, Disjoint ((st a).toThickened.thickening \ Set.range (b a).map) W := by
    intro a
    rw [Set.disjoint_left]
    intro y hy hw
    have hyS : y ∈ S := Or.inr (Set.mem_iUnion.mpr ⟨a, hy.1⟩)
    exact Set.disjoint_left.mp (hFrontier a) ⟨hy, subset_closure hyS, hw.2⟩ hw.1
  obtain ⟨g, hgc, hgb, hga, hgs, hcorr⟩ :=
    bdyV2_stage_family_onePass_corridor_pushdown hr hc hL hcL hη_lip
      hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij hΦ_shell hδs0 hδs_lt k_self hB_cd
      hΦ_sheetF hF_strip_clean hG_arc_off_B st hSt_pw hKkeep_cl hWcl
      hBdry_sub_keep hOpen_disj_keep hExposed hSt_disj_MB hSt_shell
      (hΦ_disj_keep.mono_right hWsub) hΦ_disj_st hf_cont hf_bdry
      (hf_disj.mono_right hWsub) hf_shell hBaseCor hTorCor
  refine ⟨g, hgc, hgb, hga, hgs, ?_⟩
  intro p hp hMB τ hτ hbad
  exact hcorr p hp hMB τ hτ ⟨hbad, fun hint =>
    Set.disjoint_left.mp hga ⟨v0VertArcPt p τ, v0VertArcPt_mem_parabLens2D hp hτ, rfl⟩
      (interior_subset hint)⟩

/-- A single-stage push retains the whole closed wall when its exposed
frontier misses the open body and the exterior meridians have clean caps. -/
theorem cdxAstraV3B_pushdown_one_of_frontier_clearance
    {r : M → HalfLine} (hr : Continuous r)
    {η_r2W : ControlRadius} {c L : ℝ}
    (hc : 0 < c) (hL : 0 ≤ L) (hcL : 2 * c + c * L ≤ 1)
    (hη_lip : ∀ x y : HalfLine, |η_r2W x - η_r2W y| ≤ L * dist x y)
    {p₀ : M}
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΦ_shell : ∀ y ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D,
      dist (r p₀) (r y) < c * η_r2W (r p₀))
    {K' : Set M} {b : FramedDiskBoundary M K'} (st : SmoothModelSurfaceStage4D b)
    {K_keep K_bB : Set M} (hKkeep_cl : IsClosed K_keep) (hKbB_cl : IsClosed K_bB)
    (hBdry_sub_keep : Set.range b.map ⊆ K_keep)
    (hOpen_disj : Disjoint (st.toThickened.thickening \ Set.range b.map) K_keep)
    (hFrontier : Disjoint ((st.toThickened.thickening \ Set.range b.map) ∩
      frontier (K_keep ∪ st.toThickened.thickening)) K_bB)
    (hSt_shell : ∀ y ∈ st.toThickened.thickening, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hΦ_disj_keep : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (K_keep ∪ K_bB))
    (hΦ_disj_st : Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) st.toThickened.thickening)
    {f : Euc 2 → M}
    (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ p ∈ parabLensBdry2D, f p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D) (K_keep ∪ K_bB))
    (hf_shell : ∀ p ∈ parabLens2D, dist (r p₀) (r (f p)) < c * η_r2W (r p₀))
    (hBaseCap : ∀ u₀ : Euc 2, ‖u₀‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus < ‖u₀ - punctureCenter st.toThickened.genus j₂‖) →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = st.baseMap (euc2ProdToEuc4 (u₀, (1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) (K_keep ∪ K_bB ∪ st.toThickened.thickening) ∧
          ∀ y ∈ Set.range D, dist (r p₀) (r y) < c * η_r2W (r p₀))
    (hTorCap : ∀ (j₂ : Fin st.toThickened.genus) (θ₀ φ₀ : BoundaryS1),
      (θ₀, φ₀) ∈ torusPunctured2D →
      ∃ r_max > 0, ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r_max →
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 ((1 + r₀) • z.1))) ∧
          Disjoint (Set.range D) (K_keep ∪ K_bB ∪ st.toThickened.thickening) ∧
          ∀ y ∈ Set.range D, dist (r p₀) (r y) < c * η_r2W (r p₀)) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∧
      Disjoint (f' '' parabLens2D) (K_keep ∪ K_bB ∪ st.toThickened.thickening) ∧
      (∀ p ∈ parabLens2D, dist (r p₀) (r (f' p)) < c * η_r2W (r p₀)) := by
  let S := K_keep ∪ st.toThickened.thickening
  let W := K_keep ∪ (K_bB \ interior S)
  have hWcl : IsClosed W := hKkeep_cl.union (hKbB_cl.sdiff isOpen_interior)
  have hSub : W ⊆ K_keep ∪ K_bB := Set.union_subset_union_right _ Set.sdiff_subset
  have hEq : W ∪ st.toThickened.thickening = K_keep ∪ K_bB ∪ st.toThickened.thickening := by
    refine Set.Subset.antisymm (Set.union_subset_union_left _ hSub) ?_
    rintro y ((hk | hb) | hs)
    · exact Or.inl (Or.inl hk)
    · by_cases hi : y ∈ interior S
      · exact (interior_subset hi).elim (fun h => Or.inl (Or.inl h)) Or.inr
      · exact Or.inl (Or.inr ⟨hb, hi⟩)
    · exact Or.inr hs
  have hOpen : Disjoint (st.toThickened.thickening \ Set.range b.map) W := by
    rw [Set.disjoint_left]
    intro y hy hW
    rcases hW with hk | hw
    · exact Set.disjoint_left.mp hOpen_disj hy hk
    · exact Set.disjoint_left.mp hFrontier
        ⟨hy, subset_closure (show y ∈ S from Or.inr hy.1), hw.2⟩ hw.1
  simpa only [hEq] using
    bdyV2_surfaceStage_pushdown_one hr hc hL hcL hη_lip hρc0 hρc1 hΦ_sm hΦ_inj hΦ_bij
      hΦ_shell st hWcl (fun y hy => Or.inl (hBdry_sub_keep hy)) hOpen hSt_shell
      (hΦ_disj_keep.mono_right hSub) hΦ_disj_st hf_cont hf_bdry
      (hf_disj.mono_right hSub) hf_shell (by simpa only [hEq] using hBaseCap)
      (by simpa only [hEq] using hTorCap)

#print axioms cdxAstraV3B_pushdown_one_of_frontier_clearance
#print axioms cdxAstraV3B_onePass_of_frontier_clearance

end Poincare4DModern.Core
