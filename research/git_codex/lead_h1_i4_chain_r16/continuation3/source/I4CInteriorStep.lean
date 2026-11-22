import I4CCompactSideH0
import I4CFrontierCount
import HLFMain

/-!
# Stratum characterization and frontier collar stepping into `interiorStratum U` (`I4CInteriorStep`)

Proves UNCONDITIONALLY:
- `interiorStratum_iff_Ioo`: `w ∈ interiorStratum U ↔ 0 < (w.val.2 : ℝ) ∧ (w.val.2 : ℝ) < 1`.
- `exists_frontier_interior_same_comp`: via `HCLevelCollars.bflow` and `tflow`, every point of
  `frontier X ∩ O` is joined inside `frontier X ∩ O` to a point of `frontier X ∩ interiorStratum U ∩ O`.
- `exists_inward_collar_path`: via `HCLevelCollars.fflow`, any `x ∈ frontier X ∩ interiorStratum U ∩ O`
  connects by a continuous path `seg` with `seg 0 = x` and `seg t ∈ interior X ∩ interiorStratum U ∩ O`
  for all `t > 0`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

lemma interiorStratum_iff_Ioo (w : W U) :
    w ∈ interiorStratum U ↔ (0 : ℝ) < (w.val.2 : ℝ) ∧ (w.val.2 : ℝ) < 1 := by
  have hbot : w ∈ sideSet U .bottom ↔ w.val.2 = (0 : unitInterval) := by
    constructor
    · rintro ⟨p, hp⟩; rw [← hp]; rfl
    · intro h; exact ⟨w.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩
  have htop : w ∈ sideSet U .top ↔ w.val.2 = (1 : unitInterval) := by
    constructor
    · rintro ⟨u, hu⟩; rw [← hu]; rfl
    · intro h
      have hu : w.val.1 ∈ (U : Set P) := by
        rcases w.property with hlt | hmem
        · exact absurd (h ▸ hlt) (lt_irrefl _)
        · exact hmem
      exact ⟨⟨w.val.1, hu⟩, Subtype.ext (Prod.ext rfl h.symm)⟩
  change ¬ (w ∈ sideSet U .bottom ∨ w ∈ sideSet U .top) ↔ _
  rw [hbot, htop, not_or]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨lt_of_le_of_ne w.val.2.property.1 (fun h => h0 (Subtype.ext h.symm)),
      lt_of_le_of_ne w.val.2.property.2 (fun h => h1 (Subtype.ext h))⟩
  · rintro ⟨h0, h1⟩
    exact ⟨fun h => h0.ne' (congrArg Subtype.val h), fun h => h1.ne (congrArg Subtype.val h)⟩

/-- Every point `x ∈ frontier X ∩ O` (for open `O`) is joined inside `frontier X ∩ O` to a point
in `frontier X ∩ interiorStratum U ∩ O`, via `HCLevelCollars.bflow` and `tflow`. -/
theorem exists_frontier_interior_same_comp {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) (x : frontier X) (hxO : x.val ∈ O) :
    ∃ x' : frontier X, x'.val ∈ interiorStratum U ∧ x'.val ∈ O ∧ Joined x x' ∧
      JoinedIn (X ∩ O) x.val x'.val := by
  by_cases hi : x.val ∈ interiorStratum U
  · exact ⟨x, hi, hxO, Joined.refl x, JoinedIn.refl ⟨(neat_isClosed N).frontier_subset x.property, hxO⟩⟩
  have hx_eq : N.ρ x.val = N.c := (neat_frontier_eq N).subset x.property
  obtain ⟨R_c, hR, hxR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N {x.val} isCompact_singleton
      (fun w hw => by rw [mem_singleton_iff.mp hw]; exact hx_eq)
  have hxR' : x.val ∈ R_c := hxR (mem_singleton _)
  have hside : x.val ∈ sideSet U .bottom ∨ x.val ∈ sideSet U .top := by
    by_contra hn; exact hi hn
  rcases hside with ⟨p, hp⟩ | ⟨u, hu⟩
  · have hpR : bottom (U : Set P) p ∈ R_c := hp.symm ▸ hxR'
    have hcont : ContinuousOn (fun t : ℝ => C.bflow (p, t)) (Ico 0 ε) :=
      C.bflow_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hpR, ht⟩)
    have h0O : C.bflow (p, 0) ∈ O := by rw [C.bflow_zero p hpR, hp]; exact hxO
    have hpre : Ico 0 ε ∩ (fun t : ℝ => C.bflow (p, t)) ⁻¹' O ∈ 𝓝[Ico 0 ε] (0 : ℝ) :=
      Filter.inter_mem self_mem_nhdsWithin (hcont 0 ⟨le_rfl, hε⟩ (hO.mem_nhds h0O))
    obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
    let d : ℝ := min (ε / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hδ0)
    have hd_lt : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hmem_Ico (t : unitInterval) : (t : ℝ) * d ∈ Ico 0 ε :=
      ⟨mul_nonneg t.property.1 hd_pos.le, by nlinarith [t.property.2]⟩
    have hmem_fr (t : unitInterval) : C.bflow (p, (t : ℝ) * d) ∈ frontier X := by
      rw [neat_frontier_eq N]; change N.ρ _ = N.c; rw [C.bflow_level p hpR _ (hmem_Ico t), hp]; exact hx_eq
    have hmem_O (t : unitInterval) : C.bflow (p, (t : ℝ) * d) ∈ O := by
      have hdist : (t : ℝ) * d ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg t.property.1 hd_pos.le)]
        have : d ≤ δ / 2 := min_le_right _ _; nlinarith [t.property.2]
      exact (hδsub ⟨hdist, hmem_Ico t⟩).2
    have h1fr : C.bflow (p, d) ∈ frontier X := by simpa using hmem_fr 1
    let γ : Path x ⟨C.bflow (p, d), h1fr⟩ :=
      ⟨⟨fun t => ⟨C.bflow (p, (t : ℝ) * d), hmem_fr t⟩,
        (hcont.comp_continuous (continuous_subtype_val.mul continuous_const) hmem_Ico).subtype_mk _⟩,
        Subtype.ext (by simp [C.bflow_zero p hpR, hp]), Subtype.ext (by simp)⟩
    exact ⟨⟨C.bflow (p, d), h1fr⟩, C.bflow_off p hpR d ⟨hd_pos, hd_lt⟩,
      by simpa using hmem_O 1, ⟨γ⟩,
      ⟨γ.map continuous_subtype_val, fun t => ⟨(neat_isClosed N).frontier_subset (hmem_fr t), hmem_O t⟩⟩⟩
  · have huR : top (U : Set P) u ∈ R_c := hu.symm ▸ hxR'
    have hcont : ContinuousOn (fun t : ℝ => C.tflow (u, t)) (Ico 0 ε) :=
      C.tflow_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨huR, ht⟩)
    have h0O : C.tflow (u, 0) ∈ O := by rw [C.tflow_zero u huR, hu]; exact hxO
    have hpre : Ico 0 ε ∩ (fun t : ℝ => C.tflow (u, t)) ⁻¹' O ∈ 𝓝[Ico 0 ε] (0 : ℝ) :=
      Filter.inter_mem self_mem_nhdsWithin (hcont 0 ⟨le_rfl, hε⟩ (hO.mem_nhds h0O))
    obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhdsWithin_iff.mp hpre
    let d : ℝ := min (ε / 2) (δ / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hδ0)
    have hd_lt : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hmem_Ico (t : unitInterval) : (t : ℝ) * d ∈ Ico 0 ε :=
      ⟨mul_nonneg t.property.1 hd_pos.le, by nlinarith [t.property.2]⟩
    have hmem_fr (t : unitInterval) : C.tflow (u, (t : ℝ) * d) ∈ frontier X := by
      rw [neat_frontier_eq N]; change N.ρ _ = N.c; rw [C.tflow_level u huR _ (hmem_Ico t), hu]; exact hx_eq
    have hmem_O (t : unitInterval) : C.tflow (u, (t : ℝ) * d) ∈ O := by
      have hdist : (t : ℝ) * d ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg t.property.1 hd_pos.le)]
        have : d ≤ δ / 2 := min_le_right _ _; nlinarith [t.property.2]
      exact (hδsub ⟨hdist, hmem_Ico t⟩).2
    have h1fr : C.tflow (u, d) ∈ frontier X := by simpa using hmem_fr 1
    let γ : Path x ⟨C.tflow (u, d), h1fr⟩ :=
      ⟨⟨fun t => ⟨C.tflow (u, (t : ℝ) * d), hmem_fr t⟩,
        (hcont.comp_continuous (continuous_subtype_val.mul continuous_const) hmem_Ico).subtype_mk _⟩,
        Subtype.ext (by simp [C.tflow_zero u huR, hu]), Subtype.ext (by simp)⟩
    exact ⟨⟨C.tflow (u, d), h1fr⟩, C.tflow_off u huR d ⟨hd_pos, hd_lt⟩,
      by simpa using hmem_O 1, ⟨γ⟩,
      ⟨γ.map continuous_subtype_val, fun t => ⟨(neat_isClosed N).frontier_subset (hmem_fr t), hmem_O t⟩⟩⟩

/-- From `x ∈ frontier X ∩ interiorStratum U ∩ O`, push inward along `HCLevelCollars.fflow` to get a
path staying in `interior X ∩ interiorStratum U ∩ O` for all `t > 0`. -/
theorem exists_inward_collar_path {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {x : W U} (hxF : x ∈ frontier X) (hxI : x ∈ interiorStratum U) (hxO : x ∈ O) :
    ∃ (p : W U) (γ : Path x p),
      (p ∈ interior X ∧ p ∈ interiorStratum U ∧ p ∈ O) ∧
      (∀ t : unitInterval, γ t ∈ X ∧ γ t ∈ interiorStratum U ∧ γ t ∈ O) ∧
      (∀ t : unitInterval, t ≠ 0 → γ t ∈ interior X) := by
  have hx_eq : N.ρ x = N.c := (neat_frontier_eq N).subset hxF
  obtain ⟨R_c, hR, hxR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N {x} isCompact_singleton
      (fun w hw => by rw [mem_singleton_iff.mp hw]; exact hx_eq)
  have hxR' : x ∈ R_c := hxR (mem_singleton _)
  have hcont : ContinuousOn (fun s : ℝ => C.fflow (x, s)) (Ioo (-ε) ε) :=
    C.fflow_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs => ⟨hxR', hs⟩)
  have h0O : C.fflow (x, 0) ∈ O := by rw [C.fflow_zero x hxR']; exact hxO
  have hpre : Ioo (-ε) ε ∩ (fun s : ℝ => C.fflow (x, s)) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    (hcont.isOpen_inter_preimage isOpen_Ioo hO).mem_nhds ⟨⟨neg_neg_of_pos hε, hε⟩, h0O⟩
  obtain ⟨δ, hδ0, hδsub⟩ := Metric.mem_nhds_iff.mp hpre
  let d : ℝ := min (ε / 2) (δ / 2)
  have hd_pos : 0 < d := lt_min (half_pos hε) (half_pos hδ0)
  have hd_lt : d < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hmem_Ioo (t : unitInterval) : (t : ℝ) * d ∈ Ioo (-ε) ε :=
    ⟨by nlinarith [t.property.1], by nlinarith [t.property.2]⟩
  have hmem_O (t : unitInterval) : C.fflow (x, (t : ℝ) * d) ∈ O := by
    have hdist : (t : ℝ) * d ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg t.property.1 hd_pos.le)]
      have : d ≤ δ / 2 := min_le_right _ _; nlinarith [t.property.2]
    exact (hδsub hdist).2
  have hmem_intS (t : unitInterval) : C.fflow (x, (t : ℝ) * d) ∈ interiorStratum U := by
    rintro (hb | ht)
    · exact hxI (Or.inl ((C.fflow_strata x hxR' _ (hmem_Ioo t) .bottom).mp hb))
    · exact hxI (Or.inr ((C.fflow_strata x hxR' _ (hmem_Ioo t) .top).mp ht))
  have hρ (t : unitInterval) : N.ρ (C.fflow (x, (t : ℝ) * d)) = N.c + (t : ℝ) * d := by
    rw [C.fflow_level x hxR' _ (hmem_Ioo t), hx_eq]
  let γ : Path x (C.fflow (x, d)) :=
    ⟨⟨fun t => C.fflow (x, (t : ℝ) * d),
      hcont.comp_continuous (continuous_subtype_val.mul continuous_const) hmem_Ioo⟩,
      by simp [C.fflow_zero x hxR'], by simp⟩
  have hgt (t : unitInterval) (ht : t ≠ 0) : γ t ∈ interior X := by
    rw [neat_interior_eq N]; change N.c < N.ρ (C.fflow (x, (t : ℝ) * d)); rw [hρ t]
    have ht0 : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (fun h => ht (Subtype.ext h.symm))
    linarith [mul_pos ht0 hd_pos]
  refine ⟨C.fflow (x, d), γ,
    ⟨by simpa using hgt 1 one_ne_zero, by simpa using hmem_intS 1, by simpa using hmem_O 1⟩,
    fun t => ⟨N.eq.symm.subset (show N.c ≤ N.ρ (C.fflow (x, (t : ℝ) * d)) by rw [hρ t]; nlinarith [t.property.1]),
      hmem_intS t, hmem_O t⟩, hgt⟩

end Poincare4D.H1.Handle.I4C
