import I4CSingleHalfInv3
import I4CFrontierCount
import I4CInteriorStep

/-! Stratum-preserving side collar paths and interior pushing (`I4CHalfCollar`). -/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff unitInterval Classical

namespace Poincare4D.H1.Handle.I4C
open Poincare4D.H1 Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem exists_inward_side_collar_path {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {s : Side} {x : W U} (hxF : x ∈ frontier X) (hxS : x ∈ sideSet U s) (hxO : x ∈ O) :
    ∃ (p : W U) (γ : Path x p),
      (p ∈ interior X ∧ p ∈ sideSet U s ∧ p ∈ O) ∧
      (∀ t : unitInterval, γ t ∈ X ∧ γ t ∈ sideSet U s ∧ γ t ∈ O) ∧
      (∀ t : unitInterval, t ≠ 0 → γ t ∈ interior X) := by
  have hx_eq : N.ρ x = N.c := (neat_frontier_eq N).subset hxF
  obtain ⟨R_c, hR, hxR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N {x} isCompact_singleton
      (fun w hw => by rw [mem_singleton_iff.mp hw]; exact hx_eq)
  have hxR' : x ∈ R_c := hxR (mem_singleton _)
  have hcont : ContinuousOn (fun u : ℝ => C.fflow (x, u)) (Ioo (-ε) ε) :=
    C.fflow_smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu => ⟨hxR', hu⟩)
  have h0O : C.fflow (x, 0) ∈ O := by rw [C.fflow_zero x hxR']; exact hxO
  have hpre : Ioo (-ε) ε ∩ (fun u : ℝ => C.fflow (x, u)) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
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
  have hmem_S (t : unitInterval) : C.fflow (x, (t : ℝ) * d) ∈ sideSet U s :=
    (C.fflow_strata x hxR' _ (hmem_Ioo t) s).mpr hxS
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
    ⟨by simpa using hgt 1 one_ne_zero, by simpa using hmem_S 1, by simpa using hmem_O 1⟩,
    fun t => ⟨N.eq.symm.subset (show N.c ≤ N.ρ (C.fflow (x, (t : ℝ) * d)) by rw [hρ t]; nlinarith [t.property.1]),
      hmem_S t, hmem_O t⟩, hgt⟩

theorem push_side_path_into_interiorX {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {s : Side} {p q : W U}
    (hp : p ∈ interior X ∧ p ∈ sideSet U s ∧ p ∈ O)
    (hq : q ∈ interior X ∧ q ∈ sideSet U s ∧ q ∈ O)
    (γ : Path p q) (hγ : range γ ⊆ X ∩ sideSet U s ∩ O) :
    ∃ γ' : Path p q, range γ' ⊆ interior X ∩ sideSet U s ∩ O := by
  let K : Set (W U) := range γ ∩ frontier X
  have hK_comp : IsCompact K := (isCompact_range γ.continuous).inter_right isClosed_frontier
  obtain ⟨R_c, hR_open, hKR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N K hK_comp (fun w hw => by rw [← neat_frontier_eq N]; exact hw.2)
  have hK_sub_RO : K ⊆ R_c ∩ O := fun w hw => ⟨hKR hw, (hγ hw.1).2⟩
  have hff_cont : ContinuousOn C.fflow (R_c ×ˢ Ioo (-ε) ε) := C.fflow_smooth.continuousOn
  have hloc : ∀ w ∈ K, ∃ (V : Set (W U)) (η : ℝ), IsOpen V ∧ w ∈ V ∧ V ⊆ R_c ∩ O ∧ 0 < η ∧ η ≤ ε ∧
      ∀ z ∈ V, ∀ u ∈ Ioo (-η) η, C.fflow (z, u) ∈ O := fun w hw => by
    have hmem0 : (w, (0 : ℝ)) ∈ (R_c ×ˢ Ioo (-ε) ε) ∩ C.fflow ⁻¹' O :=
      ⟨⟨hKR hw, neg_neg_of_pos hε, hε⟩, by change C.fflow (w, 0) ∈ O; rw [C.fflow_zero w (hKR hw)]; exact (hγ hw.1).2⟩
    have hopen : IsOpen ((R_c ×ˢ Ioo (-ε) ε) ∩ C.fflow ⁻¹' O) :=
      hff_cont.isOpen_inter_preimage (hR_open.prod isOpen_Ioo) hO
    obtain ⟨V1, V2, hV1, hV2, hw1, h02, hprod⟩ := isOpen_prod_iff.mp hopen w 0 hmem0
    obtain ⟨η, hη0, hηb⟩ := Metric.isOpen_iff.mp hV2 0 h02
    refine ⟨V1 ∩ (R_c ∩ O), min η ε, hV1.inter (hR_open.inter hO), ⟨hw1, hK_sub_RO hw⟩, inter_subset_right,
      lt_min hη0 hε, min_le_right _ _, fun z hz u hu => ?_⟩
    have hu2 : u ∈ V2 := hηb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hu.1, lt_of_lt_of_le hu.2 (min_le_left _ _)⟩)
    exact (hprod ⟨hz.1, hu2⟩).2
  choose V η hV hwV hVsub hη0 hηle hVO using hloc
  let V' (w : W U) : Set (W U) := if hw : w ∈ K then V w hw else ∅
  obtain ⟨finK, _, hfinK_fin, hfinK_cov⟩ := hK_comp.elim_finite_subcover_image (c := V')
    (fun w hw => by dsimp only [V']; rw [dite_eq_left hw]; exact hV w hw)
    (fun w hw => mem_iUnion₂.mpr ⟨w, hw, by dsimp only [V']; rw [dite_eq_left hw]; exact hwV w hw⟩)
  let finKs : Finset (W U) := hfinK_fin.toFinset
  let R' : Set (W U) := ⋃ w ∈ finKs, if hw : w ∈ K then V w hw else ∅
  have hR'_open : IsOpen R' := isOpen_biUnion fun w _ => by split_ifs with hw; exact hV w hw; exact isOpen_empty
  have hKR' : K ⊆ R' := fun w hw => by
    have := hfinK_cov hw; simp only [mem_iUnion] at this
    obtain ⟨u, huf, hwu⟩ := this; exact mem_biUnion (hfinK_fin.mem_toFinset.mpr huf) hwu
  let ε' : ℝ := finKs.fold min ε (fun w => if hw : w ∈ K then η w hw else ε)
  have hε'_pos : 0 < ε' := by
    have : ∀ t : Finset (W U), 0 < t.fold min ε (fun w => if hw : w ∈ K then η w hw else ε) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using hε
      | insert a t _ ih => rw [Finset.fold_insert_idem]; apply lt_min _ ih; split_ifs with ha; exact hη0 a ha; exact hε
    exact this finKs
  have hε'_le_ε : ε' ≤ ε := by
    have : ∀ t : Finset (W U), t.fold min ε (fun w => if hw : w ∈ K then η w hw else ε) ≤ ε := fun t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t _ ih => rw [Finset.fold_insert_idem]; exact le_trans (min_le_right _ _) ih
    exact this finKs
  have hR'_ff : ∀ z ∈ R', ∀ u ∈ Ioo (-ε') ε', C.fflow (z, u) ∈ O := fun z hz u hu => by
    obtain ⟨w, hwf, hzw⟩ := mem_iUnion₂.mp hz
    by_cases hwK : w ∈ K
    · rw [dite_eq_left hwK] at hzw
      have hle : ε' ≤ η w hwK :=
        (Finset.fold_min_le (s := finKs) (b := ε) (f := fun v => if hv : v ∈ K then η v hv else ε) (c := η w hwK)).mpr
          (Or.inr ⟨w, hwf, by rw [dite_eq_left hwK]⟩)
      exact hVO w hwK z hzw u ⟨lt_of_le_of_lt (neg_le_neg hle) hu.1, lt_of_lt_of_le hu.2 hle⟩
    · rw [dite_eq_right hwK] at hzw; exact False.elim hzw
  have hR'_sub_R : R' ⊆ R_c := fun z hz => by
    obtain ⟨w, _, hzw⟩ := mem_iUnion₂.mp hz
    by_cases hwK : w ∈ K
    · rw [dite_eq_left hwK] at hzw; exact (hVsub w hwK hzw).1
    · rw [dite_eq_right hwK] at hzw; exact False.elim hzw
  have hp_gt : N.c < N.ρ p := (neat_interior_eq N).subset hp.1
  have hq_gt : N.c < N.ρ q := (neat_interior_eq N).subset hq.1
  have hgap : ∃ δ > 0, δ < ε' ∧ N.c + δ < N.ρ p ∧ N.c + δ < N.ρ q ∧
      ∀ t : unitInterval, N.ρ (γ t) ≤ N.c + δ → γ t ∈ R' := by
    let S_out : Set (W U) := range γ \ R'
    have hS_comp : IsCompact S_out := (isCompact_range γ.continuous).diff hR'_open
    by_cases hSne : S_out.Nonempty
    · obtain ⟨w0, hw0, hmin⟩ := hS_comp.exists_isMinOn hSne N.smooth.continuous.continuousOn
      have hw0_gt : N.c < N.ρ w0 := by
        have hge : N.c ≤ N.ρ w0 := (Set.ext_iff.mp N.eq w0).mp (hγ hw0.1).1.1
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact False.elim (hw0.2 (hKR' ⟨hw0.1, (neat_frontier_eq N).symm.subset heq.symm⟩))
        · exact hlt
      let δ := min (ε' / 2) (min ((N.ρ p - N.c) / 2) (min ((N.ρ q - N.c) / 2) ((N.ρ w0 - N.c) / 2)))
      have hδ0 : 0 < δ := lt_min (half_pos hε'_pos) (lt_min (half_pos (sub_pos.mpr hp_gt))
        (lt_min (half_pos (sub_pos.mpr hq_gt)) (half_pos (sub_pos.mpr hw0_gt))))
      refine ⟨δ, hδ0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε'_pos),
        by have h : δ ≤ (N.ρ p - N.c) / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith,
        by have h : δ ≤ (N.ρ q - N.c) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)); linarith,
        fun t ht => by
          by_contra hnt; have hle : N.ρ w0 ≤ N.ρ (γ t) := hmin ⟨mem_range_self t, hnt⟩
          have h : δ ≤ (N.ρ w0 - N.c) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)); linarith⟩
    · let δ := min (ε' / 2) (min ((N.ρ p - N.c) / 2) ((N.ρ q - N.c) / 2))
      have hδ0 : 0 < δ := lt_min (half_pos hε'_pos) (lt_min (half_pos (sub_pos.mpr hp_gt)) (half_pos (sub_pos.mpr hq_gt)))
      refine ⟨δ, hδ0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε'_pos),
        by have h : δ ≤ (N.ρ p - N.c) / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith,
        by have h : δ ≤ (N.ρ q - N.c) / 2 := le_trans (min_le_right _ _) (min_le_right _ _); linarith,
        fun t _ => by by_contra hnt; exact hSne ⟨γ t, mem_range_self t, hnt⟩⟩
  obtain ⟨δ, hδ0, hδε, hdp, hdq, hR'_of_le⟩ := hgap
  let γ1_fun (t : unitInterval) : W U :=
    if N.ρ (γ t) ≤ N.c + δ then C.fflow (γ t, N.c + δ - N.ρ (γ t)) else γ t
  have hγ1_cont : Continuous γ1_fun := by
    let F1 : Set unitInterval := {t | N.ρ (γ t) ≤ N.c + δ}
    let F2 : Set unitInterval := {t | N.c + δ ≤ N.ρ (γ t)}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun t => le_total (N.ρ (γ t)) (N.c + δ) : F1 ∪ F2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le (N.smooth.continuous.comp γ.continuous) continuous_const)
        (isClosed_le continuous_const (N.smooth.continuous.comp γ.continuous)))
    · refine (hff_cont.comp (γ.continuous.prodMk (continuous_const.sub (N.smooth.continuous.comp γ.continuous))).continuousOn
        fun t ht => ?_).congr fun t ht => ite_eq_left ht
      have hge : N.c ≤ N.ρ (γ t) := (Set.ext_iff.mp N.eq (γ t)).mp (hγ (mem_range_self t)).1.1
      exact ⟨hR'_sub_R (hR'_of_le t ht), show -ε < N.c + δ - N.ρ (γ t) by linarith [show N.ρ (γ t) ≤ N.c + δ from ht],
        show N.c + δ - N.ρ (γ t) < ε by linarith⟩
    · refine γ.continuous.continuousOn.congr fun t ht => ?_
      dsimp only [γ1_fun]; split_ifs with hle
      · have heq : N.c + δ - N.ρ (γ t) = 0 := by linarith [show N.c + δ ≤ N.ρ (γ t) from ht]
        rw [heq]; exact C.fflow_zero (γ t) (hR'_sub_R (hR'_of_le t hle))
      · rfl
  refine ⟨⟨⟨γ1_fun, hγ1_cont⟩,
    by dsimp only [γ1_fun]; rw [γ.source, ite_eq_right (not_le.mpr hdp)],
    by dsimp only [γ1_fun]; rw [γ.target, ite_eq_right (not_le.mpr hdq)]⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  change γ1_fun t ∈ interior X ∩ sideSet U s ∩ O
  dsimp only [γ1_fun]; split_ifs with hle
  · have hge : N.c ≤ N.ρ (γ t) := (Set.ext_iff.mp N.eq (γ t)).mp (hγ (mem_range_self t)).1.1
    have hR't := hR'_of_le t hle
    refine ⟨⟨(neat_interior_eq N).symm.subset (show N.c < N.ρ _ by
      rw [C.fflow_level (γ t) (hR'_sub_R hR't) _ ⟨by linarith, by linarith⟩]; linarith),
      (C.fflow_strata (γ t) (hR'_sub_R hR't) _ ⟨by linarith, by linarith⟩ s).mpr (hγ (mem_range_self t)).1.2⟩,
      hR'_ff (γ t) hR't _ ⟨by linarith, by linarith⟩⟩
  · exact ⟨⟨(neat_interior_eq N).symm.subset (show N.c < N.ρ (γ t) by linarith [not_le.mp hle]),
      (hγ (mem_range_self t)).1.2⟩, (hγ (mem_range_self t)).2⟩

end Poincare4D.H1.Handle.I4C
