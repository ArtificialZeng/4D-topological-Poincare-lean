import I4CInteriorStep

/-!
# Unconditional interior tunneling `ArcRequest` construction (`I4CInteriorArc`)

Proves UNCONDITIONALLY:
1. `push_path_into_interiorX_interiorStratum`: pushes any path in `X ∩ O` between points of
   `interior X ∩ interiorStratum U ∩ O` into `interior X ∩ interiorStratum U ∩ O` (fixing endpoints).
2. `exists_interior_arcRequest_of_joined`: given distinct `a, b ∈ frontier X ∩ O` joined in `X ∩ O`
   (open `O`), produces an interior `H1I2.ArcRequest {x | N.ρ x ≤ N.c}` whose support has compact
   closure inside `O ∩ interiorStratum U` and whose endpoints lie in the SAME connected components
   of `frontier X` as `a` and `b`!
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

/-- Push a path in `X ∩ O` between two points of `interior X ∩ interiorStratum U ∩ O` into
`interior X ∩ interiorStratum U ∩ O`, keeping endpoints fixed. -/
theorem push_path_into_interiorX_interiorStratum {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {p q : W U}
    (hp : p ∈ interior X ∧ p ∈ interiorStratum U ∧ p ∈ O)
    (hq : q ∈ interior X ∧ q ∈ interiorStratum U ∧ q ∈ O)
    (γ : Path p q) (hγ : range γ ⊆ X ∩ O) :
    ∃ γ' : Path p q, range γ' ⊆ interior X ∩ interiorStratum U ∩ O := by
  classical
  let K : Set (W U) := range γ ∩ frontier X
  have hK_comp : IsCompact K := (isCompact_range γ.continuous).inter_right isClosed_frontier
  obtain ⟨R_c, hR_open, hKR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N K hK_comp (fun w hw => by rw [← neat_frontier_eq N]; exact hw.2)
  have hK_sub_RO : K ⊆ R_c ∩ O := fun w hw => ⟨hKR hw, (hγ hw.1).2⟩
  have hff_cont : ContinuousOn C.fflow (R_c ×ˢ Ioo (-ε) ε) := C.fflow_smooth.continuousOn
  have hloc : ∀ w ∈ K, ∃ (V : Set (W U)) (η : ℝ), IsOpen V ∧ w ∈ V ∧ V ⊆ R_c ∩ O ∧ 0 < η ∧ η ≤ ε ∧
      ∀ z ∈ V, ∀ s ∈ Ioo (-η) η, C.fflow (z, s) ∈ O := fun w hw => by
    have hmem0 : (w, (0 : ℝ)) ∈ (R_c ×ˢ Ioo (-ε) ε) ∩ C.fflow ⁻¹' O :=
      ⟨⟨hKR hw, neg_neg_of_pos hε, hε⟩, by change C.fflow (w, 0) ∈ O; rw [C.fflow_zero w (hKR hw)]; exact (hγ hw.1).2⟩
    have hopen : IsOpen ((R_c ×ˢ Ioo (-ε) ε) ∩ C.fflow ⁻¹' O) :=
      hff_cont.isOpen_inter_preimage (hR_open.prod isOpen_Ioo) hO
    obtain ⟨V1, V2, hV1, hV2, hw1, h02, hprod⟩ := isOpen_prod_iff.mp hopen w 0 hmem0
    obtain ⟨η, hη0, hηb⟩ := Metric.isOpen_iff.mp hV2 0 h02
    refine ⟨V1 ∩ (R_c ∩ O), min η ε, hV1.inter (hR_open.inter hO), ⟨hw1, hK_sub_RO hw⟩, inter_subset_right,
      lt_min hη0 hε, min_le_right _ _, fun z hz s hs => ?_⟩
    have hs2 : s ∈ V2 := hηb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hs.1, lt_of_lt_of_le hs.2 (min_le_left _ _)⟩)
    exact (hprod ⟨hz.1, hs2⟩).2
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
    obtain ⟨u, huf, hwu⟩ := this
    exact mem_biUnion (hfinK_fin.mem_toFinset.mpr huf) hwu
  let ε' : ℝ := finKs.fold min ε (fun w => if hw : w ∈ K then η w hw else ε)
  have hε'_pos : 0 < ε' := by
    have : ∀ s : Finset (W U), 0 < s.fold min ε (fun w => if hw : w ∈ K then η w hw else ε) := fun s => by
      induction s using Finset.induction_on with
      | empty => simpa using hε
      | insert a s _ ih =>
        rw [Finset.fold_insert_idem]; apply lt_min _ ih
        split_ifs with ha; exact hη0 a ha; exact hε
    exact this finKs
  have hε'_le_ε : ε' ≤ ε := by
    have : ∀ s : Finset (W U), s.fold min ε (fun w => if hw : w ∈ K then η w hw else ε) ≤ ε := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact le_trans (min_le_right _ _) ih
    exact this finKs
  have hR'_ff : ∀ z ∈ R', ∀ s ∈ Ioo (-ε') ε', C.fflow (z, s) ∈ O := fun z hz s hs => by
    obtain ⟨w, hwf, hzw⟩ := mem_iUnion₂.mp hz
    by_cases hwK : w ∈ K
    · rw [dite_eq_left hwK] at hzw
      have hle : ε' ≤ η w hwK :=
        (Finset.fold_min_le (s := finKs) (b := ε) (f := fun u => if hu : u ∈ K then η u hu else ε) (c := η w hwK)).mpr
          (Or.inr ⟨w, hwf, by rw [dite_eq_left hwK]⟩)
      exact hVO w hwK z hzw s ⟨lt_of_le_of_lt (neg_le_neg hle) hs.1, lt_of_lt_of_le hs.2 hle⟩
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
        have hge : N.c ≤ N.ρ w0 := (Set.ext_iff.mp N.eq w0).mp (hγ hw0.1).1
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
      have hδ0 : 0 < δ := lt_min (half_pos hε'_pos)
        (lt_min (half_pos (sub_pos.mpr hp_gt)) (half_pos (sub_pos.mpr hq_gt)))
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
    have hF1 : IsClosed F1 := isClosed_le (N.smooth.continuous.comp γ.continuous) continuous_const
    have hF2 : IsClosed F2 := isClosed_le continuous_const (N.smooth.continuous.comp γ.continuous)
    refine continuousOn_univ.mp ((eq_univ_of_forall fun t => le_total (N.ρ (γ t)) (N.c + δ) : F1 ∪ F2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_ hF1 hF2)
    · refine (hff_cont.comp (γ.continuous.prodMk (continuous_const.sub (N.smooth.continuous.comp γ.continuous))).continuousOn
        fun t ht => ?_).congr fun t ht => ite_eq_left ht
      have hge : N.c ≤ N.ρ (γ t) := (Set.ext_iff.mp N.eq (γ t)).mp (hγ (mem_range_self t)).1
      exact ⟨hR'_sub_R (hR'_of_le t ht),
        show -ε < N.c + δ - N.ρ (γ t) by linarith [show N.ρ (γ t) ≤ N.c + δ from ht],
        show N.c + δ - N.ρ (γ t) < ε by linarith⟩
    · refine γ.continuous.continuousOn.congr fun t ht => ?_
      dsimp only [γ1_fun]; split_ifs with hle
      · have heq : N.c + δ - N.ρ (γ t) = 0 := by linarith [show N.c + δ ≤ N.ρ (γ t) from ht]
        rw [heq]; exact C.fflow_zero (γ t) (hR'_sub_R (hR'_of_le t hle))
      · rfl
  have hγ1_mem (t : unitInterval) : γ1_fun t ∈ interior X ∩ O := by
    dsimp only [γ1_fun]; split_ifs with hle
    · have hge : N.c ≤ N.ρ (γ t) := (Set.ext_iff.mp N.eq (γ t)).mp (hγ (mem_range_self t)).1
      have hR't := hR'_of_le t hle
      refine ⟨(neat_interior_eq N).symm.subset (show N.c < N.ρ _ by
        rw [C.fflow_level (γ t) (hR'_sub_R hR't) _ ⟨by linarith, by linarith⟩]; linarith),
        hR'_ff (γ t) hR't _ ⟨by linarith, by linarith⟩⟩
    · exact ⟨(neat_interior_eq N).symm.subset (show N.c < N.ρ (γ t) by linarith [not_le.mp hle]),
        (hγ (mem_range_self t)).2⟩
  let G : Set (W U) := interior X ∩ O
  have hG_open : IsOpen G := isOpen_interior.inter hO
  let clamp (η : ℝ) (hη : η ∈ Ico (0 : ℝ) (1 / 2)) (w : W U) : W U :=
    ⟨(w.val.1, ⟨max η (min (1 - η) (w.val.2 : ℝ)),
        ⟨le_trans hη.1 (le_max_left _ _), max_le (by linarith [hη.2]) (le_trans (min_le_right _ _) w.val.2.property.2)⟩⟩),
      by
        by_cases h0 : η = 0
        · have heq : max η (min (1 - η) (w.val.2 : ℝ)) = (w.val.2 : ℝ) := by
            rw [h0, sub_zero, min_eq_right w.val.2.property.2, max_eq_right w.val.2.property.1]
          rcases w.property with hlt | hmem
          · exact Or.inl (by change max η (min (1 - η) (w.val.2 : ℝ)) < 1; rw [heq]; exact hlt)
          · exact Or.inr hmem
        · refine Or.inl (by
            change max η (min (1 - η) (w.val.2 : ℝ)) < 1
            have hpos : 0 < η := lt_of_le_of_ne hη.1 (Ne.symm h0)
            exact max_lt (by linarith [hη.2]) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))⟩
  have hclamp_cont : Continuous (fun q : unitInterval × (Ico (0 : ℝ) (1 / 2)) => clamp q.2.val q.2.property (γ1_fun q.1)) :=
    continuous_induced_rng.mpr (Continuous.prodMk
      (continuous_fst.comp (continuous_subtype_val.comp (hγ1_cont.comp continuous_fst)))
      (continuous_induced_rng.mpr ((continuous_subtype_val.comp continuous_snd).max
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).min
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp (hγ1_cont.comp continuous_fst))))))))
  have h0_mem : ∀ t : unitInterval, clamp 0 ⟨le_rfl, by norm_num⟩ (γ1_fun t) = γ1_fun t := fun t => by
    apply Subtype.ext; apply Prod.ext; rfl; apply Subtype.ext
    change max (0 : ℝ) (min (1 - 0) ((γ1_fun t).val.2 : ℝ)) = ((γ1_fun t).val.2 : ℝ)
    rw [sub_zero, min_eq_right (γ1_fun t).val.2.property.2, max_eq_right (γ1_fun t).val.2.property.1]
  have hslice : (univ : Set unitInterval) ×ˢ ({⟨0, le_rfl, by norm_num⟩} : Set (Ico (0 : ℝ) (1 / 2))) ⊆
      (fun q : unitInterval × (Ico (0 : ℝ) (1 / 2)) => clamp q.2.val q.2.property (γ1_fun q.1)) ⁻¹' G := by
    rintro ⟨t, ⟨η, hη⟩⟩ ⟨-, h0⟩
    have hη0 : η = 0 := congrArg Subtype.val (mem_singleton_iff.mp h0)
    subst hη0; change clamp 0 hη (γ1_fun t) ∈ G; rw [h0_mem]; exact hγ1_mem t
  obtain ⟨U_t, V_η, _, hV_η, hUt, h0V, hsubV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hG_open.preimage hclamp_cont) hslice
  obtain ⟨W_η, hW_η, hW_eq⟩ := isOpen_induced_iff.mp hV_η
  obtain ⟨r, hr0, hrb⟩ := Metric.isOpen_iff.mp hW_η 0 (show (⟨0, le_rfl, by norm_num⟩ : Ico (0 : ℝ) (1 / 2)) ∈ Subtype.val ⁻¹' W_η from hW_eq.symm ▸ (h0V rfl))
  have hpI := (interiorStratum_iff_Ioo p).mp hp.2.1
  have hqI := (interiorStratum_iff_Ioo q).mp hq.2.1
  let η0 : ℝ := min (r / 2) (min (1 / 4) (min (p.val.2 : ℝ) (min (1 - (p.val.2 : ℝ)) (min (q.val.2 : ℝ) (1 - (q.val.2 : ℝ))))))
  have hη0_pos : 0 < η0 := lt_min (half_pos hr0) (lt_min (by norm_num)
    (lt_min hpI.1 (lt_min (sub_pos.mpr hpI.2) (lt_min hqI.1 (sub_pos.mpr hqI.2)))))
  have hη0_mem : η0 ∈ Ico (0 : ℝ) (1 / 2) := ⟨hη0_pos.le, lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by norm_num)⟩
  have hη0_V : (⟨η0, hη0_mem⟩ : Ico (0 : ℝ) (1 / 2)) ∈ V_η := by
    rw [← hW_eq]; apply hrb; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη0_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr0)
  have hγ1_0 : γ1_fun 0 = p := by dsimp only [γ1_fun]; rw [γ.source, ite_eq_right (not_le.mpr hdp)]
  have hγ1_1 : γ1_fun 1 = q := by dsimp only [γ1_fun]; rw [γ.target, ite_eq_right (not_le.mpr hdq)]
  have hclamp_fix (w : W U) (h1 : η0 ≤ (w.val.2 : ℝ)) (h2 : (w.val.2 : ℝ) ≤ 1 - η0) :
      clamp η0 hη0_mem w = w := by
    apply Subtype.ext; apply Prod.ext; rfl; apply Subtype.ext
    change max η0 (min (1 - η0) (w.val.2 : ℝ)) = (w.val.2 : ℝ); rw [min_eq_right h2, max_eq_right h1]
  refine ⟨⟨⟨fun t => clamp η0 hη0_mem (γ1_fun t),
    hclamp_cont.comp (continuous_id.prodMk (continuous_const (y := (⟨η0, hη0_mem⟩ : Ico (0 : ℝ) (1 / 2)))))⟩, ?_, ?_⟩, ?_⟩
  · dsimp only; rw [hγ1_0]; exact hclamp_fix p
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
      (by have h : η0 ≤ 1 - (p.val.2 : ℝ) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))); linarith)
  · dsimp only; rw [hγ1_1]; exact hclamp_fix q
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
      (by have h : η0 ≤ 1 - (q.val.2 : ℝ) := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))); linarith)
  · rintro _ ⟨t, rfl⟩
    have hG_mem : clamp η0 hη0_mem (γ1_fun t) ∈ G :=
      hsubV (show (t, (⟨η0, hη0_mem⟩ : Ico (0 : ℝ) (1 / 2))) ∈ U_t ×ˢ V_η from ⟨hUt (mem_univ t), hη0_V⟩)
    refine ⟨⟨hG_mem.1, (interiorStratum_iff_Ioo _).mpr ⟨lt_of_lt_of_le hη0_pos (le_max_left _ _), ?_⟩⟩, hG_mem.2⟩
    change max η0 (min (1 - η0) _) < 1
    exact max_lt (by linarith [hη0_mem.2]) (lt_of_le_of_lt (min_le_left _ _) (by linarith))

/-- Build an interior `H1I2.ArcRequest {x | N.ρ x ≤ N.c}` inside open `O ∩ interiorStratum U`
whose endpoints lie in the SAME connected components of `frontier X` as `a` and `b`! -/
theorem exists_interior_arcRequest_of_joined {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {a b : frontier X} (haO : a.val ∈ O) (hbO : b.val ∈ O)
    (hdiff : ConnectedComponents.mk a ≠ ConnectedComponents.mk b)
    (hjoin : JoinedIn (X ∩ O) a.val b.val) :
    ∃ A : H1I2.ArcRequest {x | N.ρ x ≤ N.c},
      A.placement = .interior ∧ A.support ⊆ O ∩ interiorStratum U ∧
      ∃ (ha' : A.source ∈ frontier X) (hb' : A.target ∈ frontier X),
        ConnectedComponents.mk (⟨A.source, ha'⟩ : frontier X) = ConnectedComponents.mk a ∧
        ConnectedComponents.mk (⟨A.target, hb'⟩ : frontier X) = ConnectedComponents.mk b := by
  obtain ⟨a', ha'I, ha'O, hja, hja_XO⟩ := exists_frontier_interior_same_comp N hO a haO
  obtain ⟨b', hb'I, hb'O, hjb, hjb_XO⟩ := exists_frontier_interior_same_comp N hO b hbO
  have hca : ConnectedComponents.mk a' = ConnectedComponents.mk a :=
    (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component a hja))).symm
  have hcb : ConnectedComponents.mk b' = ConnectedComponents.mk b :=
    (ConnectedComponents.coe_eq_coe.mpr (connectedComponent_eq (pathComponent_subset_component b hjb))).symm
  have hne : a'.val ≠ b'.val := fun h => hdiff (hca.symm.trans ((congrArg ConnectedComponents.mk (Subtype.ext h)).trans hcb))
  obtain ⟨pa, γa, hpa, hγa_all, hγa_gt⟩ := exists_inward_collar_path N hO a'.property ha'I ha'O
  obtain ⟨pb, γb, hpb, hγb_all, hγb_gt⟩ := exists_inward_collar_path N hO b'.property hb'I hb'O
  have hjoin_ab : JoinedIn (X ∩ O) a'.val b'.val := hja_XO.symm.trans (hjoin.trans hjb_XO)
  have hjoin_pa : JoinedIn (X ∩ O) pa a'.val := ⟨γa.symm, fun t => ⟨(hγa_all _).1, (hγa_all _).2.2⟩⟩
  have hjoin_pb : JoinedIn (X ∩ O) b'.val pb := ⟨γb, fun t => ⟨(hγb_all _).1, (hγb_all _).2.2⟩⟩
  obtain ⟨γmid0, hγmid0⟩ := hjoin_pa.trans (hjoin_ab.trans hjoin_pb)
  obtain ⟨γmid, hγmid⟩ := push_path_into_interiorX_interiorStratum N hO hpa hpb γmid0 (range_subset_iff.mpr hγmid0)
  let γ := (γa.trans γmid).trans γb.symm
  have hO_int_open : IsOpen (O ∩ interiorStratum U) :=
    hO.inter ((isClosed_sideSet_uncond .bottom).union (isClosed_sideSet_uncond .top)).isOpen_compl
  have hγ_intS : range γ ⊆ interiorStratum U := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.mpr fun t => (hγa_all t).2.1)
      (hγmid.trans (inter_subset_left.trans inter_subset_right))) (range_subset_iff.mpr fun t => (hγb_all t).2.1)
  have hγ_O : range γ ⊆ O := by
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (range_subset_iff.mpr fun t => (hγa_all t).2.2)
      (hγmid.trans inter_subset_right)) (range_subset_iff.mpr fun t => (hγb_all t).2.2)
  have hγ_out : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → γ t ∉ ({x | N.ρ x ≤ N.c} : Set (W U)) := fun t ht0 ht1 => by
    suffices h : γ t ∈ interior X by
      rw [neat_interior_eq N] at h; exact not_le.mpr (show N.c < N.ρ (γ t) from h)
    change ((γa.trans γmid).trans γb.symm) t ∈ interior X
    rw [Path.trans_apply]; split_ifs with h1
    · rw [Path.trans_apply]; split_ifs with h2
      · apply hγa_gt; intro hz
        have hval : (2 : ℝ) * ((2 : ℝ) * (t : ℝ)) = 0 := congrArg Subtype.val hz
        exact ht0 (Subtype.ext (show (t : ℝ) = 0 by linarith))
      · exact (hγmid (mem_range_self _)).1.1
    · apply hγb_gt; intro hz
      have hval : 1 - (2 * (t : ℝ) - 1) = 0 := congrArg Subtype.val hz
      exact ht1 (Subtype.ext (show (t : ℝ) = 1 by linarith))
  refine ⟨{
    placement := .interior
    not_mixed := fun s => by simp
    support := O ∩ interiorStratum U
    open_support := hO_int_open
    source := a'.val
    target := b'.val
    distinct := hne
    path := γ
    in_support := subset_inter hγ_O hγ_intS
    in_stratum := hγ_intS
    source_frontier := by rw [neat_frontier_le_eq N]; exact a'.property
    target_frontier := by rw [neat_frontier_le_eq N]; exact b'.property
    outside := hγ_out }, rfl, Subset.rfl, a'.property, b'.property, hca, hcb⟩

end Poincare4D.H1.Handle.I4C
