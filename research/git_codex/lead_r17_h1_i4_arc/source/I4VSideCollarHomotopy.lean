import I4VFrontierSplit

/-!
# Homotopy-Retaining Interior Push & Half `ArcRequest` (`I4VSideCollarHomotopy`)

Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
1. `push_side_path_into_interiorX_homotopic`: upgrades `I4C.push_side_path_into_interiorX` to retain
   a path homotopy rel endpoints inside `X ∩ sideSet U s ∩ O`.
2. `exists_homotopic_half_arcRequest`: given any path `α : Path a b` in `X ∩ sideSet U s ∩ O`
   between distinct points `a, b ∈ frontierSide s X ∩ O`, constructs a half `ArcRequest` on
   `{x | N.ρ x ≤ N.c}` whose `path` is path-homotopic rel `{a, b}` to `α` inside `X ∩ sideSet U s ∩ O`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4V
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4S Poincare4D.H1.Handle.I4T Poincare4D.H1.Handle.I4U
open Poincare4D.H1.Handle.H1I2 Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem push_side_path_into_interiorX_homotopic {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {s : Side} {p q : (X ∩ sideSet U s ∩ O : Set (W U))}
    (hp : p.val ∈ interior X) (hq : q.val ∈ interior X)
    (γ : Path p q) :
    ∃ γ' : Path p q, (∀ t, (γ' t).val ∈ interior X) ∧ Path.Homotopic γ γ' := by
  let γW : Path p.val q.val := γ.map continuous_subtype_val
  let K : Set (W U) := range γW ∩ frontier X
  have hK_comp : IsCompact K := (isCompact_range γW.continuous).inter_right isClosed_frontier
  obtain ⟨R_c, hR_open, hKR, ε, hε, ⟨C⟩⟩ :=
    hcCompactLevelCollarsTarget_holds X N K hK_comp (fun w hw => by rw [← neat_frontier_eq N]; exact hw.2)
  have hγW_mem (t : unitInterval) : γW t ∈ X ∩ sideSet U s ∩ O := (γ t).property
  have hK_sub_RO : K ⊆ R_c ∩ O := fun w hw => by
    obtain ⟨t, rfl⟩ := hw.1; exact ⟨hKR hw, (hγW_mem t).2⟩
  have hff_cont : ContinuousOn C.fflow (R_c ×ˢ Ioo (-ε) ε) := C.fflow_smooth.continuousOn
  have hloc : ∀ w ∈ K, ∃ (V : Set (W U)) (η : ℝ), IsOpen V ∧ w ∈ V ∧ V ⊆ R_c ∩ O ∧ 0 < η ∧ η ≤ ε ∧
      ∀ z ∈ V, ∀ u ∈ Ioo (-η) η, C.fflow (z, u) ∈ O := fun w hw => by
    have hwO : w ∈ O := (hK_sub_RO hw).2
    have hmem0 : (w, (0 : ℝ)) ∈ (R_c ×ˢ Ioo (-ε) ε) ∩ C.fflow ⁻¹' O :=
      ⟨⟨hKR hw, neg_neg_of_pos hε, hε⟩, by change C.fflow (w, 0) ∈ O; rw [C.fflow_zero w (hKR hw)]; exact hwO⟩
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
    obtain ⟨u, huf, hwu⟩ := mem_iUnion₂.mp (hfinK_cov hw)
    exact mem_biUnion (hfinK_fin.mem_toFinset.mpr huf) hwu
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
  have hp_gt : N.c < N.ρ p.val := (neat_interior_eq N).subset hp
  have hq_gt : N.c < N.ρ q.val := (neat_interior_eq N).subset hq
  have hgap : ∃ δ > 0, δ < ε' ∧ N.c + δ < N.ρ p.val ∧ N.c + δ < N.ρ q.val ∧
      ∀ t : unitInterval, N.ρ (γW t) ≤ N.c + δ → γW t ∈ R' := by
    let S_out : Set (W U) := range γW \ R'
    have hS_comp : IsCompact S_out := (isCompact_range γW.continuous).diff hR'_open
    by_cases hSne : S_out.Nonempty
    · obtain ⟨w0, hw0, hmin⟩ := hS_comp.exists_isMinOn hSne N.smooth.continuous.continuousOn
      have hw0_gt : N.c < N.ρ w0 := by
        obtain ⟨t0, ht0⟩ := hw0.1
        have hge : N.c ≤ N.ρ w0 := (Set.ext_iff.mp N.eq w0).mp (ht0 ▸ (hγW_mem t0).1.1)
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact False.elim (hw0.2 (hKR' ⟨hw0.1, (neat_frontier_eq N).symm.subset heq.symm⟩))
        · exact hlt
      let δ := min (ε' / 2) (min ((N.ρ p.val - N.c) / 2) (min ((N.ρ q.val - N.c) / 2) ((N.ρ w0 - N.c) / 2)))
      have hδ0 : 0 < δ := lt_min (half_pos hε'_pos) (lt_min (half_pos (sub_pos.mpr hp_gt))
        (lt_min (half_pos (sub_pos.mpr hq_gt)) (half_pos (sub_pos.mpr hw0_gt))))
      refine ⟨δ, hδ0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε'_pos),
        by have h : δ ≤ (N.ρ p.val - N.c) / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith,
        by have h : δ ≤ (N.ρ q.val - N.c) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)); linarith,
        fun t ht => by
          by_contra hnt; have hle : N.ρ w0 ≤ N.ρ (γW t) := hmin ⟨mem_range_self t, hnt⟩
          have h : δ ≤ (N.ρ w0 - N.c) / 2 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)); linarith⟩
    · let δ := min (ε' / 2) (min ((N.ρ p.val - N.c) / 2) ((N.ρ q.val - N.c) / 2))
      have hδ0 : 0 < δ := lt_min (half_pos hε'_pos) (lt_min (half_pos (sub_pos.mpr hp_gt)) (half_pos (sub_pos.mpr hq_gt)))
      refine ⟨δ, hδ0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε'_pos),
        by have h : δ ≤ (N.ρ p.val - N.c) / 2 := le_trans (min_le_right _ _) (min_le_left _ _); linarith,
        by have h : δ ≤ (N.ρ q.val - N.c) / 2 := le_trans (min_le_right _ _) (min_le_right _ _); linarith,
        fun t _ => by by_contra hnt; exact hSne ⟨γW t, mem_range_self t, hnt⟩⟩
  obtain ⟨δ, hδ0, hδε, hdp, hdq, hR'_of_le⟩ := hgap
  let H_raw (z : unitInterval × unitInterval) : W U :=
    if N.ρ (γW z.2) ≤ N.c + δ then C.fflow (γW z.2, (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2))) else γW z.2
  have hshift_in (z : unitInterval × unitInterval) (hle : N.ρ (γW z.2) ≤ N.c + δ) :
      (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2)) ∈ Ioo (-ε') ε' := by
    have hge : N.c ≤ N.ρ (γW z.2) := (Set.ext_iff.mp N.eq (γW z.2)).mp (hγW_mem z.2).1.1
    have hnn : 0 ≤ (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2)) := mul_nonneg z.1.property.1 (by linarith)
    have hle_d : (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2)) ≤ δ :=
      (mul_le_of_le_one_left (by linarith) z.1.property.2).trans (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hH_cont : Continuous H_raw := by
    let F1 : Set (unitInterval × unitInterval) := {z | N.ρ (γW z.2) ≤ N.c + δ}
    let F2 : Set (unitInterval × unitInterval) := {z | N.c + δ ≤ N.ρ (γW z.2)}
    refine continuousOn_univ.mp ((eq_univ_of_forall fun z => le_total (N.ρ (γW z.2)) (N.c + δ) : F1 ∪ F2 = univ) ▸
      ContinuousOn.union_of_isClosed ?_ ?_
        (isClosed_le (N.smooth.continuous.comp (γW.continuous.comp continuous_snd)) continuous_const)
        (isClosed_le continuous_const (N.smooth.continuous.comp (γW.continuous.comp continuous_snd))))
    · refine (hff_cont.comp ((γW.continuous.comp continuous_snd).prodMk
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_const.sub (N.smooth.continuous.comp (γW.continuous.comp continuous_snd))))).continuousOn
        fun z hz => ?_).congr fun z hz => ite_eq_left hz
      have hs := hshift_in z hz
      exact ⟨hR'_sub_R (hR'_of_le z.2 hz),
        show -ε < (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2)) by linarith [hs.1],
        show (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2)) < ε by linarith [hs.2]⟩
    · refine (γW.continuous.comp continuous_snd).continuousOn.congr fun z hz => ?_
      dsimp only [H_raw]; split_ifs with hle
      · have h0 : (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2)) = 0 := by
          have : N.c + δ - N.ρ (γW z.2) = 0 := by linarith [show N.c + δ ≤ N.ρ (γW z.2) from hz]
          rw [this, mul_zero]
        rw [h0]; exact C.fflow_zero (γW z.2) (hR'_sub_R (hR'_of_le z.2 hle))
      · rfl
  have hH_mem (z : unitInterval × unitInterval) : H_raw z ∈ X ∩ sideSet U s ∩ O := by
    dsimp only [H_raw]; split_ifs with hle
    · have hge : N.c ≤ N.ρ (γW z.2) := (Set.ext_iff.mp N.eq (γW z.2)).mp (hγW_mem z.2).1.1
      have hR't := hR'_of_le z.2 hle
      have hs' := hshift_in z hle
      have hs_eps : (z.1 : ℝ) * (N.c + δ - N.ρ (γW z.2)) ∈ Ioo (-ε) ε := ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
      refine ⟨⟨N.eq.symm.subset (show N.c ≤ N.ρ _ by
        rw [C.fflow_level (γW z.2) (hR'_sub_R hR't) _ hs_eps]; nlinarith [z.1.property.1]),
        (C.fflow_strata (γW z.2) (hR'_sub_R hR't) _ hs_eps s).mpr (hγW_mem z.2).1.2⟩,
        hR'_ff (γW z.2) hR't _ hs'⟩
    · exact hγW_mem z.2
  have hH_0 (t : unitInterval) : H_raw (0, t) = (γ t).val := by
    dsimp only [H_raw]; split_ifs with hle
    · rw [show ((0 : unitInterval) : ℝ) * (N.c + δ - N.ρ (γW t)) = 0 by simp]
      exact C.fflow_zero (γW t) (hR'_sub_R (hR'_of_le t hle))
    · rfl
  have hH_t0 (u : unitInterval) : H_raw (u, 0) = p.val := by
    dsimp only [H_raw]; rw [γW.source, ite_eq_right (not_le.mpr hdp)]
  have hH_t1 (u : unitInterval) : H_raw (u, 1) = q.val := by
    dsimp only [H_raw]; rw [γW.target, ite_eq_right (not_le.mpr hdq)]
  let γ' : Path p q :=
    ⟨⟨fun t => ⟨H_raw (1, t), hH_mem (1, t)⟩, (hH_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
      Subtype.ext (hH_t0 1), Subtype.ext (hH_t1 1)⟩
  refine ⟨γ', fun t => ?_, ⟨{
    toFun := fun z => ⟨H_raw z, hH_mem z⟩
    continuous_toFun := hH_cont.subtype_mk _
    map_zero_left := fun t => Subtype.ext (hH_0 t)
    map_one_left := fun _ => rfl
    prop' := fun u _ ht => by
      rcases ht with rfl | rfl
      · exact Subtype.ext ((hH_t0 u).trans (congrArg Subtype.val γ.source.symm))
      · exact Subtype.ext ((hH_t1 u).trans (congrArg Subtype.val γ.target.symm)) }⟩⟩
  change H_raw (1, t) ∈ interior X
  dsimp only [H_raw]; split_ifs with hle
  · have hR't := hR'_of_le t hle
    have hs' := hshift_in (1, t) hle
    have hs_eps : ((1 : unitInterval) : ℝ) * (N.c + δ - N.ρ (γW t)) ∈ Ioo (-ε) ε :=
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    refine (neat_interior_eq N).symm.subset (show N.c < N.ρ _ by
      rw [C.fflow_level (γW t) (hR'_sub_R hR't) _ hs_eps]
      rw [show ((1 : unitInterval) : ℝ) * (N.c + δ - N.ρ (γW t)) = N.c + δ - N.ρ (γW t) by simp]
      linarith)
  · exact (neat_interior_eq N).symm.subset (show N.c < N.ρ (γW t) by linarith [not_le.mp hle])

theorem exists_homotopic_half_arcRequest {X O : Set (W U)} (N : NeatFrontier U X)
    (hO : IsOpen O) {s : Side} {a b : frontierSide s X} (haO : a.val ∈ O) (hbO : b.val ∈ O)
    (hne : a.val ≠ b.val)
    (α : Path (⟨a.val, ⟨(neat_isClosed N).frontier_subset a.property.1, a.property.2⟩, haO⟩ :
      (X ∩ sideSet U s ∩ O : Set (W U)))
      ⟨b.val, ⟨(neat_isClosed N).frontier_subset b.property.1, b.property.2⟩, hbO⟩) :
    ∃ (A : H1I2.ArcRequest {x | N.ρ x ≤ N.c}) (_ : A.placement = .half s) (_ : A.support = O)
      (hsrc : A.source = a.val) (htgt : A.target = b.val)
      (hpath : ∀ t, A.path t ∈ X ∩ sideSet U s ∩ O),
      Path.Homotopic α
        ⟨⟨fun t => ⟨A.path t, hpath t⟩, A.path.continuous.subtype_mk hpath⟩,
          Subtype.ext (A.path.source.trans hsrc), Subtype.ext (A.path.target.trans htgt)⟩ := by
  let S_sub := (X ∩ sideSet U s ∩ O : Set (W U))
  let aS : S_sub := ⟨a.val, ⟨(neat_isClosed N).frontier_subset a.property.1, a.property.2⟩, haO⟩
  let bS : S_sub := ⟨b.val, ⟨(neat_isClosed N).frontier_subset b.property.1, b.property.2⟩, hbO⟩
  obtain ⟨pa, γaW, hpa, hγa_all, hγa_gt⟩ := exists_inward_side_collar_path N hO a.property.1 a.property.2 haO
  obtain ⟨pb, γbW, hpb, hγb_all, hγb_gt⟩ := exists_inward_side_collar_path N hO b.property.1 b.property.2 hbO
  let paS : S_sub := ⟨pa, ⟨interior_subset hpa.1, hpa.2.1⟩, hpa.2.2⟩
  let pbS : S_sub := ⟨pb, ⟨interior_subset hpb.1, hpb.2.1⟩, hpb.2.2⟩
  let γa : Path aS paS :=
    ⟨⟨fun t => ⟨γaW t, ⟨(hγa_all t).1, (hγa_all t).2.1⟩, (hγa_all t).2.2⟩, γaW.continuous.subtype_mk _⟩,
      Subtype.ext γaW.source, Subtype.ext γaW.target⟩
  let γb : Path bS pbS :=
    ⟨⟨fun t => ⟨γbW t, ⟨(hγb_all t).1, (hγb_all t).2.1⟩, (hγb_all t).2.2⟩, γbW.continuous.subtype_mk _⟩,
      Subtype.ext γbW.source, Subtype.ext γbW.target⟩
  let γmid0 : Path paS pbS := γa.symm.trans (α.trans γb)
  obtain ⟨γmid, hγmid_int, hγmid_hom⟩ := push_side_path_into_interiorX_homotopic N hO hpa.1 hpb.1 γmid0
  let γS : Path aS bS := (γa.trans γmid).trans γb.symm
  let γW : Path a.val b.val := γS.map continuous_subtype_val
  have hγ_out : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → γW t ∉ ({x | N.ρ x ≤ N.c} : Set (W U)) := fun t ht0 ht1 => by
    suffices h : γW t ∈ interior X by
      rw [neat_interior_eq N] at h; exact not_le.mpr (show N.c < N.ρ (γW t) from h)
    change (((γa.trans γmid).trans γb.symm) t).val ∈ interior X
    rw [Path.trans_apply]; split_ifs with h1
    · rw [Path.trans_apply]; split_ifs with h2
      · apply hγa_gt; intro hz
        have : (2 : ℝ) * ((2 : ℝ) * (t : ℝ)) = 0 := congrArg Subtype.val hz
        exact ht0 (Subtype.ext (show (t : ℝ) = 0 by linarith))
      · exact hγmid_int _
    · apply hγb_gt; intro hz
      have : 1 - (2 * (t : ℝ) - 1) = 0 := congrArg Subtype.val hz
      exact ht1 (Subtype.ext (show (t : ℝ) = 1 by linarith))
  have hhom : Path.Homotopic α γS := by
    have h1 : Path.Homotopic γS ((γa.trans (γa.symm.trans (α.trans γb))).trans γb.symm) :=
      (((Path.Homotopic.refl γa).hcomp hγmid_hom.symm).hcomp (Path.Homotopic.refl γb.symm))
    have h2 : Path.Homotopic (γa.trans (γa.symm.trans (α.trans γb))) (α.trans γb) :=
      (Path.Homotopic.trans_assoc γa γa.symm (α.trans γb)).symm.trans
        (((Path.Homotopic.trans_symm γa).hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.refl_trans _))
    have h3 : Path.Homotopic ((α.trans γb).trans γb.symm) α :=
      (Path.Homotopic.trans_assoc α γb γb.symm).trans
        (((Path.Homotopic.refl α).hcomp (Path.Homotopic.trans_symm γb)).trans (Path.Homotopic.trans_refl α))
    exact (h1.trans ((h2.hcomp (Path.Homotopic.refl γb.symm)).trans h3)).symm
  let A : H1I2.ArcRequest {x | N.ρ x ≤ N.c} := {
    placement := .half s
    not_mixed := fun _ => by simp
    support := O
    open_support := hO
    source := a.val
    target := b.val
    distinct := hne
    path := γW
    in_support := by rintro _ ⟨t, rfl⟩; exact (γS t).property.2
    in_stratum := by rintro _ ⟨t, rfl⟩; exact (γS t).property.1.2
    source_frontier := by rw [neat_frontier_le_eq N]; exact a.property.1
    target_frontier := by rw [neat_frontier_le_eq N]; exact b.property.1
    outside := hγ_out }
  refine ⟨A, rfl, rfl, rfl, rfl, fun t => (γS t).property, ?_⟩
  have hEq : (⟨⟨fun t => ⟨A.path t, (γS t).property⟩, A.path.continuous.subtype_mk _⟩,
      Subtype.ext A.path.source, Subtype.ext A.path.target⟩ : Path aS bS) = γS :=
    Path.ext (funext fun _ => Subtype.ext rfl)
  rw [hEq]; exact hhom

end Poincare4D.H1.Handle.I4V
