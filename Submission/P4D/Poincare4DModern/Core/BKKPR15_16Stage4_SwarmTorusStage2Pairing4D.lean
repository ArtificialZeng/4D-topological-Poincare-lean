import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2Signs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18ParallelDiscSigns4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Two independently offset cap sheets: distinct-label signed correspondence

The local-box proof and private compactness helpers below are adapted
from BKKPR17_18ParallelDiscSigns4D. That module treats two copies of
one disc. Here both maps are allowed to be different: the diagonal
exclusion is no longer needed. This gives a literal bijection of the
ordered intersection sets, rather than simply localization of signs.
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma equiv_of_local_unique_boxes {X : Type*} {S S' : Set X} {sgn sgn' : X → ℤ}
    (U : S → Set X) (hU_pw : Pairwise fun a b => Disjoint (U a) (U b))
    (hcov : S' ⊆ ⋃ a : S, U a)
    (huniq : ∀ a : S, ∃ y, y ∈ U a ∧ y ∈ S' ∧ sgn' y = sgn a.1 ∧ ∀ z ∈ U a, z ∈ S' → z = y) :
    ∃ e : S ≃ S', (∀ a : S, sgn' (e a).1 = sgn a.1) ∧ (∀ a : S, (e a).1 ∈ U a) := by
  classical
  choose f hfU hfS' hfsgn hfuniq using huniq
  have hinv_ex : ∀ y : S', ∃ a : S, y.1 ∈ U a := fun y => mem_iUnion.mp (hcov y.2)
  choose g hgU using hinv_ex
  let e : S ≃ S' :=
    { toFun := fun a => ⟨f a, hfS' a⟩
      invFun := g
      left_inv := fun a => by
        by_contra hne
        have hdisj := hU_pw hne
        exact Set.disjoint_left.mp hdisj (hgU ⟨f a, hfS' a⟩) (hfU a)
      right_inv := fun y => Subtype.ext (hfuniq (g y) y.1 (hgU y) y.2).symm }
  exact ⟨e, (fun a => hfsgn a), (fun a => hfU a)⟩


private lemma compact_compl_disjoint_of_c0_small
    {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [MetricSpace M]
    {F₁ : A × Euc 2 → M} {F₂ : B × Euc 2 → M}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂)
    {K_rest : Set (A × B)} (hK : IsCompact K_rest)
    (hne : ∀ p ∈ K_rest, F₁ (p.1, 0) ≠ F₂ (p.2, 0)) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p ∈ K_rest, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < ε → ‖v₂‖ < ε → F₁ (p.1, v₁) ≠ F₂ (p.2, v₂) := by
  classical
  by_cases hneK : K_rest.Nonempty
  · let d₀ : A × B → ℝ := fun p => dist (F₁ (p.1, 0)) (F₂ (p.2, 0))
    have hd₀_cont : Continuous d₀ :=
      (hF₁.comp (continuous_fst.prodMk continuous_const)).dist
        (hF₂.comp (continuous_snd.prodMk continuous_const))
    obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK.exists_isMinOn hneK hd₀_cont.continuousOn
    let m : ℝ := d₀ p₀
    have hm_pos : 0 < m := dist_pos.mpr (hne p₀ hp₀K)
    -- By compactness of `K_rest`, choose `ε > 0` such that `dist (F₁ (p.1, v₁)) (F₁ (p.1, 0)) < m / 3`
    -- and `dist (F₂ (p.2, v₂)) (F₂ (p.2, 0)) < m / 3` on `K_rest × ball 0 ε`!
    have htube : ∀ p ∈ K_rest, ∃ U : Set (A × B), IsOpen U ∧ p ∈ U ∧ ∃ r : ℝ, 0 < r ∧
        ∀ q ∈ U, ∀ v₁ v₂ : Euc 2, ‖v₁‖ < r → ‖v₂‖ < r →
          dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) < m / 3 ∧ dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) < m / 3 := by
      intro p _
      have h1 : ContinuousAt (fun z : (A × B) × Euc 2 => dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0))) (p, 0) :=
        ((hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk continuous_const))).continuousAt
      have h2 : ContinuousAt (fun z : (A × B) × Euc 2 => dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0))) (p, 0) :=
        ((hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)).dist
          (hF₂.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const))).continuousAt
      have hv1 : {z : (A × B) × Euc 2 | dist (F₁ (z.1.1, z.2)) (F₁ (z.1.1, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc 2)) :=
        h1.preimage_mem_nhds (Iio_mem_nhds (by simp [hm_pos]))
      have hv2 : {z : (A × B) × Euc 2 | dist (F₂ (z.1.2, z.2)) (F₂ (z.1.2, 0)) < m / 3} ∈ 𝓝 (p, (0 : Euc 2)) :=
        h2.preimage_mem_nhds (Iio_mem_nhds (by simp [hm_pos]))
      rw [nhds_prod_eq] at hv1 hv2
      obtain ⟨U₁, hU₁, V₁, hV₁, hsub₁⟩ := Filter.mem_prod_iff.mp hv1
      obtain ⟨U₂, hU₂, V₂, hV₂, hsub₂⟩ := Filter.mem_prod_iff.mp hv2
      obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV₁ hV₂)
      refine ⟨W, hW_open, hpW, r, hr_pos, fun q hqW v₁ v₂ hv₁ hv₂ => ⟨?_, ?_⟩⟩
      · exact hsub₁ (Set.mk_mem_prod (hW_sub hqW).1 (hr_sub (mem_ball_zero_iff.mpr hv₁)).1)
      · exact hsub₂ (Set.mk_mem_prod (hW_sub hqW).2 (hr_sub (mem_ball_zero_iff.mpr hv₂)).2)
    choose U hU_open hpU r hr_pos hr_spec using fun p : K_rest => htube p.1 p.2
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun p : K_rest => U p) hU_open
      (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, hpU ⟨p, hp⟩⟩)
    have ht_ne : t.Nonempty := by
      rcases mem_iUnion₂.mp (ht_cov hp₀K) with ⟨p, hpt, _⟩; exact ⟨p, hpt⟩
    let ε := t.inf' ht_ne r
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff ht_ne).mpr fun p _ => hr_pos p
    refine ⟨ε, hε_pos, fun q hqK v₁ v₂ hv₁ hv₂ hEq => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hqK) with ⟨p, hpt, hqU⟩
    have hε_le : ε ≤ r p := Finset.inf'_le _ hpt
    obtain ⟨hd1, hd2⟩ := hr_spec p q hqU v₁ v₂ (lt_of_lt_of_le hv₁ hε_le) (lt_of_lt_of_le hv₂ hε_le)
    have hmin : m ≤ d₀ q := hp₀_min hqK
    have htri : dist (F₁ (q.1, 0)) (F₂ (q.2, 0)) ≤
        dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) + dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) := by
      calc dist (F₁ (q.1, 0)) (F₂ (q.2, 0))
          ≤ dist (F₁ (q.1, 0)) (F₁ (q.1, v₁)) + dist (F₁ (q.1, v₁)) (F₂ (q.2, 0)) :=
            dist_triangle _ _ _
        _ = dist (F₁ (q.1, v₁)) (F₁ (q.1, 0)) + dist (F₂ (q.2, v₂)) (F₂ (q.2, 0)) := by
            rw [dist_comm (F₁ (q.1, 0)) _, hEq]
    linarith [hmin]
  · refine ⟨1, zero_lt_one, fun p hp => False.elim (hneK ⟨p, hp⟩)⟩


private lemma exists_pairwise_disjoint_ball_radii {X : Type*} [MetricSpace X]
    {S : Set X} (hS_fin : S.Finite) (r₀ : S → ℝ) (hr₀ : ∀ a : S, 0 < r₀ a) :
    ∃ r : S → ℝ, (∀ a, 0 < r a) ∧ (∀ a, r a ≤ r₀ a) ∧
      Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r a)) (Metric.ball b.1 (r b))) := by
  classical
  have : Fintype S := hS_fin.fintype
  let r : S → ℝ := fun a =>
    let others : Finset S := Finset.univ.filter fun b => b ≠ a
    if h : others.Nonempty then
      min (r₀ a) ((others.inf' h fun b => dist a.1 b.1) / 3)
    else r₀ a
  have hr_pos : ∀ a : S, 0 < r a := fun a => by
    dsimp only [r]
    split_ifs with h
    · refine lt_min (hr₀ a) (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb => ?_) (by norm_num))
      exact dist_pos.mpr fun heq => (Finset.mem_filter.mp hb).2 (Subtype.ext heq.symm)
    · exact hr₀ a
  have hr_le : ∀ a : S, r a ≤ r₀ a := fun a => by
    dsimp only [r]; split_ifs; exact min_le_left _ _; exact le_rfl
  have hr_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r a)) (Metric.ball b.1 (r b))) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro z hza hzb
    have ha_mem : b ∈ Finset.univ.filter fun c : S => c ≠ a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm⟩
    have hb_mem : a ∈ Finset.univ.filter fun c : S => c ≠ b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hra : r a ≤ dist a.1 b.1 / 3 := by
      dsimp only [r]
      rw [dite_eq_left ⟨b, ha_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ ha_mem) (by norm_num))
    have hrb : r b ≤ dist b.1 a.1 / 3 := by
      dsimp only [r]
      rw [dite_eq_left ⟨a, hb_mem⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hb_mem) (by norm_num))
    have hda : dist z a.1 < r a := Metric.mem_ball.mp hza
    have hdb : dist z b.1 < r b := Metric.mem_ball.mp hzb
    have htri := dist_triangle a.1 z b.1
    rw [dist_comm a.1 z] at htri
    rw [dist_comm b.1 a.1] at hrb
    have hpos : 0 < dist a.1 b.1 := dist_pos.mpr fun h => hab (Subtype.ext h)
    linarith
  exact ⟨r, hr_pos, hr_le, hr_pw⟩


private lemma finset_fold_min_spec {ι : Type*} [Fintype ι] (ε₀ : ℝ) (f : ι → ℝ)
    (hε₀ : 0 < ε₀) (hf : ∀ i, 0 < f i) :
    let ε := Finset.univ.fold min ε₀ f
    0 < ε ∧ ε ≤ ε₀ ∧ ∀ i, ε ≤ f i := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h : ∀ s : Finset ι, 0 < s.fold min ε₀ f := fun s => by
      induction s using Finset.induction with
      | empty => simpa using hε₀
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact lt_min (hf a) ih
    exact h Finset.univ
  · have h : ∀ s : Finset ι, s.fold min ε₀ f ≤ ε₀ := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s _ ih => rw [Finset.fold_insert_idem]; exact (min_le_right _ _).trans ih
    exact h Finset.univ
  · intro i
    have h : ∀ s : Finset ι, i ∈ s → s.fold min ε₀ f ≤ f i := fun s => by
      induction s using Finset.induction with
      | empty => intro hi; exact False.elim (Finset.notMem_empty _ hi)
      | insert a s _ ih =>
        intro hi; rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hi with rfl | hs
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (ih hs)
    exact h Finset.univ (Finset.mem_univ i)


private lemma parallelDisc_core_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) (u : ClosedD2) :
    D.extMap (euc2ProdToEuc4 (u.1,0)) = D.core u :=
  D.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)

theorem swarm_distinct_disc_parallelOffset_signs_close
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (τ : ℝ) (hτ : 0 < τ)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    (hint : ∀ x y : ClosedD2, D.core x = E.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0)
    (hS_fin : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ v w : Euc2, ‖v‖ < ε → ‖w‖ < ε →
      ∃ e : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | discOffsetCore4D D v p.1.1 = discOffsetCore4D E w p.2.1},
        (∀ p, manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D E w) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1) ∧ ∀ p, dist (e p).1 p.1 < τ := by
  classical
  let S : Set (ClosedD2 × ClosedD2) := {p | D.core p.1 = E.core p.2}
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have horient_loc := orient.chartSign_locallyConstant
  have hloc : ∀ (p : S) (δ : ℝ), 0 < δ → ∃ (r_box ε_p : ℝ), 0 < r_box ∧ r_box ≤ δ ∧ 0 < ε_p ∧
      ∀ (v w : Euc2), ‖v‖ < ε_p → ‖w‖ < ε_p →
        ∃ q : ClosedD2 × ClosedD2,
          q ∈ Metric.ball p.1 r_box ∧ (discOffsetCore4D D v q.1.1 = discOffsetCore4D E w q.2.1) ∧
          manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D E w) q.1.1 q.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 ∧
          ∀ q' ∈ Metric.ball p.1 r_box, (discOffsetCore4D D v q'.1.1 = discOffsetCore4D E w q'.2.1) → q' = q := by
    intro p δ hδ
    have hEq0 : D.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = E.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      rw [parallelDisc_core_eq D p.1.1, parallelDisc_core_eq E p.1.2]; exact p.2
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient horient_loc
        D.contMDiff_extMap E.contMDiff_extMap hEq0 (htransv p.1.1 p.1.2 p.2)
    have ⟨hn1, hn2⟩ := hint p.1.1 p.1.2 p.2
    let r_box : ℝ := min δ (min ρ_st
      (min ((1 - ‖(p.1.1 : Euc 2)‖) / 4) ((1 - ‖(p.1.2 : Euc 2)‖) / 4)))
    have hr_box_pos : 0 < r_box :=
      lt_min hδ (lt_min hρ_st (lt_min (by linarith) (by linarith)))
    have hr_box_le_δ : r_box ≤ δ := min_le_left _ _
    have hr_box_le_ρ : r_box ≤ ρ_st := (min_le_right _ _).trans (min_le_left _ _)
    have hr_box_le_1 : r_box ≤ (1 - ‖(p.1.1 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_box_le_2 : r_box ≤ (1 - ‖(p.1.2 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let W_euc : Set (Euc 2 × Euc 2) := Metric.ball p.1.1.1 r_box ×ˢ Metric.ball p.1.2.1 r_box
    let K_ann : Set (Euc 2 × Euc 2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \ W_euc
    have hK_ann_cpt : IsCompact K_ann :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hK_ann_ne : ∀ z ∈ K_ann, D.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ E.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      obtain ⟨p_u, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
      have hzp : z = (p.1.1.1, p.1.2.1) :=
        (huniq0 z hz.1.1 hz.1.2 hEqz).trans
          (huniq0 (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
      exact hz.2 (by rw [hzp]; exact ⟨Metric.mem_ball_self hr_box_pos, Metric.mem_ball_self hr_box_pos⟩)
    obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := compact_compl_disjoint_of_c0_small
      (F₁ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
      (F₂ := fun zv : Euc 2 × Euc 2 => E.extMap (euc2ProdToEuc4 zv))
      (D.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      (E.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      hK_ann_cpt hK_ann_ne
    let ε_p : ℝ := min ε_st ε_ann
    have hε_p_pos : 0 < ε_p := lt_min hε_st hε_ann_pos
    refine ⟨r_box, ε_p, hr_box_pos, hr_box_le_δ, hε_p_pos, fun v w hv hw => ?_⟩
    obtain ⟨uv, huv1_b, huv2_b, huv_Eq, huv_sgn, huv_uniq⟩ :=
      hstab (fun _ => v) (fun _ => w) contDiff_const contDiff_const
        (fun _ _ => by rw [fderiv_const_apply,norm_zero]; exact ⟨hv.trans_le (min_le_left _ _),hε_st⟩)
        (fun _ _ => by rw [fderiv_const_apply,norm_zero]; exact ⟨hw.trans_le (min_le_left _ _),hε_st⟩)
    have huv_W : uv ∈ W_euc := by
      by_contra hnotW
      exact hε_ann_spec uv ⟨⟨Metric.ball_subset_closedBall huv1_b, Metric.ball_subset_closedBall huv2_b⟩, hnotW⟩
        v w (hv.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) huv_Eq
    have huv1_D2 : uv.1 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.1 - p.1.1.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.1
      have htr := norm_add_le (uv.1 - p.1.1.1) p.1.1.1; rw [sub_add_cancel] at htr; linarith
    have huv2_D2 : uv.2 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.2 - p.1.2.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.2
      have htr := norm_add_le (uv.2 - p.1.2.1) p.1.2.1; rw [sub_add_cancel] at htr; linarith
    let q : ClosedD2 × ClosedD2 := (⟨uv.1, huv1_D2⟩, ⟨uv.2, huv2_D2⟩)
    have hq_ball : q ∈ Metric.ball p.1 r_box := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.1,
        by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.2⟩
    have hq_Eq : discOffsetCore4D D v q.1.1 = discOffsetCore4D E w q.2.1 := huv_Eq
    have hq_sgn : manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D E w) q.1.1 q.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := huv_sgn
    refine ⟨q, hq_ball, hq_Eq, hq_sgn, fun q' hq'_ball hq'_Eq => ?_⟩
    have hq'1_cl : q'.1.1 ∈ Metric.closedBall p.1.1.1 ρ_st := by
      have hlt : dist q'.1 p.1.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).1
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'2_cl : q'.2.1 ∈ Metric.closedBall p.1.2.1 ρ_st := by
      have hlt : dist q'.2 p.1.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).2
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'_eEq : D.extMap (euc2ProdToEuc4 (q'.1.1,v)) = E.extMap (euc2ProdToEuc4 (q'.2.1,w)) := hq'_Eq
    have hpair_eq := huv_uniq (q'.1.1, q'.2.1) hq'1_cl hq'2_cl hq'_eEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair_eq)) (Subtype.ext (congrArg Prod.snd hpair_eq))
  obtain ⟨δ_d, hδ_d_pos, hδ_d_le, hδ_d_pw⟩ := exists_pairwise_disjoint_ball_radii hS_fin (fun _ => τ) (fun _ => hτ)
  choose r_d ε_p hr_d_pos hr_d_le hε_p_pos hloc_spec using fun p : S => hloc p (δ_d p) (hδ_d_pos p)
  have hr_d_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b))) :=
    fun a b hab => (hδ_d_pw hab).mono (Metric.ball_subset_ball (hr_d_le a)) (Metric.ball_subset_ball (hr_d_le b))
  let K_rest : Set (ClosedD2 × ClosedD2) := (⋃ p : S, Metric.ball p.1 (r_d p))ᶜ
  have hK_rest_cpt : IsCompact K_rest := (isOpen_iUnion fun _ => Metric.isOpen_ball).isClosed_compl.isCompact
  have hK_rest_ne : ∀ z ∈ K_rest, D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ E.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    have hzS : z ∈ S := by
      rw [parallelDisc_core_eq D z.1, parallelDisc_core_eq E z.2] at hEq
      exact hEq
    exact hz (mem_iUnion.mpr ⟨⟨z, hzS⟩, Metric.mem_ball_self (hr_d_pos ⟨z, hzS⟩)⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => E.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (E.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_rest_cpt hK_rest_ne
  have : Fintype S := hS_fin.fintype
  let ε : ℝ := Finset.univ.fold min (min ε_rest (1/4)) ε_p
  obtain ⟨hε_pos, hε_le_base, hε_le_p⟩ :=
    finset_fold_min_spec (min ε_rest (1/4)) ε_p (lt_min hε_rest_pos (by norm_num)) hε_p_pos
  have hε_le_rest : ε ≤ ε_rest := hε_le_base.trans (min_le_left _ _)
  refine ⟨ε,hε_pos,hε_le_base.trans (min_le_right _ _),fun v w hv hw => ?_⟩
  let S' : Set (ClosedD2 × ClosedD2) := {p | discOffsetCore4D D v p.1.1 = discOffsetCore4D E w p.2.1}
  have hcov : S' ⊆ ⋃ p : S, Metric.ball p.1 (r_d p) := by
    intro q hq
    by_contra hnot
    exact hε_rest_spec q hnot v w (hv.trans_le hε_le_rest) (hw.trans_le hε_le_rest) hq
  obtain ⟨e,he,hebox⟩ := equiv_of_local_unique_boxes
    (sgn := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1 p.2.1)
    (sgn' := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D E w) p.1.1 p.2.1)
    (fun p : S => Metric.ball p.1 (r_d p)) hr_d_pw hcov (fun p => by
    obtain ⟨q,hq_box,hq_Eq,hq_sgn,hq_uniq⟩ :=
      hloc_spec p v w (hv.trans_le (hε_le_p p)) (hw.trans_le (hε_le_p p))
    exact ⟨q,hq_box,hq_Eq,hq_sgn,fun z hz hEqz => hq_uniq z hz hEqz⟩)
  exact ⟨e,he,fun p => (mem_ball.mp (hebox p)).trans_le ((hr_d_le p).trans (hδ_d_le p))⟩

/-- Non-quantitative corollary of the close distinct-cap correspondence. -/
theorem swarm_distinct_disc_parallelOffset_signs
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D : CInfFramedDisc b₁) (E : CInfFramedDisc b₂)
    (hint : ∀ x y : ClosedD2, D.core x = E.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, D.core x = E.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) x.1 y.1 ≠ 0)
    (hS_fin : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ v w : Euc2, ‖v‖ < ε → ‖w‖ < ε →
      ∃ e : {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | discOffsetCore4D D v p.1.1 = discOffsetCore4D E w p.2.1},
        ∀ p, manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D E w) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 := by
  obtain ⟨ε,hε,hε1,h⟩ := swarm_distinct_disc_parallelOffset_signs_close orient 1 zero_lt_one D E hint htransv hS_fin
  refine ⟨ε,hε,hε1,fun v w hv hw => ?_⟩
  obtain ⟨e,he,_⟩ := h v w hv hw
  exact ⟨e,he⟩

/-- The self/parallel correspondence with arbitrarily prescribed preimage closeness,
following the local-box proof in BKKPR17_18ParallelDiscSigns4D. -/
theorem swarm_self_disc_parallelOffset_signs_close
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) (τ : ℝ) (hτ : 0 < τ)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hint : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y → ‖(x : Euc2)‖ < 1 ∧ ‖(y : Euc2)‖ < 1)
    (htransv : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (hS_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ ∀ v w : Euc2, ‖v‖ < ε → ‖w‖ < ε →
      ∃ e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ w) ∧
          discOffsetCore4D D v p.1.1 = discOffsetCore4D D w p.2.1},
        (∀ p, manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) (e p).1.1.1 (e p).1.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1) ∧ ∀ p, dist (e p).1 p.1 < τ := by
  classical
  let S : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have horient_loc := orient.chartSign_locallyConstant
  obtain ⟨δ_inj,ε_inj,hδ_inj_pos,hε_inj_pos,hε_inj_le,hinj⟩ := disc_framing_uniform_local_inj_v3 D
  have hloc : ∀ (p : S) (δ : ℝ), 0 < δ → ∃ (r_box ε_p : ℝ), 0 < r_box ∧ r_box ≤ δ ∧ 0 < ε_p ∧
      ∀ (v w : Euc2), ‖v‖ < ε_p → ‖w‖ < ε_p →
        ∃ q : ClosedD2 × ClosedD2,
          q ∈ Metric.ball p.1 r_box ∧ (q.1 ≠ q.2 ∧ discOffsetCore4D D v q.1.1 = discOffsetCore4D D w q.2.1) ∧
          manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) q.1.1 q.2.1 =
          manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 ∧
          ∀ q' ∈ Metric.ball p.1 r_box, (q'.1 ≠ q'.2 ∧ discOffsetCore4D D v q'.1.1 = discOffsetCore4D D w q'.2.1) → q' = q := by
    intro p δ hδ
    have hEq0 : D.extMap (euc2ProdToEuc4 (p.1.1.1, 0)) = D.extMap (euc2ProdToEuc4 (p.1.2.1, 0)) := by
      rw [parallelDisc_core_eq D p.1.1, parallelDisc_core_eq D p.1.2]; exact p.2.2
    obtain ⟨ρ_st, ε_st, hρ_st, hε_st, hstab⟩ :=
      local_manifold_transverse_stability_normal_pert orient horient_loc
        D.contMDiff_extMap D.contMDiff_extMap hEq0 (htransv p.1.1 p.1.2 p.2.1 p.2.2)
    have ⟨hn1, hn2⟩ := hint p.1.1 p.1.2 p.2.1 p.2.2
    have hdist_pos : 0 < dist p.1.1 p.1.2 := dist_pos.mpr p.2.1
    let r_box : ℝ := min δ (min (min ρ_st (dist p.1.1 p.1.2 / 3))
      (min ((1 - ‖(p.1.1 : Euc 2)‖) / 4) ((1 - ‖(p.1.2 : Euc 2)‖) / 4)))
    have hr_box_pos : 0 < r_box :=
      lt_min hδ (lt_min (lt_min hρ_st (by linarith)) (lt_min (by linarith) (by linarith)))
    have hr_box_le_δ : r_box ≤ δ := min_le_left _ _
    have hr_box_le_ρ : r_box ≤ ρ_st := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hr_box_le_sep : r_box ≤ dist p.1.1 p.1.2 / 3 :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have hr_box_le_1 : r_box ≤ (1 - ‖(p.1.1 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_box_le_2 : r_box ≤ (1 - ‖(p.1.2 : Euc 2)‖) / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    let W_euc : Set (Euc 2 × Euc 2) := Metric.ball p.1.1.1 r_box ×ˢ Metric.ball p.1.2.1 r_box
    let K_ann : Set (Euc 2 × Euc 2) :=
      (Metric.closedBall p.1.1.1 ρ_st ×ˢ Metric.closedBall p.1.2.1 ρ_st) \ W_euc
    have hK_ann_cpt : IsCompact K_ann :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball)
    have hK_ann_ne : ∀ z ∈ K_ann, D.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2, 0)) := by
      intro z hz hEqz
      obtain ⟨p_u, _, _, _, _, huniq0⟩ := hstab (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
        (fun _ _ => by simp [hε_st]) (fun _ _ => by simp [hε_st])
      have hzp : z = (p.1.1.1, p.1.2.1) :=
        (huniq0 z hz.1.1 hz.1.2 hEqz).trans
          (huniq0 (p.1.1.1, p.1.2.1) (mem_closedBall_self hρ_st.le) (mem_closedBall_self hρ_st.le) hEq0).symm
      exact hz.2 (by rw [hzp]; exact ⟨Metric.mem_ball_self hr_box_pos, Metric.mem_ball_self hr_box_pos⟩)
    obtain ⟨ε_ann, hε_ann_pos, hε_ann_spec⟩ := compact_compl_disjoint_of_c0_small
      (F₁ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
      (F₂ := fun zv : Euc 2 × Euc 2 => D.extMap (euc2ProdToEuc4 zv))
      (D.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      (D.contMDiff_extMap.continuous.comp continuous_euc2ProdToEuc4)
      hK_ann_cpt hK_ann_ne
    let ε_p : ℝ := min ε_st ε_ann
    have hε_p_pos : 0 < ε_p := lt_min hε_st hε_ann_pos
    refine ⟨r_box, ε_p, hr_box_pos, hr_box_le_δ, hε_p_pos, fun v w hv hw => ?_⟩
    obtain ⟨uv, huv1_b, huv2_b, huv_Eq, huv_sgn, huv_uniq⟩ :=
      hstab (fun _ => v) (fun _ => w) contDiff_const contDiff_const
        (fun _ _ => by rw [fderiv_const_apply,norm_zero]; exact ⟨hv.trans_le (min_le_left _ _),hε_st⟩)
        (fun _ _ => by rw [fderiv_const_apply,norm_zero]; exact ⟨hw.trans_le (min_le_left _ _),hε_st⟩)
    have huv_W : uv ∈ W_euc := by
      by_contra hnotW
      exact hε_ann_spec uv ⟨⟨Metric.ball_subset_closedBall huv1_b, Metric.ball_subset_closedBall huv2_b⟩, hnotW⟩
        v w (hv.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _)) huv_Eq
    have huv1_D2 : uv.1 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.1 - p.1.1.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.1
      have htr := norm_add_le (uv.1 - p.1.1.1) p.1.1.1; rw [sub_add_cancel] at htr; linarith
    have huv2_D2 : uv.2 ∈ ClosedD2 := by
      rw [ClosedD2, mem_closedBall_zero_iff]
      have h1 : ‖uv.2 - p.1.2.1‖ < r_box := by simpa [Metric.mem_ball, dist_eq_norm] using huv_W.2
      have htr := norm_add_le (uv.2 - p.1.2.1) p.1.2.1; rw [sub_add_cancel] at htr; linarith
    let q : ClosedD2 × ClosedD2 := (⟨uv.1, huv1_D2⟩, ⟨uv.2, huv2_D2⟩)
    have hq_ball : q ∈ Metric.ball p.1 r_box := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.1,
        by simpa [Subtype.dist_eq, dist_eq_norm] using huv_W.2⟩
    have hq_ne : q.1 ≠ q.2 := by
      intro heq
      have hd1 : dist q.1 p.1.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).1
      have hd2 : dist q.2 p.1.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq_ball)).2
      rw [heq] at hd1
      have htri := dist_triangle p.1.1 q.2 p.1.2
      rw [dist_comm p.1.1 q.2] at htri; linarith
    have hq_Eq : discOffsetCore4D D v q.1.1 = discOffsetCore4D D w q.2.1 := huv_Eq
    have hq_sgn : manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) q.1.1 q.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1 := huv_sgn
    refine ⟨q, hq_ball, ⟨hq_ne, hq_Eq⟩, hq_sgn, fun q' hq'_ball hq'_Eq => ?_⟩
    have hq'1_cl : q'.1.1 ∈ Metric.closedBall p.1.1.1 ρ_st := by
      have hlt : dist q'.1 p.1.1 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).1
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'2_cl : q'.2.1 ∈ Metric.closedBall p.1.2.1 ρ_st := by
      have hlt : dist q'.2 p.1.2 < r_box := (max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hq'_ball)).2
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]; exact hlt.le.trans hr_box_le_ρ
    have hq'_eEq : D.extMap (euc2ProdToEuc4 (q'.1.1,v)) = D.extMap (euc2ProdToEuc4 (q'.2.1,w)) := hq'_Eq.2
    have hpair_eq := huv_uniq (q'.1.1, q'.2.1) hq'1_cl hq'2_cl hq'_eEq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpair_eq)) (Subtype.ext (congrArg Prod.snd hpair_eq))
  obtain ⟨δ_d, hδ_d_pos, hδ_d_le, hδ_d_pw⟩ := exists_pairwise_disjoint_ball_radii hS_fin (fun _ => τ) (fun _ => hτ)
  choose r_d ε_p hr_d_pos hr_d_le hε_p_pos hloc_spec using fun p : S => hloc p (δ_d p) (hδ_d_pos p)
  have hr_d_pw : Pairwise (fun a b : S => Disjoint (Metric.ball a.1 (r_d a)) (Metric.ball b.1 (r_d b))) :=
    fun a b hab => (hδ_d_pw hab).mono (Metric.ball_subset_ball (hr_d_le a)) (Metric.ball_subset_ball (hr_d_le b))
  let K_rest : Set (ClosedD2 × ClosedD2) :=
    {z : ClosedD2 × ClosedD2 | δ_inj ≤ ‖(z.1 : Euc 2) - (z.2 : Euc 2)‖} \ (⋃ p : S, Metric.ball p.1 (r_d p))
  have hK_rest_cpt : IsCompact K_rest :=
    (isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub
        (continuous_subtype_val.comp continuous_snd)).norm)).isCompact.diff
      (isOpen_iUnion fun _ => Metric.isOpen_ball)
  have hK_rest_ne : ∀ z ∈ K_rest, D.extMap (euc2ProdToEuc4 (z.1.1, 0)) ≠ D.extMap (euc2ProdToEuc4 (z.2.1, 0)) := by
    intro z hz hEq
    have hne : z.1 ≠ z.2 := fun h => by
      have hge : δ_inj ≤ ‖(z.1 : Euc 2) - (z.2 : Euc 2)‖ := hz.1
      rw [h, sub_self, norm_zero] at hge; linarith
    have hzS : z ∈ S := ⟨hne, by
      rw [parallelDisc_core_eq D z.1, parallelDisc_core_eq D z.2] at hEq
      exact hEq⟩
    exact hz.2 (mem_iUnion.mpr ⟨⟨z, hzS⟩, Metric.mem_ball_self (hr_d_pos ⟨z, hzS⟩)⟩)
  obtain ⟨ε_rest, hε_rest_pos, hε_rest_spec⟩ := compact_compl_disjoint_of_c0_small
    (F₁ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (F₂ := fun zv : ClosedD2 × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1, zv.2)))
    (D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hK_rest_cpt hK_rest_ne
  have : Fintype S := hS_fin.fintype
  let ε : ℝ := Finset.univ.fold min (min ε_rest ε_inj) ε_p
  obtain ⟨hε_pos, hε_le_base, hε_le_p⟩ :=
    finset_fold_min_spec (min ε_rest ε_inj) ε_p (lt_min hε_rest_pos hε_inj_pos) hε_p_pos
  have hε_le_rest : ε ≤ ε_rest := hε_le_base.trans (min_le_left _ _)
  have hε_le_inj : ε ≤ ε_inj := hε_le_base.trans (min_le_right _ _)
  refine ⟨ε,hε_pos,hε_le_inj.trans hε_inj_le,fun v w hv hw => ?_⟩
  let S' : Set (ClosedD2 × ClosedD2) := {p | (p.1 ≠ p.2 ∨ v ≠ w) ∧
    discOffsetCore4D D v p.1.1 = discOffsetCore4D D w p.2.1}
  have hcov : S' ⊆ ⋃ p : S, Metric.ball p.1 (r_d p) := by
    intro q hq
    by_contra hnot
    have hEq' : D.extMap (euc2ProdToEuc4 (q.1.1,v)) =
        D.extMap (euc2ProdToEuc4 (q.2.1,w)) := hq.2
    have hge : δ_inj ≤ ‖(q.1 : Euc2) - (q.2 : Euc2)‖ := by
      by_contra hlt
      exact hinj q.1 q.2 v w (not_le.mp hlt) (hv.trans_le hε_le_inj) (hw.trans_le hε_le_inj) hq.1 hEq'
    exact hε_rest_spec q ⟨hge,hnot⟩ v w (hv.trans_le hε_le_rest) (hw.trans_le hε_le_rest) hEq'
  obtain ⟨e,he,hebox⟩ := equiv_of_local_unique_boxes
    (sgn := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.2.1)
    (sgn' := fun p : ClosedD2 × ClosedD2 =>
      manifoldTransverseSign4D orient (discOffsetCore4D D v) (discOffsetCore4D D w) p.1.1 p.2.1)
    (fun p : S => Metric.ball p.1 (r_d p)) hr_d_pw hcov (fun p => by
    obtain ⟨q,hq_box,hq_Eq,hq_sgn,hq_uniq⟩ :=
      hloc_spec p v w (hv.trans_le (hε_le_p p)) (hw.trans_le (hε_le_p p))
    refine ⟨q,hq_box,⟨Or.inl hq_Eq.1,hq_Eq.2⟩,hq_sgn,fun z hz hEqz => ?_⟩
    have hzne : z.1 ≠ z.2 := by
      -- All boxes were chosen strictly separated from the diagonal;
      -- alternatively hEqz.1 and uniform local injectivity exclude it.
      intro he
      have hn : v ≠ w := hEqz.1.resolve_left (fun h => h he)
      have hel : ‖(z.1 : Euc2) - (z.2 : Euc2)‖ < δ_inj := by rw [he,sub_self,norm_zero]; exact hδ_inj_pos
      exact hinj z.1 z.2 v w hel (hv.trans_le hε_le_inj) (hw.trans_le hε_le_inj) (Or.inr hn) hEqz.2
    exact hq_uniq z hz ⟨hzne,hEqz.2⟩)
  exact ⟨e,he,fun p => (mem_ball.mp (hebox p)).trans_le ((hr_d_le p).trans (hδ_d_le p))⟩

/-- A finite signed coincidence set with no unpaired elements. The sign
is the actual integer transverse sign, not an independently chosen
Boolean assignment. -/
structure SwarmFiniteOppositePairing {X : Type} (S : Set X) (sgn : X → ℤ) where
  finite : S.Finite
  inv : S → S
  involutive : Function.Involutive inv
  no_fixed : ∀ p, inv p ≠ p
  opposite : ∀ p, sgn (inv p).1 = -sgn p.1
  sign_abs : ∀ p : S, |sgn p.1| = 1

/-- Transfer all finite signed pairing data along a genuine bijection
which preserves the actual signs. -/
def SwarmFiniteOppositePairing.transport
    {X : Type} {S T : Set X} {s t : X → ℤ}
    (A : SwarmFiniteOppositePairing S s) (e : S ≃ T)
    (he : ∀ p : S, t (e p).1 = s p.1) :
    SwarmFiniteOppositePairing T t where
  finite := by
    let : Fintype S := A.finite.fintype
    let : Fintype T := Fintype.ofEquiv S e
    exact Set.toFinite T
  inv := e ∘ A.inv ∘ e.symm
  involutive := fun p => by
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rw [A.involutive,e.apply_symm_apply]
  no_fixed := fun p h => by
    apply A.no_fixed (e.symm p)
    exact e.injective (h.trans (e.apply_symm_apply p).symm)
  opposite := fun p => by
    change t (e (A.inv (e.symm p))).1 = -t p.1
    rw [he,A.opposite,← he,e.apply_symm_apply]
  sign_abs := fun p => by rw [← e.apply_symm_apply p,he]; exact A.sign_abs _

/-- The exact normal offset vector used in the parallel basis caps. -/
def swarmCapOffset (o : ℝ) : Euc2 := WithLp.toLp 2 ![0,o]

theorem swarmCapOffset_norm (o : ℝ) : ‖swarmCapOffset o‖ = |o| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [swarmCapOffset,Real.norm_eq_abs,sq_abs]

theorem swarmCapOffset_injective : Function.Injective swarmCapOffset := by
  intro a b h
  exact congrArg (fun v : Euc2 => v 1) h

/-- The globally reparametrized parallel cap has its exact raw normal
slice as the core map, composed with the common base reparametrization. -/
theorem SmoothCap4D.swarm_parallel_coreMap_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (s : Bool)
    {o ρ : ℝ} (ho : |o| ≤ 1/2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) (x : Euc2) :
    discCoreMap4D (C.swarmParSubCap s ho hρ0 hρ).disc x =
      discOffsetCore4D C.disc (swarmCapOffset o) (swarmPuncDiskDiffeo2D.toEquiv x) := by
  unfold discCoreMap4D discOffsetCore4D SmoothCap4D.swarmParSubCap
  dsimp only [Function.comp_apply]
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  apply congrArg C.disc.extMap
  apply congrArg euc2ProdToEuc4
  refine Prod.ext rfl ?_
  change (WithLp.toLp 2 ![ρ * (0 : Euc2) 0, o + (if s then -ρ else ρ) * (0 : Euc2) 1] : Euc2) = swarmCapOffset o
  ext i; fin_cases i <;> simp [swarmCapOffset]

/-- At central intersections the base modification is the identity as a
germ, so the genuine signs of the raw slices are also the signs of the
actual parallel caps. -/
theorem SmoothCap4D.swarm_parallel_coreMap_germ
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b) (s : Bool)
    {o ρ : ℝ} (ho : |o| ≤ 1/2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32)
    {x : Euc2} (hx : ‖x‖ < 1/2) :
    discCoreMap4D (C.swarmParSubCap s ho hρ0 hρ).disc =ᶠ[𝓝 x]
      discOffsetCore4D C.disc (swarmCapOffset o) := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  rw [C.swarm_parallel_coreMap_eq s ho hρ0 hρ y,
    swarmPuncDiskDiffeo2D_eq_id_of_norm_le hy.le]

theorem swarm_sign_congr_germ
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] (orient : SmoothOrientation4D M)
    {α₁ α₂ β₁ β₂ : Euc2 → M} {x y : Euc2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α₁ β₁ x y = manifoldTransverseSign4D orient α₂ β₂ x y := by
  unfold manifoldTransverseSign4D
  rw [hα.eq_of_nhds]
  unfold transverseSign
  simp only [transverseDiffMap, (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq,
    (hβ.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq]
  rfl

section V4
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  (Qv : P1APreparedStage3Output_v4 η P)

def swarmV4OffsetPairs (i j : SwarmV4CapLabel Qv) (v w : Euc2) : Set (ClosedD2 × ClosedD2) :=
  {p | (i,p.1,v) ≠ (j,p.2,w) ∧
    discOffsetCore4D (Qv.capSmooth i.1 i.2).disc v p.1.1 =
      discOffsetCore4D (Qv.capSmooth j.1 j.2).disc w p.2.1}

def swarmV4OffsetSign (i j : SwarmV4CapLabel Qv) (v w : Euc2)
    (p : ClosedD2 × ClosedD2) : ℤ :=
  manifoldTransverseSign4D P.orient
    (discOffsetCore4D (Qv.capSmooth i.1 i.2).disc v)
    (discOffsetCore4D (Qv.capSmooth j.1 j.2).disc w) p.1.1 p.2.1

/-- Genuine finite opposite-sign pairings on all sufficiently small
independent normal offsets of any two prepared caps. This includes
different copies of the same original cap, not just distinct labels. -/
theorem swarm_v4_pair_offset_pairing
    (i j : SwarmV4CapLabel Qv) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ v w : Euc2, ‖v‖ < ε → ‖w‖ < ε →
        Nonempty (SwarmFiniteOppositePairing (swarmV4OffsetPairs Qv i j v w)
          (swarmV4OffsetSign Qv i j v w)) := by
  classical
  by_cases h : i = j
  · subst j
    let D := (Qv.capSmooth i.1 i.2).disc
    let S := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}
    obtain ⟨T,hsign,_⟩ := Qv.caps_self_trivial_signed i.1 i.2
    have hS : T.points = S := by
      rw [T.eq_offdiag_coincidence, ← Qv.swarm_preparedCapCore_eq]
    let sig (p : ClosedD2 × ClosedD2) := manifoldTransverseSign4D P.orient
      (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.2.1
    let TT : SwarmFiniteOppositePairing T.points sig := {
      finite := T.finite
      inv := T.pairInvolution
      involutive := T.involutive
      no_fixed := T.no_fixed
      opposite := fun p => by
        rw [show sig (T.pairInvolution p).1 = _ from (hsign _).symm,
          show sig p.1 = _ from (hsign p).symm,T.opposite_sign]
        cases T.sign p <;> decide
      sign_abs := fun p => by
        rw [show sig p.1 = _ from (hsign p).symm]
        cases T.sign p <;> decide }
    let AS : SwarmFiniteOppositePairing S sig := hS ▸ TT
    have hne (x y : ClosedD2) (hne : x ≠ y) :
        (⟨i.1,(i.2,x)⟩ : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2) ≠
          ⟨i.1,(i.2,y)⟩ := by
      intro h
      exact hne (congrArg Prod.snd (Sigma.mk.inj_iff.mp h).2.eq)
    obtain ⟨ε,hε,hε1,heq⟩ := disc_parallelOffset_signs P.orient D
      (fun x y hxy he => by
        obtain ⟨h1,h2⟩ := Qv.cap_inter_central i.1 i.1 i.2 i.2 x y (hne x y hxy) he
        exact ⟨h1.trans (by norm_num),h2.trans (by norm_num)⟩)
      (fun x y hxy he =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((parallelDisc_core_eq D x).trans (he.trans (parallelDisc_core_eq D y).symm))).mpr
          (Qv.cap_transverse i.1 i.1 i.2 i.2 x y (hne x y hxy))) AS.finite
    refine ⟨ε,hε,hε1,?_⟩
    intro v w hv hw
    obtain ⟨e,he⟩ := heq v w hv hw
    have hs : {p : ClosedD2 × ClosedD2 | (p.1 ≠ p.2 ∨ v ≠ w) ∧
          discOffsetCore4D D v p.1.1 = discOffsetCore4D D w p.2.1} =
        swarmV4OffsetPairs Qv i i v w := by
      ext p
      simp [swarmV4OffsetPairs, D]
      tauto
    exact ⟨hs ▸ AS.transport e he⟩
  · let D := (Qv.capSmooth i.1 i.2).disc
    let E := (Qv.capSmooth j.1 j.2).disc
    let S := {p : ClosedD2 × ClosedD2 | D.core p.1 = E.core p.2}
    obtain ⟨T,hsign,_⟩ := Qv.caps_alg_trivial_distinct_signed i.1 j.1 i.2 j.2 h
    have hS : T.points = S := by
      rw [T.eq_coincidence, ← Qv.swarm_preparedCapCore_eq, ← Qv.swarm_preparedCapCore_eq]
    let sig (p : ClosedD2 × ClosedD2) := manifoldTransverseSign4D P.orient
      (discCoreMap4D D) (discCoreMap4D E) p.1.1 p.2.1
    let TT : SwarmFiniteOppositePairing T.points sig := {
      finite := T.finite
      inv := T.pairInvolution
      involutive := T.involutive
      no_fixed := T.no_fixed
      opposite := fun p => by
        rw [show sig (T.pairInvolution p).1 = _ from (hsign _).symm,
          show sig p.1 = _ from (hsign p).symm,T.opposite_sign]
        cases T.sign p <;> decide
      sign_abs := fun p => by
        rw [show sig p.1 = _ from (hsign p).symm]
        cases T.sign p <;> decide }
    let AS : SwarmFiniteOppositePairing S sig := hS ▸ TT
    have hne (x y : ClosedD2) :
        (⟨i.1,(i.2,x)⟩ : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2) ≠
          ⟨j.1,(j.2,y)⟩ := by
      intro hh
      exact h (congrArg (fun z : Σ k : Qv.Q.S.κ, PreparedCapIndex (Qv.Q.transverseSurface k) × ClosedD2 =>
        (⟨z.1,z.2.1⟩ : SwarmV4CapLabel Qv)) hh)
    obtain ⟨ε,hε,hε1,heq⟩ := swarm_distinct_disc_parallelOffset_signs P.orient D E
      (fun x y he => by
        obtain ⟨h1,h2⟩ := Qv.cap_inter_central i.1 j.1 i.2 j.2 x y (hne x y) he
        exact ⟨h1.trans (by norm_num),h2.trans (by norm_num)⟩)
      (fun x y he =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          ((parallelDisc_core_eq D x).trans (he.trans (parallelDisc_core_eq E y).symm))).mpr
          (Qv.cap_transverse i.1 j.1 i.2 j.2 x y (hne x y))) AS.finite
    refine ⟨ε,hε,hε1,?_⟩
    intro v w hv hw
    obtain ⟨e,he⟩ := heq v w hv hw
    have hs : {p : ClosedD2 × ClosedD2 | discOffsetCore4D D v p.1.1 =
        discOffsetCore4D E w p.2.1} = swarmV4OffsetPairs Qv i j v w := by
      ext p; simp [swarmV4OffsetPairs,D,E,h]
    exact ⟨hs ▸ AS.transport e he⟩

/-- The per-pair correspondence can be made simultaneous on the entire
locally finite family. Disjoint full original cap framings contribute
empty coincidence sets; hence no global positive infimum over infinitely
many unrelated label pairs is required. -/
theorem swarm_v4_simultaneous_offset_pairing :
    ∃ ε : SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      ∀ (i j : SwarmV4CapLabel Qv) (v w : Euc2), ‖v‖ < ε i → ‖w‖ < ε j →
        Nonempty (SwarmFiniteOppositePairing (swarmV4OffsetPairs Qv i j v w)
          (swarmV4OffsetSign Qv i j v w)) := by
  classical
  choose d hd hd1 hpair using swarm_v4_pair_offset_pairing Qv
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨a,ha,hbound⟩ := swarm_locallyFinite_pair_thresholds
    (swarm_v4_cap_framings_lf Qv) (fun i => isCompact_range (swarmV4CapMap Qv i).continuous) d hd
  let ε (i : SwarmV4CapLabel Qv) := min (a i) (1/4)
  refine ⟨ε,fun i => ⟨lt_min (ha i) (by norm_num),min_le_right _ _⟩,?_⟩
  intro i j v w hv hw
  by_cases h : (range (swarmV4CapMap Qv i) ∩ range (swarmV4CapMap Qv j)).Nonempty
  · obtain ⟨h1,h2⟩ := hbound i j h
    exact hpair i j v w
      (hv.trans_le ((min_le_left _ _).trans h1)) (hw.trans_le ((min_le_left _ _).trans h2))
  · let S := swarmV4OffsetPairs Qv i j v w
    have hS : IsEmpty S := ⟨fun p => by
      let vv : ClosedD2 := ⟨v,mem_closedBall_zero_iff.mpr
        ((hv.le.trans (min_le_right _ _)).trans (by norm_num))⟩
      let ww : ClosedD2 := ⟨w,mem_closedBall_zero_iff.mpr
        ((hw.le.trans (min_le_right _ _)).trans (by norm_num))⟩
      have hp := p.2.2
      change discOffsetCore4D (Qv.capSmooth i.1 i.2).disc v p.1.1.1 =
        discOffsetCore4D (Qv.capSmooth j.1 j.2).disc w p.1.2.1 at hp
      unfold discOffsetCore4D at hp
      apply h
      refine ⟨swarmV4CapMap Qv i (p.1.1,vv),⟨_,rfl⟩,⟨(p.1.2,ww),?_⟩⟩
      change (Qv.capSmooth j.1 j.2).disc.framing (p.1.2,ww) =
        (Qv.capSmooth i.1 i.2).disc.framing (p.1.1,vv)
      rw [← (Qv.capSmooth j.1 j.2).disc.extMap_eq, ← (Qv.capSmooth i.1 i.2).disc.extMap_eq]
      exact hp.symm⟩
    exact ⟨{
      finite := Set.finite_empty.subset (fun p hp => (hS.false ⟨p,hp⟩).elim)
      inv := id
      involutive := fun _ => rfl
      no_fixed := fun p => (hS.false p).elim
      opposite := fun p => (hS.false p).elim
      sign_abs := fun p => (hS.false p).elim }⟩

/-- Simultaneous pairing on the actual parallel subcaps, including their
base reparametrizations. Equal original labels and equal offsets retain
only off-diagonal preimages. Different bands or labels include all
coincidences. Widths and normal reflection bits do not affect the
central core signs. -/
theorem swarm_v4_simultaneous_parallel_subcap_pairing :
    ∃ ε : SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1/4) ∧
      ∀ (i j : SwarmV4CapLabel Qv) (s₁ s₂ : Bool)
        {o₁ o₂ ρ₁ ρ₂ : ℝ} (ho₁ : |o₁| ≤ 1/2) (ho₂ : |o₂| ≤ 1/2)
        (hρ₁0 : 0 < ρ₁) (hρ₂0 : 0 < ρ₂) (hρ₁ : ρ₁ ≤ 1/32) (hρ₂ : ρ₂ ≤ 1/32),
        |o₁| < ε i → |o₂| < ε j →
        let D := ((Qv.capSmooth i.1 i.2).swarmParSubCap s₁ ho₁ hρ₁0 hρ₁).disc
        let E := ((Qv.capSmooth j.1 j.2).swarmParSubCap s₂ ho₂ hρ₂0 hρ₂).disc
        Nonempty (SwarmFiniteOppositePairing
          {p : ClosedD2 × ClosedD2 | (i,p.1,o₁) ≠ (j,p.2,o₂) ∧ D.core p.1 = E.core p.2}
          (fun p => manifoldTransverseSign4D P.orient (discCoreMap4D D) (discCoreMap4D E)
            p.1.1 p.2.1)) := by
  classical
  obtain ⟨a,ha,hpairs⟩ := swarm_v4_simultaneous_offset_pairing Qv
  obtain ⟨b,hb,hclear⟩ := swarm_v4_simultaneous_cap_offset_clearance Qv
  let ε (i : SwarmV4CapLabel Qv) := min (a i) (b i)
  refine ⟨ε,fun i => ⟨lt_min (ha i).1 (hb i),(min_le_left _ _).trans (ha i).2⟩,?_⟩
  intro i j s₁ s₂ o₁ o₂ ρ₁ ρ₂ ho₁ ho₂ hρ₁0 hρ₂0 hρ₁ hρ₂ h₁ h₂ D E
  let v := swarmCapOffset o₁
  let w := swarmCapOffset o₂
  have hv : ‖v‖ < a i := by
    rw [swarmCapOffset_norm]
    exact h₁.trans_le (min_le_left _ _)
  have hw : ‖w‖ < a j := by
    rw [swarmCapOffset_norm]
    exact h₂.trans_le (min_le_left _ _)
  obtain ⟨A⟩ := hpairs i j v w hv hw
  let vv : ClosedD2 := ⟨v,mem_closedBall_zero_iff.mpr
    ((hv.le.trans (ha i).2).trans (by norm_num))⟩
  let ww : ClosedD2 := ⟨w,mem_closedBall_zero_iff.mpr
    ((hw.le.trans (ha j).2).trans (by norm_num))⟩
  have hneq (x y : ClosedD2) : (i,x,o₁) ≠ (j,y,o₂) ↔ (i,x,v) ≠ (j,y,w) := by
    simp only [Prod.mk.injEq,ne_eq]
    exact not_congr (and_congr_right' (and_congr_right' swarmCapOffset_injective.eq_iff.symm))
  have hraw (x y : ClosedD2) (hne : (i,x,v) ≠ (j,y,w))
      (heq : discOffsetCore4D (Qv.capSmooth i.1 i.2).disc v x.1 =
        discOffsetCore4D (Qv.capSmooth j.1 j.2).disc w y.1) :
      ‖(x : Euc2)‖ < 1/2 ∧ ‖(y : Euc2)‖ < 1/2 := by
    have hn : (i,(x,vv)) ≠ (j,(y,ww)) := by
      intro h
      exact hne (congrArg (fun p : SwarmV4CapLabel Qv × StandardHandle => (p.1,p.2.1,p.2.2.1)) h)
    have hv' : ‖(vv : Euc2)‖ < b i := by
      show ‖v‖ < b i
      rw [swarmCapOffset_norm]
      exact h₁.trans_le (min_le_right _ _)
    have hw' : ‖(ww : Euc2)‖ < b j := by
      show ‖w‖ < b j
      rw [swarmCapOffset_norm]
      exact h₂.trans_le (min_le_right _ _)
    have hh : swarmV4CapMap Qv i (x,vv) = swarmV4CapMap Qv j (y,ww) := by
      change (Qv.capSmooth i.1 i.2).disc.framing (x,vv) =
        (Qv.capSmooth j.1 j.2).disc.framing (y,ww)
      rw [← (Qv.capSmooth i.1 i.2).disc.extMap_eq,← (Qv.capSmooth j.1 j.2).disc.extMap_eq]
      exact heq
    exact ⟨(hclear i j (x,vv) (y,ww) hn hv' hw' hh).1,
      (hclear i j (x,vv) (y,ww) hn hv' hw' hh).2.1⟩
  let φ (x : ClosedD2) : ClosedD2 :=
    ⟨swarmPuncDiskDiffeo2D.toEquiv x.1,mem_closedBall_zero_iff.mpr
      (by rw [norm_swarmPuncDiskDiffeo2D]; exact mem_closedBall_zero_iff.mp x.2)⟩
  have hφ_inj : Function.Injective φ := fun x y h =>
    Subtype.ext (swarmPuncDiskDiffeo2D.toEquiv.injective (congrArg Subtype.val h))
  have hD (x : ClosedD2) : D.core x =
      discOffsetCore4D (Qv.capSmooth i.1 i.2).disc v (φ x).1 := by
    rw [← parallelDisc_core_eq D x]
    exact (Qv.capSmooth i.1 i.2).swarm_parallel_coreMap_eq s₁ ho₁ hρ₁0 hρ₁ x.1
  have hE (y : ClosedD2) : E.core y =
      discOffsetCore4D (Qv.capSmooth j.1 j.2).disc w (φ y).1 := by
    rw [← parallelDisc_core_eq E y]
    exact (Qv.capSmooth j.1 j.2).swarm_parallel_coreMap_eq s₂ ho₂ hρ₂0 hρ₂ y.1
  let S := {p : ClosedD2 × ClosedD2 | (i,p.1,o₁) ≠ (j,p.2,o₂) ∧ D.core p.1 = E.core p.2}
  have hset : swarmV4OffsetPairs Qv i j v w = S := by
    ext p
    constructor
    · intro hp
      obtain ⟨hx,hy⟩ := hraw p.1 p.2 hp.1 hp.2
      have hxφ : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hx.le)
      have hyφ : φ p.2 = p.2 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hy.le)
      exact ⟨(hneq _ _).mpr hp.1,by rw [hD,hE,hxφ,hyφ]; exact hp.2⟩
    · intro hp
      have hn : (i,φ p.1,v) ≠ (j,φ p.2,w) := by
        intro h
        apply (hneq _ _).mp hp.1
        have h1 : i = j := congrArg Prod.fst h
        have h2 : φ p.1 = φ p.2 := congrArg (fun z : SwarmV4CapLabel Qv × ClosedD2 × Euc2 => z.2.1) h
        have h3 : v = w := congrArg (fun z : SwarmV4CapLabel Qv × ClosedD2 × Euc2 => z.2.2) h
        exact Prod.ext h1 (Prod.ext (hφ_inj h2) h3)
      have he := hp.2
      rw [hD,hE] at he
      obtain ⟨hx,hy⟩ := hraw (φ p.1) (φ p.2) hn he
      change ‖swarmPuncDiskDiffeo2D.toEquiv p.1.1‖ < 1/2 at hx
      change ‖swarmPuncDiskDiffeo2D.toEquiv p.2.1‖ < 1/2 at hy
      rw [norm_swarmPuncDiskDiffeo2D] at hx hy
      have hxφ : φ p.1 = p.1 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hx.le)
      have hyφ : φ p.2 = p.2 := Subtype.ext (swarmPuncDiskDiffeo2D_eq_id_of_norm_le hy.le)
      rw [hxφ,hyφ] at he
      exact ⟨(hneq _ _).mp hp.1,he⟩
  let e : swarmV4OffsetPairs Qv i j v w ≃ S := {
    toFun := fun p => ⟨p.1,hset ▸ p.2⟩
    invFun := fun p => ⟨p.1,hset.symm ▸ p.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  refine ⟨A.transport e (fun p => ?_)⟩
  obtain ⟨hx,hy⟩ := hraw p.1.1 p.1.2 p.2.1 p.2.2
  change manifoldTransverseSign4D P.orient (discCoreMap4D D) (discCoreMap4D E) p.1.1.1 p.1.2.1 =
    swarmV4OffsetSign Qv i j v w p.1
  exact swarm_sign_congr_germ P.orient
    ((Qv.capSmooth i.1 i.2).swarm_parallel_coreMap_germ s₁ ho₁ hρ₁0 hρ₁ hx)
    ((Qv.capSmooth j.1 j.2).swarm_parallel_coreMap_germ s₂ ho₂ hρ₂0 hρ₂ hy)

end V4

#print axioms SwarmFiniteOppositePairing.transport
#print axioms swarm_v4_pair_offset_pairing
#print axioms swarm_v4_simultaneous_offset_pairing
#print axioms swarm_v4_simultaneous_parallel_subcap_pairing
#print axioms swarm_distinct_disc_parallelOffset_signs
#print axioms swarm_distinct_disc_parallelOffset_signs_close
#print axioms swarm_self_disc_parallelOffset_signs_close

end Poincare4DModern.Core
