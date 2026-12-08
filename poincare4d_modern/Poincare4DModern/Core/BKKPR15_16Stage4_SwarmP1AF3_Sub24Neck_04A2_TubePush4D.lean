import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04A_Pass1AndTubePush4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 04A2: Chart-Generic Normal Radial Tube Pushout
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04A2_TubePush4D`)

Exports `sub24Neck_normal_radial_pushout_tube`: closed-form continuous normal radial pushout in
any regular 4D tube chart `(F, UF)`, fixing the base coordinate `u` and fixing `parabLensBdry2D`,
clearing `F '' (A_dom ×ˢ ClosedD2)` once `A_push ×ˢ {0}`, `frontier A_push ×ˢ ClosedD2`, and
`(A_dom \ A_push) ×ˢ ClosedD2` are already avoided.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section NormalRadialPushoutTube

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma sub24Neck_isCompact_parabLensBdry2D : IsCompact parabLensBdry2D := by
  have hsub : parabLensBdry2D ⊆ parabLens2D := fun q hq => by
    have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1]
    exact ⟨hq.1, by rcases hq.2 with h | h <;> linarith, by rcases hq.2 with h | h <;> linarith⟩
  have hp0 : Continuous (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hcl : IsClosed parabLensBdry2D :=
    (isClosed_le hp0.abs continuous_const).inter
      ((isClosed_eq hp1 ((hp0.pow 2).sub continuous_const)).union
        (isClosed_eq hp1 (continuous_const.sub (hp0.pow 2))))
  exact isCompact_parabLens2D.of_isClosed_subset hcl hsub

/-- **Chart-Generic Normal Radial Pushout in a 4D Tube (`sub24Neck_normal_radial_pushout_tube`)**. -/
theorem sub24Neck_normal_radial_pushout_tube
    {F : Euc4 → M} {UF : Set Euc4}
    (hUF_open : IsOpen UF)
    (hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF)
    (hF_bij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    {A_dom A_push : Set (Euc 2)}
    (hAdom_cpt : IsCompact A_dom) (hApush_cpt : IsCompact A_push) (hApush_sub : A_push ⊆ A_dom)
    (hAdom_UF : euc2ProdToEuc4 '' (A_dom ×ˢ ClosedD2) ⊆ UF)
    (hAdom_inj : Set.InjOn F (euc2ProdToEuc4 '' (A_dom ×ˢ ClosedD2)))
    {K_avoid U_shell : Set M} (hK_cl : IsClosed K_avoid) (hU_open : IsOpen U_shell)
    (hPush_avoid : Disjoint (F '' (euc2ProdToEuc4 '' (A_push ×ˢ ClosedD2))) K_avoid)
    (hPush_shell : F '' (euc2ProdToEuc4 '' (A_push ×ˢ ClosedD2)) ⊆ U_shell)
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_avoid : Disjoint (f '' parabLens2D) K_avoid)
    (hf_shell : f '' parabLens2D ⊆ U_shell)
    (hf_bdry_miss : Disjoint (f '' parabLensBdry2D) (F '' (euc2ProdToEuc4 '' (A_push ×ˢ ClosedD2))))
    (hf_zero_miss : Disjoint (f '' parabLens2D) (F '' (euc2ProdToEuc4 '' (A_push ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))))
    (hf_front_miss : Disjoint (f '' parabLens2D) (F '' (euc2ProdToEuc4 '' (frontier A_push ×ˢ ClosedD2))))
    (hf_off_miss : Disjoint (f '' parabLens2D) (F '' (euc2ProdToEuc4 '' ((A_dom \ A_push) ×ˢ ClosedD2)))) :
    ∃ f' : Euc 2 → M,
      ContinuousOn f' parabLens2D ∧
      (∀ p ∈ parabLensBdry2D, f' p = f p) ∧
      Disjoint (f' '' parabLens2D) (K_avoid ∪ F '' (euc2ProdToEuc4 '' (A_dom ×ˢ ClosedD2))) ∧
      f' '' parabLens2D ⊆ U_shell := by
  classical
  let K_dom : Set Euc4 := euc2ProdToEuc4 '' (A_dom ×ˢ ClosedD2)
  have hKdom_cpt : IsCompact K_dom := (hAdom_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r_inj, hrinj0, hrinj_sub, hrinj⟩ :=
    r2b_injOn_open_nhds_of_compact hUF_open hKdom_cpt hAdom_UF hF_cd hF_bij hAdom_inj
  have hf_img_cl : IsClosed (f '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hf_cont).isClosed
  have hf_bdry_cl : IsClosed (f '' parabLensBdry2D) :=
    (sub24Neck_isCompact_parabLensBdry2D.image_of_continuousOn (hf_cont.mono fun q hq => by
      have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1]
      exact ⟨hq.1, by rcases hq.2 with h | h <;> linarith, by rcases hq.2 with h | h <;> linarith⟩)).isClosed
  let K_push : Set Euc4 := euc2ProdToEuc4 '' (A_push ×ˢ ClosedD2)
  have hKpush_cpt : IsCompact K_push := (hApush_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let U_good : Set Euc4 := Metric.thickening r_inj K_dom ∩ F ⁻¹' (U_shell ∩ K_avoidᶜ ∩ (f '' parabLensBdry2D)ᶜ)
  have hUgood_open : IsOpen U_good :=
    (hF_cd.continuousOn.mono hrinj_sub).isOpen_inter_preimage Metric.isOpen_thickening
      ((hU_open.inter hK_cl.isOpen_compl).inter hf_bdry_cl.isOpen_compl)
  obtain ⟨r_good, hrgood0, hrgood_sub⟩ := hKpush_cpt.exists_thickening_subset_open hUgood_open fun z hz => by
    rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨Metric.self_subset_thickening hrinj0 K_dom ⟨(u, v), ⟨hApush_sub hu, hv⟩, rfl⟩,
      ⟨hPush_shell ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩,
       Set.disjoint_left.mp hPush_avoid ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩,
      Set.disjoint_left.mp hf_bdry_miss.symm ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩
  let K_fr : Set Euc4 := euc2ProdToEuc4 '' (frontier A_push ×ˢ ClosedD2)
  have hFr_cpt : IsCompact (frontier A_push) := hApush_cpt.of_isClosed_subset isClosed_frontier (by
    rw [hApush_cpt.isClosed.frontier_eq]; exact Set.sdiff_subset)
  have hKfr_cpt : IsCompact K_fr := (hFr_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  let U_fr : Set Euc4 := Metric.thickening r_inj K_dom ∩ F ⁻¹' (f '' parabLens2D)ᶜ
  have hUfr_open : IsOpen U_fr :=
    (hF_cd.continuousOn.mono hrinj_sub).isOpen_inter_preimage Metric.isOpen_thickening hf_img_cl.isOpen_compl
  obtain ⟨r_fr, hrfr0, hrfr_sub⟩ := hKfr_cpt.exists_thickening_subset_open hUfr_open fun z hz => by
    rcases hz with ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    have huP : u ∈ A_push := by rw [hApush_cpt.isClosed.frontier_eq] at hu; exact hu.1
    exact ⟨Metric.self_subset_thickening hrinj0 K_dom ⟨(u, v), ⟨hApush_sub huP, hv⟩, rfl⟩,
      Set.disjoint_left.mp hf_front_miss.symm ⟨_, ⟨(u, v), ⟨hu, hv⟩, rfl⟩, rfl⟩⟩
  let ε : ℝ := min (r_inj / 2) (min (r_good / 2) (r_fr / 2))
  have hε0 : 0 < ε := lt_min (half_pos hrinj0) (lt_min (half_pos hrgood0) (half_pos hrfr0))
  have hε_lt_inj : ε < r_inj := (min_le_left _ _).trans_lt (half_lt_self hrinj0)
  have hε_lt_good : ε < r_good := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hrgood0)
  have hε_lt_fr : ε < r_fr := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hrfr0)
  have hdist_rad : ∀ {u v : Euc 2} {A : Set (Euc 2)} {ρ : ℝ}, u ∈ A → ‖v‖ ≤ 1 + ε → ε < ρ →
      euc2ProdToEuc4 (u, v) ∈ Metric.thickening ρ (euc2ProdToEuc4 '' (A ×ˢ ClosedD2)) := by
    intro u v A ρ hu hv hερ
    by_cases hv1 : ‖v‖ ≤ 1
    · exact Metric.self_subset_thickening (hε0.trans hερ) _ ⟨(u, v), ⟨hu, mem_closedBall_zero_iff.mpr hv1⟩, rfl⟩
    · have hv1' : 1 < ‖v‖ := lt_of_not_ge hv1
      have hvpos : 0 < ‖v‖ := by linarith
      let v₀ : Euc 2 := ‖v‖⁻¹ • v
      have hv₀1 : ‖v₀‖ = 1 := by
        dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u, v₀),
        ⟨(u, v₀), ⟨hu, mem_closedBall_zero_iff.mpr hv₀1.le⟩, rfl⟩, ?_⟩
      have hdv : dist v v₀ = ‖v‖ - 1 := by
        rw [dist_eq_norm, show v - v₀ = (1 - ‖v‖⁻¹) • v by dsimp only [v₀]; rw [sub_smul, one_smul],
          norm_smul, Real.norm_of_nonneg (by linarith [(inv_le_one₀ hvpos).mpr hv1'.le]),
          show (1 - ‖v‖⁻¹) * ‖v‖ = ‖v‖ - 1 by rw [sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']]
      have hd := s24c_euc2Prod_dist_le u v u v₀
      rw [dist_self, zero_add, hdv] at hd; linarith
  let B_ε : Set Euc4 := euc2ProdToEuc4 '' (A_push ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε))
  have hBε_cpt : IsCompact B_ε :=
    (hApush_cpt.prod (isCompact_closedBall (0 : Euc 2) (1 + ε))).image euc2ProdToEuc4CLM.continuous
  have hBε_sub_good : B_ε ⊆ U_good := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hrgood_sub (hdist_rad hu (mem_closedBall_zero_iff.mp hv) hε_lt_good)
  have hDomε_sub_inj : euc2ProdToEuc4 '' (A_dom ×ˢ Metric.closedBall (0 : Euc 2) (1 + ε)) ⊆ Metric.thickening r_inj K_dom := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact hdist_rad hu (mem_closedBall_zero_iff.mp hv) hε_lt_inj
  have hBε_inj : Set.InjOn F B_ε := hrinj.mono fun z hz => (hBε_sub_good hz).1
  let B_open : Set Euc4 := euc2ProdToEuc4 '' (interior A_push ×ˢ Metric.ball (0 : Euc 2) (1 + ε))
  have hBopen_open : IsOpen B_open := by
    have hEq : B_open = euc4ToEuc2Prod ⁻¹' (interior A_push ×ˢ Metric.ball (0 : Euc 2) (1 + ε)) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using huv
      · intro hz; exact ⟨euc4ToEuc2Prod z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    rw [hEq]; exact (isOpen_interior.prod Metric.isOpen_ball).preimage contDiff_euc4ToEuc2Prod.continuous
  have hFBopen_open : IsOpen (F '' B_open) :=
    s24c_isOpen_image_of_bij_fderiv hUF_open hF_cd hF_bij hBopen_open (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      exact hrinj_sub (hBε_sub_good ⟨(u, v), ⟨interior_subset hu, Metric.ball_subset_closedBall hv⟩, rfl⟩).1)
  have hFBε_cl : IsClosed (F '' B_ε) :=
    (hBε_cpt.image_of_continuousOn ((hF_cd.continuousOn.mono hrinj_sub).mono fun z hz => (hBε_sub_good hz).1)).isClosed
  let _ : CompactSpace B_ε := isCompact_iff_compactSpace.mp hBε_cpt
  let eB : B_ε ≃ₜ (F '' B_ε) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun z : B_ε => (⟨F z.1, ⟨z.1, z.2, rfl⟩⟩ : F '' B_ε))
        ⟨fun z₁ z₂ h => Subtype.ext (hBε_inj z₁.2 z₂.2 (congrArg Subtype.val h)),
         fun ⟨y, z, hz, hy⟩ => ⟨⟨z, hz⟩, Subtype.ext hy⟩⟩)
      (((hF_cd.continuousOn.mono fun z hz => hrinj_sub (hBε_sub_good hz).1).domRestrict).subtype_mk _)
  let invB : M → Euc4 := fun y => if h : y ∈ F '' B_ε then (eB.symm ⟨y, h⟩).1 else 0
  have hinvB_spec : ∀ {y : M} (hy : y ∈ F '' B_ε), invB y ∈ B_ε ∧ F (invB y) = y := fun {y} hy => by
    have h1 : invB y = (eB.symm ⟨y, hy⟩).1 := by simp only [invB, hy, ↓reduceDIte]
    rw [h1]; refine ⟨(eB.symm ⟨y, hy⟩).2, ?_⟩
    exact congrArg Subtype.val (eB.apply_symm_apply ⟨y, hy⟩)
  let pushFib : Euc4 → Euc4 := fun z =>
    let uv := euc4ToEuc2Prod z
    euc2ProdToEuc4 (uv.1, ((1 + ε) / ‖uv.2‖) • uv.2)
  let f' : Euc 2 → M := fun p => if f p ∈ F '' B_ε then F (pushFib (invB (f p))) else f p
  let S_in : Set (Euc 2) := parabLens2D ∩ f ⁻¹' (F '' B_ε)
  let S_out : Set (Euc 2) := parabLens2D ∩ f ⁻¹' (F '' B_open)ᶜ
  have hSin_cl : IsClosed S_in := hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hFBε_cl
  have hSout_cl : IsClosed S_out := hf_cont.preimage_isClosed_of_isClosed isCompact_parabLens2D.isClosed hFBopen_open.isClosed_compl
  have hCov : parabLens2D = S_in ∪ S_out := by
    ext p; constructor
    · intro hp
      by_cases h : f p ∈ F '' B_ε
      · exact Or.inl ⟨hp, h⟩
      · exact Or.inr ⟨hp, fun hO => h (Set.image_mono (by
          rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
          exact ⟨(u, v), ⟨interior_subset hu, Metric.ball_subset_closedBall hv⟩, rfl⟩) hO)⟩
    · rintro (h | h) <;> exact h.1
  have hOverlap : ∀ p ∈ S_in, f p ∉ F '' B_open → f' p = f p := by
    intro p ⟨hpL, hpIn⟩ hpOut
    have hspec := hinvB_spec hpIn
    rcases hspec.1 with ⟨⟨u, v⟩, ⟨huP, hvLe⟩, hEq⟩
    have huNotFr : u ∉ frontier A_push := fun huF =>
      (hrfr_sub (hdist_rad huF (mem_closedBall_zero_iff.mp hvLe) hε_lt_fr)).2
        ⟨p, hpL, hspec.2.symm.trans (congrArg F hEq.symm)⟩
    have huInt : u ∈ interior A_push := by
      by_contra hnot
      exact huNotFr (by rw [hApush_cpt.isClosed.frontier_eq]; exact ⟨huP, hnot⟩)
    have hvGe : 1 + ε ≤ ‖v‖ := by
      by_contra hlt
      exact hpOut ⟨euc2ProdToEuc4 (u, v), ⟨(u, v), ⟨huInt, mem_ball_zero_iff.mpr (lt_of_not_ge hlt)⟩, rfl⟩,
        (congrArg F hEq).trans hspec.2⟩
    have hvEq : ‖v‖ = 1 + ε := le_antisymm (mem_closedBall_zero_iff.mp hvLe) hvGe
    have hpIn' : f p ∈ F '' B_ε := hpIn
    simp only [f', hpIn', ↓reduceIte, ← hEq, pushFib, euc4ToEuc2Prod_euc2ProdToEuc4, hvEq,
      div_self (by linarith : (1 + ε) ≠ 0), one_smul]
    exact (congrArg F hEq).trans hspec.2
  have hPush_nz : ∀ p ∈ S_in, (euc4ToEuc2Prod (invB (f p))).2 ≠ 0 := by
    intro p ⟨hpL, hpIn⟩ hv0
    have hspec := hinvB_spec hpIn
    rcases hspec.1 with ⟨⟨u, v⟩, ⟨huP, _⟩, hEq⟩
    have hv0' : v = 0 := by rw [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4] at hv0; exact hv0
    exact Set.disjoint_left.mp hf_zero_miss ⟨p, hpL, rfl⟩
      ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨huP, rfl⟩, rfl⟩, by rw [← hv0', hEq, hspec.2]⟩
  have hPush_mem : ∀ p ∈ S_in, pushFib (invB (f p)) ∈ B_ε := by
    intro p hp
    have hspec := hinvB_spec hp.2
    rcases hspec.1 with ⟨⟨u, v⟩, ⟨huP, _⟩, hEq⟩
    have hvnz : v ≠ 0 := by have := hPush_nz p hp; rwa [← hEq, euc4ToEuc2Prod_euc2ProdToEuc4] at this
    refine ⟨(u, ((1 + ε) / ‖v‖) • v), ⟨huP, ?_⟩, by simp only [pushFib, ← hEq, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hvnz)]
  have hCont_in : ContinuousOn f' S_in := by
    have hEq_in : Set.EqOn f' (fun p => F (pushFib (invB (f p)))) S_in := fun p hp => if_pos hp.2
    refine ContinuousOn.congr ?_ hEq_in
    have hInv_c : ContinuousOn (fun p => invB (f p)) S_in := by
      have h1 : Continuous (fun p : S_in => (eB.symm ⟨f p.1, p.2.2⟩).1) :=
        continuous_subtype_val.comp (eB.symm.continuous.comp
          (((hf_cont.mono fun _ h => h.1).domRestrict).subtype_mk fun p => p.2.2))
      rw [continuousOn_iff_continuous_domRestrict]
      exact h1.congr fun p => by
        change (eB.symm ⟨f p.1, p.2.2⟩).1 = invB (f p.1)
        have hp' : f p.1 ∈ F '' B_ε := p.2.2
        simp only [invB, hp', ↓reduceDIte]
    have hPf_c : ContinuousOn (fun p => pushFib (invB (f p))) S_in := by
      refine euc2ProdToEuc4CLM.continuous.comp_continuousOn (ContinuousOn.prodMk
        (euc4FstCLM.continuous.comp_continuousOn hInv_c) ?_)
      have hSnd := euc4SndCLM.continuous.comp_continuousOn hInv_c
      exact (continuousOn_const.div hSnd.norm (fun p hp => norm_ne_zero_iff.mpr (hPush_nz p hp))).smul hSnd
    exact (hF_cd.continuousOn.mono fun z hz => hrinj_sub (hBε_sub_good hz).1).comp hPf_c hPush_mem
  have hCont_out : ContinuousOn f' S_out := by
    refine (hf_cont.mono fun _ h => h.1).congr fun p hp => ?_
    by_cases hIn : f p ∈ F '' B_ε
    · exact hOverlap p ⟨hp.1, hIn⟩ hp.2
    · simp only [f', hIn, ↓reduceIte]
  have hf'_cont : ContinuousOn f' parabLens2D := by
    rw [hCov]; exact hCont_in.union_of_isClosed hCont_out hSin_cl hSout_cl
  refine ⟨f', hf'_cont, ?_, ?_, ?_⟩
  · intro p hp
    have hNotIn : f p ∉ F '' B_ε := fun ⟨z, hz, hEq⟩ => (hBε_sub_good hz).2.2 ⟨p, hp, hEq.symm⟩
    simp only [f', hNotIn, ↓reduceIte]
  · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (hK | hDom)
    · by_cases hIn : f p ∈ F '' B_ε
      · simp only [f', hIn, ↓reduceIte] at hK
        exact (hBε_sub_good (hPush_mem p ⟨hp, hIn⟩)).2.1.2 hK
      · simp only [f', hIn, ↓reduceIte] at hK
        exact Set.disjoint_left.mp hf_avoid ⟨p, hp, rfl⟩ hK
    · rcases hDom with ⟨_, ⟨⟨u', v'⟩, ⟨hu'D, hv'1⟩, rfl⟩, hEq⟩
      by_cases hIn : f p ∈ F '' B_ε
      · simp only [f', hIn, ↓reduceIte] at hEq
        have hPmem := hPush_mem p ⟨hp, hIn⟩
        have hzEq := hrinj (hDomε_sub_inj ⟨(u', v'), ⟨hu'D, Metric.closedBall_subset_closedBall (by linarith) hv'1⟩, rfl⟩)
          (hBε_sub_good hPmem).1 hEq
        have hspec := hinvB_spec hIn
        rcases hspec.1 with ⟨⟨u, v⟩, ⟨_, _⟩, hzInv⟩
        have hvnz : v ≠ 0 := by have := hPush_nz p ⟨hp, hIn⟩; rwa [← hzInv, euc4ToEuc2Prod_euc2ProdToEuc4] at this
        have hv'Eq : v' = ((1 + ε) / ‖v‖) • v := by
          have := congrArg (fun w => (euc4ToEuc2Prod w).2) hzEq
          simpa [pushFib, ← hzInv, euc4ToEuc2Prod_euc2ProdToEuc4] using this
        have hnorm : ‖v'‖ = 1 + ε := by
          rw [hv'Eq, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (norm_nonneg v)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hvnz)]
        linarith [mem_closedBall_zero_iff.mp hv'1]
      · simp only [f', hIn, ↓reduceIte] at hEq
        by_cases hu'P : u' ∈ A_push
        · exact hIn ⟨euc2ProdToEuc4 (u', v'), ⟨(u', v'), ⟨hu'P, Metric.closedBall_subset_closedBall (by linarith) hv'1⟩, rfl⟩, hEq⟩
        · exact Set.disjoint_left.mp hf_off_miss ⟨p, hp, rfl⟩
            ⟨euc2ProdToEuc4 (u', v'), ⟨(u', v'), ⟨⟨hu'D, hu'P⟩, hv'1⟩, rfl⟩, hEq⟩
  · rintro _ ⟨p, hp, rfl⟩
    by_cases hIn : f p ∈ F '' B_ε
    · simp only [f', hIn, ↓reduceIte]; exact (hBε_sub_good (hPush_mem p ⟨hp, hIn⟩)).2.1.1
    · simp only [f', hIn, ↓reduceIte]; exact hf_shell ⟨p, hp, rfl⟩

end NormalRadialPushoutTube

#print axioms sub24Neck_normal_radial_pushout_tube

end Poincare4DModern.Core
