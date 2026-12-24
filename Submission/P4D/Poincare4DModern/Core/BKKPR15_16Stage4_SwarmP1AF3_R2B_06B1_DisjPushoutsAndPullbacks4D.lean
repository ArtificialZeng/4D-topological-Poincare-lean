import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_BdyV2_06B1_Stage2GAPushDown4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03A_OnePassCorridorStepC4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2B2A_CollarIsolationAndHitFin4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Pass 2B — Module R2B_06B1: Disjoint Pushout Composition, Envelopes, Pullbacks & Collar `M_B` Isolation
(`BKKPR15_16Stage4_SwarmP1AF3_R2B_06B1_DisjPushoutsAndPullbacks4D`)

Self-contained geometric primitives powering the one-pass simultaneous vertical-corridor Stage-2 `GB`
clearing engine (`R2B_06B2` / `R2B_06C`):
1. `r2b_compose_disj_pushouts`: composes a finite family `P : Fin K → C(M, M)` supported in
   pairwise-disjoint sets `S : Fin K → Set M` (`P k '' S k ⊆ S k`) into a single `C(M, M)` acting
   as `P k` on `S k` and `id` outside `⋃ k, S k`.
2. `r2b_exists_disj_open_envelopes`: builds pairwise-disjoint open neighborhoods `W k ⊆ U k` around
   any finite family of pairwise-disjoint compact sets `C k ⊆ U k`.
3. `r2b_isCompact_unitSqBdry` & `r2b_exists_pos_min_unitSqBdry`: extracts positive lower bounds for
   continuous nonvanishing normal pullbacks on `r2bUnitSqBdry`.
4. `r2b_transverse_local_pullback` & `r2b_torus_transverse_local_pullback`: local `C^∞` transverse
   pullbacks `(a, b)` for `BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`.
5. `r2b_collar_MB_isolation`, `r2b_collar_MB_int_clear`, & `r2b_wCore_outer_noMB`: isolates
   `v6StepDKMB` on `Φ_col '' thickening ρ_1 parabLensBdry4D` to `parabSheetF`, certifying finite
   interior `K_MB` hits.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Disjoint Pushout Composition, Open Envelopes & Unit-Square Helpers -/

section DisjPushoutsAndEnvelopes

variable {M : Type} [MetricSpace M]

/-- **Pairwise-Disjoint Pushout Composition (`r2b_compose_disj_pushouts`)**:
Composes a finite family `P : Fin K → C(M, M)` whose supports `S k` are pairwise disjoint and
self-preserving (`P k '' S k ⊆ S k`, `∀ x ∉ S k, P k x = x`) into a single `P_tot : C(M, M)`
satisfying `P_tot x = P k x` on `S k` and `P_tot x = x` outside `⋃ k, S k`. -/
theorem r2b_compose_disj_pushouts {K : ℕ}
    (S : Fin K → Set M) (hS_pw : Pairwise fun a b => Disjoint (S a) (S b))
    (P : Fin K → C(M, M))
    (hP_out : ∀ k : Fin K, ∀ x ∉ S k, P k x = x)
    (hP_in : ∀ k : Fin K, ∀ x ∈ S k, P k x ∈ S k) :
    ∃ P_tot : C(M, M),
      (∀ x : M, (∀ k : Fin K, x ∉ S k) → P_tot x = x) ∧
      (∀ k : Fin K, ∀ x ∈ S k, P_tot x = P k x) ∧
      (∀ k : Fin K, ∀ x ∈ S k, P_tot x ∈ S k) := by
  have hInd : ∀ n : ℕ, n ≤ K →
      ∃ Pn : C(M, M),
        (∀ x : M, (∀ k : Fin K, k.1 < n → x ∉ S k) → Pn x = x) ∧
        (∀ k : Fin K, k.1 < n → ∀ x ∈ S k, Pn x = P k x) := by
    intro n; induction n with
    | zero =>
      intro _
      exact ⟨ContinuousMap.id M, fun _ _ => rfl, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      intro hn_le
      obtain ⟨Pn, hPn_out, hPn_in⟩ := ih (Nat.le_of_succ_le hn_le)
      let kn : Fin K := ⟨n, hn_le⟩
      refine ⟨(P kn).comp Pn, fun x hx => ?_, fun k hk x hxk => ?_⟩
      · have h1 : Pn x = x := hPn_out x fun j hj => hx j (Nat.lt_succ_of_lt hj)
        change P kn (Pn x) = x
        rw [h1, hP_out kn x (hx kn (Nat.lt_succ_self n))]
      · change P kn (Pn x) = P k x
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · rw [hPn_in k hlt x hxk]
          have hne : k ≠ kn := fun h => by subst h; exact Nat.lt_irrefl _ hlt
          exact hP_out kn (P k x) (Set.disjoint_left.mp (hS_pw hne) (hP_in k x hxk))
        · have hkeq : k = kn := Fin.ext heq
          subst hkeq
          have hnot_prev : ∀ j : Fin K, j.1 < n → x ∉ S j := fun j hj hxj =>
            Set.disjoint_left.mp (hS_pw (show j ≠ kn from fun h => by subst h; exact Nat.lt_irrefl _ hj)) hxj hxk
          rw [hPn_out x hnot_prev]
  obtain ⟨P_tot, hOut, hIn⟩ := hInd K le_rfl
  exact ⟨P_tot, fun x hx => hOut x fun k _ => hx k,
    fun k x hx => hIn k k.2 x hx,
    fun k x hx => (hIn k k.2 x hx).symm ▸ hP_in k x hx⟩

/-- **Pairwise-Disjoint Open Envelopes Around Finite Pairwise-Disjoint Compact Sets**:
Given compact pairwise-disjoint `C k ⊆ U k` (`U k` open), produces pairwise-disjoint open sets
`W k` with `C k ⊆ W k ⊆ U k`. -/
theorem r2b_exists_disj_open_envelopes {K : ℕ}
    (C U : Fin K → Set M)
    (hC_cpt : ∀ k, IsCompact (C k))
    (hC_pw : Pairwise fun a b => Disjoint (C a) (C b))
    (hU_open : ∀ k, IsOpen (U k))
    (hCU : ∀ k, C k ⊆ U k) :
    ∃ W : Fin K → Set M,
      (∀ k, IsOpen (W k)) ∧
      (∀ k, C k ⊆ W k) ∧
      (∀ k, W k ⊆ U k) ∧
      Pairwise fun a b => Disjoint (W a) (W b) := by
  have hEach : ∀ k : Fin K, ∃ ρ : ℝ, 0 < ρ ∧
      Metric.thickening ρ (C k) ⊆ U k ∧
      ∀ j : Fin K, j ≠ k → Disjoint (Metric.thickening (2 * ρ) (C k)) (C j) := fun k => by
    let K_other : Set M := ⋃ (j : Fin K) (_ : j ≠ k), C j
    have hKo_cl : IsClosed K_other :=
      isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (hC_cpt j).isClosed
    have hCk_sub : C k ⊆ U k ∩ K_otherᶜ := fun x hx =>
      ⟨hCU k hx, fun ho => by
        rcases Set.mem_iUnion.mp ho with ⟨j, hj⟩
        rcases Set.mem_iUnion.mp hj with ⟨hjk, hxj⟩
        exact Set.disjoint_left.mp (hC_pw hjk.symm) hx hxj⟩
    obtain ⟨r₀, hr₀0, hr₀_sub⟩ :=
      (hC_cpt k).exists_thickening_subset_open ((hU_open k).inter hKo_cl.isOpen_compl) hCk_sub
    refine ⟨r₀ / 3, by positivity,
      (Metric.thickening_mono (by linarith) _).trans (hr₀_sub.trans Set.inter_subset_left),
      fun j hjk => Set.disjoint_left.mpr fun x hx hxj => ?_⟩
    have h2 : 2 * (r₀ / 3) ≤ r₀ := by linarith
    exact (hr₀_sub (Metric.thickening_mono h2 _ hx)).2
      (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjk, hxj⟩⟩)
  choose ρ hρ0 hρU hρDisj using hEach
  let r_min : ℝ :=
    if h : (Finset.univ : Finset (Fin K)).Nonempty then
      (Finset.univ.image ρ).min' (h.image ρ)
    else 1
  have hrmin0 : 0 < r_min := by
    dsimp only [r_min]; split_ifs with h
    · rw [Finset.lt_min'_iff]; rintro _ hm; rcases Finset.mem_image.mp hm with ⟨k, _, rfl⟩; exact hρ0 k
    · exact zero_lt_one
  have hrmin_le : ∀ k : Fin K, r_min ≤ ρ k := fun k => by
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨k, Finset.mem_univ k⟩
    dsimp only [r_min]; rw [dite_eq_left hne]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem ρ (Finset.mem_univ k))
  refine ⟨fun k => Metric.thickening r_min (C k),
    fun _ => Metric.isOpen_thickening,
    fun k => Metric.self_subset_thickening hrmin0 (C k),
    fun k => (Metric.thickening_mono (hrmin_le k) _).trans (hρU k),
    fun a b hab => Set.disjoint_left.mpr fun x hxa hxb => ?_⟩
  rcases Metric.mem_thickening_iff.mp hxa with ⟨ca, hca, hda⟩
  rcases Metric.mem_thickening_iff.mp hxb with ⟨cb, hcb, hdb⟩
  have htri : dist cb ca < 2 * ρ a := by
    calc dist cb ca ≤ dist cb x + dist x ca := dist_triangle cb x ca
      _ = dist x cb + dist x ca := by rw [dist_comm cb x]
      _ < r_min + r_min := add_lt_add hdb hda
      _ ≤ 2 * ρ a := by linarith [hrmin_le a]
  exact Set.disjoint_left.mp (hρDisj a b hab.symm)
    (Metric.mem_thickening_iff.mpr ⟨ca, hca, htri⟩) hcb

lemma r2b_isCompact_unitSqBdry : IsCompact r2bUnitSqBdry := by
  have hcl : IsClosed r2bUnitSqBdry :=
    isClosed_eq (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs).max
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs)) continuous_const
  refine (isCompact_closedBall (0 : Euc 2) 2).of_isClosed_subset hcl fun u hu => ?_
  have hsq := r2bUnitSqBdry_subset hu
  rw [mem_closedBall_zero_iff]
  have h1 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have h0s : u 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.1, abs_nonneg (u 0)]
  have h1s : u 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hsq.2, abs_nonneg (u 1)]
  nlinarith [norm_nonneg u]

lemma r2b_exists_pos_min_unitSqBdry {g : Euc 2 → Euc 2}
    (hg_cont : ContinuousOn g r2bUnitSqBdry)
    (hg_ne : ∀ u ∈ r2bUnitSqBdry, g u ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ ∀ u ∈ r2bUnitSqBdry, m ≤ ‖g u‖ := by
  have hne : r2bUnitSqBdry.Nonempty := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    change max |(1 : ℝ)| |(0 : ℝ)| = 1; norm_num⟩
  obtain ⟨u₀, hu₀, hmin⟩ := r2b_isCompact_unitSqBdry.exists_isMinOn hne hg_cont.norm
  exact ⟨‖g u₀‖, norm_pos_iff.mpr (hg_ne u₀ hu₀), fun u hu => hmin hu⟩

end DisjPushoutsAndEnvelopes

/-! ## Section 2: Local `C^∞` Transverse Pullbacks (Base & Torus Charts) -/

section TransverseLocalPullbacks

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Generic Chart Transverse Pullback (`r2b_transverse_local_pullback`)**:
Given a local 4D immersion `Ψ` on open `U_Ψ`, smooth `f` on open `U_f`, and a transverse core hit
`f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0))`, extracts `(a, b, r_dom)` directly compatible with
`BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`. -/
theorem r2b_transverse_local_pullback
    {Ψ : Euc4 → M} {U_Ψ : Set Euc4}
    (hUΨ_open : IsOpen U_Ψ) {x₀ : Euc 2}
    (hz₀_mem : euc2ProdToEuc4 (x₀, 0) ∈ U_Ψ)
    (hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ)
    (hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (x₀, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (x₀, 0))))
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = Ψ (euc2ProdToEuc4 (x₀, 0)))
    (htr : IsManifoldTransverseAt 4 (fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) f x₀ p₀)
    {δ_x r_norm : ℝ} (hδx0 : 0 < δ_x) (hrnorm0 : 0 < r_norm) :
    ∃ (a b : Euc 2 → Euc 2) (r_dom : ℝ),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = x₀ ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      ∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        p₀ + h ∈ U_f ∧ euc2ProdToEuc4 (a h, b h) ∈ U_Ψ ∧
        a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ ≤ r_norm ∧
        f (p₀ + h) = Ψ (euc2ProdToEuc4 (a h, b h)) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (x₀, 0)
  let e := chartAt Euc4 (Ψ z₀)
  have hΨz₀_src : Ψ z₀ ∈ e.source := mem_chart_source Euc4 (Ψ z₀)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Ψ z₀))
  have hfΨ_cd : ContDiffAt ℝ ∞ (e ∘ Ψ) z₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds hΨz₀_src)).comp z₀ (hΨ_cd.contMDiffAt (hUΨ_open.mem_nhds hz₀_mem)))
  have hff_cd : ContDiffAt ℝ ∞ (e ∘ f) p₀ := contMDiffAt_iff_contDiffAt.mp
    ((he_on.contMDiffAt (e.open_source.mem_nhds (hhit.symm ▸ hΨz₀_src))).comp p₀
      (hf_cd.contMDiffAt (hUf_open.mem_nhds hp₀_mem)))
  let L_Ψ : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (e ∘ Ψ) z₀).toLinearMap hΨ_bij).toContinuousLinearEquiv
  have hLΨ_st : HasStrictFDerivAt (e ∘ Ψ) (L_Ψ : Euc4 →L[ℝ] Euc4) z₀ := by
    have : (L_Ψ : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ Ψ) z₀ := by ext v; rfl
    rw [this]; exact hfΨ_cd.hasStrictFDerivAt_fderiv (by simp)
  let ph := hfΨ_cd.toOpenPartialHomeomorph (e ∘ Ψ) hLΨ_st.hasFDerivAt (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hfΨ_cd.mem_toOpenPartialHomeomorph_source hLΨ_st.hasFDerivAt (by simp)
  let τ : Euc 2 → Euc4 := fun h => ph.symm (e (f (p₀ + h)))
  let a : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).1
  let b : Euc 2 → Euc 2 := fun h => (euc4ToEuc2Prod (τ h)).2
  have hτ0 : τ 0 = z₀ := by
    dsimp only [τ]; rw [add_zero, hhit]; exact ph.left_inv hz₀_ph
  have ha0 : a 0 = x₀ := by dsimp only [a]; rw [hτ0]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hb0 : b 0 = 0 := by dsimp only [b]; rw [hτ0]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (x₀, 0))
  have hph_symm_cd : ContDiffAt ℝ ∞ ph.symm (e (f p₀)) := by
    rw [hhit]; exact hfΨ_cd.to_localInverse hLΨ_st.hasFDerivAt (by simp)
  have hshift_cd : ContDiffAt ℝ ∞ (fun h : Euc 2 => (e ∘ f) (p₀ + h)) 0 :=
    ContDiffAt.comp (g := e ∘ f) (f := fun h => p₀ + h) (0 : Euc 2) (by simpa using hff_cd)
      (contDiff_const.add contDiff_id).contDiffAt
  have hτ_cd : ContDiffAt ℝ ∞ τ 0 :=
    ContDiffAt.comp (g := ph.symm) (f := fun h => e (f (p₀ + h))) (0 : Euc 2)
      (by simpa [add_zero] using hph_symm_cd) hshift_cd
  have hb_cd : ContDiffAt ℝ ∞ b 0 := euc4SndCLM.contDiff.contDiffAt.comp 0 hτ_cd
  have hinv_fd : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) (e (f p₀)) := by
    have hdiff_inv : DifferentiableAt ℝ ph.symm (e (Ψ z₀)) :=
      (hhit.symm ▸ hph_symm_cd).differentiableAt (by simp)
    have hev : (ph.symm ∘ e ∘ Ψ) =ᶠ[𝓝 z₀] id := by
      filter_upwards [ph.open_source.mem_nhds hz₀_ph] with z hz
      exact ph.left_inv hz
    have hcomp_id : (fderiv ℝ ph.symm (e (Ψ z₀))).comp (L_Ψ : Euc4 →L[ℝ] Euc4) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := (hdiff_inv.hasFDerivAt.comp z₀ hLΨ_st.hasFDerivAt).fderiv
      rw [hev.fderiv_eq, fderiv_id] at hc
      exact hc.symm
    have hfd_eq : fderiv ℝ ph.symm (e (Ψ z₀)) = (L_Ψ.symm : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun v => by
        have h1 := congrArg (fun M : Euc4 →L[ℝ] Euc4 => M (L_Ψ.symm v)) hcomp_id
        simpa [ContinuousLinearMap.comp_apply] using h1
    rw [hhit, ← hfd_eq]
    exact hdiff_inv.hasFDerivAt
  have hτ_fd : fderiv ℝ τ 0 = (L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀) := by
    have hadd_fd : HasFDerivAt (fun h : Euc 2 => p₀ + h) (ContinuousLinearMap.id ℝ (Euc 2)) 0 :=
      (hasFDerivAt_const p₀ (0 : Euc 2)).add (hasFDerivAt_id (0 : Euc 2)) |>.congr_fderiv (zero_add _)
    have hef_fd : HasFDerivAt (e ∘ f) (fderiv ℝ (e ∘ f) p₀) (p₀ + 0) := by
      rw [add_zero]; exact (hff_cd.differentiableAt (by simp)).hasFDerivAt
    have hinv_fd' : HasFDerivAt ph.symm (L_Ψ.symm : Euc4 →L[ℝ] Euc4) ((e ∘ f) (p₀ + 0)) := by
      simpa [add_zero] using hinv_fd
    exact (hinv_fd'.comp (0 : Euc 2) (hef_fd.comp (0 : Euc 2) hadd_fd)).fderiv.trans
      (by simp [ContinuousLinearMap.comp_id])
  have hb_fd : fderiv ℝ b 0 = euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (e ∘ f) p₀)) := by
    have hcomp := (euc4SndCLM.hasFDerivAt.comp (0 : Euc 2) (hτ_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hτ_fd] at hcomp
    exact hcomp
  have hb_bij : Function.Bijective (fderiv ℝ b 0) := by
    rw [hb_fd]
    have hspan_raw := htr hhit.symm
    have hcore_fd : fderiv ℝ (e ∘ fun u : Euc 2 => Ψ (euc2ProdToEuc4 (u, 0))) x₀ =
        (L_Ψ : Euc4 →L[ℝ] Euc4).comp
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) := by
      have h1 : HasFDerivAt (fun u : Euc 2 => euc2ProdToEuc4 (u, 0))
          (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))) x₀ :=
        euc2ProdToEuc4CLM.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).prodMk (hasFDerivAt_const (0 : Euc 2) x₀))
      exact (hLΨ_st.hasFDerivAt.comp x₀ h1).fderiv
    have hspan : LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (e ∘ f) p₀).toLinearMap = ⊤ := by
      rw [← hcore_fd]; exact hspan_raw
    let Df : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (e ∘ f) p₀
    let L_b : Euc 2 →L[ℝ] Euc 2 := euc4SndCLM.comp ((L_Ψ.symm : Euc4 →L[ℝ] Euc4).comp Df)
    suffices hinj : Function.Injective L_b.toLinearMap by
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let A : Submodule ℝ Euc4 := LinearMap.range ((L_Ψ : Euc4 →L[ℝ] Euc4).comp
      (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2)))).toLinearMap
    let B : Submodule ℝ Euc4 := LinearMap.range Df.toLinearMap
    have hfin4 : Module.finrank ℝ Euc4 = 4 := by simp [Euc4]
    have hfin2 : Module.finrank ℝ (Euc 2) = 2 := by simp
    have hA_le : Module.finrank ℝ A ≤ 2 := (LinearMap.finrank_range_le _).trans_eq hfin2
    have hB_le : Module.finrank ℝ B ≤ 2 := (LinearMap.finrank_range_le _).trans_eq hfin2
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq A B
    rw [hspan, finrank_top, hfin4] at hsum
    have hinf0 : Module.finrank ℝ (A ⊓ B : Submodule ℝ Euc4) = 0 := by omega
    have hB2 : Module.finrank ℝ B = 2 := by omega
    have hDf_inj : Function.Injective Df.toLinearMap := by
      have hker := LinearMap.finrank_range_add_finrank_ker Df.toLinearMap
      rw [hfin2] at hker
      have hk0 : Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 0 := by
        change Module.finrank ℝ B + Module.finrank ℝ (LinearMap.ker Df.toLinearMap) = 2 at hker; omega
      exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
    have hAB_bot : A ⊓ B = ⊥ := Submodule.finrank_eq_zero.mp hinf0
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hLb0 : euc4SndCLM (L_Ψ.symm (Df w)) = 0 := hw
    let u : Euc 2 := euc4FstCLM (L_Ψ.symm (Df w))
    have hrecon : L_Ψ.symm (Df w) = euc2ProdToEuc4 (u, 0) := by
      have h1 := euc2ProdToEuc4_euc4ToEuc2Prod (L_Ψ.symm (Df w))
      rw [← h1]; congr 1; exact Prod.ext rfl hLb0
    have hDf_eq : Df w = L_Ψ (euc2ProdToEuc4 (u, 0)) := by rw [← hrecon, L_Ψ.apply_symm_apply]
    have hDf0 : Df w = 0 := by
      have hm : Df w ∈ (⊥ : Submodule ℝ Euc4) :=
        hAB_bot ▸ (⟨⟨u, hDf_eq.symm⟩, ⟨w, rfl⟩⟩ : Df w ∈ A ⊓ B)
      simpa using hm
    exact hDf_inj (by change Df w = Df 0; rw [hDf0, map_zero])
  have hf_shift_c : ContinuousAt (fun h : Euc 2 => f (p₀ + h)) 0 :=
    ContinuousAt.comp (g := f) (f := fun h : Euc 2 => p₀ + h)
      (by simpa [add_zero] using hf_cd.continuousOn.continuousAt (hUf_open.mem_nhds hp₀_mem))
      (continuous_const.add continuous_id).continuousAt
  have hτ_c : ContinuousAt τ 0 := hτ_cd.continuousAt
  have hnb : ∀ᶠ h in 𝓝 (0 : Euc 2),
      p₀ + h ∈ U_f ∧ f (p₀ + h) ∈ e.source ∧ e (f (p₀ + h)) ∈ ph.target ∧
      τ h ∈ U_Ψ ∧ Ψ (τ h) ∈ e.source ∧
      a h ∈ Metric.ball x₀ δ_x ∧ ‖b h‖ < r_norm := by
    have h1 : ∀ᶠ h in 𝓝 (0 : Euc 2), p₀ + h ∈ U_f :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hUf_open.mem_nhds hp₀_mem)
    have h2 : ∀ᶠ h in 𝓝 (0 : Euc 2), f (p₀ + h) ∈ e.source :=
      hf_shift_c.preimage_mem_nhds (by simpa [hhit] using e.open_source.mem_nhds hΨz₀_src)
    have h3 : ∀ᶠ h in 𝓝 (0 : Euc 2), e (f (p₀ + h)) ∈ ph.target := by
      refine hshift_cd.continuousAt.preimage_mem_nhds ?_
      change ph.target ∈ 𝓝 (e (f (p₀ + 0)))
      rw [add_zero, hhit]
      exact ph.open_target.mem_nhds (ph.map_source hz₀_ph)
    have h4 : ∀ᶠ h in 𝓝 (0 : Euc 2), τ h ∈ U_Ψ :=
      hτ_c.preimage_mem_nhds (by rw [hτ0]; exact hUΨ_open.mem_nhds hz₀_mem)
    have h5 : ∀ᶠ h in 𝓝 (0 : Euc 2), Ψ (τ h) ∈ e.source := by
      have hΨ_at : ContinuousAt Ψ (τ 0) := by
        rw [hτ0]; exact hΨ_cd.continuousOn.continuousAt (hUΨ_open.mem_nhds hz₀_mem)
      exact (hΨ_at.comp hτ_c).preimage_mem_nhds
        (by change e.source ∈ 𝓝 (Ψ (τ 0)); rw [hτ0]; exact e.open_source.mem_nhds hΨz₀_src)
    have h6 : ∀ᶠ h in 𝓝 (0 : Euc 2), a h ∈ Metric.ball x₀ δ_x :=
      (euc4FstCLM.continuous.continuousAt.comp hτ_c).preimage_mem_nhds
        (by change Metric.ball x₀ δ_x ∈ 𝓝 (a 0); rw [ha0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδx0))
    have h7 : ∀ᶠ h in 𝓝 (0 : Euc 2), ‖b h‖ < r_norm :=
      (hb_cd.continuousAt.norm).preimage_mem_nhds (t := Set.Iio r_norm)
        (by rw [hb0, norm_zero]; exact isOpen_Iio.mem_nhds hrnorm0)
    filter_upwards [h1, h2, h3, h4, h5, h6, h7] with h p1 p2 p3 p4 p5 p6 p7
    exact ⟨p1, p2, p3, p4, p5, p6, p7⟩
  obtain ⟨r_dom, hrdom0, hdom⟩ := Metric.eventually_nhds_iff.mp hnb
  have hτ_contOn : ContinuousOn τ (Metric.ball (0 : Euc 2) r_dom) := by
    have hfe : ContinuousOn (fun h : Euc 2 => e (f (p₀ + h))) (Metric.ball (0 : Euc 2) r_dom) := by
      refine e.continuousOn.comp
        (hf_cd.continuousOn.comp (continuous_const.add continuous_id).continuousOn
          fun h hh => (hdom (Metric.mem_ball.mp hh)).1)
        fun h hh => (hdom (Metric.mem_ball.mp hh)).2.1
    exact ph.continuousOn_symm.comp hfe fun h hh => (hdom (Metric.mem_ball.mp hh)).2.2.1
  refine ⟨a, b, r_dom, hrdom0,
    euc4FstCLM.continuous.comp_continuousOn hτ_contOn, ha0,
    euc4SndCLM.continuous.comp_continuousOn hτ_contOn, hb0,
    hb_cd, hb_bij, fun h hh => ?_⟩
  obtain ⟨hp1, hp2, hp3, hp4, hp5, hp6, hp7⟩ := hdom (Metric.mem_ball.mp hh)
  have hτ_eq : euc2ProdToEuc4 (a h, b h) = τ h := euc2ProdToEuc4_euc4ToEuc2Prod (τ h)
  refine ⟨hp1, hτ_eq.symm ▸ hp4, hp6, hp7.le, ?_⟩
  rw [hτ_eq]
  have he_eq : e (Ψ (τ h)) = e (f (p₀ + h)) := ph.right_inv hp3
  exact (e.injOn hp5 hp2 he_eq).symm

/-- **Torus Chart Transverse Pullback (`r2b_torus_transverse_local_pullback`)**:
Specializes `r2b_transverse_local_pullback` to `Ψ(u, v) := G (r2bTorusLocalMap θ₀ φ₀ (u, v))`
at `x₀ = 0`, returning `(a, b, r_dom)` directly compatible with
`BdyV2_06A.bdyV2_transverse_pullback_corridor_cap_sq`. -/
theorem r2b_torus_transverse_local_pullback
    {G : Euc4 → M} {UG : Set Euc4}
    (hUG_open : IsOpen UG)
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hG_bij : ∀ z ∈ UG, Function.Bijective (fderiv ℝ (chartAt Euc4 (G z) ∘ G) z))
    {θ₀ φ₀ : BoundaryS1}
    (h0_mem : torusThickMap θ₀.1 φ₀.1 0 ∈ UG)
    {f : Euc 2 → M} {U_f : Set (Euc 2)}
    (hUf_open : IsOpen U_f) {p₀ : Euc 2} (hp₀_mem : p₀ ∈ U_f)
    (hf_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f U_f)
    (hhit : f p₀ = G (torusThickMap θ₀.1 φ₀.1 0))
    (htr : IsManifoldTransverseAt 4
      (fun u : Euc 2 => G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (u, 0)))) f 0 p₀)
    {δ_u r_norm : ℝ} (hδu0 : 0 < δ_u) (hrnorm0 : 0 < r_norm) :
    ∃ (a b : Euc 2 → Euc 2) (r_dom : ℝ),
      0 < r_dom ∧
      ContinuousOn a (Metric.ball (0 : Euc 2) r_dom) ∧ a 0 = 0 ∧
      ContinuousOn b (Metric.ball (0 : Euc 2) r_dom) ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      ∀ h ∈ Metric.ball (0 : Euc 2) r_dom,
        p₀ + h ∈ U_f ∧
        a h ∈ Metric.ball (0 : Euc 2) δ_u ∧ ‖b h‖ ≤ r_norm ∧
        f (p₀ + h) = G (torusThickMap
          (s32cRotS1 (a h 0) θ₀).1 (s32cRotS1 (a h 1) φ₀).1 (b h)) := by
  let Lmap := r2bTorusLocalMap θ₀ φ₀
  let Ψ : Euc4 → M := G ∘ Lmap
  let U_Ψ : Set Euc4 := Lmap ⁻¹' UG
  have hUΨ_open : IsOpen U_Ψ := hUG_open.preimage (contDiff_r2bTorusLocalMap θ₀ φ₀).continuous
  have hz₀_mem : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) ∈ U_Ψ := by
    show r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)) ∈ UG
    rw [r2bTorusLocalMap_zero_left]; exact h0_mem
  have hΨ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ U_Ψ :=
    hG_cd.comp (contDiff_r2bTorusLocalMap θ₀ φ₀).contMDiff.contMDiffOn fun _ h => h
  have h0_eq : euc2ProdToEuc4 ((0 : Euc 2), (0 : Euc 2)) = (0 : Euc4) := by
    ext i; fin_cases i <;> simp [euc2ProdToEuc4]
  have hΨ_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, 0))) ∘ Ψ)
      (euc2ProdToEuc4 (0, 0))) := by
    have hcomp_eq : chartAt Euc4 (Ψ (euc2ProdToEuc4 (0, 0))) ∘ Ψ =
        (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0)))) ∘ G) ∘ Lmap := rfl
    rw [hcomp_eq]
    have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0)))))
        (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0))))).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) _)
    have hG_diff : DifferentiableAt ℝ (chartAt Euc4 (G (Lmap (euc2ProdToEuc4 (0, 0)))) ∘ G)
        (Lmap (euc2ProdToEuc4 (0, 0))) :=
      (contMDiffAt_iff_contDiffAt.mp ((he_on.contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hG_cd.contMDiffAt (hUG_open.mem_nhds hz₀_mem)))).differentiableAt (by simp)
    have hL_diff : DifferentiableAt ℝ Lmap (euc2ProdToEuc4 (0, 0)) :=
      ((contDiff_r2bTorusLocalMap θ₀ φ₀).contDiffAt).differentiableAt (by simp)
    rw [fderiv_comp _ hG_diff hL_diff]
    exact (hG_bij _ hz₀_mem).comp (by rw [h0_eq]; exact r2bTorusLocalMap_bij_fderiv_zero θ₀ φ₀)
  have hhit' : f p₀ = Ψ (euc2ProdToEuc4 (0, 0)) := by
    rw [hhit]; change G (torusThickMap θ₀.1 φ₀.1 0) = G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (0, 0)))
    rw [r2bTorusLocalMap_zero_left]
  obtain ⟨a, b, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, hprops⟩ :=
    r2b_transverse_local_pullback hUΨ_open hz₀_mem hΨ_cd hΨ_bij hUf_open hp₀_mem hf_cd
      hhit' htr hδu0 hrnorm0
  refine ⟨a, b, r_dom, hrdom0, ha_c, ha0, hb_c, hb0, hb_cd, hb_bij, fun h hh => ?_⟩
  obtain ⟨h1, _, h3, h4, h5⟩ := hprops h hh
  refine ⟨h1, h3, h4, ?_⟩
  rw [h5]
  change G (r2bTorusLocalMap θ₀ φ₀ (euc2ProdToEuc4 (a h, b h))) = _
  unfold r2bTorusLocalMap
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  rfl

/-- Precomposition by a smooth diffeomorphism `ψ⁻¹` preserves `IsManifoldTransverseAt`. -/
lemma r2b_isManifoldTransverseAt_comp_diffeo
    {α β : Euc 2 → M} {U_β : Set (Euc 2)} (hUβ : IsOpen U_β)
    (hβ_cd : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β U_β)
    (ψ : SmoothEucDiffeo 2) {x p : Euc 2} (hp : p ∈ U_β)
    (htr : IsManifoldTransverseAt 4 α β x p) :
    IsManifoldTransverseAt 4 α (fun q => β (ψ.toEquiv.symm q)) x (ψ.toEquiv p) := by
  intro heq
  have heq' : α x = β p := by simpa using heq
  have hraw := htr heq'
  let e := chartAt Euc4 (α x)
  have he_on : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x))
  have hβ_diff : DifferentiableAt ℝ (e ∘ β) p :=
    (contMDiffAt_iff_contDiffAt.mp
      ((he_on.contMDiffAt (e.open_source.mem_nhds (heq'.symm ▸ mem_chart_source Euc4 (α x)))).comp p
        (hβ_cd.contMDiffAt (hUβ.mem_nhds hp)))).differentiableAt (by simp)
  have hψinv_diff : DifferentiableAt ℝ ψ.toEquiv.symm (ψ.toEquiv p) :=
    (ψ.contDiff_invFun.contDiffAt).differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ.toEquiv p :=
    (ψ.contDiff_toFun.contDiffAt).differentiableAt (by simp)
  have hcomp_eq : e ∘ (fun q => β (ψ.toEquiv.symm q)) = (e ∘ β) ∘ ψ.toEquiv.symm := rfl
  have hfd : fderiv ℝ (e ∘ fun q => β (ψ.toEquiv.symm q)) (ψ.toEquiv p) =
      (fderiv ℝ (e ∘ β) p).comp (fderiv ℝ ψ.toEquiv.symm (ψ.toEquiv p)) := by
    rw [hcomp_eq]
    have h1 := fderiv_comp (ψ.toEquiv p) (by simpa using hβ_diff) hψinv_diff
    simpa using h1
  have hsurj : Function.Surjective (fderiv ℝ ψ.toEquiv.symm (ψ.toEquiv p)) := by
    have hid : (fderiv ℝ ψ.toEquiv.symm (ψ.toEquiv p)).comp (fderiv ℝ ψ.toEquiv p) =
        ContinuousLinearMap.id ℝ (Euc 2) := by
      have h1 := (hψinv_diff.hasFDerivAt.comp p hψ_diff.hasFDerivAt).fderiv
      have h2 : (ψ.toEquiv.symm ∘ ψ.toEquiv) = id := funext fun z => ψ.toEquiv.symm_apply_apply z
      rw [h2, fderiv_id] at h1
      exact h1.symm
    intro w
    refine ⟨fderiv ℝ ψ.toEquiv p w, ?_⟩
    have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L w) hid
    simpa [ContinuousLinearMap.comp_apply] using h1
  have hrng : LinearMap.range (fderiv ℝ (e ∘ fun q => β (ψ.toEquiv.symm q)) (ψ.toEquiv p)).toLinearMap =
      LinearMap.range (fderiv ℝ (e ∘ β) p).toLinearMap := by
    rw [hfd]
    ext v; constructor
    · rintro ⟨w, rfl⟩; exact ⟨fderiv ℝ ψ.toEquiv.symm (ψ.toEquiv p) w, rfl⟩
    · rintro ⟨u, rfl⟩; obtain ⟨w, hw⟩ := hsurj u; exact ⟨w, congrArg (fderiv ℝ (e ∘ β) p) hw⟩
  change LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ fun q => β (ψ.toEquiv.symm q)) (ψ.toEquiv p)).toLinearMap = ⊤
  rw [hrng]; exact hraw

end TransverseLocalPullbacks

/-! ## Section 3: Collar `v6StepDKMB` Sheet Isolation & Outer Zero-Hit Lemma -/

section CollarMBIsolation

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Collar `v6StepDKMB` Isolation (`r2b_collar_MB_isolation`)**:
Shrinks `ρ_c` to `ρ_1 ∈ (0, min ρ_c (8 * δ_strip)]` so `Φ_col '' thickening ρ_1 parabLensBdry4D`
intersects `v6StepDKMB Qv M_B` ONLY on `parabSheetF '' {|s| < 1 + δ_strip ∧ |t| < δ_strip}`. -/
theorem r2b_collar_MB_isolation
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (M_B : ∀ k : Qv.Q.S.κ, SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    {ρ_c : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (k_self : Qv.Q.S.κ) (φ_F : Euc 2 ≃ₜ Euc 2)
    {δ_strip : ℝ} (hδ0 : 0 < δ_strip) (hδ_lt : δ_strip < ρ_c / 4)
    (hΦ_sheetF : ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) =
        discCoreMap4D (M_B k_self).disc (φ_F (WithLp.toLp 2 ![s, t])))
    (hF_strip_clean : ∀ (k : Qv.Q.S.κ) (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s t : ℝ, |s| ≤ 1 + δ_strip → |t| ≤ δ_strip →
      discCoreMap4D (M_B k).disc v = Φ_col (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = k_self ∧ v = φ_F (WithLp.toLp 2 ![s, t]))
    (hG_arc_off_B : ∀ (k : Qv.Q.S.κ) (v : Euc 2), v ∈ Metric.closedBall (0 : Euc 2) 1 →
      ∀ s : ℝ, |s| < 1 →
      discCoreMap4D (M_B k).disc v ≠ Φ_col (parabSheetG (WithLp.toLp 2 ![0, s])))
    (hCol_clear_foreignMB : ∀ k : Qv.Q.S.κ, k ≠ k_self →
      Disjoint (Φ_col '' Metric.thickening ρ_c parabLensBdry4D) (Set.range (M_B k).disc.core)) :
    ∃ ρ_1 : ℝ, 0 < ρ_1 ∧ ρ_1 ≤ ρ_c ∧ ρ_1 ≤ 8 * δ_strip ∧
      ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, Φ_col z ∈ v6StepDKMB Qv M_B →
        ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧
          z = parabSheetF (WithLp.toLp 2 ![s, t]) := by
  let S_open : Set (Euc 2) := {p : Euc 2 | |p 0| < 1 + δ_strip ∧ |p 1| < δ_strip}
  have hS_open : IsOpen S_open :=
    (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
  let V_open : Set (Euc 2) := φ_F '' S_open
  have hV_open : IsOpen V_open := φ_F.isOpenMap _ hS_open
  let S_out : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1 \ V_open
  have hSout_cpt : IsCompact S_out := (isCompact_closedBall (0 : Euc 2) 1).diff hV_open
  let K_out : Set M := discCoreMap4D (M_B k_self).disc '' S_out
  have hKout_cl : IsClosed K_out :=
    (hSout_cpt.image (swarmW03_contMDiff_discCoreMap4D (M_B k_self).disc).continuous).isClosed
  have hBdry_disj_Kout : Disjoint (Φ_col '' parabLensBdry4D) K_out := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨v, ⟨hv1, hvnot⟩, hvEq⟩
    rcases hz with ⟨hz0, hz3, hzs, hlo | hhi⟩
    · have hzF : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
        ext i; fin_cases i
        · exact hz0
        · rfl
        · exact hlo
        · exact hz3
      rw [hzF] at hvEq
      have hcl := hF_strip_clean k_self v hv1 (z 1) 0 (by linarith) (by simp; linarith) hvEq
      apply hvnot
      exact ⟨WithLp.toLp 2 ![z 1, 0], ⟨by simpa using (by linarith : |z 1| < 1 + δ_strip),
        by simpa using hδ0⟩, hcl.2.symm⟩
    · by_cases hlt : |z 1| < 1
      · have hzG : z = parabSheetG (WithLp.toLp 2 ![0, z 1]) := by
          ext i; fin_cases i
          · exact hz0
          · rfl
          · exact hhi
          · exact hz3
        rw [hzG] at hvEq
        exact hG_arc_off_B k_self v hv1 (z 1) hlt hvEq
      · have heq1 : |z 1| = 1 := le_antisymm hzs (not_lt.mp hlt)
        have hsq : z 1 ^ 2 = 1 := by rw [← sq_abs, heq1]; norm_num
        have hzF : z = parabSheetF (WithLp.toLp 2 ![z 1, 0]) := by
          ext i; fin_cases i
          · exact hz0
          · rfl
          · change z 2 = z 1 ^ 2 - 1; linarith
          · exact hz3
        rw [hzF] at hvEq
        have hcl := hF_strip_clean k_self v hv1 (z 1) 0 (by linarith) (by simp; linarith) hvEq
        apply hvnot
        exact ⟨WithLp.toLp 2 ![z 1, 0], ⟨by simpa using (by linarith : |z 1| < 1 + δ_strip),
          by simpa using hδ0⟩, hcl.2.symm⟩
  let U_pre : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩ Φ_col ⁻¹' K_outᶜ
  have hUpre_open : IsOpen U_pre :=
    hΦ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKout_cl.isOpen_compl
  have hBdry_sub : parabLensBdry4D ⊆ U_pre := fun z hz =>
    ⟨Metric.self_subset_thickening hρc0 parabLensBdry4D hz,
      fun hK => Set.disjoint_left.mp hBdry_disj_Kout ⟨z, hz, rfl⟩ hK⟩
  obtain ⟨ρ_a, hρa0, hρa_sub⟩ := isCompact_parabLensBdry4D.exists_thickening_subset_open hUpre_open hBdry_sub
  let ρ_1 : ℝ := min ρ_a (min ρ_c (8 * δ_strip))
  have hρ10 : 0 < ρ_1 := lt_min hρa0 (lt_min hρc0 (by positivity))
  have hρ1_le_c : ρ_1 ≤ ρ_c := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨ρ_1, hρ10, hρ1_le_c, (min_le_right _ _).trans (min_le_right _ _), fun z hz hMB => ?_⟩
  rcases Set.mem_iUnion.mp hMB with ⟨k, ⟨v, hvEq⟩⟩
  have hz_c : z ∈ Metric.thickening ρ_c parabLensBdry4D := Metric.thickening_mono hρ1_le_c _ hz
  have hk_eq : k = k_self := by
    by_contra hne
    exact Set.disjoint_left.mp (hCol_clear_foreignMB k hne) ⟨z, hz_c, rfl⟩ ⟨v, hvEq⟩
  subst hk_eq
  have hv_dc : discCoreMap4D (M_B k).disc v.1 = Φ_col z := (discCoreMap4D_eq_core (M_B k).disc v).trans hvEq
  have hv_not_out : v.1 ∉ S_out := fun hout =>
    (hρa_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 ⟨v.1, hout, hv_dc⟩
  have hv_in_V : v.1 ∈ V_open := by
    by_contra hnot; exact hv_not_out ⟨v.2, hnot⟩
  rcases hv_in_V with ⟨p, ⟨hs, ht⟩, hpEq⟩
  have hp_eq : p = WithLp.toLp 2 ![p 0, p 1] := by ext i; fin_cases i <;> rfl
  rw [hp_eq] at hpEq
  have hsh := hΦ_sheetF (p 0) (p 1) hs.le ht.le
  rw [hpEq, hv_dc] at hsh
  have hmem_F : parabSheetF (WithLp.toLp 2 ![p 0, p 1]) ∈ Metric.thickening ρ_c parabLensBdry4D :=
    v6_parabSheetF_mem_thickening hρc1 hδ0 hδ_lt hs.le ht.le
  exact ⟨p 0, p 1, hs, ht, (hΦ_inj hmem_F hz_c hsh).symm⟩

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Interior collar clearance corollary for `03D1B`. -/
lemma r2b_collar_MB_int_clear
    {Φ_col : Euc4 → M} {ρ_1 δ_strip : ℝ} {K_MB : Set M}
    (hIso : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, Φ_col z ∈ K_MB →
      ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧ z = parabSheetF (WithLp.toLp 2 ![s, t]))
    {p : Euc 2} (hp : p ∈ parabLensInt2D)
    (hth : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening ρ_1 parabLensBdry4D) :
    Φ_col (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_MB := by
  intro hMB
  obtain ⟨s, t, _, _, hz⟩ := hIso _ hth hMB
  have h1 : p 0 = s := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 1) hz
  have h2 : p 1 = s ^ 2 - 1 := by simpa [parabSheetF] using congrArg (fun z : Euc4 => z 2) hz
  rw [← h1] at h2
  linarith [hp.2.1]

omit [SecondCountableTopology M] in
/-- Outer collar zero-hit corollary: `W.wCore` avoids `K_MB` on
`parabLensInt2D \ (lensInnerMap W.ε '' ball 0 (1 - W.ε ^ 2 / 8))`. -/
lemma r2b_wCore_outer_noMB
    {η_r2W : ControlRadius} {K_full K_MB : Set M} {ρ_1 δ_strip : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r η_r2W K_full ρ_1 Φ_col)
    (hIso : ∀ z ∈ Metric.thickening ρ_1 parabLensBdry4D, Φ_col z ∈ K_MB →
      ∃ s t : ℝ, |s| < 1 + δ_strip ∧ |t| < δ_strip ∧ z = parabSheetF (WithLp.toLp 2 ![s, t]))
    (hW_outer_th : ∀ p ∈ parabLens2D, p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8) →
      collarTwistMap W.m W.lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∈
        Metric.thickening ρ_1 parabLensBdry4D)
    {p : Euc 2} (hp : p ∈ parabLensInt2D)
    (hout : p ∉ lensInnerMap W.ε '' Metric.ball (0 : Euc 2) (1 - W.ε ^ 2 / 8)) :
    W.wCore p ∉ K_MB := by
  intro hMB
  have hp_l := parabLensInt2D_subset_parabLens2D hp
  have hct := W.core_outer_eq_collarTwist p hp_l hout
  change W.Ψ_W _ ∈ K_MB at hMB
  rw [hct] at hMB
  obtain ⟨s, t, _, _, hz⟩ := hIso _ (hW_outer_th p hp_l hout) hMB
  exact (collarTwistMap_core_meet_sheets W.m W.hlam_pos W.hlam_lt hp.1 hp.2.1 hp.2.2).1
    (WithLp.toLp 2 ![s, t]) hz

end CollarMBIsolation

#print axioms r2b_compose_disj_pushouts
#print axioms r2b_exists_disj_open_envelopes
#print axioms r2b_isCompact_unitSqBdry
#print axioms r2b_exists_pos_min_unitSqBdry
#print axioms r2b_transverse_local_pullback
#print axioms r2b_torus_transverse_local_pullback
#print axioms r2b_isManifoldTransverseAt_comp_diffeo
#print axioms r2b_collar_MB_isolation
#print axioms r2b_collar_MB_int_clear
#print axioms r2b_wCore_outer_noMB

end Poincare4DModern.Core
