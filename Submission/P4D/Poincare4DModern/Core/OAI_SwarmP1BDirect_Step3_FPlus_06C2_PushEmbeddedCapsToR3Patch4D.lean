import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPos4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09B1_CrossGeneric4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C2_SurfaceClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 1 Piece 2 Engine 2:
# Embedded Cap General Position, Multi-Cap Tower Push-Down, & Planar-Patch Sliding
(`OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D`)

Provides four reusable, interface-independent engines for Prop. 18.1 Step 1 Piece 2:
1. **`fplus_embeddedCap_genPos_with_tower`**: puts ANY globally embedded `C : SmoothCap4D b`
   (whose boundary avoids `Φ_emb '' T.support`) into `P1BStep2GenericCap` + `P1BStep2GoodTowerHits`
   against an embedded OAI `Tower` `T` strictly inside `Set.range C.disc.framing` via ONE
   `collarShear` perturbation (`measure_zero_bad_normal_shift_local` + local 1D curve Sard +
   `p1bStep2_tower_cover_smooth` + `p1bStep2_finite_transverse_surface_hits`), preserving exact `b`,
   global framing injectivity, and exact outer-collar identity on `{R_fix ≤ ‖p.1‖}`!
2. **`fplus_singleHandle_pushDown_embedded_caps_to_r3`**: pushes a finite family `C : Fin n → SmoothCap4D (b_C i)`
   of globally embedded, pairwise framing-disjoint caps down an embedded admissible OAI tower
   `T = Tower.attach r₃ h₃` onto `r₃.surface`, preserving global embeddedness, pairwise framing
   disjointness, exact boundaries `b_C i`, `Ω_roomᶜ` and `Z_prot` pointwise, and yielding
   `Disjoint (range C'_i.disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T)` +
   `P1BStep2GoodSurfaceHits orient (C' i) r₃.surface Φ_emb` for every `i : Fin n`!
3. **`fplus_singleHandle_slide_embedded_caps_into_patch`**: slides ALL finitely many hits of a
   finite family `C : Fin n → SmoothCap4D (b_C i)` on an embedded OAI `FramedSurface S` into
   distinct transverse points `u_s k ∈ OpenD2` on an embedded planar patch `(F_patch, z_patch)`
   avoiding guard balls `closedBall (z_g q) r_g`, while preserving global embeddedness, pairwise
   framing disjointness, exact boundaries `b_C i`, and fixing `Ω_roomᶜ` and `Z_prot` pointwise!
4. **`fplus_subCap_far_disj_closed`**: thins a `SmoothCap4D b` by `subCap 0 ρ` (`0 < ρ ≤ 1/32`) so
   its framing outside `⋃ k, ball (x_s k) (r_0 k)` avoids any closed `K_tgt` disjoint from the
   punctured core!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Manifold ContDiff Topology Real BigOperators

/-! ## Section 1 — Embedded-Cap General Position Against an Embedded OAI Tower -/

section EmbeddedCapGenPos

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Local normal-fiber inverse image of finitely many smooth 1D curves `curve : Fin mC → Euc 1 → M`
under a regular framed disc `D` near `(u₀, 0)` has Lebesgue measure zero in `Euc 2` (`1 < 2`). -/
private lemma fplus06c2_local_curve_bad_shifts_null
    {K' : Set M} {b : FramedDiskBoundary M K'} (D : CInfFramedDisc b)
    {u₀ : Euc 2}
    (hbij : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (euc2ProdToEuc4 (u₀, 0))) ∘ D.extMap)
        (euc2ProdToEuc4 (u₀, 0))))
    {mC : ℕ} (curve : Fin mC → Euc 1 → M)
    (hcurve_sm : ∀ i : Fin mC, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (curve i)) :
    ∃ (δ ρ : ℝ), 0 < δ ∧ 0 < ρ ∧
      ∃ B : Set (Euc 2), volume B = 0 ∧
        ∀ (u c : Euc 2), dist u u₀ < δ → ‖c‖ < ρ →
          (∃ (i : Fin mC) (t : Euc 1), D.extMap (euc2ProdToEuc4 (u, c)) = curve i t) → c ∈ B := by
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let e := chartAt Euc4 (D.extMap z₀)
  let F : Euc4 → Euc4 := e ∘ D.extMap
  have hF_cd : ContDiffAt ℝ ∞ F z₀ := contMDiffAt_iff_contDiffAt.mp <|
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ D.contMDiff_extMap.contMDiffAt
  let L : Euc4 ≃L[ℝ] Euc4 :=
    (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap hbij).toContinuousLinearEquiv
  have hL_eq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := ContinuousLinearMap.ext fun _ => rfl
  have hF_hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := by
    rw [hL_eq]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
  let ph := hF_cd.toOpenPartialHomeomorph F hF_hfd (by simp)
  have hz₀_src : z₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_hfd (by simp)
  have hF_ev : ∀ᶠ z in 𝓝 z₀, D.extMap z ∈ e.source ∧ Function.Bijective (fderiv ℝ F z) := by
    have h1 : ∀ᶠ z in 𝓝 z₀, D.extMap z ∈ e.source :=
      (e.open_source.preimage D.contMDiff_extMap.continuous).mem_nhds (mem_chart_source Euc4 _)
    have hcont_fd : ContinuousAt (fderiv ℝ F) z₀ := hF_cd.continuousAt_fderiv (by simp)
    let cInv : ℝ := 1 / (‖(L.symm : Euc4 →L[ℝ] Euc4)‖ + 1)
    have hcInv_pos : 0 < cInv := by positivity
    have h2 : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ < cInv := by
      have hball : Metric.ball (fderiv ℝ F z₀) cInv ∈ 𝓝 (fderiv ℝ F z₀) := Metric.ball_mem_nhds _ hcInv_pos
      filter_upwards [hcont_fd.preimage_mem_nhds hball] with z hz
      rw [hL_eq]; exact dist_eq_norm (fderiv ℝ F z) (fderiv ℝ F z₀) ▸ Metric.mem_ball.mp hz
    filter_upwards [h1, h2] with z hz1 hz2
    refine ⟨hz1, ?_⟩
    have hinj : Function.Injective (fderiv ℝ F z).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv; by_contra hv0
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      have hv_eq : v = L.symm ((L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v) := by
        have hfz : fderiv ℝ F z v = 0 := hv
        rw [hfz, sub_zero]; exact (L.symm_apply_apply v).symm
      have hbd1 : ‖v‖ ≤ ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z) v‖ := by
        calc ‖v‖ = ‖L.symm ((L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v)‖ := congrArg norm hv_eq
          _ ≤ ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖(L : Euc4 →L[ℝ] Euc4) v - fderiv ℝ F z v‖ :=
            (L.symm : Euc4 →L[ℝ] Euc4).le_opNorm _
          _ = _ := rfl
      have hbd2 : ‖((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z) v‖ ≤
          ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ * ‖v‖ := by
        rw [norm_sub_rev]; exact ((L : Euc4 →L[ℝ] Euc4) - fderiv ℝ F z).le_opNorm v
      have hprod : ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * ‖fderiv ℝ F z - (L : Euc4 →L[ℝ] Euc4)‖ < 1 := by
        have hm := mul_le_mul_of_nonneg_left hz2.le (norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4))
        have hlt : ‖(L.symm : Euc4 →L[ℝ] Euc4)‖ * cInv < 1 := by
          dsimp only [cInv]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
        linarith
      nlinarith [norm_nonneg (L.symm : Euc4 →L[ℝ] Euc4), hbd1, hbd2]
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  obtain ⟨r₀, hr₀_pos, hr₀_ev⟩ := Metric.eventually_nhds_iff.mp hF_ev
  have hopen_src : IsOpen (ph.source ∩ Metric.ball z₀ r₀) := ph.open_source.inter Metric.isOpen_ball
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_src z₀ ⟨hz₀_src, Metric.mem_ball_self hr₀_pos⟩
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hpair_mem : ∀ u c : Euc 2, dist u u₀ < δ → ‖c‖ < δ →
      euc2ProdToEuc4 (u, c) ∈ ph.source ∩ Metric.ball z₀ r₀ := fun u c hu hc => by
    apply hr_sub; rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : euc2ProdToEuc4 (u, c) - z₀ = euc2ProdToEuc4 (u - u₀, c) := by
      ext i; fin_cases i <;> simp [z₀, euc2ProdToEuc4]
    rw [hdiff]
    have hnsq : ‖euc2ProdToEuc4 (u - u₀, c)‖ ^ 2 = ‖u - u₀‖ ^ 2 + ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc2ProdToEuc4]; ring
    have hu' : ‖u - u₀‖ < r / 2 := by simpa [δ, dist_eq_norm] using hu
    have hc' : ‖c‖ < r / 2 := by simpa [δ] using hc
    have hsq : ‖euc2ProdToEuc4 (u - u₀, c)‖ ^ 2 < r ^ 2 := by
      rw [hnsq]; nlinarith [norm_nonneg (u - u₀), norm_nonneg c]
    nlinarith [norm_nonneg (euc2ProdToEuc4 (u - u₀, c)), hr_pos]
  let S : Fin mC → Set (Euc 1) := fun i =>
    {s : Euc 1 | curve i s ∈ e.source ∧ e (curve i s) ∈ ph.target ∧
      ph.symm (e (curve i s)) ∈ Metric.ball z₀ r₀}
  let g : Fin mC → Euc 1 → Euc 2 := fun i s => euc4SndCLM (ph.symm (e (curve i s)))
  have hnull_i : ∀ i : Fin mC, volume (g i '' S i) = 0 := fun i => by
    refine volume_image_eq_zero_of_lt (m := 1) (n := 2) (by decide) fun s hs => ?_
    have heγ_cd : ContMDiffAt (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (e ∘ curve i) s :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hs.1)).comp s (hcurve_sm i).contMDiffAt
    have heγ_diff : DifferentiableAt ℝ (e ∘ curve i) s :=
      (contMDiffAt_iff_contDiffAt.mp heγ_cd).differentiableAt (by simp)
    have hinv_diff : DifferentiableAt ℝ ph.symm (e (curve i s)) := by
      let z := ph.symm (e (curve i s))
      have hz_ev := hr₀_ev (Metric.mem_ball.mp hs.2.2)
      have hz_cd : ContDiffAt ℝ ∞ F z := contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds hz_ev.1)).comp z D.contMDiff_extMap.contMDiffAt
      let Lz : Euc4 ≃L[ℝ] Euc4 :=
        (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap hz_ev.2).toContinuousLinearEquiv
      have hLz_eq : (Lz : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z := ContinuousLinearMap.ext fun _ => rfl
      have hz_hfd : HasFDerivAt ph (Lz : Euc4 →L[ℝ] Euc4) z := by
        rw [hLz_eq]; exact (hz_cd.differentiableAt (by simp)).hasFDerivAt
      have hz_cd_ph : ContDiffAt ℝ ∞ (ph : Euc4 → Euc4) z := hz_cd
      exact (ph.contDiffAt_symm hs.2.1 (f₀' := Lz) hz_hfd hz_cd_ph).differentiableAt (by simp)
    have hcomp2 : DifferentiableAt ℝ (euc4SndCLM ∘ ph.symm) ((e ∘ curve i) s) :=
      euc4SndCLM.differentiableAt.comp ((e ∘ curve i) s) hinv_diff
    exact (hcomp2.comp s heγ_diff).differentiableWithinAt
  refine ⟨δ, δ, hδ_pos, hδ_pos, ⋃ i : Fin mC, g i '' S i, measure_iUnion_null hnull_i, ?_⟩
  rintro u c hu hc ⟨i, t, hEq⟩
  have hmem := hpair_mem u c hu hc
  have hγ_e : curve i t ∈ e.source := hEq ▸ (hr₀_ev (Metric.mem_ball.mp hmem.2)).1
  have hFeq : e (curve i t) = ph (euc2ProdToEuc4 (u, c)) := by rw [← hEq]; rfl
  have hγ_t : e (curve i t) ∈ ph.target := hFeq ▸ ph.map_source hmem.1
  refine Set.mem_iUnion.mpr ⟨i, t,
    ⟨hγ_e, hγ_t, by simpa [hFeq, ph.left_inv hmem.1] using hmem.2⟩, ?_⟩
  change euc4SndCLM (ph.symm (e (curve i t))) = c
  rw [hFeq, ph.left_inv hmem.1]
  ext j; fin_cases j <;> rfl

/-- `SmoothCap4D.collarShear` preserves global framing injectivity. -/
private lemma fplus06c2_collarShear_injective
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hC_inj : Function.Injective C.disc.framing)
    {r₀ R : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < R) (hR_le : R ≤ 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4) :
    Function.Injective (C.collarShear hr₀_pos hr₀_lt hR_le φ hφ hφ_supp hφ_norm).disc.framing := by
  intro p₁ p₂ hEq
  obtain ⟨q₁, hq₁, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p₁
  obtain ⟨q₂, hq₂, _, _⟩ := collarShearMap4D_maps_handle hr₀_lt hφ_supp hφ_norm p₂
  have h1 : C.disc.framing q₁ = C.disc.framing q₂ := by
    rw [← C.disc.extMap_eq q₁, ← C.disc.extMap_eq q₂, ← hq₁, ← hq₂]
    exact hEq
  have hq : q₁ = q₂ := hC_inj h1
  have hz : collarShearMap4D r₀ R φ (handleToEuc4 p₁) = collarShearMap4D r₀ R φ (handleToEuc4 p₂) := by
    rw [hq₁, hq₂, hq]
  have hp4 : handleToEuc4 p₁ = handleToEuc4 p₂ := by
    have := congrArg (collarShearMap4DInv r₀ R φ) hz
    rwa [collarShearMap4D_left_inv, collarShearMap4D_left_inv] at this
  exact isEmbedding_handleToEuc4.injective hp4

omit [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Congruence of `IsManifoldTransverseAt 4` under eventual equality in `𝓝 u₀`. -/
private lemma fplus06c2_transv_congr_left
    {f₁ f₂ g : Euc 2 → M} {u₀ y : Euc 2}
    (hev : f₁ =ᶠ[𝓝 u₀] f₂)
    (htr : IsManifoldTransverseAt 4 f₂ g u₀ y) :
    IsManifoldTransverseAt 4 f₁ g u₀ y := by
  intro hEq
  have hval : f₁ u₀ = f₂ u₀ := hev.eq_of_nhds
  have hfd : fderiv ℝ (chartAt Euc4 (f₁ u₀) ∘ f₁) u₀ = fderiv ℝ (chartAt Euc4 (f₂ u₀) ∘ f₂) u₀ := by
    rw [hval]; exact (hev.fun_comp (chartAt Euc4 (f₂ u₀))).fderiv_eq
  have htr' := htr (hval.symm.trans hEq)
  dsimp only at htr' ⊢
  rw [hfd, hval]
  exact htr'

/-- Any globally embedded `SmoothCap4D` automatically satisfies `P1BStep2GenericCap`. -/
private lemma fplus06c2_genericCap_of_injective
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (hC_inj : Function.Injective C.disc.framing) :
    P1BStep2GenericCap orient C := by
  have hCore_inj : Function.Injective C.disc.core := fun u v hEq => by
    have h1 : (u, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) =
        (v, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) := hC_inj hEq
    exact congrArg Prod.fst h1
  refine ⟨fun u hu v hv hne hEq => ?_, fun u hu v hv hne hEq => ?_,
    fun u hu v hv w _ h12 _ => ?_, ?_⟩
  · exfalso
    have h1 : C.disc.core ⟨u, hu⟩ = C.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    exact hne (congrArg Subtype.val (hCore_inj h1))
  · exfalso
    have h1 : C.disc.core ⟨u, hu⟩ = C.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    exact hne (congrArg Subtype.val (hCore_inj h1))
  · left
    have h1 : C.disc.core ⟨u, hu⟩ = C.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h12
    exact congrArg Subtype.val (hCore_inj h1)
  · suffices hE : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2} = ∅ by
      rw [hE]; exact finite_empty
    ext p; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hne hEq; exact hne (hCore_inj hEq)

/-- Structural induction turning `P1BStep2TowerTransvAt` + global core injectivity + boundary
disjointness into `P1BStep2GoodTowerHits` via `p1bStep2_finite_transverse_surface_hits`. -/
private lemma fplus06c2_goodTowerHits_of_transv
    (orient : SmoothOrientation4D M) {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hCore_inj : Function.Injective C.disc.core)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) :
    T.support ⊆ W_amb →
    Disjoint (Set.range b.map) (Φ_emb '' T.support) →
    (∀ u : ClosedD2, P1BStep2TowerTransvAt orient (discCoreMap4D C.disc) u.1 T Φ_emb) →
    P1BStep2GoodTowerHits orient C T Φ_emb := by
  induction T with
  | terminal g =>
    intro _ _ hTr
    rw [P1BStep2GoodTowerHits, Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ hu
    exact hTr u ((discCoreMap4D_eq_core C.disc u).symm ▸ hu)
  | @attach m r h ih =>
    intro hT_W hBdy_T hTr
    have hSurf_sub : r.surface.image ⊆ (Tower.attach r h).support :=
      r.body.trans (Tower.stage h)
    have hCore_bdy_not : ∀ u : ClosedD2, C.disc.core u ∈ Φ_emb '' (Tower.attach r h).support → u.1 ∈ OpenD2 := by
      intro u hu
      rw [OpenD2, mem_ball_zero_iff]
      by_contra hge; push Not at hge
      have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) hge
      let p : attachingRegion :=
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
      have hbm : C.disc.core u = b.map p := C.disc.agrees_boundary p
      exact Set.disjoint_left.mp hBdy_T ⟨p, hbm.symm⟩ hu
    have hSurf_good : P1BStep2GoodSurfaceHits orient C r.surface Φ_emb := by
      have hHit_tr : ∀ u : ClosedD2, C.disc.core u ∈ Φ_emb '' r.surface.image →
          ∃ x ∈ r.surface.sites.regularInterior,
            Φ_emb (r.surface.parametrization x) = C.disc.core u ∧
            p1bStep2_surfaceOrientedSign4D orient r.surface Φ_emb (discCoreMap4D C.disc) u.1 x ≠ 0 := by
        intro u hu
        obtain ⟨x, hx_reg, hx_eq, hx_sgn⟩ := (hTr u).1 ((discCoreMap4D_eq_core C.disc u).symm ▸ hu)
        exact ⟨x, hx_reg, hx_eq.trans (discCoreMap4D_eq_core C.disc u), hx_sgn⟩
      refine ⟨p1bStep2_finite_transverse_surface_hits orient hK_obs C r.surface hW_open hΦ_cd hΦ_inj hΦ_reg
          (hSurf_sub.trans hT_W) hHit_tr, fun u hu => ?_⟩
      exact ⟨hCore_bdy_not u (image_mono hSurf_sub hu), fun v hv => hCore_inj hv, hHit_tr u hu⟩
    refine ⟨hSurf_good, fun hm p hp => ?_, fun i =>
      ih i ((Tower.child_subset h i).trans hT_W)
        (hBdy_T.mono_right (image_mono (Tower.child_subset h i))) (fun u => (hTr u).2.2 i)⟩
    have hCap_sub : (r.cap p).image ⊆ (Tower.attach r h).support :=
      ((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)
    have hHit_tr : ∀ u : ClosedD2, C.disc.core u ∈ Φ_emb '' (r.cap p).image →
        ∃ x ∈ (r.cap p).sites.regularInterior,
          Φ_emb ((r.cap p).parametrization x) = C.disc.core u ∧
          p1bStep2_surfaceOrientedSign4D orient (r.cap p) Φ_emb (discCoreMap4D C.disc) u.1 x ≠ 0 := by
      intro u hu
      obtain ⟨x, hx_reg, hx_eq, hx_sgn⟩ := (hTr u).2.1 hm p hp ((discCoreMap4D_eq_core C.disc u).symm ▸ hu)
      exact ⟨x, hx_reg, hx_eq.trans (discCoreMap4D_eq_core C.disc u), hx_sgn⟩
    refine ⟨p1bStep2_finite_transverse_surface_hits orient hK_obs C (r.cap p) hW_open hΦ_cd hΦ_inj hΦ_reg
        (hCap_sub.trans hT_W) hHit_tr, fun u hu => ?_⟩
    exact ⟨hCore_bdy_not u (image_mono hCap_sub hu), fun v hv => hCore_inj hv, hHit_tr u hu⟩

/-- Vacuous `P1BStep2TowerTransvAt` when `α u ∉ Φ_emb '' T.support`. -/
private lemma fplus06c2_towerTransvAt_vac
    (orient : SmoothOrientation4D M) {Φ_emb : complexTwoSpace → M}
    (T : Tower) (α : Euc 2 → M) (u : Euc 2) (hnot : α u ∉ Φ_emb '' T.support) :
    P1BStep2TowerTransvAt orient α u T Φ_emb := by
  induction T with
  | terminal _ => exact hnot
  | @attach m r h ih =>
    refine ⟨fun hm => (hnot (image_mono (r.body.trans (Tower.stage h)) hm)).elim,
      fun hm p hp hm' => (hnot (image_mono (((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)) hm')).elim,
      fun i => ih i fun hm => hnot (image_mono (Tower.child_subset h i) hm)⟩

set_option maxHeartbeats 2400000 in
/-- **Embedded-Cap General Position Against an Embedded OAI Tower (`fplus_embeddedCap_genPos_with_tower`)**:
Perturbs ANY globally embedded `C : SmoothCap4D b` (whose boundary avoids `Φ_emb '' T.support`)
strictly inside `Set.range C.disc.framing` via ONE `collarShear` into full `P1BStep2GenericCap` +
`P1BStep2GoodTowerHits` against `T`, preserving exact `b`, global framing injectivity, and exact
outer-collar agreement on `{R_fix ≤ ‖p.1‖}`! -/
theorem fplus_embeddedCap_genPos_with_tower
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hC_inj : Function.Injective C.disc.framing)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (hT_sub : T.support ⊆ W_amb)
    (hBdy_disj : Disjoint (Set.range b.map) (Φ_emb '' T.support)) :
    ∃ (C' : SmoothCap4D b) (R_fix : ℝ),
      0 < R_fix ∧ R_fix < 1 ∧
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ p : StandardHandle, R_fix ≤ ‖(p.1 : Euc 2)‖ → C'.disc.framing p = C.disc.framing p) ∧
      P1BStep2GenericCap orient C' ∧
      P1BStep2GoodTowerHits orient C' T Φ_emb := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hT_cpt : IsCompact (Φ_emb '' T.support) :=
    T.compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hT_sub)
  have hT_cl : IsClosed (Φ_emb '' T.support) := hT_cpt.isClosed
  -- Step 1: Find `r_hit ∈ (0, 1)` so `C.disc.core '' {r_hit ≤ ‖u‖}` avoids `Φ_emb '' T.support`.
  have hS1_disj : ∀ u : Euc 2, u ∈ Metric.sphere (0 : Euc 2) 1 →
      discCoreMap4D C.disc u ∉ Φ_emb '' T.support := by
    intro u hu hmem
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩
    let p : attachingRegion := ⟨(uC, ⟨0, mem_closedBall_self zero_le_one⟩), hu⟩
    have heq : discCoreMap4D C.disc u = b.map p :=
      (discCoreMap4D_eq_core C.disc uC).trans (C.disc.agrees_boundary p)
    exact Set.disjoint_left.mp hBdy_disj ⟨p, heq.symm⟩ hmem
  have hCore_cont : Continuous (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ_bdy, hδbdy0, hδbdy_sub⟩ :=
    (isCompact_sphere (0 : Euc 2) 1).exists_thickening_subset_open
      (hT_cl.isOpen_compl.preimage hCore_cont) hS1_disj
  let r_hit : ℝ := max (1 / 2) (1 - δ_bdy / 2)
  have hrhit0 : 0 < r_hit := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrhit1 : r_hit < 1 := max_lt (by norm_num) (by linarith)
  have hOuter_disj : ∀ u : ClosedD2, r_hit ≤ ‖u.1‖ → C.disc.core u ∉ Φ_emb '' T.support := by
    intro u hu
    have hu_pos : 0 < ‖u.1‖ := lt_of_lt_of_le hrhit0 hu
    let w : Euc 2 := ‖u.1‖⁻¹ • u.1
    have hw_sph : w ∈ Metric.sphere (0 : Euc 2) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hu_pos,
        inv_mul_cancel₀ hu_pos.ne']
    have hdist : dist u.1 w < δ_bdy := by
      rw [dist_eq_norm]
      have hsub : u.1 - w = (1 - ‖u.1‖⁻¹) • u.1 := by
        dsimp only [w]; rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hle1 : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
      have hinv_ge : 1 ≤ ‖u.1‖⁻¹ := (one_le_inv₀ hu_pos).mpr hle1
      rw [abs_of_nonpos (by linarith)]
      have hval : -(1 - ‖u.1‖⁻¹) * ‖u.1‖ = 1 - ‖u.1‖ := by field_simp [hu_pos.ne']; ring
      rw [hval]
      have hge2 : 1 - δ_bdy / 2 ≤ ‖u.1‖ := (le_max_right _ _).trans hu
      linarith
    have hmem : u.1 ∈ Metric.thickening δ_bdy (Metric.sphere (0 : Euc 2) 1) :=
      Metric.mem_thickening_iff.mpr ⟨w, hw_sph, hdist⟩
    rw [← discCoreMap4D_eq_core C.disc u]
    exact hδbdy_sub hmem
  -- Radii `0 < r_hit < r_mid < r₀ < R_fix < 1` and smooth bump `χ`.
  let r_mid : ℝ := r_hit + (1 - r_hit) / 4
  let r₀ : ℝ := r_hit + (1 - r_hit) / 2
  let R_fix : ℝ := r_hit + 3 * (1 - r_hit) / 4
  have hrmid_gt : r_hit < r_mid := by dsimp [r_mid]; linarith
  have hrmid_pos : 0 < r_mid := hrhit0.trans hrmid_gt
  have hr0_gt : r_mid < r₀ := by dsimp [r_mid, r₀]; linarith
  have hr0_pos : 0 < r₀ := hrmid_pos.trans hr0_gt
  have hRfix_gt : r₀ < R_fix := by dsimp [r₀, R_fix]; linarith
  have hRfix_pos : 0 < R_fix := hr0_pos.trans hRfix_gt
  have hRfix_lt1 : R_fix < 1 := by dsimp [R_fix]; linarith
  let χ : Euc 2 → ℝ := fun u =>
    1 - Real.smoothTransition ((‖u‖ ^ 2 - r_mid ^ 2) / (r₀ ^ 2 - r_mid ^ 2))
  have hχ_cd : ContDiff ℝ ∞ χ :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))
  have hden_pos : 0 < r₀ ^ 2 - r_mid ^ 2 := by nlinarith
  have hχ_bnd (u : Euc 2) : 0 ≤ χ u ∧ χ u ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((‖u‖ ^ 2 - r_mid ^ 2) / (r₀ ^ 2 - r_mid ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u‖ ^ 2 - r_mid ^ 2) / (r₀ ^ 2 - r_mid ^ 2))
    dsimp only [χ]; constructor <;> linarith
  have hχ_one {u : Euc 2} (hu : ‖u‖ ≤ r_mid) : χ u = 1 := by
    dsimp only [χ]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [norm_nonneg u]) hden_pos.le), sub_zero]
  have hχ_zero {u : Euc 2} (hu : r₀ ≤ ‖u‖) : χ u = 0 := by
    dsimp only [χ]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hden_pos).mpr
      (by nlinarith [norm_nonneg u])), sub_self]
  -- Step 2: Uniform normal margin `ε_out > 0` on `{r_hit ≤ ‖u‖ ≤ 1}` avoiding `Φ_emb '' T.support`.
  let K_out : Set Euc4 := euc2ProdToEuc4 '' ({u : Euc 2 | r_hit ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ×ˢ {(0 : Euc 2)})
  have hKout_cpt : IsCompact K_out :=
    (((isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKout_pre : K_out ⊆ C.disc.extMap ⁻¹' (Φ_emb '' T.support)ᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have h1 := hOuter_disj ⟨u, mem_closedBall_zero_iff.mpr hu.2⟩ hu.1
    rwa [← discCoreMap4D_eq_core C.disc] at h1
  obtain ⟨ε_out, hεout0, hεout_sub⟩ :=
    hKout_cpt.exists_thickening_subset_open (hT_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKout_pre
  have hOut_avoid : ∀ (u : ClosedD2) (v : Euc 2), r_hit ≤ ‖u.1‖ → ‖v‖ < ε_out →
      C.disc.extMap (euc2ProdToEuc4 (u.1, v)) ∉ Φ_emb '' T.support := by
    intro u v hu hv
    refine hεout_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0),
      ⟨(u.1, 0), ⟨⟨hu, mem_closedBall_zero_iff.mp u.2⟩, rfl⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u.1 v u.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at hle
    exact hle.trans_lt hv
  -- Step 3: Cover `T` via `p1bStep2_tower_cover_smooth` and cover `closedBall 0 r_mid` by Sard balls!
  obtain ⟨B, surf, C_c, K_c, curve, hsurf_sm, _hKc_cpt, hcurve_sm, hCov_spec⟩ :=
    p1bStep2_tower_cover_smooth T hW_open hΦ_cd hΦ_inj hΦ_reg hT_sub
  have hLoc : ∀ u₀ ∈ Metric.closedBall (0 : Euc 2) r_mid,
      ∃ (ru ηu : ℝ) (Bu : Set (Euc 2)),
        0 < ru ∧ 0 < ηu ∧ volume Bu = 0 ∧
        (∀ c ∈ Metric.ball (0 : Euc 2) ηu, c ∉ Bu →
          ∀ u ∈ Metric.ball u₀ ru,
            (∀ idx : Fin C_c, ∀ t ∈ K_c idx, C.disc.extMap (euc2ProdToEuc4 (u, c)) ≠ curve idx t) ∧
            (∀ j : Fin B, ∀ y ∈ ClosedD2,
              IsManifoldTransverseAt 4 (fun w => C.disc.extMap (euc2ProdToEuc4 (w, c))) (surf j) u y)) := by
    intro u₀ hu₀
    have hu₀_le1 : ‖u₀‖ ≤ 1 := (mem_closedBall_zero_iff.mp hu₀).trans (hr0_gt.trans (hRfix_gt.trans hRfix_lt1)).le
    have hbij₀ : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u₀, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u₀, 0))) :=
      C.bij_fderiv (⟨u₀, mem_closedBall_zero_iff.mpr hu₀_le1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    choose r_s η_s hr_s hη_s hvol_s using fun j : Fin B =>
      measure_zero_bad_normal_shift_local C.disc.contMDiff_extMap u₀ hbij₀ isOpen_univ (hsurf_sm j).contMDiffOn
    obtain ⟨δ_c, ρ_c, hδc0, hρc0, Bc, hBc_vol, hBc_spec⟩ :=
      fplus06c2_local_curve_bad_shifts_null C.disc hbij₀ curve hcurve_sm
    let r_set : Finset ℝ := insert δ_c (Finset.univ.image r_s)
    let η_set : Finset ℝ := insert ρ_c (Finset.univ.image η_s)
    let ru : ℝ := r_set.min' (Finset.insert_nonempty _ _)
    let ηu : ℝ := η_set.min' (Finset.insert_nonempty _ _)
    have hru0 : 0 < ru := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hδc0
      · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩; exact hr_s j
    have hηu0 : 0 < ηu := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hρc0
      · rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩; exact hη_s j
    let Bu : Set (Euc 2) := Bc ∪ ⋃ j : Fin B,
      {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) (η_s j) ∧
        ∃ u ∈ Metric.ball u₀ (r_s j), ∃ y ∈ Set.univ,
          C.disc.extMap (euc2ProdToEuc4 (u, c)) = surf j y ∧
          ¬ IsManifoldTransverseAt 4 (fun w => C.disc.extMap (euc2ProdToEuc4 (w, c))) (surf j) u y}
    have hBu_vol : volume Bu = 0 :=
      measure_union_null hBc_vol (measure_iUnion_null hvol_s)
    refine ⟨ru, ηu, Bu, hru0, hηu0, hBu_vol, fun c hc hc_nB u hu => ⟨fun idx t _ hEq => ?_, fun j y _ => ?_⟩⟩
    · have hru_le : ru ≤ δ_c := Finset.min'_le r_set δ_c (Finset.mem_insert_self _ _)
      have hηu_le : ηu ≤ ρ_c := Finset.min'_le η_set ρ_c (Finset.mem_insert_self _ _)
      exact hc_nB (Or.inl (hBc_spec u c ((Metric.mem_ball.mp hu).trans_le hru_le)
        ((mem_ball_zero_iff.mp hc).trans_le hηu_le) ⟨idx, t, hEq⟩))
    · by_contra hnot
      have hEq : C.disc.extMap (euc2ProdToEuc4 (u, c)) = surf j y := by
        by_contra hne; exact hnot fun h => (hne h).elim
      have hru_le : ru ≤ r_s j :=
        Finset.min'_le r_set _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      have hηu_le : ηu ≤ η_s j :=
        Finset.min'_le η_set _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      exact hc_nB (Or.inr (Set.mem_iUnion.mpr ⟨j, Metric.ball_subset_ball hηu_le hc,
        u, Metric.ball_subset_ball hru_le hu, y, trivial, hEq, hnot⟩))
  choose ru ηu Bu hru0 hηu0 hBu_vol hLoc_spec using hLoc
  let K_in : Set (Euc 2) := Metric.closedBall (0 : Euc 2) r_mid
  obtain ⟨F_cov, hF_cov⟩ := (isCompact_closedBall (0 : Euc 2) r_mid).elim_finite_subcover
    (fun a : K_in => Metric.ball a.1 (ru a.1 a.2)) (fun _ => isOpen_ball)
    (fun u hu => Set.mem_iUnion.mpr ⟨⟨u, hu⟩, Metric.mem_ball_self (hru0 u hu)⟩)
  let η_fin : Finset ℝ := insert (min (1 / 4) ε_out) (F_cov.image fun a => ηu a.1 a.2)
  let η_all : ℝ := η_fin.min' (Finset.insert_nonempty _ _)
  have hηall0 : 0 < η_all := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact lt_min (by norm_num) hεout0
    · rcases Finset.mem_image.mp hx' with ⟨a, _, rfl⟩; exact hηu0 a.1 a.2
  have hηall_le_q : η_all ≤ 1 / 4 :=
    (Finset.min'_le η_fin _ (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
  have hηall_le_out : η_all ≤ ε_out :=
    (Finset.min'_le η_fin _ (Finset.mem_insert_self _ _)).trans (min_le_right _ _)
  let Bad : Set (Euc 2) := ⋃ a ∈ F_cov, Bu a.1 a.2
  have hBad_vol : volume Bad = 0 := by
    dsimp only [Bad]
    have hEq : (⋃ a ∈ F_cov, Bu a.1 a.2) = ⋃ a : {x // x ∈ F_cov}, Bu a.1.1 a.1.2 := by
      ext x; simp only [Set.mem_iUnion, Subtype.exists]
    rw [hEq]
    exact measure_iUnion_null fun a => hBu_vol a.1.1 a.1.2
  have hNonempty : (Metric.ball (0 : Euc 2) η_all \ Bad).Nonempty := by
    by_contra hEmp
    have hsub : Metric.ball (0 : Euc 2) η_all ⊆ Bad := fun x hx => by
      by_contra hnB; exact hEmp ⟨x, hx, hnB⟩
    have hzero : volume (Metric.ball (0 : Euc 2) η_all) = 0 :=
      measure_mono_null hsub hBad_vol
    exact (Metric.measure_ball_pos volume (0 : Euc 2) hηall0).ne' hzero
  obtain ⟨c, hc_ball, hc_nBad⟩ := hNonempty
  have hc_lt_out : ‖c‖ < ε_out := (mem_ball_zero_iff.mp hc_ball).trans_le hηall_le_out
  have hc_le_q : ‖c‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp hc_ball).le.trans hηall_le_q
  -- Step 4: Apply ONE `collarShear` with `φ u := χ u • c`!
  let φ : Euc 2 → Euc 2 := fun u => χ u • c
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.smul contDiff_const
  have hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by
    dsimp only [φ]; rw [hχ_zero hu.le, zero_smul]
  have hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4 := fun u => by
    dsimp only [φ]
    rw [norm_smul, Real.norm_of_nonneg (hχ_bnd u).1]
    nlinarith [(hχ_bnd u).2, norm_nonneg c, hc_le_q]
  let C' : SmoothCap4D b := C.collarShear hr0_pos hRfix_gt hRfix_lt1.le φ hφ_cd hφ_supp hφ_norm
  have hC'_inj : Function.Injective C'.disc.framing :=
    fplus06c2_collarShear_injective C hC_inj hr0_pos hRfix_gt hRfix_lt1.le φ hφ_cd hφ_supp hφ_norm
  have hC'_core_inj : Function.Injective C'.disc.core := fun u v hEq =>
    congrArg Prod.fst (hC'_inj hEq)
  have hC'_coreMap : discCoreMap4D C'.disc = fun u => C.disc.extMap (euc2ProdToEuc4 (u, φ u)) :=
    collarShearDisc_discCoreMap4D_eq C.disc hr0_pos hRfix_gt hRfix_lt1.le φ hφ_cd hφ_supp hφ_norm C.bij_fderiv
  have hC'_transv : ∀ u : ClosedD2, P1BStep2TowerTransvAt orient (discCoreMap4D C'.disc) u.1 T Φ_emb := by
    intro u
    by_cases hu : ‖u.1‖ < r_mid
    · have hu_in : u.1 ∈ K_in := mem_closedBall_zero_iff.mpr hu.le
      obtain ⟨a, haF, hua⟩ := Set.mem_iUnion₂.mp (hF_cov hu_in)
      have hc_a : c ∈ Metric.ball (0 : Euc 2) (ηu a.1 a.2) :=
        Metric.ball_subset_ball
          (Finset.min'_le η_fin _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haF))) hc_ball
      have hc_nBa : c ∉ Bu a.1 a.2 := fun h => hc_nBad (Set.mem_biUnion haF h)
      have hspec := hLoc_spec a.1 a.2 c hc_a hc_nBa u.1 hua
      have hev : discCoreMap4D C'.disc =ᶠ[𝓝 u.1] fun w => C.disc.extMap (euc2ProdToEuc4 (w, c)) := by
        rw [hC'_coreMap]
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)] with w hw
        dsimp only [φ]
        rw [hχ_one (mem_ball_zero_iff.mp hw).le, one_smul]
      refine hCov_spec orient (discCoreMap4D C'.disc) u.1 (fun idx t ht => ?_) (fun j y hy => ?_)
      · rw [hev.eq_of_nhds]; exact hspec.1 idx t ht
      · exact fplus06c2_transv_congr_left hev (hspec.2 j y hy)
    · push Not at hu
      refine fplus06c2_towerTransvAt_vac orient T (discCoreMap4D C'.disc) u.1 ?_
      rw [hC'_coreMap]
      have hφ_lt : ‖φ u.1‖ < ε_out := by
        dsimp only [φ]
        rw [norm_smul, Real.norm_of_nonneg (hχ_bnd u.1).1]
        calc χ u.1 * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right (hχ_bnd u.1).2 (norm_nonneg c)
          _ = ‖c‖ := one_mul _
          _ < ε_out := hc_lt_out
      exact hOut_avoid u (φ u.1) (hrmid_gt.le.trans hu) hφ_lt
  exact ⟨C', R_fix, hRfix_pos, hRfix_lt1, hC'_inj,
    collarShearDisc_range_subset C.disc hr0_pos hRfix_gt hRfix_lt1.le φ hφ_cd hφ_supp hφ_norm C.bij_fderiv,
    fun p hp => collarShearDisc_framing_eq_of_norm_ge C.disc hr0_pos hRfix_gt hRfix_lt1.le φ hφ_cd hφ_supp hφ_norm C.bij_fderiv hp,
    fplus06c2_genericCap_of_injective orient C' hC'_inj,
    fplus06c2_goodTowerHits_of_transv orient hK_obs C' hC'_core_inj hW_open hΦ_cd hΦ_inj hΦ_reg T hT_sub hBdy_disj hC'_transv⟩

end EmbeddedCapGenPos

/-! ## Section 2 — Multi-Cap Tower Push-Down onto `r₃.surface` (`Stage A`) -/

section MultiCapTowerPushDown

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- For an admissible tower `Tower.attach r h` with `.uncapped` root `r`, `p1bStep2_towerAboveRoot`
is disjoint from `r.surface.parametrization '' r.surface.sites.regularInterior`. -/
private lemma fplus06c2_regularInterior_disj_towerAboveRoot
    (r : TowerStage .uncapped) (h : r.Outlet → Tower)
    (hAdm : (Tower.attach r h).Admissible) :
    Disjoint (r.surface.parametrization '' r.surface.sites.regularInterior)
      (p1bStep2_towerAboveRoot (Tower.attach r h)) := by
  rw [Set.disjoint_left]
  rintro y ⟨x, hx_reg, rfl⟩ hy
  rcases hy with hyC | hyCap
  · rcases Set.mem_iUnion.mp hyC with ⟨i, hyi⟩
    rw [Tower.support_eq_union] at hyi
    rcases hyi with hyInt | hyBdy
    · exact Set.disjoint_left.mp (hAdm.interior_disjoint i) hyInt (r.body ⟨x, hx_reg.1.1, rfl⟩)
    · rw [(hAdm.entry i).framedCircle_image_eq] at hyBdy
      have hax : r.surface.parametrization x ∈ r.surface.parametrization '' r.surface.sites.axisCircles := by
        rw [(r.outletCircle i).image_eq_range_circle] at hyBdy
        rcases hyBdy with ⟨z, hz⟩
        have hcirc : (r.outletCircle i).circle z =
            r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 z) :=
          congrFun (r.surface.circle_outgoingBoundary i.1) z
        exact ⟨r.surface.sites.generatingCircle i.1.1.1 i.1.2 z,
          r.surface.sites.generatingCircle_axisCircles i.1.1.2 i.1.2 z, hcirc.symm.trans hz⟩
      rcases hax with ⟨x', hx'_ax, hxEq⟩
      have hx's : x' ∈ r.surface.sites.surface := (r.surface.sites.axisCircles_subset_interior hx'_ax).1
      have hxx' : x' = x := r.surface.embeddingOn_parametrization.injOn hx's hx_reg.1.1 hxEq
      exact hx_reg.2 (hxx' ▸ hx'_ax)
  · simp at hyCap

/-- Simultaneous `SmoothCap4D.mapDiffeoRel` preserves global framing injectivity. -/
private lemma fplus06c2_mapDiffeoRel_injective
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hC_inj : Function.Injective C.disc.framing)
    (Φ : SmoothDiffeo4D M) (hK : Disjoint (Φ '' Set.range C.disc.framing) K)
    (hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p) :
    Function.Injective (C.mapDiffeoRel Φ hK hfix).disc.framing := fun _ _ hEq =>
  hC_inj (Φ.injective hEq)

set_option maxHeartbeats 2800000 in
/-- **Multi-Cap Tower Push-Down onto Root `r₃.surface` (`fplus_singleHandle_pushDown_embedded_caps_to_r3`)**:
Pushes a finite family `C : Fin n → SmoothCap4D (b_C i)` of globally embedded, pairwise
framing-disjoint caps down an embedded admissible OAI tower `T = Tower.attach r₃ h₃` onto
`r₃.surface`, preserving global embeddedness, pairwise framing disjointness, exact boundaries `b_C i`,
`range (C' i).disc.framing ⊆ range (C i).disc.framing ∪ Ω_room`, and fixing `Z_prot` pointwise! -/
theorem fplus_singleHandle_pushDown_embedded_caps_to_r3
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (r₃ : TowerStage .uncapped) (h₃ : r₃.Outlet → Tower)
    (hT_eq : T = Tower.attach r₃ h₃) (hT_adm : T.Admissible) (hT_sub : T.support ⊆ W_amb)
    {n : ℕ} {b_C : Fin n → FramedDiskBoundary M K_obs}
    (C : ∀ i : Fin n, SmoothCap4D (b_C i))
    (hC_inj : ∀ i, Function.Injective (C i).disc.framing)
    (hC_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C i₁).disc.framing) (Set.range (C i₂).disc.framing))
    {Ω_room Z_prot O_bdy : Set M}
    (hΩ_open : IsOpen Ω_room) (hT_Ω : Φ_emb '' T.support ⊆ Ω_room)
    (hObdy_open : IsOpen O_bdy) (hObdy_sub : ∀ i, Set.range (b_C i).map ⊆ O_bdy)
    (hObdy_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_act : Disjoint (closure Z_prot) (Φ_emb '' p1bStep2_towerActiveAboveRoot T))
    (hBdy_disj_T : ∀ i, Disjoint (Set.range (b_C i).map) (Φ_emb '' T.support)) :
    ∃ (C' : ∀ i : Fin n, SmoothCap4D (b_C i)),
      (∀ i, Function.Injective (C' i).disc.framing) ∧
      Pairwise (fun i₁ i₂ => Disjoint (Set.range (C' i₁).disc.framing) (Set.range (C' i₂).disc.framing)) ∧
      (∀ i, Set.range (C' i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
      (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C' i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
      (∀ i, Disjoint (Set.range (C' i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T)) ∧
      (∀ i, P1BStep2GoodSurfaceHits orient (C' i) r₃.surface Φ_emb) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hAct_sub : p1bStep2_towerActiveAboveRoot T ⊆ p1bStep2_towerAboveRoot T :=
    p1bStep2_towerActiveAboveRoot_sub_aboveRoot hT_adm
  have hReg_disj_above : Disjoint (Φ_emb '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior))
      (Φ_emb '' p1bStep2_towerAboveRoot T) := by
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hy₁W : y₁ ∈ W_amb := by
      rcases hy₁ with ⟨x, hx, rfl⟩
      exact hT_sub (hT_eq ▸ Tower.stage h₃ (r₃.body ⟨x, hx.1.1, rfl⟩))
    have hy₂W : y₂ ∈ W_amb := by
      have hs : p1bStep2_towerAboveRoot T ⊆ T.support := by
        rw [hT_eq, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
      exact hT_sub (hs hy₂)
    have h12 : y₁ = y₂ := hΦ_inj hy₁W hy₂W hEq.symm
    exact Set.disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot r₃ h₃ (hT_eq ▸ hT_adm))
      hy₁ (h12 ▸ (hT_eq ▸ hy₂))
  -- Inductively push `C 0, ..., C (k - 1)` down `T` onto `r₃.surface`:
  have hLoop : ∀ k : ℕ, k ≤ n →
      ∃ C_k : ∀ i : Fin n, SmoothCap4D (b_C i),
        (∀ i, Function.Injective (C_k i).disc.framing) ∧
        Pairwise (fun i₁ i₂ => Disjoint (Set.range (C_k i₁).disc.framing) (Set.range (C_k i₂).disc.framing)) ∧
        (∀ i, Set.range (C_k i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_k i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
        (∀ i : Fin n, i.1 < k →
          Disjoint (Set.range (C_k i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T) ∧
          P1BStep2GoodSurfaceHits orient (C_k i) r₃.surface Φ_emb) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨C, hC_inj, hC_pw, fun _ => subset_union_left, fun _ _ _ hx => hx, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkle
      obtain ⟨C_k, hCk_inj, hCk_pw, hCk_sub, hCk_Z, hCk_done⟩ := ih (Nat.le_of_succ_le hkle)
      let i₀ : Fin n := ⟨k, hkle⟩
      -- Substep 1: Put `C_k i₀` into general position against `T` strictly inside `range (C_k i₀).disc.framing`!
      obtain ⟨C_gp, _, _, _, hCgp_inj, hCgp_sub, _, hCgp_gen, hCgp_good⟩ :=
        fplus_embeddedCap_genPos_with_tower orient hK_obs (C_k i₀) (hCk_inj i₀)
          hW_open hΦ_cd hΦ_inj hΦ_reg T hT_sub (hBdy_disj_T i₀)
      let C_mid : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        if h : i = i₀ then h ▸ C_gp else C_k i
      have hCmid_eq0 : C_mid i₀ = C_gp := by simp [C_mid]
      have hCmid_ne (i : Fin n) (hne : i ≠ i₀) : C_mid i = C_k i := by simp [C_mid, hne]
      have hCmid_sub_Ck (i : Fin n) : Set.range (C_mid i).disc.framing ⊆ Set.range (C_k i).disc.framing := by
        by_cases h : i = i₀
        · subst h; rw [hCmid_eq0]; exact hCgp_sub
        · rw [hCmid_ne i h]
      have hCmid_inj (i : Fin n) : Function.Injective (C_mid i).disc.framing := by
        by_cases h : i = i₀
        · subst h; rw [hCmid_eq0]; exact hCgp_inj
        · rw [hCmid_ne i h]; exact hCk_inj i
      have hCmid_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C_mid i₁).disc.framing) (Set.range (C_mid i₂).disc.framing) :=
        fun i₁ i₂ hne => (hCk_pw hne).mono (hCmid_sub_Ck i₁) (hCmid_sub_Ck i₂)
      -- Substep 2: Push `C_gp` down `T` onto `r₃.surface` fixing `Z_prot ∪ ⋃_{j < k} range (C_k j).core` and `O_keep ⊇ X_k`!
      let K_prev : Set M := ⋃ j : {j : Fin n // j.1 < k}, Set.range (C_k j.1).disc.core
      have hKprev_cpt : IsCompact K_prev :=
        isCompact_iUnion fun j => isCompact_range (C_k j.1).disc.core.continuous
      let Z_ext : Set M := Z_prot ∪ K_prev
      have hZext_disj_act : Disjoint (closure Z_ext) (Φ_emb '' p1bStep2_towerActiveAboveRoot T) := by
        rw [closure_union, hKprev_cpt.isClosed.closure_eq, disjoint_union_left]
        refine ⟨hZ_disj_act, disjoint_iUnion_left.mpr fun j =>
          (hCk_done j.1 j.2).1.mono_right (image_mono hAct_sub)⟩
      let X_ext : Set M := ⋃ j : {j : Fin n // j.1 < k}, (Set.range (C_k j.1).disc.core ∩ Φ_emb '' r₃.surface.image)
      have hXext_fin : X_ext.Finite :=
        Set.finite_iUnion fun j => ((hCk_done j.1 j.2).2.1.image (C_k j.1).disc.core).subset (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)
      have hXext_disj_above : Disjoint X_ext (Φ_emb '' p1bStep2_towerAboveRoot T) :=
        disjoint_iUnion_left.mpr fun j => hReg_disj_above.mono_left (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩
          obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := (hCk_done j.1 j.2).2.2 u huS
          exact ⟨r₃.surface.parametrization x, ⟨x, hx_reg, rfl⟩, hx_eq⟩)
      obtain ⟨Φ, C_pd, O_keep, _, hOk_open, hOk_sub, hΦ_out, hΦ_Zext, hΦ_Ok, _, _, _, hCpd_pt,
          _, _, _, hCpd_disjAbove, hCpd_goodS, _, _, _, _⟩ :=
        p1bStep2_pushDown_tower_to_root orient hW_open hΦ_cd hΦ_inj hΦ_reg T r₃ h₃ hT_eq hT_adm hT_sub
          C_gp hΩ_open hT_Ω hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left)
          (hK_Z.trans subset_union_left) hZext_disj_act hXext_fin hXext_disj_above hCgp_gen hCgp_good
      have hΦ_Zprot : ∀ x ∈ Z_prot, Φ x = x := fun x hx => hΦ_Zext x (Or.inl hx)
      have hΦ_fix_all (i : Fin n) (p : attachingRegion) : Φ ((b_C i).map p) = (b_C i).map p :=
        hΦ_Zprot _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩))
      have hΦ_K_all (i : Fin n) : Disjoint (Φ '' Set.range (C_mid i).disc.framing) K_obs := by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
        have hEq : Φ x = x := Φ.injective (hΦ_Zprot (Φ x) (hK_Z hK))
        exact Set.disjoint_left.mp (C_mid i).disc.disjoint_K hx (hEq ▸ hK)
      let C_next : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        (C_mid i).mapDiffeoRel Φ (hΦ_K_all i) (hΦ_fix_all i)
      have hCnext_fr (i : Fin n) : Set.range (C_next i).disc.framing = Φ '' Set.range (C_mid i).disc.framing :=
        ((C_mid i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).1
      have hCnext_core_pt (i : Fin n) (u : ClosedD2) : (C_next i).disc.core u = Φ ((C_mid i).disc.core u) := rfl
      have hCnext_coreMap (i : Fin n) (u : Euc 2) : discCoreMap4D (C_next i).disc u = Φ (discCoreMap4D (C_mid i).disc u) := rfl
      refine ⟨C_next, fun i => fplus06c2_mapDiffeoRel_injective (C_mid i) (hCmid_inj i) Φ _ _,
        fun i₁ i₂ hne => by
          dsimp only; rw [hCnext_fr i₁, hCnext_fr i₂, Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
          exact Set.disjoint_left.mp (hCmid_pw hne) ha (Φ.injective hEq ▸ hb),
        fun i => ?_, fun i x hxZ hxNext => ?_, fun i hi => ?_⟩
      · rw [hCnext_fr i]
        rintro _ ⟨x, hx, rfl⟩
        by_cases hxΩ : x ∈ Ω_room
        · right
          by_contra hnout
          have h1 : Φ x = x := Φ.injective (hΦ_out (Φ x) hnout)
          exact hnout (h1.symm ▸ hxΩ)
        · rw [hΦ_out x hxΩ]
          exact hCk_sub i (hCmid_sub_Ck i hx)
      · rw [hCnext_fr i] at hxNext
        rcases hxNext with ⟨y, hy, hyEq⟩
        have hyx : y = x := Φ.injective (hyEq.trans (hΦ_Zprot x hxZ).symm)
        exact hCk_Z i x hxZ (hCmid_sub_Ck i (hyx ▸ hy))
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i ≠ i₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
          have hFix_core (u : ClosedD2) : (C_next i).disc.core u = (C_k i).disc.core u := by
            rw [hCnext_core_pt i u, hCmid_ne i hne]
            exact hΦ_Zext _ (Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩⟩))
          have hRange_core : Set.range (C_next i).disc.core = Set.range (C_k i).disc.core := by
            ext y; simp [hFix_core]
          refine ⟨hRange_core ▸ (hCk_done i hlt).1, ?_, fun u hu => ?_⟩
          · have hSetEq : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image} =
                {u : ClosedD2 | (C_k i).disc.core u ∈ Φ_emb '' r₃.surface.image} := by
              ext u; simp [hFix_core]
            rw [hSetEq]; exact (hCk_done i hlt).2.1
          · rw [hFix_core u] at hu
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := (hCk_done i hlt).2.2 u hu
            have hu_Ok : (C_k i).disc.core u ∈ O_keep :=
              hOk_sub (Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩, hu⟩))
            have hev : discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_k i).disc := by
              have h1 : discCoreMap4D (C_next i).disc = fun w => Φ (discCoreMap4D (C_k i).disc w) := by
                funext w; rw [hCnext_coreMap i w, hCmid_ne i hne]
              rw [h1]
              exact p1bStep2_diffeo_ev_eq_at (C_k i) Φ hOk_open hΦ_Ok hu_Ok
            refine ⟨huO, fun v hv => huniq v (by rwa [hFix_core v, hFix_core u] at hv),
              x, hx_reg, hx_eq.trans (hFix_core u).symm, ?_⟩
            rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x hev]
        · have hi_eq : i = i₀ := Fin.ext heq
          subst hi_eq
          have hCoreEq : discCoreMap4D (C_next i₀).disc = discCoreMap4D C_pd.disc := by
            funext u; rw [hCnext_coreMap i₀ u, hCmid_eq0, hCpd_pt u]
          have hCorePt (u : ClosedD2) : (C_next i₀).disc.core u = C_pd.disc.core u := by
            rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreEq]
          have hRangeEq : Set.range (C_next i₀).disc.core = Set.range C_pd.disc.core := by
            ext y; simp [hCorePt]
          refine ⟨hRangeEq ▸ hCpd_disjAbove, ?_, fun u hu => ?_⟩
          · have hSetEq : {u : ClosedD2 | (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image} =
                {u : ClosedD2 | C_pd.disc.core u ∈ Φ_emb '' r₃.surface.image} := by
              ext u; simp [hCorePt]
            rw [hSetEq]; exact hCpd_goodS.1
          · rw [hCorePt u] at hu
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := hCpd_goodS.2 u hu
            refine ⟨huO, fun v hv => huniq v (by rwa [hCorePt v, hCorePt u] at hv),
              x, hx_reg, hx_eq.trans (hCorePt u).symm, ?_⟩
            rwa [hCoreEq]
  obtain ⟨C', hC'_inj, hC'_pw, hC'_sub, hC'_Z, hC'_done⟩ := hLoop n le_rfl
  exact ⟨C', hC'_inj, hC'_pw, hC'_sub, hC'_Z, fun i => (hC'_done i i.2).1, fun i => (hC'_done i i.2).2⟩

end MultiCapTowerPushDown

/-! ## Section 3 — Multi-Cap Surface-to-Patch Sliding (`Stage B`) & Normal-Far Thinning -/

section MultiCapSurfaceSlide

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Two disjoint compact sets in a metric space admit an open neighborhood of the first whose
closure is disjoint from the second. -/
private lemma fplus06c2_exists_open_nhd_closure_disjoint_cpt
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hDisj : Disjoint K₁ K₂) :
    ∃ O : Set M, IsOpen O ∧ K₁ ⊆ O ∧ Disjoint (closure O) K₂ := by
  obtain ⟨ε, hε0, hε_sub⟩ := hK₁.exists_thickening_subset_open hK₂.isClosed.isOpen_compl
    (Set.disjoint_left.mp hDisj)
  let O : Set M := Metric.thickening (ε / 2) K₁
  refine ⟨O, Metric.isOpen_thickening, Metric.self_subset_thickening (half_pos hε0) K₁, ?_⟩
  rw [Set.disjoint_left]
  intro y hyCl hy2
  have hBall_disj : Disjoint (Metric.ball y (ε / 2)) O := by
    rw [Set.disjoint_left]
    intro z hzB hzO
    obtain ⟨x, hx1, hxz⟩ := Metric.mem_thickening_iff.mp hzO
    have hxy : dist y x < ε := calc
      dist y x ≤ dist y z + dist z x := dist_triangle y z x
      _ = dist z y + dist z x := by rw [dist_comm y z]
      _ < ε / 2 + ε / 2 := add_lt_add (Metric.mem_ball.mp hzB) hxz
      _ = ε := add_halves ε
    exact hε_sub (Metric.mem_thickening_iff.mpr ⟨x, hx1, hxy⟩) hy2
  obtain ⟨z, hzO, hzB⟩ := Metric.mem_closure_iff.mp hyCl (ε / 2) (half_pos hε0)
  exact Set.disjoint_left.mp hBall_disj (Metric.mem_ball.mpr (by rw [dist_comm]; exact hzB)) hzO

private lemma fplus06c2_rem2_sub_rem34 (C : HandleSites) :
    C.remainingPlane (closedDisk 2) ⊆ C.remainingPlane (closedDisk (3 / 4)) := by
  intro z hz
  rw [C.remainingPlane_iff] at hz ⊢
  intro p hp hmem
  exact hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma fplus06c2_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma fplus06c2_isOpen_rem2 (C : HandleSites) : IsOpen (C.remainingPlane (closedDisk 2)) := by
  have heq : C.remainingPlane (closedDisk 2) = (⋃ p ∈ C.sites, p.parametrize '' closedDisk 2)ᶜ := by
    ext z; simp only [HandleSites.remainingPlane, mem_compl_iff, mem_iUnion, exists_prop]
  rw [heq]
  exact (C.finite.isCompact_biUnion fun p _ =>
    (isCompact_closedDisk (2 : ℝ)).image p.continuous_parametrize).isClosed.isOpen_compl

/-- Slides a single planar crossing `z₀ → z₁` avoiding guard balls `closedBall (z_g q) r_g` AND
fixing an open neighborhood `O_other` of any compact `K_other` whose intersection with
`Φ_emb '' S.image` lies in `X_forbid`. -/
private lemma fplus06c2_slide_plane_avoiding_compact_and_balls
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {N_g : ℕ} (z_g : Fin N_g → ℂ) {r_g : ℝ} (hrg_pos : 0 < r_g)
    (hB_sub : ∀ q : Fin N_g, closedBall (z_g q) r_g ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hB_pw : Pairwise fun q₁ q₂ : Fin N_g => Disjoint (closedBall (z_g q₁) r_g) (closedBall (z_g q₂) r_g))
    {z₀ z₁ : ℂ}
    (hz₀_ball : z₀ ∈ ball (0 : ℂ) 1) (hz₁_ball : z₁ ∈ ball (0 : ℂ) 1)
    (hz₀_rem : z₀ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₁_rem : z₁ ∈ S.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₀_nB : ∀ q : Fin N_g, z₀ ∉ closedBall (z_g q) r_g)
    (hz₁_nB : ∀ q : Fin N_g, z₁ ∉ closedBall (z_g q) r_g)
    {Ω_room Z_prot O_bdy X_forbid K_other : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hKother_cpt : IsCompact K_other)
    (hKother_S : K_other ∩ Φ_emb '' S.image ⊆ X_forbid)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin N_g, closedBall (z_g q) r_g)))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∈
      range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \
      {Φ_emb (S.parametrization (S.sites.planeInclusion z₀))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) ∉ X_forbid)
    (hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion z₁)) ∉ X_forbid)
    (hGen : P1BStep2GenericCap orient C) :
    let p_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₀))
    let q_pt := Φ_emb (S.parametrization (S.sites.planeInclusion z₁))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X O_other : Set M),
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      IsOpen O_other ∧ K_other ⊆ O_other ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      (∀ x ∈ O_other, Φ x = x) ∧
      Φ p_pt = q_pt ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc 2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image = ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀ (S.sites.planeInclusion z₁) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀ (S.sites.planeInclusion z₀)) := by
  classical
  intro p_pt q_pt
  by_cases hEqz : z₀ = z₁
  · subst hEqz
    refine ⟨SmoothDiffeo4D.refl M, C, univ, univ, isOpen_univ, subset_univ _, isOpen_univ, subset_univ _,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
      by change range C.disc.core = id '' range C.disc.core; simp, fun _ => rfl, ?_, fun _ _ _ => rfl⟩
    ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
    exact ⟨fun hy => by by_cases h : y = p_pt <;> [exact Or.inr h; exact Or.inl ⟨hy, h⟩],
      by rintro (⟨hy, _⟩ | rfl); exact hy; exact hp_mem⟩
  · let D_pl : Set ℂ := ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))
    have hDpl_open : IsOpen D_pl := by
      have hr : IsOpen (S.sites.remainingPlane (closedDisk (3 / 4))) := by
        have heq : S.sites.remainingPlane (closedDisk (3 / 4)) =
            (⋃ p ∈ S.sites.sites, p.parametrize '' closedDisk (3 / 4))ᶜ := by
          ext z; simp only [HandleSites.remainingPlane, mem_compl_iff, mem_iUnion, exists_prop]
        rw [heq]
        exact (S.sites.finite.isCompact_biUnion fun p _ =>
          (isCompact_closedDisk (3 / 4 : ℝ)).image p.continuous_parametrize).isClosed.isOpen_compl
      exact isOpen_ball.inter hr
    let ψ_pl : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.planeInclusion z))
    have hψ_surf : ∀ z ∈ D_pl, S.sites.planeInclusion z ∈ S.sites.surface := fun z hz =>
      (S.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart S.sites hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hψ_inj : InjOn ψ_pl D_pl := fun a ha b hb hEq => by
      have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ (hψ_surf a ha)))
        (hImg_sub (mem_image_of_mem _ (hψ_surf b hb))) hEq
      have h2 := S.embeddingOn_parametrization.injOn (hψ_surf a ha) (hψ_surf b hb) h1
      exact S.sites.diffeoOn_planeInclusion.injOn
        (fplus06c2_rem34_sub_chart S.sites ha.2) (fplus06c2_rem34_sub_chart S.sites hb.2) h2
    let Z_C : Set ℂ := D_pl ∩ ψ_pl ⁻¹' X_forbid
    have hZC_fin : Z_C.Finite :=
      Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
        (hψ_inj.mono inter_subset_left)
    obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_prop⟩ :=
      p1bStep3_sub1E_planarArc_avoiding_sites_and_balls S.sites z_g hrg_pos hB_sub hB_pw hEqz
        hz₀_ball hz₁_ball hz₀_rem hz₁_rem hz₀_nB hz₁_nB hZC_fin (fun h => hp_nX h.2) (fun h => hq_nX h.2)
    let U_pl_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' D_pl
    have hUplE_open : IsOpen U_pl_E := hDpl_open.preimage complexToEuc2CLE_A8.symm.continuous
    let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
    have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
    have hΓ_U : Γ ⊆ U_pl_E := by
      rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩
    obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUplE_open hΓ_U
    let K_pl : Set Euc2 := cthickening ε_k Γ
    have hKpl_cpt : IsCompact K_pl :=
      isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
    obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
      p1bStep2_framedSurface_planeChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hKpl_cpt
        (fun u hu => fplus06c2_rem34_sub_chart S.sites (hεk_sub hu).2)
        (fun u hu => by
          have := mem_ball_zero_iff.mp (hεk_sub hu).1
          rw [complexToEuc2CLE_A8_symm_norm] at this; exact this.le)
    let U_dom : Set Euc2 := thickening ε_k Γ
    have hUdom_open : IsOpen U_dom := isOpen_thickening
    have hUdom_sub : U_dom ⊆ K_pl := thickening_subset_cthickening ε_k Γ
    have hF0_eq (u : Euc2) :
        p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)) = ψ_pl (complexToEuc2CLE_A8.symm u) := by
      simp [p1bStep2_planeChartMap, ψ_pl, FramedSurface.parametrization,
        HandleSites.thickenedBase, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hp_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
      rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
    have hq_eq : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ 1, 0)) = q_pt := by
      rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply]
    -- Build open `O_other ⊇ K_other` with `closure O_other` disjoint from the compact arc `Γ_M`!
    let Γ_M : Set M := (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) '' Γ
    have hΓM_cpt : IsCompact Γ_M := by
      have hc : ContinuousOn (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0))) Γ :=
        hF_cd.continuousOn.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)).continuousOn
          fun u hu => hBox u (hUdom_sub (self_subset_thickening hεk_pos Γ hu)) 0 (by simpa using hr_pos)
      exact hΓ_cpt.image_of_continuousOn hc
    have hKother_disj_ΓM : Disjoint K_other Γ_M := by
      rw [Set.disjoint_left]; rintro _ hyK ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hSmem : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ t, 0)) ∈ Φ_emb '' S.image := by
        rw [hF0_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ (hψ_surf _ ⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩))
      have hxF : p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (γ t, 0)) ∈ X_forbid :=
        hKother_S ⟨hyK, hSmem⟩
      rw [hF0_eq] at hxF
      exact (hγ_prop t ht).2.2.2 ⟨⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩, hxF⟩
    obtain ⟨O_other, hOoth_o, hKoth_O, hClOoth_disj⟩ :=
      fplus06c2_exists_open_nhd_closure_disjoint_cpt hKother_cpt hΓM_cpt hKother_disj_ΓM
    obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z', hΦ_OX, hΦp, _, _, hCo_eq, hCo_pt, hHit,
        _, _, _, _, _, hsign⟩ :=
      p1bStep2_slide_cap_along_arc_in_flatChart (Z_prot := Z_prot ∪ O_other) orient C hr_pos
        hW_o hFW_o hF_cd hinv_cd hleft hright hγ_cd hγ_inj hγ_imm hUdom_open
        (self_subset_thickening hεk_pos Γ) (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
        hΩ_open hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
        hX_fin (hp_eq.symm ▸ hOther_X)
        (fun u hu => by rw [hF0_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ (hψ_surf _ (hεk_sub (hUdom_sub hu)))))
        (fun z hz hm => (hF_zero z hz hm).1)
        (fun t ht => hImg_Ω (by
          rw [hF0_eq]; exact mem_image_of_mem _ (mem_image_of_mem _ (hψ_surf _ ⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩))))
        (fun t ht hcl => by
          rw [closure_union] at hcl
          rcases hcl with hclZ | hclO
          · rw [hF0_eq] at hclZ
            refine Set.disjoint_left.mp hZ_disj_pl hclZ
              (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ ⟨⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩, ?_⟩)))
            intro hB; rcases mem_iUnion.mp hB with ⟨q, hq⟩; exact (hγ_prop t ht).2.2.1 q hq
          · exact Set.disjoint_left.mp hClOoth_disj hclO ⟨γ t, ⟨t, ht, rfl⟩, rfl⟩)
        (fun t ht hx => (hγ_prop t ht).2.2.2 ⟨⟨(hγ_prop t ht).1, (hγ_prop t ht).2.1⟩,
          show ψ_pl (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩)
        (hp_eq.symm ▸ hp_mem) hGen.dp_open hGen.transverse hGen.no_triple
    refine ⟨Φ, C', O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out,
      fun x hx => hΦ_Z' x (Or.inl hx), hΦ_OX, fun x hx => hΦ_Z' x (Or.inr hx),
      hp_eq ▸ hq_eq ▸ hΦp, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit, fun u₀ hu₀ hCu₀ => ?_⟩
    rw [p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (fplus06c2_rem34_sub_chart S.sites hz₁_rem),
      p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb _ u₀ (fplus06c2_rem34_sub_chart S.sites hz₀_rem),
      ← hγ1, ← hγ0]
    exact hsign u₀ hu₀ (hCu₀.trans hp_eq.symm)

set_option maxHeartbeats 1600000 in
/-- Slides a single torus crossing `w₀ ∈ openUnitSquare \ punctureDisk.openDisk` to a clean seam
point `θ ∈ unitCircleSet` while fixing an open neighborhood `O_other` of compact `K_other`
whose intersection with `Φ_emb '' S.image` lies in `X_forbid`. -/
private lemma fplus06c2_slide_torus_to_seam_avoiding_compact
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {p : ScaledDisk} (hp : p ∈ S.sites.sites)
    {w₀ : ℂ} (hw₀_sq : w₀ ∈ openUnitSquare) (hw₀_out : w₀ ∉ punctureDisk.openDisk)
    {Ω_room Z_prot O_bdy X_forbid K_other : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hX_fin : X_forbid.Finite)
    (hKother_cpt : IsCompact K_other)
    (hKother_S : K_other ∩ Φ_emb '' S.image ⊆ X_forbid)
    (hZ_disj_tor : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hp_mem : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ∈
      range C.disc.core ∩ Φ_emb '' S.image)
    (hOther_X : (range C.disc.core ∩ Φ_emb '' S.image) \
      {Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀)))} ⊆ X_forbid)
    (hp_nX : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) ∉ X_forbid)
    (hGen : P1BStep2GenericCap orient C) :
    let p_pt := Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀)))
    ∃ (θ : ℂ) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X O_other : Set M),
      θ ∈ unitCircleSet ∧
      Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∉ X_forbid ∧
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      IsOpen O_other ∧ K_other ⊆ O_other ∧
      (∀ x ∉ Ω_room, Φ x = x) ∧
      (∀ x ∈ Z_prot, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      (∀ x ∈ O_other, Φ x = x) ∧
      Φ p_pt = Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ))) ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc 2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      range C'.disc.core ∩ Φ_emb '' S.image =
        ((range C.disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪
          {Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ)))} ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C.disc u₀ = p_pt →
        p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C'.disc) u₀
            (S.sites.planeInclusion (p.parametrize θ)) =
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (discCoreMap4D C.disc) u₀
            (S.sites.torusInclusion p (torusParam w₀))) := by
  classical
  intro p_pt
  have hOpenSq_open : IsOpen openUnitSquare :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hOpenSq_conv : Convex ℝ openUnitSquare := by
    intro x hx y hy a b ha hb hab
    simp only [openUnitSquare, Set.mem_ofPred_eq, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hx hy ⊢
    have h1 := lt_min hx.1.1 hy.1.1; have h2 := max_lt hx.1.2 hy.1.2
    have h3 := lt_min hx.2.1 hy.2.1; have h4 := max_lt hx.2.2 hy.2.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · nlinarith [min_le_left x.re y.re, min_le_right x.re y.re]
    · nlinarith [le_max_left x.re y.re, le_max_right x.re y.re]
    · nlinarith [min_le_left x.im y.im, min_le_right x.im y.im]
    · nlinarith [le_max_left x.im y.im, le_max_right x.im y.im]
  have hSeam_sq : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp hθ).le.trans (by norm_num))
  have hw₀_rad : (1 / 64 : ℝ) ≤ ‖w₀ - squareCenter‖ := by
    by_contra hlt; push Not at hlt
    apply hw₀_out
    refine ⟨(64 : ℝ) • (w₀ - squareCenter), mem_ball_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]; linarith
    · simp only [ScaledDisk.parametrize, punctureDisk]; rw [smul_smul]; norm_num
  have hw₀_ne : w₀ - squareCenter ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let D_free : Set ℂ := openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)
  have hDfree_open : IsOpen D_free :=
    hOpenSq_open.sdiff ((isCompact_closedDisk _).image punctureDisk.continuous_parametrize).isClosed
  have hDfree_src : ∀ z ∈ D_free, torusParam z ∈ torusChartSource := fun z hz => by
    rintro ⟨q, hq, heq⟩
    have hqe := torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))))
      hz.1 heq
    exact hz.2 ⟨q, hq, hqe⟩
  let ψ_tor : ℂ → M := fun z => Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam z)))
  have hψ_inj : InjOn ψ_tor D_free := fun a ha b hb heq => by
    have ha_s := S.sites.torusInclusion_mem_surface hp (hDfree_src a ha)
    have hb_s := S.sites.torusInclusion_mem_surface hp (hDfree_src b hb)
    have h1 := hΦ_inj (hImg_sub (mem_image_of_mem _ ha_s)) (hImg_sub (mem_image_of_mem _ hb_s)) heq
    have h2 := S.embeddingOn_parametrization.injOn ha_s hb_s h1
    have h3 := (S.sites.diffeoOn_torusInclusion hp).injOn (hDfree_src a ha) (hDfree_src b hb) h2
    exact torusParam_eq_of_interior (openUnitSquare_subset ha.1) hb.1 h3
  have hw₀_Dfree : w₀ ∈ D_free := ⟨hw₀_sq, fun ⟨q, hq, heq⟩ => by
    have h1 : ‖w₀ - squareCenter‖ = (1 / 64 : ℝ) * ‖q‖ := by
      rw [← heq]; simp [ScaledDisk.parametrize, punctureDisk]
    linarith [closedDisk_mem.mp hq]⟩
  let z_dir : ℂ := (‖w₀ - squareCenter‖⁻¹ : ℝ) • (w₀ - squareCenter)
  have hzdir_norm : ‖z_dir‖ = 1 := by
    dsimp [z_dir]; rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  let θ_seq : ℕ → ℂ := fun n => z_dir * Complex.exp (Complex.I * ((1 / (10 * ((n : ℝ) + 1)) : ℝ) : ℂ))
  have hθ_unit (n : ℕ) : θ_seq n ∈ unitCircleSet := by
    rw [mem_unitCircleSet]; dsimp [θ_seq]
    rw [norm_mul, hzdir_norm, one_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hθ_inj : Injective θ_seq := fun n₁ n₂ heq => by
    have hz0 : z_dir ≠ 0 := norm_ne_zero_iff.mp (by rw [hzdir_norm]; norm_num)
    have h1 := mul_left_cancel₀ hz0 heq
    rw [Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨k, hk⟩ := h1
    have him := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero] at him
    have ha1 : (0 : ℝ) < 1 / (10 * ((n₁ : ℝ) + 1)) := by positivity
    have ha2 : (0 : ℝ) < 1 / (10 * ((n₂ : ℝ) + 1)) := by positivity
    have hb1 : 1 / (10 * ((n₁ : ℝ) + 1)) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n₁])
    have hb2 : 1 / (10 * ((n₂ : ℝ) + 1)) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n₂])
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    subst hk0; simp only [Int.cast_zero, zero_mul, add_zero] at him
    have hinv : 10 * ((n₁ : ℝ) + 1) = 10 * ((n₂ : ℝ) + 1) := by
      have := congrArg Inv.inv him; simpa using this
    exact Nat.cast_injective (R := ℝ) (by linarith)
  let Z_C : Set ℂ := D_free ∩ ψ_tor ⁻¹' X_forbid
  have hZC_fin : Z_C.Finite :=
    Set.Finite.of_finite_image (hX_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      (hψ_inj.mono inter_subset_left)
  let Bad_θ : Set ℂ := punctureDisk.parametrize ⁻¹' (Z_C ∪ {w₀})
  have hBad_fin : Bad_θ.Finite := (hZC_fin.union (finite_singleton w₀)).preimage
    punctureDisk.injective_parametrize.injOn
  obtain ⟨_, ⟨n, rfl⟩, hθ_notBad⟩ := (infinite_range_of_injective hθ_inj).exists_notMem_finite hBad_fin
  let θ₀ := θ_seq n
  have hθ₀_unit : θ₀ ∈ unitCircleSet := hθ_unit n
  let w₁ : ℂ := punctureDisk.parametrize θ₀
  have hw₁_sq : w₁ ∈ openUnitSquare := hSeam_sq (mem_image_of_mem _ hθ₀_unit)
  have hw₁_Dfree : w₁ ∈ D_free := ⟨hw₁_sq, fun ⟨q, hq, heq⟩ => by
    have hqe := punctureDisk.injective_parametrize heq
    have : ‖θ₀‖ ≤ 1 / 2 := hqe ▸ closedDisk_mem.mp hq
    linarith [mem_unitCircleSet.mp hθ₀_unit]⟩
  have hw₀₁_ne : w₀ ≠ w₁ := fun h => hθ_notBad (Or.inr h.symm)
  have hseam_eq : S.sites.planeInclusion (p.parametrize θ₀) = S.sites.torusInclusion p (torusParam w₁) :=
    S.sites.circle_identification hp hθ₀_unit
  have hq_nX : Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ₀))) ∉ X_forbid := by
    rw [hseam_eq]; intro hx; exact hθ_notBad (Or.inl ⟨hw₁_Dfree, hx⟩)
  have hSeg_Dfree : segment ℝ w₀ w₁ ⊆ D_free := by
    rintro z ⟨a, b_c, ha, hb, hab, rfl⟩
    refine ⟨hOpenSq_conv hw₀_sq hw₁_sq ha hb hab, ?_⟩
    rintro ⟨q, hq, heq⟩
    have hnorm_q : ‖(a • w₀ + b_c • w₁) - squareCenter‖ ≤ 1 / 128 := by
      rw [← heq]; simp only [ScaledDisk.parametrize, punctureDisk, add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 64)]
      linarith [closedDisk_mem.mp hq]
    have hdiff : (a • w₀ + b_c • w₁) - squareCenter =
        a • (w₀ - squareCenter) + b_c • ((1 / 64 : ℝ) • θ₀) := by
      have : squareCenter = (a + b_c) • squareCenter := by rw [hab, one_smul]
      conv_lhs => rw [this, add_smul]
      simp only [w₁, ScaledDisk.parametrize, punctureDisk, smul_add, smul_sub]; abel
    let α_ang : ℝ := 1 / (10 * ((n : ℝ) + 1))
    have hα_pos : 0 < α_ang := by positivity
    have hα_le : α_ang ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hcos_ge : (7 / 8 : ℝ) ≤ Real.cos α_ang := by
      have h1 := Real.one_sub_sq_div_two_le_cos (x := α_ang); nlinarith
    have hinner_ge : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤
        inner ℝ (w₀ - squareCenter) ((1 / 64 : ℝ) • θ₀) := by
      have hw0_eq : w₀ - squareCenter = ‖w₀ - squareCenter‖ • z_dir := by
        dsimp [z_dir]; rw [← mul_assoc, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne), Complex.ofReal_one, one_mul]
      have hin : inner ℝ z_dir θ₀ = Real.cos α_ang := by
        rw [Complex.inner]
        have hmul : θ₀ * starRingEnd ℂ z_dir =
            (z_dir * starRingEnd ℂ z_dir) * Complex.exp ((α_ang : ℂ) * Complex.I) := by
          dsimp [θ₀, θ_seq, α_ang]; rw [mul_comm Complex.I]; ring
        rw [hmul, Complex.mul_conj', hzdir_norm, Complex.ofReal_one, one_pow,
          one_mul, Complex.exp_mul_I]
        simp [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      rw [hw0_eq, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial, hin]
      nlinarith [hw₀_rad]
    have hnsq : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤ ‖a • (w₀ - squareCenter) + b_c • ((1 / 64 : ℝ) • θ₀)‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, norm_smul,
        Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 64),
        mem_unitCircleSet.mp hθ₀_unit, mul_one, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
      have hsq1 : (1 / 64 : ℝ) ^ 2 ≤ ‖w₀ - squareCenter‖ ^ 2 := by nlinarith [hw₀_rad]
      have hsq2 : (7 / 8 : ℝ) * (1 / 64) ^ 2 ≤ (1 / 64 : ℝ) ^ 2 := by norm_num
      have hcomb : (a + b_c) ^ 2 = 1 := by rw [hab]; norm_num
      nlinarith [sq_nonneg a, sq_nonneg b_c, mul_nonneg ha hb]
    rw [← hdiff] at hnsq
    have hsq_le : ‖(a • w₀ + b_c • w₁) - squareCenter‖ ^ 2 ≤ (1 / 128 : ℝ) ^ 2 := by
      nlinarith [norm_nonneg ((a • w₀ + b_c • w₁) - squareCenter)]
    linarith [hnsq, hsq_le]
  let U_tor_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' D_free
  have hUtorE_open : IsOpen U_tor_E := hDfree_open.preimage complexToEuc2CLE_A8.symm.continuous
  have hSeg_E : segment ℝ (complexToEuc2CLE_A8 w₀) (complexToEuc2CLE_A8 w₁) ⊆ U_tor_E := by
    rintro u ⟨a, b_c, ha, hb, hab, rfl⟩
    change complexToEuc2CLE_A8.symm (a • complexToEuc2CLE_A8 w₀ + b_c • complexToEuc2CLE_A8 w₁) ∈ D_free
    rw [map_add, map_smul, map_smul, complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply]
    exact hSeg_Dfree ⟨a, b_c, ha, hb, hab, rfl⟩
  let Z_E : Set Euc2 := complexToEuc2CLE_A8 '' Z_C
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_U, hγ_Z⟩ :=
    p1bStep2_quadArc_in_open_avoiding_fin hUtorE_open
      (fun h => hw₀₁_ne (complexToEuc2CLE_A8.injective h))
      (fun t ht => hSeg_E ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, rfl⟩)
      (hZC_fin.image _)
      (fun ⟨z, hz, he⟩ => hp_nX (complexToEuc2CLE_A8.injective he ▸ hz.2))
      (fun ⟨z, hz, he⟩ => hθ_notBad (Or.inl (show w₁ ∈ Z_C from complexToEuc2CLE_A8.injective he ▸ hz)))
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUtorE_open hγ_U
  let K_tor : Set Euc2 := cthickening ε_k Γ
  have hKtor_cpt : IsCompact K_tor :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_torusChart S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub hp hKtor_cpt
      (fun u hu => hεk_sub hu)
  let U_dom : Set Euc2 := thickening ε_k Γ
  have hUdom_open : IsOpen U_dom := isOpen_thickening
  have hUdom_sub : U_dom ⊆ K_tor := thickening_subset_cthickening ε_k Γ
  have hF0_eq (u : Euc2) :
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0)) = ψ_tor (complexToEuc2CLE_A8.symm u) := by
    simp [p1bStep2_torusChartMap, ψ_tor, FramedSurface.parametrization]
  have hp_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 0, 0)) = p_pt := by
    rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
  have hq_eq : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ 1, 0)) =
      Φ_emb (S.parametrization (S.sites.planeInclusion (p.parametrize θ₀))) := by
    rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply, hseam_eq]
  -- Build open `O_other ⊇ K_other` with `closure O_other` disjoint from the compact torus arc `Γ_M`!
  let Γ_M : Set M := (fun u => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0))) '' Γ
  have hΓM_cpt : IsCompact Γ_M := by
    have hc : ContinuousOn (fun u => p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (u, 0))) Γ :=
      hF_cd.continuousOn.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)).continuousOn
        fun u hu => hBox u (hUdom_sub (self_subset_thickening hεk_pos Γ hu)) 0 (by simpa using hr_pos)
    exact hΓ_cpt.image_of_continuousOn hc
  have hKother_disj_ΓM : Disjoint K_other Γ_M := by
    rw [Set.disjoint_left]; rintro _ hyK ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    have hSmem : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ t, 0)) ∈ Φ_emb '' S.image := by
      rw [hF0_eq]
      exact mem_image_of_mem _ (mem_image_of_mem _
        (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hγ_U ⟨t, ht, rfl⟩))))
    have hxF : p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (γ t, 0)) ∈ X_forbid :=
      hKother_S ⟨hyK, hSmem⟩
    exact Set.disjoint_left.mp hγ_Z ⟨t, ht, rfl⟩
      ⟨complexToEuc2CLE_A8.symm (γ t),
        ⟨hγ_U ⟨t, ht, rfl⟩, show ψ_tor (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩,
        complexToEuc2CLE_A8.apply_symm_apply _⟩
  obtain ⟨O_other, hOoth_o, hKoth_O, hClOoth_disj⟩ :=
    fplus06c2_exists_open_nhd_closure_disjoint_cpt hKother_cpt hΓM_cpt hKother_disj_ΓM
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z', hΦ_OX, hΦp, _, _, hCo_eq, hCo_pt, hHit,
      _, _, _, _, _, hsign⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart (Z_prot := Z_prot ∪ O_other) orient C hr_pos
      hW_o hFW_o hF_cd hinv_cd hleft hright hγ_cd hγ_inj hγ_imm hUdom_open
      (self_subset_thickening hεk_pos Γ) (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      hΩ_open hO_open hO_bdy (hO_Z.trans subset_union_left) (hK_Z.trans subset_union_left)
      hX_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]
        exact mem_image_of_mem _ (mem_image_of_mem _
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hεk_sub (hUdom_sub hu))))))
      hF_zero
      (fun t ht => hImg_Ω (by
        rw [hF0_eq]
        exact mem_image_of_mem _ (mem_image_of_mem _
          (S.sites.torusInclusion_mem_surface hp (hDfree_src _ (hγ_U ⟨t, ht, rfl⟩))))))
      (fun t ht hcl => by
        rw [closure_union] at hcl
        rcases hcl with hclZ | hclO
        · rw [hF0_eq] at hclZ
          exact Set.disjoint_left.mp hZ_disj_tor hclZ
            (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (hγ_U ⟨t, ht, rfl⟩)))))
        · exact Set.disjoint_left.mp hClOoth_disj hclO ⟨γ t, ⟨t, ht, rfl⟩, rfl⟩)
      (fun t ht hx => Set.disjoint_left.mp hγ_Z ⟨t, ht, rfl⟩
        ⟨complexToEuc2CLE_A8.symm (γ t),
          ⟨hγ_U ⟨t, ht, rfl⟩, show ψ_tor (complexToEuc2CLE_A8.symm (γ t)) ∈ X_forbid by rwa [← hF0_eq]⟩,
          complexToEuc2CLE_A8.apply_symm_apply _⟩)
      (hp_eq.symm ▸ hp_mem) hGen.dp_open hGen.transverse hGen.no_triple
  refine ⟨θ₀, Φ, C', O_X, O_other, hθ₀_unit, hq_nX, hOX_o, hX_OX, hOoth_o, hKoth_O,
    hΦ_out, fun x hx => hΦ_Z' x (Or.inl hx), hΦ_OX, fun x hx => hΦ_Z' x (Or.inr hx),
    hp_eq ▸ hq_eq ▸ hΦp, hCo_eq, hCo_pt, hp_eq ▸ hq_eq ▸ hHit, fun u₀ hu₀ hCu₀ => ?_⟩
  have hCu₀_tor : discCoreMap4D C.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₀, 0)) := by
    rw [hCu₀, ← hp_eq, hγ0]
  have hC'u₀_tor : discCoreMap4D C'.disc u₀ =
      p1bStep2_torusChartMap S Φ_emb p (euc2ProdToEuc4 (complexToEuc2CLE_A8 w₁, 0)) := by
    rw [hCo_pt u₀, hCu₀, ← hp_eq, hΦp, hγ1]
  rw [hseam_eq,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp
      hw₁_Dfree hC'u₀_tor,
    p1bStep2_surfaceOrientedSign4D_torus orient S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub _ u₀ hp
      hw₀_Dfree hCu₀_tor,
    ← hγ1, ← hγ0]
  exact congrArg Neg.neg (hsign u₀ hu₀ (hCu₀.trans hp_eq.symm))

set_option maxHeartbeats 2800000 in
/-- **Multi-Cap Surface-to-Patch Sliding (`fplus_singleHandle_slide_embedded_caps_into_patch`)**:
Given a finite family `C : Fin n → SmoothCap4D (b_C i)` of globally embedded, pairwise
framing-disjoint caps ALREADY in `P1BStep2GoodSurfaceHits` with an embedded OAI `FramedSurface S`,
and an embedded planar patch `(F_patch, z_patch)` on `S` together with disjoint guard balls
`closedBall (z_g q) r_g ⊆ ball 0 1 ∩ S.sites.remainingPlane (closedDisk 2)` (disjoint from
`⋃ i, range (C i).disc.core`), slides ALL finitely many hits of ALL `C i` on `Φ_emb '' S.image`
into distinct 4D-transverse hits `(own k, x_s k, u_s k)` on `F_patch.core '' OpenD2` outside all
guard balls, while preserving global embeddedness, pairwise framing disjointness, exact boundaries
`b_C i`, and fixing `Ω_roomᶜ` and `Z_prot` pointwise! -/
theorem fplus_singleHandle_slide_embedded_caps_into_patch
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    (S : FramedSurface) {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (hImg_sub : S.image ⊆ W_amb)
    {b_F : FramedDiskBoundary M K_obs} (F_patch : CInfFramedDisc b_F) (z_patch : ClosedD2 → ℂ)
    (hF_inj : Function.Injective F_patch.framing)
    (hz_cont : Continuous z_patch) (_hz_inj : Function.Injective z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch x))))
    (hF_transv_of_plane : ∀ (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_patch x →
      manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D orient α (discCoreMap4D F_patch) y x ≠ 0)
    {N_g : ℕ} (z_g : Fin N_g → ℂ) {r_g : ℝ} (hrg_pos : 0 < r_g)
    (hBg_sub : ∀ q : Fin N_g, closedBall (z_g q) r_g ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk 2))
    (hBg_pw : Pairwise fun q₁ q₂ : Fin N_g => Disjoint (closedBall (z_g q₁) r_g) (closedBall (z_g q₂) r_g))
    (x_safe : Euc 2) (hxsafe_open : x_safe ∈ OpenD2)
    (hxsafe_nBg : ∀ q : Fin N_g, z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ ∉ closedBall (z_g q) r_g)
    {n : ℕ} {b_C : Fin n → FramedDiskBoundary M K_obs}
    (C : ∀ i : Fin n, SmoothCap4D (b_C i))
    (hC_inj : ∀ i, Function.Injective (C i).disc.framing)
    (hC_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C i₁).disc.framing) (Set.range (C i₂).disc.framing))
    (hC_good : ∀ i, P1BStep2GoodSurfaceHits orient (C i) S Φ_emb)
    (hC_disj_Bg : ∀ i (q : Fin N_g), Disjoint (Set.range (C i).disc.core)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' closedBall (z_g q) r_g))))
    {Ω_room Z_prot O_bdy : Set M}
    (hΩ_open : IsOpen Ω_room) (hImg_Ω : Φ_emb '' S.image ⊆ Ω_room)
    (hObdy_open : IsOpen O_bdy) (hObdy_sub : ∀ i, Set.range (b_C i).map ⊆ O_bdy)
    (hObdy_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin N_g, closedBall (z_g q) r_g)))))
    (hZ_disj_tor : ∀ p ∈ S.sites.sites, Disjoint (closure Z_prot)
      (Φ_emb '' (S.parametrization '' (S.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))))) :
    ∃ (C' : ∀ i : Fin n, SmoothCap4D (b_C i))
      (m : ℕ) (own : Fin m → Fin n) (x_s : Fin m → ClosedD2) (u_s : Fin m → Euc 2) (r_0 : Fin m → ℝ)
      (hus_open : ∀ k, u_s k ∈ OpenD2),
      (∀ i, Function.Injective (C' i).disc.framing) ∧
      Pairwise (fun i₁ i₂ => Disjoint (Set.range (C' i₁).disc.framing) (Set.range (C' i₂).disc.framing)) ∧
      (∀ i, Set.range (C' i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
      (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C' i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
      (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C' i).disc.core → x ∈ Set.range (C i).disc.core) ∧
      (∀ k, 0 < r_0 k) ∧
      (∀ k, ‖(x_s k : Euc 2)‖ + 6 * r_0 k < 1) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → own k₁ = own k₂ → 6 * r_0 k₁ + 6 * r_0 k₂ < ‖(x_s k₁ : Euc 2) - (x_s k₂ : Euc 2)‖) ∧
      Function.Injective u_s ∧
      (∀ k (q : Fin N_g), z_patch ⟨u_s k, ball_subset_closedBall (hus_open k)⟩ ∉ closedBall (z_g q) r_g) ∧
      (∀ k, (C' (own k)).disc.core (x_s k) = F_patch.extMap (euc2ProdToEuc4 (u_s k, 0))) ∧
      (∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (C' (own k)).disc)
        (fun u : Euc 2 => F_patch.extMap (euc2ProdToEuc4 (u, 0))) (x_s k).1 (u_s k)) ∧
      (∀ (i : Fin n) (x : ClosedD2), (C' i).disc.core x ∈ Φ_emb '' S.image →
        ∃ k : Fin m, own k = i ∧ x = x_s k) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hBg_rem34 (q : Fin N_g) :
      closedBall (z_g q) r_g ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) :=
    (hBg_sub q).trans (inter_subset_inter_right _ (fplus06c2_rem2_sub_rem34 S.sites))
  have hF_in_S (x : ClosedD2) : F_patch.core x ∈ Φ_emb '' S.image := by
    rw [(hz_props x).2]; have hz := (hz_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((S.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz.2))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  -- Enumerate ALL hits across all `i : Fin n`:
  let AllHits : Set (Fin n × ClosedD2) := {p | (C p.1).disc.core p.2 ∈ Φ_emb '' S.image}
  have hAllHits_fin : AllHits.Finite := by
    have hEq : AllHits = ⋃ i : Fin n, (fun u : ClosedD2 => (i, u)) '' {u : ClosedD2 | (C i).disc.core u ∈ Φ_emb '' S.image} := by
      ext ⟨i, u⟩; simp [AllHits]
    rw [hEq]; exact Set.finite_iUnion fun i => (hC_good i).1.image _
  let m : ℕ := hAllHits_fin.toFinset.card
  let eHits : Fin m ≃ hAllHits_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let own : Fin m → Fin n := fun k => (eHits k).1.1
  let x_s : Fin m → ClosedD2 := fun k => (eHits k).1.2
  have hHit_inj : Function.Injective (fun k : Fin m => (own k, x_s k)) := fun k₁ k₂ hEq =>
    eHits.injective (Subtype.ext hEq)
  have hHit_mem (k : Fin m) : (C (own k)).disc.core (x_s k) ∈ Φ_emb '' S.image :=
    hAllHits_fin.mem_toFinset.mp (eHits k).2
  -- Pick `m` distinct clean target points `x_t k ∈ OpenD2` on `F_patch` outside all guard balls and existing `C i` hits!
  have hxt_ex : ∃ x_t : Fin m → ClosedD2,
      Function.Injective x_t ∧
      (∀ k : Fin m, (x_t k : Euc 2) ∈ OpenD2) ∧
      (∀ k : Fin m, ∀ q : Fin N_g, z_patch (x_t k) ∉ closedBall (z_g q) r_g) ∧
      (∀ k : Fin m, ∀ i : Fin n, F_patch.core (x_t k) ∉ Set.range (C i).disc.core) := by
    let B_cl : Set ℂ := ⋃ q : Fin N_g, closedBall (z_g q) r_g
    have hBcl_cl : IsClosed B_cl := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
    have hxs_in : (⟨x_safe, ball_subset_closedBall hxsafe_open⟩ : ClosedD2) ∈
        {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∩ z_patch ⁻¹' B_clᶜ := by
      refine ⟨hxsafe_open, fun h => ?_⟩
      rcases mem_iUnion.mp h with ⟨q, hq⟩; exact hxsafe_nBg q hq
    have hO_xs : IsOpen ({u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∩ z_patch ⁻¹' B_clᶜ) :=
      (isOpen_ball.preimage continuous_subtype_val).inter (hBcl_cl.isOpen_compl.preimage hz_cont)
    obtain ⟨δ_s, hδs_pos, hBδs⟩ := Metric.isOpen_iff.mp hO_xs ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ hxs_in
    let S_pts : Set ClosedD2 := {u : ClosedD2 | dist u.1 x_safe < δ_s}
    have hSpts_inf : S_pts.Infinite := by
      let r_l : ℝ := min (δ_s / 2) ((1 - ‖x_safe‖) / 2)
      have hrl_pos : 0 < r_l := lt_min (by positivity) (by have := mem_ball_zero_iff.mp hxsafe_open; linarith)
      let g_l : Ioo (0 : ℝ) r_l → ClosedD2 := fun t => ⟨x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by
          have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
            rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
          calc ‖x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]‖
              ≤ ‖x_safe‖ + t.1 * 1 := by
                simpa [norm_smul, Real.norm_of_nonneg t.2.1.le, hn1] using norm_add_le x_safe (t.1 • WithLp.toLp 2 ![(1 : ℝ), 0])
            _ ≤ 1 := by have := min_le_right (δ_s / 2) ((1 - ‖x_safe‖) / 2); linarith [t.2.2, mem_ball_zero_iff.mp hxsafe_open])⟩
      have hgl_inj : Function.Injective g_l := fun a b hEq => Subtype.ext (by
        have h1 := congrArg (fun u : ClosedD2 => (u.1 - x_safe) 0) hEq
        simpa [g_l] using h1)
      have hgl_sub : Set.range g_l ⊆ S_pts := by
        rintro _ ⟨t, rfl⟩
        change dist (x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]) x_safe < δ_s
        have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, hn1, mul_one]
        exact t.2.2.trans_le ((min_le_left _ _).trans (by linarith))
      have _ : Infinite (Ioo (0 : ℝ) r_l) := (Ioo_infinite hrl_pos).to_subtype
      exact (Set.infinite_range_of_injective hgl_inj).mono hgl_sub
    let Bad_u : Set ClosedD2 := F_patch.core ⁻¹' (⋃ i : Fin n, Set.range (C i).disc.core ∩ Φ_emb '' S.image)
    have hBad_fin : Bad_u.Finite := by
      have hFc_inj : Function.Injective F_patch.core := fun a b hEq => (Prod.mk.inj (hF_inj hEq)).1
      refine (Set.finite_iUnion fun i => ((hC_good i).1.image (C i).disc.core).subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hFc_inj.injOn
    obtain ⟨T_fin, hT_sub, hT_card⟩ := (hSpts_inf.sdiff hBad_fin).exists_subset_card_eq m
    let eT : Fin m ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    refine ⟨fun k => (eT k).1, fun k₁ k₂ hEq => eT.injective (Subtype.ext hEq),
      fun k => (hBδs (hT_sub (eT k).2).1).1,
      fun k q hm => (hBδs (hT_sub (eT k).2).1).2 (mem_iUnion.mpr ⟨q, hm⟩),
      fun k i hmem => (hT_sub (eT k).2).2 (mem_iUnion.mpr ⟨i, hmem, hF_in_S (eT k).1⟩)⟩
  obtain ⟨x_t, hxt_inj, hxt_open, hxt_nBg, hxt_nC⟩ := hxt_ex
  -- Slide hits `0, 1, ..., m - 1` one by one into `F_patch.core (x_t k)`:
  have hSlideLoop : ∀ s : ℕ, s ≤ m →
      ∃ C_s : ∀ i : Fin n, SmoothCap4D (b_C i),
        (∀ i, Function.Injective (C_s i).disc.framing) ∧
        Pairwise (fun i₁ i₂ => Disjoint (Set.range (C_s i₁).disc.framing) (Set.range (C_s i₂).disc.framing)) ∧
        (∀ i, Set.range (C_s i).disc.framing ⊆ Set.range (C i).disc.framing ∪ Ω_room) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_s i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_s i).disc.core → x ∈ Set.range (C i).disc.core) ∧
        (∀ i, P1BStep2GoodSurfaceHits orient (C_s i) S Φ_emb) ∧
        (∀ i (q : Fin N_g), Disjoint (Set.range (C_s i).disc.core)
          (Φ_emb '' (S.parametrization '' (S.sites.planeInclusion '' closedBall (z_g q) r_g)))) ∧
        (∀ (i : Fin n) (u : ClosedD2), (C_s i).disc.core u ∈ Φ_emb '' S.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k) ∧
        (∀ k : Fin m, k.1 < s →
          (C_s (own k)).disc.core (x_s k) = F_patch.core (x_t k) ∧
          manifoldTransverseSign4D orient (discCoreMap4D (C_s (own k)).disc) (discCoreMap4D F_patch)
            (x_s k).1 (x_t k).1 ≠ 0) ∧
        (∀ k : Fin m, s ≤ k.1 → ∀ i : Fin n, F_patch.core (x_t k) ∉ Set.range (C_s i).disc.core) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨C, hC_inj, hC_pw, fun _ => subset_union_left, fun _ _ _ hx => hx, fun _ _ _ hx => hx,
        hC_good, hC_disj_Bg, fun i u => ⟨fun hu => ?_, ?_⟩,
        fun _ hk => (Nat.not_lt_zero _ hk).elim, fun k _ i => hxt_nC k i⟩
      · let k : Fin m := eHits.symm ⟨(i, u), hAllHits_fin.mem_toFinset.mpr hu⟩
        refine ⟨k, ?_, ?_⟩
        · simp [k, own]
        · simp [k, x_s]
      · rintro ⟨k, rfl, rfl⟩; exact hHit_mem k
    | succ s ih =>
      intro hsle
      obtain ⟨C_s, hCs_inj, hCs_pw, hCs_sub, hCs_Zf, hCs_Zc, hCs_good, hCs_Bg, hCs_hits, hCs_done, hCs_free⟩ :=
        ih (Nat.le_of_succ_le hsle)
      let k₀ : Fin m := ⟨s, hsle⟩
      let i₀ : Fin n := own k₀
      let p_pt : M := (C_s i₀).disc.core (x_s k₀)
      let q_pt : M := F_patch.core (x_t k₀)
      have hp_S : p_pt ∈ Φ_emb '' S.image := (hCs_hits i₀ (x_s k₀)).mpr ⟨k₀, rfl, rfl⟩
      obtain ⟨_, _, x₀, hx₀_reg, hx₀_eq, hx₀_sgn⟩ := (hCs_good i₀).2 (x_s k₀) hp_S
      have hq_eq : q_pt = Φ_emb (S.parametrization (S.sites.planeInclusion (z_patch (x_t k₀)))) := (hz_props (x_t k₀)).2
      let K_other : Set M := ⋃ j : {j : Fin n // j ≠ i₀}, Set.range (C_s j.1).disc.core
      have hKoth_cpt : IsCompact K_other :=
        isCompact_iUnion fun j => isCompact_range (C_s j.1).disc.core.continuous
      let X_forb : Set M := (⋃ j : Fin n, Set.range (C_s j).disc.core ∩ Φ_emb '' S.image) \ {p_pt}
      have hXforb_fin : X_forb.Finite :=
        (Set.finite_iUnion fun j => ((hCs_good j).1.image (C_s j).disc.core).subset (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hKoth_S : K_other ∩ Φ_emb '' S.image ⊆ X_forb := by
        rintro y ⟨hyK, hyS⟩
        rcases Set.mem_iUnion.mp hyK with ⟨⟨j, hjne⟩, hyC⟩
        refine ⟨Set.mem_iUnion.mpr ⟨j, hyC, hyS⟩, fun hEq => ?_⟩
        exact Set.disjoint_left.mp (hCs_pw hjne) ((C_s j).disc.range_core_subset hyC)
          ((C_s i₀).disc.range_core_subset (hEq ▸ ⟨x_s k₀, rfl⟩))
      have hOther_X : (Set.range (C_s i₀).disc.core ∩ Φ_emb '' S.image) \ {p_pt} ⊆ X_forb := by
        rintro y ⟨hy, hne⟩; exact ⟨Set.mem_iUnion.mpr ⟨i₀, hy⟩, hne⟩
      have hp_nX : p_pt ∉ X_forb := fun h => h.2 rfl
      have hq_nX : q_pt ∉ X_forb := fun h => by
        rcases Set.mem_iUnion.mp h.1 with ⟨j, hjC, _⟩
        exact hCs_free k₀ le_rfl j hjC
      -- Produce the single-hit (or 2-step torus→seam→plane) slide diffeomorphism `Φ`:
      have hStep_ex : ∃ (Φ : SmoothDiffeo4D M) (O_X O_other : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          IsOpen O_other ∧ K_other ⊆ O_other ∧
          (∀ x ∉ Ω_room, Φ x = x) ∧
          (∀ x ∈ Z_prot, Φ x = x) ∧
          (∀ x ∈ O_X, Φ x = x) ∧
          (∀ x ∈ O_other, Φ x = x) ∧
          Φ p_pt = q_pt ∧
          (Φ '' Set.range (C_s i₀).disc.core) ∩ Φ_emb '' S.image =
            ((Set.range (C_s i₀).disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} ∧
          p1bStep2_surfaceOrientedSign4D orient S Φ_emb (fun u => Φ (discCoreMap4D (C_s i₀).disc u))
            (x_s k₀).1 (S.sites.planeInclusion (z_patch (x_t k₀))) ≠ 0 := by
        have hGen_i0 : P1BStep2GenericCap orient (C_s i₀) :=
          fplus06c2_genericCap_of_injective orient (C_s i₀) (hCs_inj i₀)
        have hC_pt : discCoreMap4D (C_s i₀).disc (x_s k₀).1 = p_pt := discCoreMap4D_eq_core _ _
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)),
            S.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, hz₀_eq⟩ := hpl
          have hz₀_nBg : ∀ q : Fin N_g, z₀ ∉ closedBall (z_g q) r_g := fun q hm =>
            Set.disjoint_left.mp (hCs_Bg i₀ q) ⟨x_s k₀, rfl⟩
              ⟨S.parametrization x₀, ⟨S.sites.planeInclusion z₀, ⟨z₀, hm, rfl⟩, hz₀_eq.symm ▸ rfl⟩, hx₀_eq⟩
          have hp_z0 : Φ_emb (S.parametrization (S.sites.planeInclusion z₀)) = p_pt := by
            rw [hz₀_eq, hx₀_eq]
          obtain ⟨Φ, C_1, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
              hΦp, hCo_eq, hCo_pt, hHit, hsign⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient (C_s i₀) S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrg_pos hBg_rem34 hBg_pw hz₀_b (hz_props (x_t k₀)).1.1 hz₀_r
              (fplus06c2_rem2_sub_rem34 S.sites (hz_props (x_t k₀)).1.2) hz₀_nBg (hxt_nBg k₀)
              hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) hObdy_Z hK_Z hXforb_fin hKoth_cpt hKoth_S
              hZ_disj_pl (hp_z0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩) (hp_z0.symm ▸ hOther_X)
              (hp_z0.symm ▸ hp_nX) (hq_eq ▸ hq_nX) hGen_i0
          refine ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
            by rwa [hp_z0, ← hq_eq] at hΦp, by rw [← hCo_eq, hHit, hp_z0, ← hq_eq], ?_⟩
          have hs := hsign (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_z0.symm)
          rw [show (fun u => Φ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C_1.disc from (funext hCo_pt).symm,
            hs, hz₀_eq]
          exact hx₀_sgn
        · -- Torus → seam → plane!
          have htor : ∃ p ∈ S.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              S.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases S.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (S.sites.planeInclusion_mem_interior_iff (S.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [S.sites.remainingPlane_iff]; intro q hq hm
                linarith [S.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes :=
                (S.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              have ht_mem : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_mem
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, hw₀_eq⟩ := htor
          have hp_w0 : Φ_emb (S.parametrization (S.sites.torusInclusion p (torusParam w₀))) = p_pt := by
            rw [hw₀_eq, hx₀_eq]
          have hpq_ne : p_pt ≠ q_pt := fun hEq => hCs_free k₀ le_rfl i₀ (by change q_pt ∈ _; rw [← hEq]; exact ⟨x_s k₀, rfl⟩)
          obtain ⟨θ₀, Φ₁, C₁, O_X1, O_o1, hθ₀_u, hmid_nX1, hOX1_o, hX1_OX1, hOo1_o, hKo1_O,
              hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁_Oo1, hΦ₁p, hCo₁, hCo₁_pt, hHit₁, hsign₁⟩ :=
            fplus06c2_slide_torus_to_seam_avoiding_compact orient (C_s i₀) S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              hp hw₀.1 hw₀.2 hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) hObdy_Z hK_Z
              (hXforb_fin.union (finite_singleton q_pt)) hKoth_cpt (hKoth_S.trans subset_union_left)
              (hZ_disj_tor p hp) (hp_w0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩)
              (hp_w0.symm ▸ hOther_X.trans subset_union_left)
              (hp_w0.symm ▸ fun h => h.elim hp_nX hpq_ne) hGen_i0
          let z_mid : ℂ := p.parametrize θ₀
          let mid_pt : M := Φ_emb (S.parametrization (S.sites.planeInclusion z_mid))
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (S.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_u)))
          have hzmid_r : z_mid ∈ S.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := S.sites.circle_mem_puncturedDisk hp hθ₀_u
            rw [S.sites.remainingPlane_iff]; intro q hq hm
            linarith [S.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          have hzmid_nBg : ∀ q : Fin N_g, z_mid ∉ closedBall (z_g q) r_g := fun q hm => by
            have hr2 := (hBg_sub q hm).2
            exact S.sites.remainingPlane_iff.mp hr2 p hp (by
              rw [ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (by rw [mem_unitCircleSet.mp hθ₀_u]; norm_num))
          have hOther₁ : (Set.range C₁.disc.core ∩ Φ_emb '' S.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · exact hOther_X (hp_w0 ▸ hy)
            · exact (hne rfl).elim
          have hGen₁ : P1BStep2GenericCap orient C₁ := by
            have hC1_core_inj : Function.Injective C₁.disc.core := fun u v hEq => by
              have h1 : Φ₁ ((C_s i₀).disc.core u) = Φ₁ ((C_s i₀).disc.core v) := by
                have hpt (a : ClosedD2) : C₁.disc.core a = Φ₁ ((C_s i₀).disc.core a) := by
                  rw [← discCoreMap4D_eq_core C₁.disc a, hCo₁_pt a.1, discCoreMap4D_eq_core]
                rw [← hpt u, ← hpt v]; exact hEq
              exact congrArg Prod.fst (hCs_inj i₀ (Φ₁.injective h1))
            refine ⟨fun u hu v hv hne hEq => ?_, fun u hu v hv hne hEq => ?_, fun u hu v hv _ _ h12 _ => ?_, ?_⟩
            · exfalso
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ := by
                rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
              exact hne (congrArg Subtype.val (hC1_core_inj h1))
            · exfalso
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ := by
                rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
              exact hne (congrArg Subtype.val (hC1_core_inj h1))
            · left
              have h1 : C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ := by
                rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h12
              exact congrArg Subtype.val (hC1_core_inj h1)
            · suffices hE : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2} = ∅ by
                rw [hE]; exact finite_empty
              ext q; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
              intro hne hEq; exact hne (hC1_core_inj hEq)
          obtain ⟨Φ₂, C₂, O_X2, O_o2, hOX2_o, hX2_OX2, hOo2_o, hKo2_O,
              hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂_Oo2, hΦ₂p, hCo₂, hCo₂_pt, hHit₂, hsign₂⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient C₁ S hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrg_pos hBg_rem34 hBg_pw hzmid_b (hz_props (x_t k₀)).1.1 hzmid_r
              (fplus06c2_rem2_sub_rem34 S.sites (hz_props (x_t k₀)).1.2) hzmid_nBg (hxt_nBg k₀)
              hΩ_open hImg_Ω hObdy_open (hObdy_sub i₀) hObdy_Z hK_Z hXforb_fin hKoth_cpt hKoth_S
              hZ_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hq_eq ▸ hq_nX) hGen₁
          refine ⟨Φ₁.trans Φ₂, O_X1 ∩ O_X2, O_o1 ∩ O_o2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX2_OX2,
            hOo1_o.inter hOo2_o, subset_inter hKo1_O hKo2_O,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Oo1 x hx.1, hΦ₂_Oo2 x hx.2],
            by change Φ₂ (Φ₁ p_pt) = q_pt; rw [← hp_w0, hΦ₁p, hΦ₂p, ← hq_eq], ?_, ?_⟩
          · have hIm : (Φ₁.trans Φ₂) '' Set.range (C_s i₀).disc.core = Set.range C₂.disc.core := by
              rw [hCo₂, hCo₁, ← image_comp]; rfl
            rw [hIm, hHit₂, hHit₁, hp_w0, ← hq_eq]
            ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · exact Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (h ▸ hOther_X ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · have hC2_eq : (fun u => (Φ₁.trans Φ₂) (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc := by
              funext u; change Φ₂ (Φ₁ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc u
              rw [hCo₂_pt u, hCo₁_pt u]
            have hC1_pt : discCoreMap4D C₁.disc (x_s k₀).1 = mid_pt := by
              rw [hCo₁_pt, hC_pt, ← hp_w0, hΦ₁p]
            rw [hC2_eq, hsign₂ (x_s k₀).1 (x_s k₀).2 hC1_pt,
              hsign₁ (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_w0.symm), hw₀_eq]
            exact hx₀_sgn
      obtain ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
          hΦp, hHit_i0, hSgn_i0⟩ := hStep_ex
      have hΦ_fix_all (i : Fin n) (p : attachingRegion) : Φ ((b_C i).map p) = (b_C i).map p :=
        hΦ_Z _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩))
      have hΦ_K_all (i : Fin n) : Disjoint (Φ '' Set.range (C_s i).disc.framing) K_obs := by
        rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
        have hEq : Φ x = x := Φ.injective (hΦ_Z (Φ x) (hK_Z hK))
        exact Set.disjoint_left.mp (C_s i).disc.disjoint_K hx (hEq ▸ hK)
      let C_next : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i =>
        (C_s i).mapDiffeoRel Φ (hΦ_K_all i) (hΦ_fix_all i)
      have hCnext_fr (i : Fin n) : Set.range (C_next i).disc.framing = Φ '' Set.range (C_s i).disc.framing :=
        ((C_s i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).1
      have hCnext_core (i : Fin n) : Set.range (C_next i).disc.core = Φ '' Set.range (C_s i).disc.core :=
        ((C_s i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).2
      have hCnext_core_pt (i : Fin n) (u : ClosedD2) : (C_next i).disc.core u = Φ ((C_s i).disc.core u) := rfl
      have hCnext_other_core (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          (C_next i).disc.core u = (C_s i).disc.core u :=
        hΦ_Ooth _ (hKoth_O (Set.mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_other_ev (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i).disc :=
        p1bStep2_diffeo_ev_eq_at (C_s i) Φ hOoth_o hΦ_Ooth (hKoth_O (Set.mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_i0_other_pt (u : ClosedD2) (hu_ne : u ≠ x_s k₀) (huS : (C_s i₀).disc.core u ∈ Φ_emb '' S.image) :
          (C_next i₀).disc.core u = (C_s i₀).disc.core u ∧
          discCoreMap4D (C_next i₀).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i₀).disc := by
        have hne_pt : (C_s i₀).disc.core u ≠ p_pt := fun hEq =>
          hu_ne (congrArg Prod.fst (hCs_inj i₀ hEq))
        have hmemX : (C_s i₀).disc.core u ∈ O_X := hX_OX (hOther_X ⟨⟨⟨u, rfl⟩, huS⟩, hne_pt⟩)
        exact ⟨hΦ_OX _ hmemX, p1bStep2_diffeo_ev_eq_at (C_s i₀) Φ hOX_o hΦ_OX hmemX⟩
      have hCnext_hits : ∀ (i : Fin n) (u : ClosedD2),
          (C_next i).disc.core u ∈ Φ_emb '' S.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k := by
        intro i u
        by_cases hi : i = i₀
        · subst hi
          constructor
          · intro huS
            have hm : (C_next i₀).disc.core u ∈ ((Set.range (C_s i₀).disc.core ∩ Φ_emb '' S.image) \ {p_pt}) ∪ {q_pt} := by
              rw [← hHit_i0, ← hCnext_core i₀]; exact ⟨⟨u, rfl⟩, huS⟩
            rcases hm with ⟨⟨⟨v, hvEq⟩, hvS⟩, hv_ne⟩ | hEq_q
            · have hvS' : (C_s i₀).disc.core v ∈ Φ_emb '' S.image := hvEq.symm ▸ hvS
              have hv_eq : Φ ((C_s i₀).disc.core v) = (C_s i₀).disc.core v :=
                hΦ_OX _ (hX_OX (hOther_X ⟨⟨⟨v, rfl⟩, hvS'⟩, hvEq.symm ▸ hv_ne⟩))
              have huv : u = v := congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hvEq.symm.trans hv_eq.symm)))
              exact (hCs_hits i₀ u).mp (huv ▸ hvS')
            · have hu0 : u = x_s k₀ :=
                congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hEq_q.trans hΦp.symm)))
              exact ⟨k₀, rfl, hu0⟩
          · rintro ⟨k, hk_own, rfl⟩
            by_cases hk : k = k₀
            · subst hk; rw [hCnext_core_pt i₀ (x_s k₀), hΦp]; exact hF_in_S (x_t k₀)
            · have hu_ne : x_s k ≠ x_s k₀ := fun h => hk (hHit_inj (Prod.ext hk_own h))
              have huS : (C_s i₀).disc.core (x_s k) ∈ Φ_emb '' S.image := (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
              rw [(hCnext_i0_other_pt (x_s k) hu_ne huS).1]; exact huS
        · rw [hCnext_other_core i hi u]; exact hCs_hits i u
      refine ⟨C_next, fun i => fplus06c2_mapDiffeoRel_injective (C_s i) (hCs_inj i) Φ _ _,
        fun i₁ i₂ hne => by
          dsimp only; rw [hCnext_fr i₁, hCnext_fr i₂, Set.disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩
          exact Set.disjoint_left.mp (hCs_pw hne) ha (Φ.injective hEq ▸ hb),
        fun i => ?_, fun i x hxZ hxN => ?_, fun i x hxZ hxN => ?_, fun i => ?_, fun i q => ?_,
        hCnext_hits, fun k hk => ?_, fun k hk i hmem => ?_⟩
      · rw [hCnext_fr i]; rintro _ ⟨x, hx, rfl⟩
        by_cases hxΩ : x ∈ Ω_room
        · right; by_contra hnout
          exact hnout ((Φ.injective (hΦ_out (Φ x) hnout)).symm ▸ hxΩ)
        · rw [hΦ_out x hxΩ]; exact hCs_sub i hx
      · rw [hCnext_fr i] at hxN; rcases hxN with ⟨y, hy, hyEq⟩
        exact hCs_Zf i x hxZ ((Φ.injective (hyEq.trans (hΦ_Z x hxZ).symm)) ▸ hy)
      · rw [hCnext_core i] at hxN; rcases hxN with ⟨y, hy, hyEq⟩
        exact hCs_Zc i x hxZ ((Φ.injective (hyEq.trans (hΦ_Z x hxZ).symm)) ▸ hy)
      · -- `P1BStep2GoodSurfaceHits orient (C_next i) S Φ_emb`:
        have hFin : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' S.image}.Finite := by
          have hSub : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' S.image} ⊆ Set.range x_s := by
            intro u hu; rcases (hCnext_hits i u).mp hu with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
          exact (Set.finite_range x_s).subset hSub
        refine ⟨hFin, fun u hu => ?_⟩
        by_cases hi : i = i₀
        · subst hi
          by_cases hu0 : u = x_s k₀
          · subst hu0
            have hzt_reg : S.sites.planeInclusion (z_patch (x_t k₀)) ∈ S.sites.regularInterior := by
              have hz := (hz_props (x_t k₀)).1
              have hsrc := fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz.2)
              exact (S.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp hz.1)
            refine ⟨((hCs_good i₀).2 (x_s k₀) hp_S).1,
              fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)),
              S.sites.planeInclusion (z_patch (x_t k₀)), hzt_reg,
              hq_eq.symm.trans (hΦp.symm), hSgn_i0⟩
          · have huS : (C_s i₀).disc.core u ∈ Φ_emb '' S.image := by
              rcases (hCnext_hits i₀ u).mp hu with ⟨k, hk_own, rfl⟩
              exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i₀).2 u huS
            have hloc := hCnext_i0_other_pt u hu0 huS
            refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)),
              x, hx_reg, hx_eq.trans hloc.1.symm, ?_⟩
            rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb x hloc.2]
        · have huS : (C_s i).disc.core u ∈ Φ_emb '' S.image := by rwa [← hCnext_other_core i hi u]
          obtain ⟨huO, _, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i).2 u huS
          refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i (Φ.injective hv)),
            x, hx_reg, hx_eq.trans (hCnext_other_core i hi u).symm, ?_⟩
          rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient S Φ_emb x (hCnext_other_ev i hi u)]
      · -- `Disjoint (range (C_next i).core) (Φ_emb '' ... closedBall (z_g q) r_g)`:
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        by_cases hi : i = i₀
        · subst hi
          have hz_surf : S.sites.planeInclusion z ∈ S.sites.surface :=
            (S.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart S.sites (hBg_rem34 q hzB).2)).mpr
              (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub q hzB).1).le)
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' S.image :=
            hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ hz_surf)
          by_cases hu0 : u = x_s k₀
          · subst hu0
            rw [hCnext_core_pt i₀ (x_s k₀), hΦp, hq_eq] at hEq
            have hz_t := (hz_props (x_t k₀)).1
            have hzt_s : S.sites.planeInclusion (z_patch (x_t k₀)) ∈ S.sites.surface :=
              (S.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz_t.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz_t.1).le)
            have hzz := S.sites.diffeoOn_planeInclusion.injOn
              (fplus06c2_rem34_sub_chart S.sites (hBg_rem34 q hzB).2)
              (fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites hz_t.2))
              (S.embeddingOn_parametrization.injOn hz_surf hzt_s
                (hΦ_inj (hImg_sub (mem_image_of_mem _ hz_surf)) (hImg_sub (mem_image_of_mem _ hzt_s)) hEq))
            exact hxt_nBg k₀ q (hzz ▸ hzB)
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' S.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k, hk_own, rfl⟩
              exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at hEq
            exact Set.disjoint_left.mp (hCs_Bg i₀ q) ⟨u, rfl⟩
              ⟨S.parametrization (S.sites.planeInclusion z), ⟨S.sites.planeInclusion z, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        · rw [hCnext_other_core i hi u] at hEq
          exact Set.disjoint_left.mp (hCs_Bg i q) ⟨u, rfl⟩
            ⟨S.parametrization (S.sites.planeInclusion z), ⟨S.sites.planeInclusion z, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
      · -- All `k < s + 1` are now positioned on `F_patch.core (x_t k)` and transverse!
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
          obtain ⟨hOld_eq, hOld_sgn⟩ := hCs_done k hlt
          by_cases hown : own k = i₀
          · have hxs_ne : x_s k ≠ x_s k₀ := fun h => hk_ne (hHit_inj (Prod.ext hown h))
            have hloc := hCnext_i0_other_pt (x_s k) hxs_ne
              (by rw [← hown]; exact (hCs_hits (own k) (x_s k)).mpr ⟨k, rfl, rfl⟩)
            have hEq_k : (C_next (own k)).disc.core (x_s k) = F_patch.core (x_t k) := by
              rw [hown, hloc.1, ← hown]; exact hOld_eq
            have hev_k : discCoreMap4D (C_next (own k)).disc =ᶠ[𝓝 (x_s k).1] discCoreMap4D (C_s (own k)).disc := by
              rw [hown]; exact hloc.2
            refine ⟨hEq_k, ?_⟩
            rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient hev_k EventuallyEq.rfl]; exact hOld_sgn
          · refine ⟨by rw [hCnext_other_core (own k) hown (x_s k)]; exact hOld_eq, ?_⟩
            rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient (hCnext_other_ev (own k) hown (x_s k)) EventuallyEq.rfl]
            exact hOld_sgn
        · have hk_eq : k = k₀ := Fin.ext heq
          subst hk_eq
          have hEq_k0 : (C_next i₀).disc.core (x_s k₀) = q_pt := hΦp
          have hEq_map : discCoreMap4D (C_next i₀).disc (x_s k₀).1 = discCoreMap4D F_patch (x_t k₀).1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq_k0
          refine ⟨hEq_k0, hF_transv_of_plane (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 (x_t k₀).1 (hxt_open k₀) hEq_map ?_⟩
          have hsrc := fplus06c2_rem34_sub_chart S.sites (fplus06c2_rem2_sub_rem34 S.sites (hz_props (x_t k₀)).1.2)
          rw [← p1bStep2_surfaceOrientedSign4D_plane orient S Φ_emb (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 hsrc]
          exact hSgn_i0
      · -- All `k ≥ s + 1` still have `F_patch.core (x_t k) ∉ range (C_next i).disc.core`!
        have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hk) (congrArg Fin.val h.symm)
        rcases hmem with ⟨u, huEq⟩
        by_cases hi : i = i₀
        · subst hi
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' S.image := huEq.symm ▸ hF_in_S (x_t k)
          by_cases hu0 : u = x_s k₀
          · subst hu0
            rw [hCnext_core_pt i₀ (x_s k₀), hΦp] at huEq
            exact hk_ne (hxt_inj (congrArg Prod.fst (hF_inj huEq.symm)))
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' S.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k', hk'_own, rfl⟩
              exact (hCs_hits i₀ (x_s k')).mpr ⟨k', hk'_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at huEq
            exact hCs_free k (Nat.le_of_succ_le hk) i₀ ⟨u, huEq⟩
        · rw [hCnext_other_core i hi u] at huEq
          exact hCs_free k (Nat.le_of_succ_le hk) i ⟨u, huEq⟩
  obtain ⟨C', hC'_inj, hC'_pw, hC'_sub, hC'_Zf, hC'_Zc, hC'_good, _, hC'_hits, hC'_done, _⟩ :=
    hSlideLoop m le_rfl
  -- Choose uniform small positive radii `r_0 : Fin m → ℝ` separating all `x_s k` and keeping `‖x_s k‖ + 6 * r_0 k < 1`!
  have hr0_ex : ∀ k : Fin m, ∃ r : ℝ, 0 < r ∧ ‖(x_s k : Euc 2)‖ + 6 * r < 1 ∧
      ∀ k' : Fin m, k' ≠ k → own k' = own k → 12 * r < ‖(x_s k : Euc 2) - (x_s k' : Euc 2)‖ := by
    intro k
    have hlt1 : ‖(x_s k : Euc 2)‖ < 1 :=
      mem_ball_zero_iff.mp ((hC'_good (own k)).2 (x_s k) ((hC'_hits (own k) (x_s k)).mpr ⟨k, rfl, rfl⟩)).1
    let d_fn : {k' : Fin m // k' ≠ k ∧ own k' = own k} → ℝ := fun q => ‖(x_s k : Euc 2) - (x_s q.1 : Euc 2)‖ / 24
    let rads : Finset ℝ := insert ((1 - ‖(x_s k : Euc 2)‖) / 12) (Finset.univ.image d_fn)
    let r : ℝ := rads.min' (Finset.insert_nonempty _ _)
    have hr0 : 0 < r := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · linarith
      · rcases Finset.mem_image.mp hx' with ⟨⟨k', hne, hown⟩, _, rfl⟩
        have hxne : (x_s k : Euc 2) ≠ (x_s k' : Euc 2) := fun h => hne (hHit_inj (Prod.ext hown (Subtype.ext h.symm)))
        exact div_pos (norm_sub_pos_iff.mpr hxne) (by norm_num)
    refine ⟨r, hr0, ?_, fun k' hne hown => ?_⟩
    · have hle : r ≤ (1 - ‖(x_s k : Euc 2)‖) / 12 := Finset.min'_le rads _ (Finset.mem_insert_self _ _)
      linarith
    · have hle : r ≤ d_fn ⟨k', hne, hown⟩ :=
        Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k', hne, hown⟩, Finset.mem_univ _, rfl⟩))
      have hpos : 0 < ‖(x_s k : Euc 2) - (x_s k' : Euc 2)‖ :=
        norm_sub_pos_iff.mpr fun h => hne (hHit_inj (Prod.ext hown (Subtype.ext h.symm)))
      dsimp only [d_fn] at hle; linarith
  choose r_0 hr0_pos hx_in hx_sep using hr0_ex
  let r_min : ℝ := if hne : (Finset.univ : Finset (Fin m)).Nonempty then (Finset.univ : Finset (Fin m)).inf' hne r_0 else 1
  have hrmin0 : 0 < r_min := by
    dsimp only [r_min]; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun k _ => hr0_pos k
    · exact zero_lt_one
  have hrmin_le (k : Fin m) : r_min ≤ r_0 k := by
    dsimp only [r_min]; have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨k, Finset.mem_univ k⟩
    split_ifs; exact Finset.inf'_le (f := r_0) (Finset.mem_univ k)
  refine ⟨C', m, own, x_s, fun k => (x_t k).1, fun _ => r_min, fun k => hxt_open k,
    hC'_inj, hC'_pw, hC'_sub, hC'_Zf, hC'_Zc,
    fun _ => hrmin0,
    fun k => by linarith [hx_in k, hrmin_le k],
    fun k₁ k₂ hne hown => by linarith [hx_sep k₁ k₂ hne.symm hown.symm, hrmin_le k₁],
    fun k₁ k₂ hEq => hxt_inj (Subtype.ext hEq),
    fun k q => by simpa [Subtype.eta] using hxt_nBg k q,
    fun k => (hC'_done k k.2).1.trans (discCoreMap4D_eq_core F_patch (x_t k)).symm,
    fun k => ?_,
    fun i x hx => (hC'_hits i x).mp hx⟩
  have hEq_map : discCoreMap4D (C' (own k)).disc (x_s k).1 = discCoreMap4D F_patch (x_t k).1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hC'_done k k.2).1
  exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_map).mp (hC'_done k k.2).2

/-- **Normal-Far Thinning (`fplus_subCap_far_disj_closed`)**:
Given `C : SmoothCap4D b`, closed `K_tgt`, and finitely many hit points `x_s k` with radii `r_0 k > 0`
such that `C.disc.core` avoids `K_tgt` outside `⋃ k, ball (x_s k) (r_0 k)`, finds `ρ ∈ (0, 1/32]`
such that `(C.subCap 0 ρ).disc.framing '' {p | ∀ k, r_0 k ≤ ‖p.1 - x_s k‖}` is completely disjoint
from `K_tgt`! -/
theorem fplus_subCap_far_disj_closed
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    {K_tgt : Set M} (hK_cl : IsClosed K_tgt)
    {m : ℕ} (x_s : Fin m → ClosedD2) (r_0 : Fin m → ℝ)
    (hCore_far : ∀ u : ClosedD2, (∀ k : Fin m, r_0 k ≤ ‖(u : Euc 2) - (x_s k : Euc 2)‖) →
      C.disc.core u ∉ K_tgt) :
    ∃ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ32 : ρ ≤ 1 / 32),
      Disjoint
        ((C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.framing ''
          {p : StandardHandle | ∀ k : Fin m, r_0 k ≤ ‖(p.1 : Euc 2) - (x_s k : Euc 2)‖})
        K_tgt := by
  let K_far_base : Set Euc2 :=
    {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ k : Fin m, r_0 k ≤ ‖u - (x_s k : Euc 2)‖}
  have hKfb_cl : IsClosed K_far_base := by
    have hEq : K_far_base = {u : Euc 2 | ‖u‖ ≤ 1} ∩ ⋂ k : Fin m, {u : Euc 2 | r_0 k ≤ ‖u - (x_s k : Euc 2)‖} := by
      ext u; simp [K_far_base]
    rw [hEq]
    exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_iInter fun k => isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hKfb_cpt : IsCompact K_far_base :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hKfb_cl fun _ hu => mem_closedBall_zero_iff.mpr hu.1
  let K_far4 : Set Euc4 := euc2ProdToEuc4 '' (K_far_base ×ˢ {(0 : Euc 2)})
  have hKf4_cpt : IsCompact K_far4 :=
    (hKfb_cpt.prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKf4_pre : K_far4 ⊆ C.disc.extMap ⁻¹' K_tgtᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    have h1 := hCore_far ⟨u, mem_closedBall_zero_iff.mpr hu.1⟩ hu.2
    rwa [← discCoreMap4D_eq_core C.disc] at h1
  obtain ⟨ε, hε0, hε_sub⟩ :=
    hKf4_cpt.exists_thickening_subset_open (hK_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKf4_pre
  let ρ : ℝ := min (1 / 32) (ε / 2)
  have hρ0 : 0 < ρ := lt_min (by norm_num) (half_pos hε0)
  have hρ32 : ρ ≤ 1 / 32 := min_le_left _ _
  have hρ_lt : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε0)
  refine ⟨ρ, hρ0, hρ32, Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨p, hp, rfl⟩ hKt
  have hfr_eq : (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.framing p =
      C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) := by
    rw [← (C.subCap (α := 0) (by norm_num) hρ0 hρ32).disc.extMap_eq p]
    change C.disc.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod (handleToEuc4 p)).1,
      WithLp.toLp 2 ![ρ * (euc4ToEuc2Prod (handleToEuc4 p)).2 0,
        Real.sin 0 + ρ * (euc4ToEuc2Prod (handleToEuc4 p)).2 1])) = _
    congr 1; rw [euc4ToEuc2Prod_handleToEuc4, Real.sin_zero, zero_add]
    apply congrArg euc2ProdToEuc4; refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp
  rw [hfr_eq] at hKt
  refine hε_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0),
    ⟨(p.1.1, 0), ⟨⟨mem_closedBall_zero_iff.mp p.1.2, hp⟩, rfl⟩, rfl⟩, ?_⟩) hKt
  rw [dist_eq_norm]
  have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
  rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ0.le] at hle
  nlinarith [mem_closedBall_zero_iff.mp p.2.2]

end MultiCapSurfaceSlide

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fplus_embeddedCap_genPos_with_tower
#print axioms Poincare4DModern.Core.fplus_singleHandle_pushDown_embedded_caps_to_r3
#print axioms Poincare4DModern.Core.fplus_singleHandle_slide_embedded_caps_into_patch
#print axioms Poincare4DModern.Core.fplus_subCap_far_disj_closed
