import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney10B1_SubdiscPipeAndPush4D

/-!
# Frontier #2 Direct Fast-Path (`SwarmWhitney10B2`): Arc-Avoiding Whitney Diffeos, Corner-to-Annulus Separation, Meridian Arc-Avoidance, & Local Quarter Clifford Builder

Clean modular building blocks feeding `SwarmWhitney10B3_Stage3AndSlide4D.lean`:
1. **Section 1 — Arc-Avoiding Ambient Diffeomorphisms (`swarmW10_exists_arcAvoiding_diffeos`)**:
   Given `F : SwarmW04GWholeFamily A`, constructs for each pair `k : F.D.κ` a global
   `SmoothDiffeo4D M` `Φ_k` supported in a compact subset of
   `(⋃ l ≠ k, interior (F.N l)) ∩ ((F.W k).Ψ_W '' thickening (F.W k).r_W parabLens4D)`
   (hence identically `id` on all of `F.N k`, `K ∪ ⋃ P.boundary`, and `⋃ i, range (A.G i).core`,
   and fixing `(F.W k).Ψ_W '' thickening (F.W k).r_W parabLens4D` setwise!) that preserves every
   `Set.range (A.F i).core` setwise via local slice-slides, preserves `whole_F_tr`, `whole_G_tr`,
   and `whole_avoid_dp`, and shifts every interior `F'`-hit of `(F.W k).wCore` strictly off ALL
   Whitney guide arcs `⋃ l s, range (F.D.sideArc l s)`!
   Corollary `swarmW10_exists_clean_bdry_margin`: yields `δ_clean k > 0` separating
   `(F.W k).Ψ_W '' thickening (δ_clean k) parabLensBdry4D` from all foreign shifted discs
   `Φ_l ((F.W l).wCore '' parabLens2D)` (`l ≠ k`), own interior `F'`-hits, own self-DPs, and all `A.G`.
2. **Section 2 — Parabolic Lens Erosion Convexity & Core-Param Coverage**:
   Proves `parabLens2D \ thickening (r_e / 2) parabLensBdry2D ⊆ swarmW04GCoreParam r_e '' ball 0 (3/8)`
   via elementary convexity + clopenness (`swarmW10_parabLens_sub_thickening_subset_coreParam_ball`).
3. **Section 3 — Corner-to-Annulus 2D Diffeomorphism (`swarmW10_exists_corner_annulus_diffeo`)**:
   Moves the preimage of `swarmModelStage.toThickened.thickening ∪ range swarmModelPuncture.framing`
   strictly into `{r_cor < ‖u‖ < 3/8}` while fixing `{3/8 ≤ ‖u‖}` verbatim and keeping ALL of
   `{r_cor ≤ ‖u‖}` inside `(swarmW04GCoreParam r_e)⁻¹' (thickening δ_clean parabLensBdry2D)`!
4. **Section 4 — Meridian Arc-Avoidance & Local-Quarter `SwarmW07CliffordPackage` Builder**:
   - `swarmW10_corner_meridian_hits_off_arcs`: lifted `swarmModelMeridian{A,B}` framing avoids every
     Whitney guide arc `F.D.sideArc l s` globally.
   - `swarmW10_build_cliffordPackage_of_local_quarter`: builds `SwarmW07CliffordPackage` directly
     from local quarter-plane agreement near `body ∪ puncture` (avoiding the unsatisfiable global
     `closedBall 0 4` equality in `swarmW07BuildCliffordPackage` at the double point `0`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-! ## Section 1: Arc-Avoiding Ambient Diffeomorphisms for `SwarmW04GWholeFamily` -/

section ArcAvoidDiffeos

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

omit [SecondCountableTopology M] in
/-- Every point of the ambient Whitney guide circle `F.D.image k` lies in
`F.Φ_col k '' parabLensBdry4D` AND in `(F.W k).wCore '' parabLensBdry2D`. -/
lemma swarmW10_sideArc_mem_bdry (F : SwarmW04GWholeFamily A) (k : F.D.κ) (s : Bool)
    (t : unitInterval) :
    ∃ p : Euc 2, p ∈ parabLensBdry2D ∧
      F.Φ_col k (swarmW04LensLift p) = F.D.sideArc k s t ∧
      (F.W k).wCore p = F.D.sideArc k s t := by
  let sval : ℝ := -1 + 2 * (t : ℝ)
  have hs0 : (0 : ℝ) ≤ t := t.2.1
  have hs1 : (t : ℝ) ≤ 1 := t.2.2
  have hs_abs : |sval| ≤ 1 := abs_le.mpr ⟨by dsimp only [sval]; linarith, by dsimp only [sval]; linarith⟩
  cases s
  · -- `s = false`: second sheet `parabSheetG (0, sval)`
    let p : Euc 2 := WithLp.toLp 2 ![sval, 1 - sval ^ 2]
    have hp_bdry : p ∈ parabLensBdry2D := ⟨hs_abs, Or.inr rfl⟩
    have hlift : swarmW04LensLift p = parabSheetG (WithLp.toLp 2 ![(0 : ℝ), sval]) := by
      ext i; fin_cases i <;> rfl
    have hΦ : F.Φ_col k (swarmW04LensLift p) = F.D.sideArc k false t := by
      rw [hlift, F.Φ_G k 0 sval (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
      change (A.F (F.D.pair k).secondDisc).extMap
        (euc2ProdToEuc4 (F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), sval]), 0)) =
        (A.F (F.D.pair k).secondDisc).core (F.D.sideParam k false t)
      have hbase : F.D.secondStripBase k (WithLp.toLp 2 ![(0 : ℝ), sval]) =
          (F.D.sideParam k false t : Euc 2) := by
        change F.D.stripMap k false (stage3ArcAffine (F.D.stripY k false) true (WithLp.toLp 2 ![0, sval])) =
          F.D.stripMap k false (Stage3MixedWhitneyArcs.stripLine (F.D.stripY k false) t)
        congr 1; ext j; fin_cases j
        · change sval / 4 = -(1 / 4 : ℝ) + (t : ℝ) / 2; dsimp only [sval]; ring
        · change F.D.stripY k false + 0 = F.D.stripY k false; ring
      rw [hbase]
      exact (A.F (F.D.pair k).secondDisc).extMap_eq (F.D.sideParam k false t, ⟨0, mem_closedBall_self zero_le_one⟩)
    refine ⟨p, hp_bdry, hΦ, ?_⟩
    change (F.W k).Ψ_W (swarmW04LensLift p) = _
    rw [hlift, (F.W k).eq_parabSheetG 0 sval (by linarith [(F.W k).hrtop_pos])
      (by rw [abs_zero]; linarith [(F.W k).hrtop_pos]), ← hlift]
    exact hΦ
  · -- `s = true`: first sheet `parabSheetF (sval, 0)`
    let p : Euc 2 := WithLp.toLp 2 ![sval, sval ^ 2 - 1]
    have hp_bdry : p ∈ parabLensBdry2D := ⟨hs_abs, Or.inl rfl⟩
    have hlift : swarmW04LensLift p = parabSheetF (WithLp.toLp 2 ![sval, (0 : ℝ)]) := by
      ext i; fin_cases i <;> rfl
    have hΦ : F.Φ_col k (swarmW04LensLift p) = F.D.sideArc k true t := by
      rw [hlift, F.Φ_F k sval 0 (by linarith [F.ρ_c_pos k]) (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
      change (A.F (F.D.pair k).firstDisc).extMap
        (euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0)) =
        (A.F (F.D.pair k).firstDisc).core (F.D.sideParam k true t)
      have hbase : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
          (F.D.sideParam k true t : Euc 2) := by
        change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
            (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)]))) =
          F.D.stripMap k true (Stage3MixedWhitneyArcs.stripLine (F.D.stripY k true) t)
        congr 1; cases F.orient k <;> (ext j; fin_cases j)
        · change sval / 4 = -(1 / 4 : ℝ) + (t : ℝ) / 2; dsimp only [sval]; ring
        · change F.D.stripY k true + 0 = F.D.stripY k true; ring
        · change sval / 4 = -(1 / 4 : ℝ) + (t : ℝ) / 2; dsimp only [sval]; ring
        · change F.D.stripY k true + -(0 : ℝ) = F.D.stripY k true; ring
      rw [hbase]
      exact (A.F (F.D.pair k).firstDisc).extMap_eq (F.D.sideParam k true t, ⟨0, mem_closedBall_self zero_le_one⟩)
    refine ⟨p, hp_bdry, hΦ, ?_⟩
    change (F.W k).Ψ_W (swarmW04LensLift p) = _
    rw [hlift, (F.W k).eq_parabSheetF sval 0 (by linarith [(F.W k).hrtop_pos])
      (by rw [abs_zero]; linarith [(F.W k).hrtop_pos]), ← hlift]
    exact hΦ

omit [SecondCountableTopology M] in
/-- Every `(F.W k).wCore` on `parabLensInt2D` has only finitely many `A.F` intersection points,
and stays strictly away from `stage3WhitneyObstacle P A.F` near `parabLensBdry2D`. -/
lemma swarmW10_whole_exists_cleanF_margin (F : SwarmW04GWholeFamily A) (k : F.D.κ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ (F.W k).r_top ∧ δ ≤ F.ρ_cl k ∧
      (F.W k).Ψ_W '' Metric.thickening δ parabLensBdry4D ⊆ interior (F.N k) ∧
      (∀ p ∈ parabLensInt2D, p ∈ Metric.thickening δ parabLensBdry2D →
        (F.W k).wCore p ∉ stage3WhitneyObstacle P A.F) ∧
      {q : Euc 2 × ι × ClosedD2 | q.1 ∈ parabLensInt2D ∧
        (F.W k).wCore q.1 = (A.F q.2.1).core q.2.2}.Finite := by
  classical
  let W := F.W k
  have hρlim0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
  have hρlim_lt : min (F.ρ_cl k) (1 / 8) < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, htw_inv, _⟩ :=
    topTwistDiffeo_inv_on_thickening W.m hρlim0 hρlim_lt
  let δ : ℝ := min ρ'_top W.r_top
  have hδ0 : 0 < δ := lt_min hρ'_pos W.hrtop_pos
  have hδ_top : δ ≤ W.r_top := min_le_right _ _
  have hδ_ρ' : δ ≤ ρ'_top := min_le_left _ _
  have hδ_cl : δ ≤ F.ρ_cl k := hδ_ρ'.trans (hρ'_le.trans (min_le_left _ _))
  have hsub_N : W.Ψ_W '' Metric.thickening δ parabLensBdry4D ⊆ interior (F.N k) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [W.eq_topTwist_near_bdry z (Metric.thickening_mono hδ_top _ hz)]
    have hz' : topTwistDiffeo W.m z ∈ Metric.thickening (F.ρ_c k) parabLensBdry4D :=
      Metric.thickening_mono ((min_le_left _ _).trans (F.ρ_cl_le k)) _
        (htw_maps ⟨z, Metric.thickening_mono hδ_ρ' _ hz, rfl⟩)
    exact F.Φ_sub k ⟨_, hz', rfl⟩
  have hclean : ∀ p ∈ parabLensInt2D, p ∈ Metric.thickening δ parabLensBdry2D →
      W.wCore p ∉ stage3WhitneyObstacle P A.F := by
    intro p hp hp_th hobs
    have hl_th : swarmW04LensLift p ∈ Metric.thickening δ parabLensBdry4D := by
      rcases Metric.mem_thickening_iff.mp hp_th with ⟨q, hq, hlt⟩
      refine Metric.mem_thickening_iff.mpr ⟨swarmW04LensLift q, ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
      have hd : dist (swarmW04LensLift p) (swarmW04LensLift q) = dist p q := by
        rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
          Fin.sum_univ_four, Fin.sum_univ_two]
        congr 1; simp [swarmW04LensLift, PiLp.sub_apply]
      rwa [hd]
    have htw_cl : topTwistDiffeo W.m (swarmW04LensLift p) ∈ Metric.thickening (F.ρ_cl k) parabLensBdry4D :=
      Metric.thickening_mono (min_le_left _ _) _
        (htw_maps ⟨_, Metric.thickening_mono hδ_ρ' _ hl_th, rfl⟩)
    change W.Ψ_W (swarmW04LensLift p) ∈ _ at hobs
    rw [W.eq_topTwist_near_bdry _ (Metric.thickening_mono hδ_top _ hl_th),
      F.clean_sheets k _ htw_cl,
      swarmW04G_topTwistDiffeo_mem_sheets_iff W.m (htw_inv _ (Metric.thickening_mono hδ_ρ' _ hl_th))] at hobs
    rcases hobs with ⟨q, hq⟩ | ⟨q, hq⟩
    · have h1 : q 0 = p 0 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun v : Euc4 => v 1) hq
      have h2 : q 0 ^ 2 - 1 = p 1 := by simpa [parabSheetF, swarmW04LensLift] using congrArg (fun v : Euc4 => v 2) hq
      rw [h1] at h2; linarith [hp.2.1]
    · have h1 : q 1 = p 0 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun v : Euc4 => v 1) hq
      have h2 : 1 - q 1 ^ 2 = p 1 := by simpa [parabSheetG, swarmW04LensLift] using congrArg (fun v : Euc4 => v 2) hq
      rw [h1] at h2; linarith [hp.2.2]
  have hfin : {q : Euc 2 × ι × ClosedD2 | q.1 ∈ parabLensInt2D ∧
      W.wCore q.1 = (A.F q.2.1).core q.2.2}.Finite := by
    let K_in : Set (Euc 2) := parabLens2D \ Metric.thickening δ parabLensBdry2D
    have hLens_cpt : IsCompact parabLens2D := by
      refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
      · have hc0 : Continuous (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
        have hc1 : Continuous (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
        exact (isClosed_le hc0.abs continuous_const).inter
          ((isClosed_le ((hc0.pow 2).sub continuous_const) hc1).inter
            (isClosed_le hc1 (continuous_const.sub (hc0.pow 2))))
      · refine isBounded_iff_forall_norm_le.mpr ⟨2, fun p hp => ?_⟩
        have h0 : |p 0| ≤ 1 := hp.1
        have h0sq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs (p 0)]; nlinarith [abs_nonneg (p 0)]
        have h1 : |p 1| ≤ 1 := abs_le.mpr ⟨by linarith [hp.2.1, sq_nonneg (p 0)], by linarith [hp.2.2, sq_nonneg (p 0)]⟩
        have hsq : ‖p‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          change |p 0| ^ 2 + |p 1| ^ 2 ≤ 4
          nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]
        nlinarith [norm_nonneg p]
    have hKin_cpt : IsCompact K_in := hLens_cpt.diff Metric.isOpen_thickening
    have hKin_int : K_in ⊆ parabLensInt2D := fun p ⟨hp, hnt⟩ => by
      have hnb : p ∉ parabLensBdry2D := fun hb => hnt (Metric.self_subset_thickening hδ0 _ hb)
      refine ⟨lt_of_le_of_ne hp.1 fun h1 => hnb ⟨hp.1, Or.inl ?_⟩,
        lt_of_le_of_ne hp.2.1 fun h1 => hnb ⟨hp.1, Or.inl h1.symm⟩,
        lt_of_le_of_ne hp.2.2 fun h1 => hnb ⟨hp.1, Or.inr h1⟩⟩
      have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs (p 0), h1]; norm_num
      linarith [hp.2.1, hp.2.2]
    have hKin_sub : K_in ⊆ swarmW04LensLift ⁻¹' Metric.thickening W.r_W parabLens4D := fun p hp =>
      Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hp.1.1, hp.1.2.1, hp.1.2.2⟩
    obtain ⟨I_env, hI_fin, hI_spec⟩ := F.env_finite k
    have hper : ∀ i : ι, {pq : Euc 2 × ClosedD2 | pq.1 ∈ K_in ∧ W.wCore pq.1 = (A.F i).core pq.2}.Finite := fun i => by
      have hf2 : {pq : Euc 2 × Euc 2 | pq.1 ∈ K_in ∧ pq.2 ∈ Metric.closedBall (0 : Euc 2) 1 ∧
          W.wCore pq.1 = discCoreMap4D (A.F i) pq.2}.Finite :=
        finite_manifold_transverse_intersections (rfl : 2 + 2 = 4)
          hKin_cpt (Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous) hKin_sub
          (swarmW04_wCore_contMDiffOn W) (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
          (swarmW03_contMDiff_discCoreMap4D (A.F i)).contMDiffOn
          (fun p hp y hy => F.whole_F_tr k i p (hKin_int hp) ⟨y, hy⟩)
      refine Set.Finite.of_finite_image (f := fun pq : Euc 2 × ClosedD2 => (pq.1, pq.2.1))
        (hf2.subset ?_) (fun a _ b _ h => Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2))
      rintro _ ⟨⟨p, y⟩, ⟨hp, hEq⟩, rfl⟩
      exact ⟨hp, y.2, hEq.trans (discCoreMap4D_eq_core (A.F i) y).symm⟩
    refine (hI_fin.biUnion fun i _ => (hper i).image (fun pq => (pq.1, i, pq.2))).subset ?_
    rintro ⟨p, i, y⟩ ⟨hp_int, hEq⟩
    have hi : i ∈ I_env := hI_spec i p hp_int (Or.inl (by rw [hEq]; exact (A.F i).range_core_subset ⟨y, rfl⟩))
    have hp_Kin : p ∈ K_in := ⟨parabLensInt2D_subset_parabLens2D hp_int, fun hth =>
      hclean p hp_int hth (Or.inr (mem_iUnion.mpr ⟨i, y, hEq.symm⟩))⟩
    exact mem_biUnion hi ⟨(p, y), ⟨hp_Kin, hEq⟩, rfl⟩
  exact ⟨δ, hδ0, hδ_top, hδ_cl, hsub_N, hclean, hfin⟩

omit [SecondCountableTopology M] in
private lemma swarmW10B2_bij_fderiv_of_homeo {Ψ : Euc 2 ≃ₜ Euc 2}
    (hΨ : ContDiff ℝ ∞ Ψ) (hΨinv : ContDiff ℝ ∞ Ψ.symm) (u : Euc 2) :
    Function.Bijective (fderiv ℝ Ψ u) := by
  have hc := fderiv_comp u (hΨinv.differentiable (by simp) _) (hΨ.differentiable (by simp) _)
  rw [show (Ψ.symm : Euc 2 → Euc 2) ∘ (Ψ : Euc 2 → Euc 2) = id from funext Ψ.symm_apply_apply,
    fderiv_id] at hc
  have hinj : Function.Injective (fderiv ℝ Ψ u).toLinearMap := fun v₁ v₂ hv => by
    have h1 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₁) hc
    have h2 := congrArg (fun f : Euc 2 →L[ℝ] Euc 2 => f v₂) hc
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    have hv' : fderiv ℝ Ψ u v₁ = fderiv ℝ Ψ u v₂ := hv
    rw [h1, h2, hv']
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

omit [SecondCountableTopology M] in
private lemma swarmW10_isManifoldTransverseAt_comp_right_diffeo2
    {f g : Euc 2 → M} {φ : Euc 2 ≃ₜ Euc 2} {x y : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f x)
    (hg : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g (φ y))
    (hφ : ContDiff ℝ ∞ φ) (hφinv : ContDiff ℝ ∞ φ.symm)
    (htr : IsManifoldTransverseAt 4 f g x (φ y)) :
    IsManifoldTransverseAt 4 f (g ∘ φ) x y := by
  intro hEq
  have htr' := htr hEq
  let c := chartAt Euc4 (f x)
  have hfc : DifferentiableAt ℝ (c ∘ f) x := by
    have hcmd := (contMDiffAt_iff.mp hf).2
    have hm : f ⁻¹' c.source ∈ 𝓝 x :=
      hf.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (mem_chart_source _ _))
    exact (hcmd.contDiffAt (by simpa [extChartAt] using hm)).differentiableAt (by simp)
  have hgc : DifferentiableAt ℝ (c ∘ g) (φ y) := by
    have hcmd := (contMDiffAt_iff.mp (hEq ▸ hg)).2
    have hm : g ⁻¹' c.source ∈ 𝓝 (φ y) :=
      hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (hEq ▸ mem_chart_source _ _))
    have : ContDiffWithinAt ℝ ∞ (c ∘ g) (g ⁻¹' c.source) (φ y) := by
      simpa [c, hEq, extChartAt] using hcmd
    exact (this.contDiffAt hm).differentiableAt (by simp)
  have hφd : DifferentiableAt ℝ φ y := hφ.differentiable (by simp) y
  have hφ_bij := swarmW10B2_bij_fderiv_of_homeo hφ hφinv y
  change (LinearMap.range (fderiv ℝ (c ∘ f) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (c ∘ (g ∘ φ)) y).toLinearMap = ⊤)
  have hcomp : fderiv ℝ (c ∘ (g ∘ φ)) y = (fderiv ℝ (c ∘ g) (φ y)).comp (fderiv ℝ φ y) :=
    (hgc.hasFDerivAt.comp y hφd.hasFDerivAt).fderiv
  have hrng : LinearMap.range (fderiv ℝ (c ∘ (g ∘ φ)) y).toLinearMap =
      LinearMap.range (fderiv ℝ (c ∘ g) (φ y)).toLinearMap := by
    rw [hcomp]; ext w; constructor
    · rintro ⟨v, rfl⟩; exact ⟨fderiv ℝ φ y v, rfl⟩
    · rintro ⟨v, rfl⟩; obtain ⟨u, hu⟩ := hφ_bij.2 v; exact ⟨u, by simp [hu]⟩
  rw [hrng]
  exact htr'

omit [SecondCountableTopology M] in
private lemma swarmW10B2_isManifoldTransverseAt_postcomp_diffeo
    (Φ : SmoothDiffeo4D M) {f g : Euc 2 → M} {x y : Euc 2}
    (hf : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f x)
    (hg : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g y)
    (htr : IsManifoldTransverseAt 4 f g x y) :
    IsManifoldTransverseAt 4 (Φ ∘ f) (Φ ∘ g) x y := by
  intro hEq
  have hxy : f x = g y := Φ.toHomeomorph.injective hEq
  have htr' := htr hxy
  let c₁ := chartAt Euc4 (f x)
  let c₂ := chartAt Euc4 (Φ (f x))
  have hΦ_bij : Function.Bijective (fderiv ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x))) := by
    have hf1 : ContDiffAt ℝ ∞ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₁.symm (c₁ (f x)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _ _)).contMDiffAt
          (c₁.open_target.mem_nhds (c₁.map_source (mem_chart_source _ _)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (c₁.symm (c₁ (f x))) := by
        rw [c₁.left_inv (mem_chart_source _ _)]; exact Φ.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₂ (Φ (c₁.symm (c₁ (f x)))) := by
        rw [c₁.left_inv (mem_chart_source _ _)]
        exact (contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas _ _)).contMDiffAt
          (c₂.open_source.mem_nhds (mem_chart_source _ _))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp _ (h2.comp _ h1))
    have hf2 : ContDiffAt ℝ ∞ (c₁ ∘ Φ.toHomeomorph.symm ∘ c₂.symm) (c₂ (Φ (f x))) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₂.symm (c₂ (Φ (f x))) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _ _)).contMDiffAt
          (c₂.open_target.mem_nhds (c₂.map_source (mem_chart_source _ _)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.toHomeomorph.symm (c₂.symm (c₂ (Φ (f x)))) := by
        rw [c₂.left_inv (mem_chart_source _ _)]; exact Φ.contMDiff_symm.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₁ (Φ.toHomeomorph.symm (c₂.symm (c₂ (Φ (f x))))) := by
        rw [c₂.left_inv (mem_chart_source _ _), Φ.toHomeomorph.symm_apply_apply]
        exact (contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas _ _)).contMDiffAt
          (c₁.open_source.mem_nhds (mem_chart_source _ _))
      exact contMDiffAt_iff_contDiffAt.mp (h3.comp _ (h2.comp _ h1))
    have hev : (c₁ ∘ Φ.toHomeomorph.symm ∘ c₂.symm) ∘ (c₂ ∘ Φ ∘ c₁.symm) =ᶠ[𝓝 (c₁ (f x))] id := by
      have hU1 : c₁.target ∈ 𝓝 (c₁ (f x)) := c₁.open_target.mem_nhds (c₁.map_source (mem_chart_source _ _))
      have hU2 : (Φ ∘ c₁.symm) ⁻¹' c₂.source ∈ 𝓝 (c₁ (f x)) :=
        (Φ.continuous.comp_continuousAt (c₁.continuousAt_symm (c₁.map_source (mem_chart_source _ _)))).preimage_mem_nhds
          (by simpa [c₁.left_inv (mem_chart_source _ _)] using c₂.open_source.mem_nhds (mem_chart_source _ _))
      filter_upwards [Filter.inter_mem hU1 hU2] with w hw
      change c₁ (Φ.toHomeomorph.symm (c₂.symm (c₂ (Φ (c₁.symm w))))) = w
      rw [c₂.left_inv hw.2, Φ.toHomeomorph.symm_apply_apply, c₁.right_inv hw.1]
    have hcd := ((hf2.differentiableAt (by simp)).hasFDerivAt.comp (c₁ (f x))
      (by simpa [c₁.left_inv (mem_chart_source _ _)] using (hf1.differentiableAt (by simp)).hasFDerivAt)).fderiv
    rw [hev.fderiv_eq, fderiv_id] at hcd
    have hinj : Function.Injective (fderiv ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x))).toLinearMap := fun u v huv => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L u) hcd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      have huv' : fderiv ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x)) u = fderiv ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x)) v := huv
      rw [← h1, ← h2, huv']
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΦ_diff : DifferentiableAt ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₁.symm (c₁ (f x)) :=
      (contMDiffOn_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas _ _)).contMDiffAt
        (c₁.open_target.mem_nhds (c₁.map_source (mem_chart_source _ _)))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (c₁.symm (c₁ (f x))) := by
      rw [c₁.left_inv (mem_chart_source _ _)]; exact Φ.contMDiff.contMDiffAt
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c₂ (Φ (c₁.symm (c₁ (f x)))) := by
      rw [c₁.left_inv (mem_chart_source _ _)]
      exact (contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas _ _)).contMDiffAt
        (c₂.open_source.mem_nhds (mem_chart_source _ _))
    exact (contMDiffAt_iff_contDiffAt.mp (h3.comp _ (h2.comp _ h1))).differentiableAt (by simp)
  have hf_diff : DifferentiableAt ℝ (c₁ ∘ f) x := by
    have hm : f ⁻¹' c₁.source ∈ 𝓝 x :=
      hf.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds (mem_chart_source _ _))
    exact ((contMDiffAt_iff.mp hf).2.contDiffAt (by simpa [extChartAt] using hm)).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ (c₁ ∘ g) y := by
    have hm : g ⁻¹' c₁.source ∈ 𝓝 y :=
      hg.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds (hxy ▸ mem_chart_source _ _))
    have hc : ContDiffWithinAt ℝ ∞ (c₁ ∘ g) (g ⁻¹' c₁.source) y := by
      simpa [c₁, hxy, extChartAt] using (contMDiffAt_iff.mp (hxy ▸ hg)).2
    exact (hc.contDiffAt hm).differentiableAt (by simp)
  have hevf : c₂ ∘ (Φ ∘ f) =ᶠ[𝓝 x] (c₂ ∘ Φ ∘ c₁.symm) ∘ (c₁ ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds (mem_chart_source _ _))] with u hu
    change c₂ (Φ (f u)) = c₂ (Φ (c₁.symm (c₁ (f u))))
    rw [c₁.left_inv hu]
  have hevg : c₂ ∘ (Φ ∘ g) =ᶠ[𝓝 y] (c₂ ∘ Φ ∘ c₁.symm) ∘ (c₁ ∘ g) := by
    filter_upwards [hg.continuousAt.preimage_mem_nhds (c₁.open_source.mem_nhds (hxy ▸ mem_chart_source _ _))] with u hu
    change c₂ (Φ (g u)) = c₂ (Φ (c₁.symm (c₁ (g u))))
    rw [c₁.left_inv hu]
  let L : Euc4 →ₗ[ℝ] Euc4 := (fderiv ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x))).toLinearMap
  have hfdf : fderiv ℝ (c₂ ∘ (Φ ∘ f)) x = (fderiv ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x))).comp (fderiv ℝ (c₁ ∘ f) x) := by
    rw [hevf.fderiv_eq]; exact (hΦ_diff.hasFDerivAt.comp x hf_diff.hasFDerivAt).fderiv
  have hfdg : fderiv ℝ (c₂ ∘ (Φ ∘ g)) y = (fderiv ℝ (c₂ ∘ Φ ∘ c₁.symm) (c₁ (f x))).comp (fderiv ℝ (c₁ ∘ g) y) := by
    rw [hevg.fderiv_eq]; exact ((by simpa [hxy] using hΦ_diff).hasFDerivAt.comp y hg_diff.hasFDerivAt).fderiv
  change LinearMap.range (fderiv ℝ (c₂ ∘ (Φ ∘ f)) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (c₂ ∘ (Φ ∘ g)) y).toLinearMap = ⊤
  rw [eq_top_iff]
  intro w _
  obtain ⟨v, hv⟩ := hΦ_bij.2 w
  have hv_mem : v ∈ LinearMap.range (fderiv ℝ (c₁ ∘ f) x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (c₁ ∘ g) y).toLinearMap := htr' ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hv_mem with ⟨a, ⟨u₁, rfl⟩, b, ⟨u₂, rfl⟩, hab⟩
  refine Submodule.mem_sup.mpr ⟨L (fderiv ℝ (c₁ ∘ f) x u₁), ⟨u₁, by rw [hfdf]; rfl⟩,
    L (fderiv ℝ (c₁ ∘ g) y u₂), ⟨u₂, by rw [hfdg]; rfl⟩, ?_⟩
  rw [← map_add, hab]; exact hv

omit [SecondCountableTopology M] in
private lemma swarmW10B2_isManifoldTransverseAt_congr
    {f₁ f₂ g₁ g₂ : Euc 2 → M} {x y : Euc 2}
    (hf : f₁ =ᶠ[𝓝 x] f₂) (hg : g₁ =ᶠ[𝓝 y] g₂)
    (htr : IsManifoldTransverseAt 4 f₁ g₁ x y) :
    IsManifoldTransverseAt 4 f₂ g₂ x y := by
  intro hEq
  have h1 : f₁ x = f₂ x := hf.eq_of_nhds
  have h2 : g₁ y = g₂ y := hg.eq_of_nhds
  have htr' := htr (h1.trans (hEq.trans h2.symm))
  change LinearMap.range (fderiv ℝ (chartAt Euc4 (f₂ x) ∘ f₂) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (chartAt Euc4 (f₂ x) ∘ g₂) y).toLinearMap = ⊤
  rw [← h1]
  rw [show fderiv ℝ (chartAt Euc4 (f₁ x) ∘ f₂) x = fderiv ℝ (chartAt Euc4 (f₁ x) ∘ f₁) x from
    (hf.symm.fun_comp (chartAt Euc4 (f₁ x))).fderiv_eq.symm,
    show fderiv ℝ (chartAt Euc4 (f₁ x) ∘ g₂) y = fderiv ℝ (chartAt Euc4 (f₁ x) ∘ g₁) y from
    (hg.symm.fun_comp (chartAt Euc4 (f₁ x))).fderiv_eq.symm]
  exact htr'

set_option maxHeartbeats 1600000 in
/-- **Arc-Avoiding Ambient Diffeomorphisms for `SwarmW04GWholeFamily`**:
For every Whitney pair `k : F.D.κ`, builds ONE global `SmoothDiffeo4D M` `Φ_k` supported in a
compact subset `Supp_k ⊆ ((F.W k).Ψ_W '' thickening (F.W k).r_W parabLens4D)` that:
- fixes `F.N k`, `K ∪ ⋃ P.boundary`, and `⋃ i, Set.range (A.G i).core` pointwise verbatim,
- preserves `(F.W k).Ψ_W '' thickening (F.W k).r_W parabLens4D` and every `Set.range (A.F i).core` setwise,
- shifts every interior `F'`-hit of `(F.W k).wCore` strictly off ALL Whitney guide arcs `F.D.sideArc l s`,
- preserves whole-interior transversality to ALL `A.F i` and ALL `A.G i`, and `whole_avoid_dp`! -/
theorem swarmW10_exists_arcAvoiding_diffeos (F : SwarmW04GWholeFamily A) :
    ∀ k : F.D.κ, ∃ (Φ : SmoothDiffeo4D M) (Supp : Set M),
      IsCompact Supp ∧
      Supp ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D ∧
      Disjoint Supp (F.N k) ∧
      Disjoint Supp ((K ∪ ⋃ i, Set.range (P.boundary i).map) ∪ ⋃ i, Set.range (A.G i).core) ∧
      (∀ x ∉ Supp, Φ x = x ∧ Φ.toHomeomorph.symm x = x) ∧
      (Φ '' ((F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) =
        (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D) ∧
      (∀ i, Φ '' Set.range (A.F i).core = Set.range (A.F i).core) ∧
      (∀ p ∈ parabLensInt2D, ∀ l (s : Bool) (t : unitInterval),
        Φ ((F.W k).wCore p) ≠ F.D.sideArc l s t) ∧
      (∀ i, ∀ p ∈ parabLensInt2D, ∀ y : ClosedD2,
        IsManifoldTransverseAt 4 (Φ ∘ (F.W k).wCore) (discCoreMap4D (A.F i)) p y.1) ∧
      (∀ i (s : SphereS2), ∀ p ∈ parabLensInt2D, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
        IsManifoldTransverseAt 4 (Φ ∘ (F.W k).wCore) (sphereLocalCoreMap4D (A.G i) s) p u) ∧
      (∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b →
        Φ ((F.W k).wCore p) ≠ sheetCore A.F A.G a) := by
  classical
  intro k
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let W := F.W k
  let K_fill : Set M := K ∪ ⋃ i, Set.range (P.boundary i).map
  let W_env : Set M := W.Ψ_W '' Metric.thickening W.r_W parabLens4D
  obtain ⟨_, _, _, _, _, _, hHit_fin⟩ := swarmW10_whole_exists_cleanF_margin F k
  let Q_hit : Set M := (fun q : Euc 2 × ι × ClosedD2 => W.wCore q.1) ''
    {q : Euc 2 × ι × ClosedD2 | q.1 ∈ parabLensInt2D ∧ W.wCore q.1 = (A.F q.2.1).core q.2.2}
  let Arcs : Set M := ⋃ l : F.D.κ, F.D.image l
  let Q_bad : Set M := Q_hit ∩ Arcs
  have hQbad_fin : Q_bad.Finite := (hHit_fin.image _).subset Set.inter_subset_left
  letI : Fintype Q_bad := hQbad_fin.fintype
  have hFG_lf : LocallyFinite (fun i => Set.range (A.F i).core) :=
    A.FG_lf.subset fun i => (A.F i).range_core_subset.trans Set.subset_union_left
  -- For each distinct bad hit `q ∈ Q_bad`, find a pairwise-disjoint metric radius `ρ_sep q > 0`
  have hsep : ∀ q : Q_bad, ∃ r_s : ℝ, 0 < r_s ∧ ∀ q' : Q_bad, q' ≠ q → r_s ≤ dist q.1 q'.1 := by
    intro q
    let S_oth : Finset Q_bad := Finset.univ.erase q
    by_cases he : S_oth.Nonempty
    · refine ⟨S_oth.inf' he (fun q' => dist q.1 q'.1), ?_, fun q' hne =>
        Finset.inf'_le (fun r => dist q.1 r.1) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)⟩
      exact (Finset.lt_inf'_iff he).mpr fun q' hq' =>
        dist_pos.mpr (fun h => (Finset.mem_erase.mp hq').1 (Subtype.ext h.symm))
    · exact ⟨1, zero_lt_one, fun q' hne =>
        False.elim (he ⟨q', Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩)⟩
  choose r_sep hr_sep_pos hr_sep_le using hsep
  -- Build a local tangential slice-slide `Φ_q` around each `q ∈ Q_bad` supported in `S_q ⊆ ball q.1 (r_sep q / 2)`!
  have hstep : ∀ q : Q_bad, ∃ (i : ι) (y : ClosedD2) (r_y : ℝ)
      (Φ_q : SmoothDiffeo4D M) (S_q : Set M) (g2 : Euc 2 ≃ₜ Euc 2),
      0 < r_y ∧ Metric.closedBall y.1 r_y ⊆ OpenD2 ∧
      q.1 = (A.F i).core y ∧
      IsCompact S_q ∧ S_q ⊆ W_env ∧ S_q ⊆ Metric.ball q.1 (r_sep q / 2) ∧
      Disjoint S_q (F.N k) ∧
      Disjoint S_q (K_fill ∪ ⋃ j, Set.range (A.G j).core) ∧
      ContDiff ℝ ∞ g2 ∧ ContDiff ℝ ∞ g2.symm ∧
      (∀ u, u ∉ Metric.ball y.1 r_y → g2 u = u ∧ g2.symm u = u) ∧
      (∀ x ∉ S_q, Φ_q x = x ∧ Φ_q.toHomeomorph.symm x = x) ∧
      (∀ j, j ≠ i → Disjoint S_q (Set.range (A.F j).core)) ∧
      Disjoint S_q ((A.F i).core '' {w : ClosedD2 | w.1 ∉ Metric.ball y.1 r_y}) ∧
      (∀ w : Euc 2, w ∈ Metric.ball y.1 r_y →
        Φ_q (discCoreMap4D (A.F i) w) = discCoreMap4D (A.F i) (g2 w) ∧
        Φ_q.toHomeomorph.symm (discCoreMap4D (A.F i) w) = discCoreMap4D (A.F i) (g2.symm w)) ∧
      (∀ w ∈ Metric.ball y.1 r_y, ∀ a b : SheetDom ι, a ≠ b →
        sheetCore A.F A.G a = sheetCore A.F A.G b → discCoreMap4D (A.F i) w ≠ sheetCore A.F A.G a) ∧
      (∀ l (s : Bool) (t : unitInterval), Φ_q q.1 ≠ F.D.sideArc l s t) ∧
      (∀ p' ∈ Q_hit, p' ≠ q.1 → p' ∉ S_q) := by
    intro q
    obtain ⟨⟨⟨p, i, y⟩, ⟨hp_int, hpEq⟩, hqp⟩, hq_arc⟩ := q.2
    have hqi : q.1 = (A.F i).core y := hqp.symm.trans hpEq
    obtain ⟨l, hl_img⟩ := mem_iUnion.mp hq_arc
    obtain ⟨s, t, hq_lst⟩ : ∃ (s : Bool) (t : unitInterval), q.1 = F.D.sideArc l s t := by
      rcases hl_img with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨true, t, ht.symm⟩
      · exact ⟨false, t, ht.symm⟩
    have hlk : l ≠ k := by
      intro hEq_lk; subst hEq_lk
      obtain ⟨pb, hpb_bdry, _, hpb_w⟩ := swarmW10_sideArc_mem_bdry F l s t
      have hne : p ≠ pb := fun he => by
        rw [he] at hp_int
        rcases hpb_bdry.2 with hF | hG
        · linarith [hp_int.2.1]
        · linarith [hp_int.2.2]
      have hpb_sq : pb 0 ^ 2 ≤ 1 := by
        rw [← sq_abs (pb 0)]; nlinarith [hpb_bdry.1, abs_nonneg (pb 0)]
      have hbd := (W.core_dp_int p (parabLensInt2D_subset_parabLens2D hp_int)
        ⟨hpb_bdry.1, by rcases hpb_bdry.2 with h | h <;> linarith,
                     by rcases hpb_bdry.2 with h | h <;> linarith⟩
        hne (hqp.trans (hq_lst.trans hpb_w.symm))).2
      rcases hpb_bdry.2 with hF | hG
      · linarith [hbd.2.1]
      · linarith [hbd.2.2]
    have hidx_eq : pairArcIndex A F.D.pair (l, s) = i ∧ F.D.sideParam l s t = y := by
      by_contra hne
      have hab : (Sum.inl (pairArcIndex A F.D.pair (l, s), F.D.sideParam l s t) : SheetDom ι) ≠
          Sum.inl (i, y) := fun h => by
        injection h with h1; exact hne ⟨(Prod.mk.inj h1).1, (Prod.mk.inj h1).2⟩
      exact F.whole_avoid_dp k p hp_int _ _ hab (hq_lst.symm.trans hqi) (hqp.trans hq_lst)
    have hi_arc : pairArcIndex A F.D.pair (l, s) = i := hidx_eq.1
    have hy_arc : y = F.D.sideParam l s t := hidx_eq.2.symm
    have hy_open : y.1 ∈ OpenD2 := hy_arc ▸ F.D.sideParam_open l s t
    have ht_open : (0 : ℝ) < t ∧ (t : ℝ) < 1 := by
      constructor
      · by_contra hle; push Not at hle
        have ht0 : t = 0 := Subtype.ext (le_antisymm hle t.2.1)
        subst ht0
        have hdp := F.D.sideArc_zero l s
        cases s
        · have hab : (Sum.inl ((F.D.pair l).firstDisc, (F.D.pair l).firstPoint false) : SheetDom ι) ≠
              Sum.inl ((F.D.pair l).secondDisc, (F.D.pair l).secondPoint false) := fun h => by
            injection h with h1
            exact (F.D.pair l).distinct_preimages false (Prod.mk.inj h1).1 (Prod.mk.inj h1).2
          exact F.whole_avoid_dp k p hp_int _ _ hab ((F.D.pair l).hits false)
            (hqp.trans (hq_lst.trans (hdp.trans ((F.D.pair l).hits false).symm)))
        · have hab : (Sum.inl ((F.D.pair l).firstDisc, (F.D.pair l).firstPoint false) : SheetDom ι) ≠
              Sum.inl ((F.D.pair l).secondDisc, (F.D.pair l).secondPoint false) := fun h => by
            injection h with h1
            exact (F.D.pair l).distinct_preimages false (Prod.mk.inj h1).1 (Prod.mk.inj h1).2
          exact F.whole_avoid_dp k p hp_int _ _ hab ((F.D.pair l).hits false)
            (hqp.trans (hq_lst.trans hdp))
      · by_contra hle; push Not at hle
        have ht1 : t = 1 := Subtype.ext (le_antisymm t.2.2 hle)
        subst ht1
        have hdp := F.D.sideArc_one l s
        have hab : (Sum.inl ((F.D.pair l).firstDisc, (F.D.pair l).firstPoint true) : SheetDom ι) ≠
            Sum.inl ((F.D.pair l).secondDisc, (F.D.pair l).secondPoint true) := fun h => by
          injection h with h1
          exact (F.D.pair l).distinct_preimages true (Prod.mk.inj h1).1 (Prod.mk.inj h1).2
        cases s
        · exact F.whole_avoid_dp k p hp_int _ _ hab ((F.D.pair l).hits true)
            (hqp.trans (hq_lst.trans (hdp.trans ((F.D.pair l).hits true).symm)))
        · exact F.whole_avoid_dp k p hp_int _ _ hab ((F.D.pair l).hits true)
            (hqp.trans (hq_lst.trans hdp))
    -- `q.1 ∈ interior W_env`
    have hp_th : swarmW04LensLift p ∈ Metric.thickening W.r_W parabLens4D :=
      Metric.self_subset_thickening W.hrW_pos _
        ⟨rfl, rfl, hp_int.1.le, hp_int.2.1.le, hp_int.2.2.le⟩
    obtain ⟨VW, hVWo, hpVW, hVW_sub, hVWinj, _⟩ :=
      exists_open_injOn_of_contMDiffOn_bijective_fderiv Metric.isOpen_thickening
        W.contMDiffOn_Ψ W.bij_fderiv_Ψ Metric.isOpen_thickening subset_rfl hp_th
    obtain ⟨eW, _, _, heW_tgt, heW_symm, _⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv hVWo (W.contMDiffOn_Ψ.mono hVW_sub)
        hVWinj (fun z hz => W.bij_fderiv_Ψ z (hVW_sub hz))
    have hUW_open : IsOpen (W.Ψ_W '' VW) := by
      have : W.Ψ_W '' VW = eW.source := by
        ext x; constructor
        · rintro ⟨z, hz, rfl⟩; rw [← heW_symm z hz]; exact eW.map_target (heW_tgt ▸ hz)
        · intro hx; exact ⟨eW x, heW_tgt ▸ eW.map_source hx,
            (heW_symm _ (heW_tgt ▸ eW.map_source hx)).trans (eW.left_inv hx)⟩
      rw [this]; exact eW.open_source
    let OtherF : Set M := ⋃ j : {j : ι // j ≠ i}, Set.range (A.F j.1).core
    have hOtherF_cl : IsClosed OtherF :=
      (hFG_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun j => (isCompact_range (A.F j.1).core.continuous).isClosed
    have hq_not_OtherF : q.1 ∉ OtherF := fun hm => by
      obtain ⟨⟨j, hji⟩, w, hw⟩ := mem_iUnion.mp hm
      exact F.whole_avoid_dp k p hp_int (Sum.inl (i, y)) (Sum.inl (j, w))
        (fun h => hji (Prod.mk.inj (Sum.inl.inj h)).1.symm) (hqi.symm.trans hw.symm) (hqp.trans hqi)
    let OtherHit : Set M := Q_hit \ {q.1}
    have hOtherHit_cl : IsClosed OtherHit := ((hHit_fin.image _).subset sdiff_subset).isClosed
    let OtherSide : Set M := Set.range (F.D.sideArc l (!s))
    have hOtherSide_cl : IsClosed OtherSide := (isCompact_range (F.D.sideArc_continuous l (!s))).isClosed
    have hq_not_OtherSide : q.1 ∉ OtherSide := by
      rintro ⟨t', ht'⟩
      have hne_st : (Sum.inl (pairArcIndex A F.D.pair (l, !s), F.D.sideParam l (!s) t') : SheetDom ι) ≠
          Sum.inl (i, y) := by
        intro h; injection h with h1
        have hi2 : pairArcIndex A F.D.pair (l, !s) = i := (Prod.mk.inj h1).1
        have hy2 : F.D.sideParam l (!s) t' = y := (Prod.mk.inj h1).2
        rw [hy_arc] at hy2
        have hdis := F.D.sideParam_disjoint_int l (!s) s (by cases s <;> decide)
          (hi2.trans hi_arc.symm) t' t
        exact hdis (by right; exact ht_open) hy2
      exact F.whole_avoid_dp k p hp_int _ _ hne_st (ht'.trans hqi) (hqp.trans hqi)
    have hq_Nl : q.1 ∈ interior (F.N l) :=
      F.image_sub l (hq_lst ▸ by cases s <;> [exact Or.inr ⟨t, rfl⟩; exact Or.inl ⟨t, rfl⟩])
    let U_q : Set M := (W.Ψ_W '' VW) ∩ interior (F.N l) ∩ Metric.ball q.1 (r_sep q / 2) ∩
      OtherFᶜ ∩ OtherHitᶜ ∩ OtherSideᶜ
    have hUq_open : IsOpen U_q :=
      (((((hUW_open.inter isOpen_interior).inter Metric.isOpen_ball).inter
        hOtherF_cl.isOpen_compl).inter hOtherHit_cl.isOpen_compl).inter hOtherSide_cl.isOpen_compl
    have hq_Uq : q.1 ∈ U_q :=
      ⟨⟨⟨⟨⟨⟨_, hpVW, hqp⟩, hq_Nl⟩, Metric.mem_ball_self (by linarith [hr_sep_pos q])⟩,
        hq_not_OtherF⟩, fun h => h.2 rfl⟩, hq_not_OtherSide⟩
    -- Open domain `Ω_F = OpenD2 × ball 0 1` on which `(A.F i).extMap` has bijective `fderiv`
    let Ω_F : Set Euc4 := {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1 ∧ ‖(euc4ToEuc2Prod z).2‖ < 1}
    have hΩF_open : IsOpen Ω_F :=
      (isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
        (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const)
    have hΩF_bij : ∀ z ∈ Ω_F, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((A.F i).extMap z) ∘ (A.F i).extMap) z) := fun z hz => by
      let sh : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1.le⟩,
        ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.le⟩)
      have hsh : handleToEuc4 sh = z := euc2ProdToEuc4_euc4ToEuc2Prod z
      simpa [hsh] using A.F_bij i sh
    have hy0_mem : euc2ProdToEuc4 (y.1, 0) ∈ Ω_F := by
      refine ⟨?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · exact mem_ball_zero_iff.mp hy_open
      · simp
    obtain ⟨VF, hVFo, hyVF, hVF_sub, hVFinj, _⟩ :=
      exists_open_injOn_of_contMDiffOn_bijective_fderiv hΩF_open
        (A.F i).contMDiff_extMap.contMDiffOn hΩF_bij hΩF_open subset_rfl hy0_mem
    have hpre_open : IsOpen (VF ∩ (A.F i).extMap ⁻¹' U_q) :=
      hVFo.inter (hUq_open.preimage (A.F i).contMDiff_extMap.continuous)
    have hy0_pre : euc2ProdToEuc4 (y.1, 0) ∈ VF ∩ (A.F i).extMap ⁻¹' U_q :=
      ⟨hyVF, by
        change (A.F i).extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)) ∈ U_q
        rw [(A.F i).extMap_eq]; exact hqi ▸ hq_Uq⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp hpre_open _ hy0_pre
    obtain ⟨r_od, hr_od_pos, hr_od_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball y.1 hy_open
    let r_y : ℝ := min (r₀ / 4) (r_od / 2)
    have hry_pos : 0 < r_y := lt_min (by positivity) (by positivity)
    have hry_cb : Metric.closedBall y.1 r_y ⊆ OpenD2 := fun u hu =>
      hr_od_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hu)
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))))
    -- `(A.F i).core '' {w : ClosedD2 | w.1 ∉ ball y.1 r_y}` is compact and avoids `q.1`!
    let RestFi : Set M := (A.F i).core '' {w : ClosedD2 | w.1 ∉ Metric.ball y.1 r_y}
    have hRestFi_cl : IsClosed RestFi :=
      ((Metric.isOpen_ball.preimage continuous_subtype_val).isClosed_compl.isCompact.image
        (A.F i).core.continuous).isClosed
    have hq_not_RestFi : q.1 ∉ RestFi := by
      rintro ⟨w, hw_out, hw_eq⟩
      have hwy : w ≠ y := fun h => hw_out (h ▸ Metric.mem_ball_self hry_pos)
      exact F.whole_avoid_dp k p hp_int (Sum.inl (i, w)) (Sum.inl (i, y))
        (fun h => hwy (Prod.mk.inj (Sum.inl.inj h)).2) (hw_eq.trans hqi) (hqp.trans hw_eq.symm)
    -- Shrink `r_y1 ≤ r_y` and `r_v > 0` so `extMap '' (closedBall y.1 r_y1 × closedBall 0 r_v)` avoids `RestFi`!
    have hpre2_open : IsOpen ((A.F i).extMap ⁻¹' RestFiᶜ) :=
      hRestFi_cl.isOpen_compl.preimage (A.F i).contMDiff_extMap.continuous
    have hy0_pre2 : euc2ProdToEuc4 (y.1, 0) ∈ (A.F i).extMap ⁻¹' RestFiᶜ := by
      change (A.F i).extMap (handleToEuc4 (y, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ RestFi
      rw [(A.F i).extMap_eq]; exact hqi ▸ hq_not_RestFi
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hpre2_open _ hy0_pre2
    let r_u : ℝ := min r_y (r₁ / 4)
    let r_v : ℝ := min (min (r₀ / 4) (r₁ / 4)) (1 / 2)
    have hru_pos : 0 < r_u := lt_min hry_pos (by positivity)
    have hrv_pos : 0 < r_v := lt_min (lt_min (by positivity) (by positivity)) (by norm_num)
    have hru_le_ry : r_u ≤ r_y := min_le_left _ _
    have hprod_dist : ∀ u v : Euc 2, dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (y.1, 0)) ≤
        dist u y.1 + ‖v‖ := fun u v => by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (u, v) - euc2ProdToEuc4 (y.1, 0) = euc2ProdToEuc4 (u - y.1, v) := by
        ext j; fin_cases j <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (u - y.1, v)‖ ^ 2 = ‖u - y.1‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc2ProdToEuc4]; ring
      nlinarith [norm_nonneg (euc2ProdToEuc4 (u - y.1, v)), norm_nonneg (u - y.1), norm_nonneg v]
    let Ω_loc : Set Euc4 := euc2ProdToEuc4 '' (Metric.ball y.1 r_u ×ˢ Metric.ball (0 : Euc 2) r_v)
    let K_loc : Set Euc4 := euc2ProdToEuc4 ''
      (Metric.closedBall y.1 (3 / 4 * r_u) ×ˢ Metric.closedBall (0 : Euc 2) (3 / 4 * r_v))
    have hΩloc_eq : Ω_loc = euc4ProdCLE ⁻¹' (Metric.ball y.1 r_u ×ˢ Metric.ball (0 : Euc 2) r_v) := by
      ext z; constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩; simpa [euc4ProdCLE] using huv
      · intro hz; exact ⟨euc4ProdCLE z, hz, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    have hΩloc_open : IsOpen Ω_loc :=
      hΩloc_eq ▸ (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage euc4ProdCLE.continuous
    have hKloc_cpt : IsCompact K_loc :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    have hKloc_sub : K_loc ⊆ Ω_loc := Set.image_mono (Set.prod_mono
      (Metric.closedBall_subset_ball (by linarith)) (Metric.closedBall_subset_ball (by linarith)))
    have hΩloc_r0 : Ω_loc ⊆ Metric.ball (euc2ProdToEuc4 (y.1, 0)) r₀ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [Metric.mem_ball] at hu hv ⊢; rw [dist_zero_right] at hv
      calc dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (y.1, 0)) ≤ dist u y.1 + ‖v‖ := hprod_dist u v
        _ < r_u + r_v := add_lt_add hu hv
        _ ≤ r₀ / 4 + r₀ / 4 := add_le_add (hru_le_ry.trans (min_le_left _ _))
            ((min_le_left _ _).trans (min_le_left _ _))
        _ < r₀ := by linarith
    have hΩloc_r1 : Ω_loc ⊆ Metric.ball (euc2ProdToEuc4 (y.1, 0)) r₁ := by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      rw [Metric.mem_ball] at hu hv ⊢; rw [dist_zero_right] at hv
      calc dist (euc2ProdToEuc4 (u, v)) (euc2ProdToEuc4 (y.1, 0)) ≤ dist u y.1 + ‖v‖ := hprod_dist u v
        _ < r_u + r_v := add_lt_add hu hv
        _ ≤ r₁ / 4 + r₁ / 4 := add_le_add (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))
        _ < r₁ := by linarith
    -- Pick a tiny shift vector `w_sh : Euc 2` moving `y.1` strictly off the 1D strip line of `(l, s)`!
    obtain ⟨η_sl, hη_sl_pos, hη_sl_spec⟩ := exists_slideBump4D_diffeo y.1 hru_pos
    let r_w : ℝ := min η_sl (r_u / 4)
    have hrw_pos : 0 < r_w := lt_min hη_sl_pos (by positivity)
    have hwy_ex : ∃ w_sh : Euc 2, ‖w_sh‖ ≤ r_w ∧
        ∀ t' : unitInterval, (y.1 + w_sh) ≠ (F.D.sideParam l s t' : Euc 2) := by
      -- Map `F.D.stripMap l s` takes `stripLine (stripY l s)` (horizontal line `v 1 = stripY l s`) to `sideParam l s`!
      let e_s := F.D.stripMap l s
      let z0 : Euc 2 := Stage3MixedWhitneyArcs.stripLine (F.D.stripY l s) t
      have hz0_eq : e_s z0 = y.1 := by rw [hy_arc]; rfl
      have hcont : ContinuousAt e_s z0 := (F.D.stripMap_contDiff l s).continuous.continuousAt
      obtain ⟨δ_w, hδw_pos, hδw_sub⟩ := Metric.continuousAt_iff.mp hcont r_w hrw_pos
      let z1 : Euc 2 := z0 + WithLp.toLp 2 ![(0 : ℝ), δ_w / 2]
      have hdz : dist z1 z0 < δ_w := by
        rw [dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [abs_of_pos hδw_pos]; linarith
      let w_sh : Euc 2 := e_s z1 - y.1
      refine ⟨w_sh, ?_, fun t' hEq => ?_⟩
      · have h := hδw_sub hdz; rw [hz0_eq, dist_eq_norm] at h; exact h.le
      · rw [show y.1 + w_sh = e_s z1 by dsimp only [w_sh]; abel] at hEq
        have hinj : z1 = Stage3MixedWhitneyArcs.stripLine (F.D.stripY l s) t' :=
          e_s.injective hEq
        have hc1 := congrArg (fun v : Euc 2 => v 1) hinj
        change F.D.stripY l s + δ_w / 2 = F.D.stripY l s at hc1
        linarith
    obtain ⟨w_sh, hw_le, hw_off⟩ := hwy_ex
    obtain ⟨Φ4, hΦ4_eq, hΦ4_cd, hΦ4_scd, hΦ4_snd, hΦ4_smallv, hΦ4_out⟩ :=
      hη_sl_spec hrv_pos w_sh (hw_le.trans (min_le_left _ _))
    have hΦ4_supp : ∀ z : Euc4, z ∉ K_loc → Φ4 z = z ∧ Φ4.symm z = z := fun z hz => by
      have hz_eq : z = euc2ProdToEuc4 (euc4FstCLM z, euc4SndCLM z) :=
        (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
      rw [hz_eq]
      apply hΦ4_out
      by_contra hnot; push Not at hnot
      exact hz ⟨(euc4FstCLM z, euc4SndCLM z),
        ⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hnot.1.le),
         mem_closedBall_zero_iff.mpr hnot.2.le⟩, hz_eq.symm⟩
    obtain ⟨Φ_q, hΦq_on, hΦq_out⟩ := swarmW09B_lift_euc4_diffeo_to_manifold
      hΩloc_open hKloc_cpt hKloc_sub
      (A.F i).contMDiff_extMap.contMDiffOn
      (fun z hz => hΩF_bij z (hVF_sub (hr₀_sub (hΩloc_r0 hz)).1))
      (hVFinj.mono fun z hz => (hr₀_sub (hΩloc_r0 hz)).1)
      Φ4 hΦ4_cd hΦ4_scd hΦ4_supp
    let g2 : Euc 2 ≃ₜ Euc 2 := {
      toFun := fun u => euc4FstCLM (Φ4 (euc2ProdToEuc4 (u, 0)))
      invFun := fun u => euc4FstCLM (Φ4.symm (euc2ProdToEuc4 (u, 0)))
      left_inv := fun u => by
        have hs : euc4SndCLM (Φ4 (euc2ProdToEuc4 (u, 0))) = 0 := by
          rw [(hΦ4_snd _).1]; exact (congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0)))
        have heq : euc2ProdToEuc4 (euc4FstCLM (Φ4 (euc2ProdToEuc4 (u, 0))), 0) =
            Φ4 (euc2ProdToEuc4 (u, 0)) := by rw [← hs]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
        rw [heq, Φ4.symm_apply_apply]
        exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
      right_inv := fun u => by
        have hs : euc4SndCLM (Φ4.symm (euc2ProdToEuc4 (u, 0))) = 0 := by
          rw [(hΦ4_snd _).2]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
        have heq : euc2ProdToEuc4 (euc4FstCLM (Φ4.symm (euc2ProdToEuc4 (u, 0))), 0) =
            Φ4.symm (euc2ProdToEuc4 (u, 0)) := by rw [← hs]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
        rw [heq, Φ4.apply_symm_apply]
        exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))
      continuous_toFun := euc4FstCLM.continuous.comp (Φ4.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
      continuous_invFun := euc4FstCLM.continuous.comp (Φ4.symm.continuous.comp
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))) }
    let S_q : Set M := (A.F i).extMap '' K_loc
    have hSq_sub_Uq : S_q ⊆ U_q := by
      rintro _ ⟨z, hz, rfl⟩; exact (hr₀_sub (hΩloc_r0 (hKloc_sub hz))).2
    have hSq_disj_Rest : Disjoint S_q RestFi := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩
      exact hr₁_sub (hΩloc_r1 (hKloc_sub hz))
    have hru_cb : Metric.closedBall y.1 r_u ⊆ OpenD2 :=
      (Metric.closedBall_subset_closedBall hru_le_ry).trans hry_cb
    have hSq_disj_Rest_u : Disjoint S_q ((A.F i).core '' {w : ClosedD2 | w.1 ∉ Metric.ball y.1 r_u}) := by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ ⟨w, hw_out, hw_eq⟩
      by_cases hwy : w.1 ∈ Metric.ball y.1 r_y
      · have hw_r0 : euc2ProdToEuc4 (w.1, 0) ∈ Metric.ball (euc2ProdToEuc4 (y.1, 0)) r₀ := by
          rw [Metric.mem_ball]
          calc dist (euc2ProdToEuc4 (w.1, 0)) (euc2ProdToEuc4 (y.1, 0))
              ≤ dist w.1 y.1 + ‖(0 : Euc 2)‖ := hprod_dist w.1 0
            _ < r_y + 0 := by rw [norm_zero]; exact add_lt_add_right (Metric.mem_ball.mp hwy) 0
            _ ≤ r₀ / 4 := by rw [add_zero]; exact min_le_left _ _
            _ < r₀ := by linarith
        have hEq_ext : (A.F i).extMap z = (A.F i).extMap (euc2ProdToEuc4 (w.1, 0)) := by
          rw [← hw_eq]; symm
          exact (A.F i).extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hz_eq := hVFinj (hr₀_sub (hΩloc_r0 (hKloc_sub hz))).1 (hr₀_sub hw_r0).1 hEq_ext
        rcases hKloc_sub hz with ⟨⟨u, v⟩, ⟨hu, _⟩, huv⟩
        rw [← huv] at hz_eq
        have huw : u = w.1 := by
          have := congrArg (fun a => (euc4ToEuc2Prod a).1) hz_eq
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hw_out (huw ▸ hu)
      · exact Set.disjoint_left.mp hSq_disj_Rest ⟨z, hz, rfl⟩ ⟨w, hwy, hw_eq⟩
    refine ⟨i, y, r_u, Φ_q, S_q, g2, hru_pos, hru_cb, hqi,
      hKloc_cpt.image (A.F i).contMDiff_extMap.continuous,
      fun x hx => Set.image_mono hVW_sub (hSq_sub_Uq hx).1.1.1.1.1,
      fun x hx => (hSq_sub_Uq hx).1.1.1.2,
      (F.N_pw hlk).mono_left fun x hx => interior_subset (hSq_sub_Uq hx).1.1.1.1.2,
      (F.N_avoid l).mono_left fun x hx => interior_subset (hSq_sub_Uq hx).1.1.1.1.2,
      euc4FstCLM.contDiff.comp (hΦ4_cd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))),
      euc4FstCLM.contDiff.comp (hΦ4_scd.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const))),
      fun u hu => by
        have hge : 3 / 4 * r_u ≤ ‖u - y.1‖ := by
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hu; linarith
        have ho := hΦ4_out u 0 (Or.inl hge)
        exact ⟨by change euc4FstCLM (Φ4 (euc2ProdToEuc4 (u, 0))) = u; rw [ho.1]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0)),
               by change euc4FstCLM (Φ4.symm (euc2ProdToEuc4 (u, 0))) = u; rw [ho.2]; exact congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u, 0))⟩,
      hΦq_out,
      fun j hji => Set.disjoint_left.mpr fun x hx hxj =>
        (hSq_sub_Uq hx).1.1.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, hxj⟩),
      hSq_disj_Rest_u,
      fun w hw => by
        have hw_mem : euc2ProdToEuc4 (w, 0) ∈ Ω_loc :=
          ⟨(w, 0), ⟨hw, Metric.mem_ball_self hrv_pos⟩, rfl⟩
        have ho := hΦq_on _ hw_mem
        have hs1 : euc4SndCLM (Φ4 (euc2ProdToEuc4 (w, 0))) = 0 := by
          rw [(hΦ4_snd _).1]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (w, 0))
        have hs2 : euc4SndCLM (Φ4.symm (euc2ProdToEuc4 (w, 0))) = 0 := by
          rw [(hΦ4_snd _).2]; exact congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (w, 0))
        constructor
        · change Φ_q ((A.F i).extMap (euc2ProdToEuc4 (w, 0))) = (A.F i).extMap (euc2ProdToEuc4 (g2 w, 0))
          rw [ho.1]; congr 1; dsimp only [g2]; rw [← hs1, euc2ProdToEuc4_euc4ToEuc2Prod]
        · change Φ_q.toHomeomorph.symm ((A.F i).extMap (euc2ProdToEuc4 (w, 0))) = (A.F i).extMap (euc2ProdToEuc4 (g2.symm w, 0))
          rw [ho.2]; congr 1; dsimp only [g2]; rw [← hs2, euc2ProdToEuc4_euc4ToEuc2Prod],
      fun w hw a b hab hEq hhit => by
        have hw_mem : euc2ProdToEuc4 (w, 0) ∈ Ω_loc :=
          ⟨(w, 0), ⟨hw, Metric.mem_ball_self hrv_pos⟩, rfl⟩
        have hw_Uq : discCoreMap4D (A.F i) w ∈ U_q := (hr₀_sub (hΩloc_r0 hw_mem)).2
        have hw_cl : w ∈ ClosedD2 := Metric.ball_subset_closedBall (hru_cb (Metric.ball_subset_closedBall hw))
        have hw_rest : discCoreMap4D (A.F i) w ∉ RestFi := hr₁_sub (hΩloc_r1 hw_mem)
        have huniq : ∀ c : SheetDom ι, discCoreMap4D (A.F i) w = sheetCore A.F A.G c →
            c = Sum.inl (i, ⟨w, hw_cl⟩) := by
          intro c hc
          rcases c with ⟨j, u⟩ | ⟨j, u⟩
          · by_cases hji : j = i
            · subst hji
              have hu_ball : u.1 ∈ Metric.ball y.1 r_y := by
                by_contra hnot; exact hw_rest ⟨u, hnot, hc.symm⟩
              have hu_r0 : euc2ProdToEuc4 (u.1, 0) ∈ Metric.ball (euc2ProdToEuc4 (y.1, 0)) r₀ := by
                rw [Metric.mem_ball]
                calc dist (euc2ProdToEuc4 (u.1, 0)) (euc2ProdToEuc4 (y.1, 0))
                    ≤ dist u.1 y.1 + ‖(0 : Euc 2)‖ := hprod_dist u.1 0
                  _ < r_y + 0 := by rw [norm_zero]; exact add_lt_add_right (Metric.mem_ball.mp hu_ball) 0
                  _ ≤ r₀ / 4 := by rw [add_zero]; exact min_le_left _ _
                  _ < r₀ := by linarith
              have hext : (A.F j).extMap (euc2ProdToEuc4 (w, 0)) = (A.F j).extMap (euc2ProdToEuc4 (u.1, 0)) :=
                hc.trans ((A.F j).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              have hz := hVFinj (hr₀_sub (hΩloc_r0 hw_mem)).1 (hr₀_sub hu_r0).1 hext
              have hwu : w = u.1 := by
                have := congrArg (fun t => (euc4ToEuc2Prod t).1) hz
                simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
              congr 1; exact Prod.ext rfl (Subtype.ext hwu.symm)
            · exact False.elim (hw_Uq.1.1.2 (mem_iUnion.mpr ⟨⟨j, hji⟩, u, hc.symm⟩))
          · exact False.elim (Set.disjoint_left.mp (F.N_avoid l) (interior_subset hw_Uq.1.1.1.1.2)
              (Or.inr (mem_iUnion.mpr ⟨j, u, hc.symm⟩)))
        exact hab ((huniq a hhit).trans (huniq b (hhit.trans hEq)).symm),
      fun l' s' t' hEq => by
        have hq_mem : q.1 ∈ S_q := ⟨euc2ProdToEuc4 (y.1, 0),
          ⟨(y.1, 0), ⟨Metric.mem_closedBall_self (by positivity), mem_closedBall_zero_iff.mpr (by positivity)⟩, rfl⟩,
          ((A.F i).extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)).trans hqi.symm⟩
        have hΦq_mem : Φ_q q.1 ∈ S_q :=
          Φ_q.image_subset_of_supported (fun x hx => (hΦq_out x hx).1) subset_rfl ⟨q.1, hq_mem, rfl⟩
        have hll' : l' = l := by
          by_contra hne
          exact Set.disjoint_left.mp (F.N_pw hne)
            (interior_subset (F.image_sub l' (by cases s' <;> [exact Or.inr ⟨t', rfl⟩; exact Or.inl ⟨t', rfl⟩])))
            (hEq ▸ interior_subset (hSq_sub_Uq hΦq_mem).1.1.1.1.2)
        subst hll'
        have hss' : s' = s := by
          by_contra hne
          have hs'_eq : s' = !s := by cases s <;> cases s' <;> simp_all
          rw [hs'_eq] at hEq
          exact (hSq_sub_Uq hΦq_mem).2 ⟨t', hEq.symm⟩
        subst hss'
        have hΦq_val : Φ_q q.1 = discCoreMap4D (A.F i) (y.1 + w_sh) := by
          rw [hqi, ← discCoreMap4D_eq_core]
          have ho := (hΦq_on _ ⟨(y.1, 0), ⟨Metric.mem_ball_self hru_pos, Metric.mem_ball_self hrv_pos⟩, rfl⟩).1
          change Φ_q ((A.F i).extMap (euc2ProdToEuc4 (y.1, 0))) = _
          rw [ho, hΦ4_eq, slideBump4D_at_center_of_small_v y.1 w_sh hru_pos hrv_pos
            (by rw [norm_zero]; positivity)]
          rfl
        have hyw_ball : y.1 + w_sh ∈ Metric.ball y.1 r_u := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
          exact lt_of_le_of_lt (hw_le.trans (min_le_right _ _)) (by linarith)
        have hparam_eq : (A.F i).extMap (euc2ProdToEuc4 (y.1 + w_sh, 0)) =
            (A.F i).core (F.D.sideParam l' s' t') := by
          rw [← hΦq_val, hEq]; cases hi_arc; rfl
        have hpt_ball : (F.D.sideParam l' s' t' : Euc 2) ∈ Metric.ball y.1 r_y := by
          by_contra hnot
          have hmem_rest : Φ_q q.1 ∈ RestFi := ⟨F.D.sideParam l' s' t', hnot, hparam_eq.symm.trans hΦq_val.symm⟩
          exact Set.disjoint_left.mp hSq_disj_Rest hΦq_mem hmem_rest
        have hpt_r0 : euc2ProdToEuc4 ((F.D.sideParam l' s' t' : Euc 2), 0) ∈
            Metric.ball (euc2ProdToEuc4 (y.1, 0)) r₀ := by
          rw [Metric.mem_ball]
          calc dist (euc2ProdToEuc4 ((F.D.sideParam l' s' t' : Euc 2), 0)) (euc2ProdToEuc4 (y.1, 0))
              ≤ dist (F.D.sideParam l' s' t' : Euc 2) y.1 + ‖(0 : Euc 2)‖ := hprod_dist _ 0
            _ < r_y + 0 := by rw [norm_zero]; exact add_lt_add_right (Metric.mem_ball.mp hpt_ball) 0
            _ ≤ r₀ / 4 := by rw [add_zero]; exact min_le_left _ _
            _ < r₀ := by linarith
        have hyw_r0 : euc2ProdToEuc4 (y.1 + w_sh, 0) ∈ Metric.ball (euc2ProdToEuc4 (y.1, 0)) r₀ :=
          hΩloc_r0 ⟨(y.1 + w_sh, 0), ⟨hyw_ball, Metric.mem_ball_self hrv_pos⟩, rfl⟩
        have hz := hVFinj (hr₀_sub hyw_r0).1 (hr₀_sub hpt_r0).1
          (hparam_eq.trans ((A.F i).extMap_eq (_, ⟨0, mem_closedBall_self zero_le_one⟩)).symm)
        have hxy : y.1 + w_sh = (F.D.sideParam l' s' t' : Euc 2) := by
          have := congrArg (fun a => (euc4ToEuc2Prod a).1) hz
          simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using this
        exact hw_off t' hxy,
      fun p' hp' hne hmem => (hSq_sub_Uq hmem).1.2 ⟨hp', hne⟩⟩
  choose iq yq ryq Φq Sq g2q hryq_pos hryq_cb hq_eq hSq_cpt hSq_W hSq_ball hSq_Nk hSq_KG
    hg2_cd hg2_scd hg2_out hΦq_out hSq_othF hSq_restF hΦq_core hball_nodp hΦq_off hSq_othHit using hstep
  have hSq_pw : Pairwise (fun a b : Q_bad => Disjoint (Sq a) (Sq b)) := by
    intro a b hab
    rw [Set.disjoint_left]; intro x hxa hxb
    have ha := Metric.mem_ball.mp (hSq_ball a hxa)
    have hb := Metric.mem_ball.mp (hSq_ball b hxb)
    have htri := dist_triangle a.1 x b.1
    rw [dist_comm a.1 x] at htri
    have h1 := hr_sep_le a b hab.symm
    have h2 := hr_sep_le b a hab
    rw [dist_comm] at h2
    linarith
  obtain ⟨Φ, hΦ_on, hΦ_off⟩ := swarmW09B_compose_lf_diffeos Φq Sq
    (fun q => (hSq_cpt q).isClosed) (locallyFinite_of_finite _) hSq_pw hΦq_out
  let Supp : Set M := ⋃ q : Q_bad, Sq q
  have hSupp_cpt : IsCompact Supp := isCompact_iUnion hSq_cpt
  have hSupp_W : Supp ⊆ W_env := Set.iUnion_subset hSq_W
  have hSupp_Nk : Disjoint Supp (F.N k) := Set.disjoint_iUnion_left.mpr hSq_Nk
  have hSupp_KG : Disjoint Supp (K_fill ∪ ⋃ j, Set.range (A.G j).core) :=
    Set.disjoint_iUnion_left.mpr hSq_KG
  have hΦ_fix : ∀ x ∉ Supp, Φ x = x ∧ Φ.toHomeomorph.symm x = x := fun x hx =>
    hΦ_off x fun q hq => hx (mem_iUnion.mpr ⟨q, hq⟩)
  have hΦ_Wenv : Φ '' W_env = W_env := by
    apply subset_antisymm
    · exact Φ.image_subset_of_supported (fun x hx => (hΦ_fix x hx).1) hSupp_W
    · intro x hx
      refine ⟨Φ.toHomeomorph.symm x, ?_, Φ.toHomeomorph.apply_symm_apply x⟩
      exact Φ.symm.image_subset_of_supported (fun y hy => (hΦ_fix y hy).2) hSupp_W ⟨x, hx, rfl⟩
  have hΦq_maps_Fi : ∀ (q : Q_bad) (i : ι), Φq q '' Set.range (A.F i).core ⊆ Set.range (A.F i).core ∧
      (Φq q).toHomeomorph.symm '' Set.range (A.F i).core ⊆ Set.range (A.F i).core := by
    intro q i
    constructor <;> (
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      by_cases hmem : (A.F i).core u ∈ Sq q
      · have hi : iq q = i := by
          by_contra hne; exact Set.disjoint_left.mp (hSq_othF q i (Ne.symm hne)) hmem ⟨u, rfl⟩
        subst hi
        have hu_ball : u.1 ∈ Metric.ball (yq q).1 (ryq q) := by
          by_contra hnot; exact Set.disjoint_left.mp (hSq_restF q) hmem ⟨u, hnot, rfl⟩
        rw [← discCoreMap4D_eq_core]
        first
        | (rw [(hΦq_core q u.1 hu_ball).1]
           have hg_ball : g2q q u.1 ∈ Metric.ball (yq q).1 (ryq q) := by
             by_contra hnot
             have := (hg2_out q _ hnot).2; rw [(g2q q).symm_apply_apply] at this
             exact hnot (this ▸ hu_ball)
           have hg_cl : g2q q u.1 ∈ ClosedD2 :=
             Metric.ball_subset_closedBall (hryq_cb q (Metric.ball_subset_closedBall hg_ball))
           exact ⟨⟨g2q q u.1, hg_cl⟩, (discCoreMap4D_eq_core _ _).symm⟩)
        | (rw [(hΦq_core q u.1 hu_ball).2]
           have hg_ball : (g2q q).symm u.1 ∈ Metric.ball (yq q).1 (ryq q) := by
             by_contra hnot
             have := (hg2_out q _ hnot).1; rw [(g2q q).apply_symm_apply] at this
             exact hnot (this ▸ hu_ball)
           have hg_cl : (g2q q).symm u.1 ∈ ClosedD2 :=
             Metric.ball_subset_closedBall (hryq_cb q (Metric.ball_subset_closedBall hg_ball))
           exact ⟨⟨(g2q q).symm u.1, hg_cl⟩, (discCoreMap4D_eq_core _ _).symm⟩)
      · first
        | (rw [(hΦq_out q _ hmem).1]; exact ⟨u, rfl⟩)
        | (rw [(hΦq_out q _ hmem).2]; exact ⟨u, rfl⟩))
  have hΦ_Fi : ∀ i, Φ '' Set.range (A.F i).core = Set.range (A.F i).core := fun i => by
    apply subset_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hm : x ∈ Supp
      · obtain ⟨q, hq⟩ := mem_iUnion.mp hm; rw [(hΦ_on q x hq).1]; exact (hΦq_maps_Fi q i).1 ⟨x, hx, rfl⟩
      · rw [(hΦ_fix x hm).1]; exact hx
    · intro x hx
      refine ⟨Φ.toHomeomorph.symm x, ?_, Φ.toHomeomorph.apply_symm_apply x⟩
      by_cases hm : x ∈ Supp
      · obtain ⟨q, hq⟩ := mem_iUnion.mp hm; rw [(hΦ_on q x hq).2]; exact (hΦq_maps_Fi q i).2 ⟨x, hx, rfl⟩
      · rw [(hΦ_fix x hm).2]; exact hx
  refine ⟨Φ, Supp, hSupp_cpt, hSupp_W, hSupp_Nk, hSupp_KG, hΦ_fix, hΦ_Wenv, hΦ_Fi, ?_, ?_, ?_, ?_⟩
  · -- Off ALL Whitney guide arcs
    intro p hp l s t hEq
    have hmem_F : Φ (W.wCore p) ∈ Set.range (A.F (pairArcIndex A F.D.pair (l, s))).core :=
      hEq ▸ ⟨F.D.sideParam l s t, rfl⟩
    have hp_F : W.wCore p ∈ Set.range (A.F (pairArcIndex A F.D.pair (l, s))).core := by
      have := hΦ_Fi (pairArcIndex A F.D.pair (l, s))
      rw [← this] at hmem_F
      obtain ⟨x, hx, hxf⟩ := hmem_F; rwa [← Φ.toHomeomorph.injective hxf]
    obtain ⟨y, hy⟩ := hp_F
    have hp_hit : W.wCore p ∈ Q_hit := ⟨(p, pairArcIndex A F.D.pair (l, s), y), ⟨hp, hy.symm⟩, rfl⟩
    by_cases hbad : W.wCore p ∈ Arcs
    · let q : Q_bad := ⟨W.wCore p, ⟨hp_hit, hbad⟩⟩
      by_cases hqS : q.1 ∈ Sq q
      · rw [(hΦ_on q q.1 hqS).1] at hEq; exact hΦq_off q l s t hEq
      · rw [(hΦq_out q q.1 hqS).1.symm] at hEq
        have hnot_oth : ∀ q' : Q_bad, q.1 ∉ Sq q' := fun q' hmem => by
          by_cases he : q' = q
          · exact hqS (he ▸ hmem)
          · exact hSq_othHit q' q.1 hp_hit (fun h => he (Subtype.ext h.symm)) hmem
        rw [(hΦ_off q.1 hnot_oth).1] at hEq
        exact hΦq_off q l s t ((hΦq_out q q.1 hqS).1.trans hEq)
    · have hnotS : W.wCore p ∉ Supp := fun hm => by
        obtain ⟨q, hq⟩ := mem_iUnion.mp hm
        exact hSq_othHit q (W.wCore p) hp_hit (fun h => hbad (h ▸ q.2.2)) hq
      rw [(hΦ_fix _ hnotS).1] at hEq
      exact hbad (mem_iUnion.mpr ⟨l, by rw [← hEq]; cases s <;> [exact Or.inr ⟨t, rfl⟩; exact Or.inl ⟨t, rfl⟩]⟩)
  · -- Transversality to ALL `A.F i`
    intro i p hp y hEq
    have hW_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p :=
      (swarmW04_wCore_contMDiffOn W).contMDiffAt
        ((Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous).mem_nhds
          (Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩))
    have hF_md : ∀ u, ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (A.F i)) u :=
      fun _ => (swarmW03_contMDiff_discCoreMap4D (A.F i)).contMDiffAt
    by_cases hm : discCoreMap4D (A.F i) y.1 ∈ Supp
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hm
      have hi : iq q = i := by
        by_contra hne; exact Set.disjoint_left.mp (hSq_othF q i (Ne.symm hne)) hq
          ⟨y, (discCoreMap4D_eq_core _ y).symm⟩
      subst hi
      have hy_ball : y.1 ∈ Metric.ball (yq q).1 (ryq q) := by
        by_contra hnot; exact Set.disjoint_left.mp (hSq_restF q) hq
          ⟨y, hnot, (discCoreMap4D_eq_core _ y).symm⟩
      have hgy_ball : (g2q q).symm y.1 ∈ Metric.ball (yq q).1 (ryq q) := by
        by_contra hnot
        have := (hg2_out q _ hnot).1; rw [(g2q q).apply_symm_apply] at this
        exact hnot (this ▸ hy_ball)
      have hgy_cl : (g2q q).symm y.1 ∈ ClosedD2 :=
        Metric.ball_subset_closedBall (hryq_cb q (Metric.ball_subset_closedBall hgy_ball))
      have hpre_eq : Φ (discCoreMap4D (A.F (iq q)) ((g2q q).symm y.1)) = discCoreMap4D (A.F (iq q)) y.1 := by
        have h1 : Φq q (discCoreMap4D (A.F (iq q)) ((g2q q).symm y.1)) = discCoreMap4D (A.F (iq q)) y.1 := by
          rw [(hΦq_core q _ hgy_ball).1, (g2q q).apply_symm_apply]
        have hmem_s : discCoreMap4D (A.F (iq q)) ((g2q q).symm y.1) ∈ Sq q := by
          have := (Φq q).symm.image_subset_of_supported (fun x hx => (hΦq_out q x hx).2) subset_rfl ⟨_, hq, rfl⟩
          rwa [← h1, (Φq q).toHomeomorph.symm_apply_apply] at this
        rw [(hΦ_on q _ hmem_s).1, h1]
      have htr0 := F.whole_F_tr k (iq q) p hp ⟨(g2q q).symm y.1, hgy_cl⟩
      have htr1 := swarmW10B2_isManifoldTransverseAt_postcomp_diffeo Φ hW_md (hF_md _) htr0
      have htr2 := swarmW10_isManifoldTransverseAt_comp_right_diffeo2
        (Φ.contMDiff.contMDiffAt.comp p hW_md) (Φ.contMDiff.contMDiffAt.comp _ (hF_md _))
        (hg2_scd q) (hg2_cd q) htr1
      have hU_open : IsOpen ((⋃ q' : {q' : Q_bad // q' ≠ q}, Sq q'.1)ᶜ) :=
        (isCompact_iUnion fun q' : {q' : Q_bad // q' ≠ q} => hSq_cpt q'.1).isClosed.isOpen_compl
      have hy_not_oth : discCoreMap4D (A.F (iq q)) y.1 ∈ (⋃ q' : {q' : Q_bad // q' ≠ q}, Sq q'.1)ᶜ := by
        intro hmem; obtain ⟨⟨q', hne⟩, hq'⟩ := mem_iUnion.mp hmem
        exact Set.disjoint_left.mp (hSq_pw hne) hq' hq
      have hevg : (Φ ∘ discCoreMap4D (A.F (iq q))) ∘ (g2q q).symm =ᶠ[𝓝 y.1] discCoreMap4D (A.F (iq q)) := by
        have hN1 : Metric.ball (yq q).1 (ryq q) ∈ 𝓝 y.1 := Metric.isOpen_ball.mem_nhds hy_ball
        have hN2 : (discCoreMap4D (A.F (iq q))) ⁻¹' (⋃ q' : {q' : Q_bad // q' ≠ q}, Sq q'.1)ᶜ ∈ 𝓝 y.1 :=
          (hF_md y.1).continuousAt.preimage_mem_nhds (hU_open.mem_nhds hy_not_oth)
        filter_upwards [Filter.inter_mem hN1 hN2] with u ⟨hu_b, hu_no⟩
        have hgu_b : (g2q q).symm u ∈ Metric.ball (yq q).1 (ryq q) := by
          by_contra hnot
          have := (hg2_out q _ hnot).1; rw [(g2q q).apply_symm_apply] at this
          exact hnot (this ▸ hu_b)
        change Φ (discCoreMap4D (A.F (iq q)) ((g2q q).symm u)) = discCoreMap4D (A.F (iq q)) u
        have hq_step : Φq q (discCoreMap4D (A.F (iq q)) ((g2q q).symm u)) = discCoreMap4D (A.F (iq q)) u := by
          rw [(hΦq_core q _ hgu_b).1, (g2q q).apply_symm_apply]
        by_cases hus : discCoreMap4D (A.F (iq q)) ((g2q q).symm u) ∈ Sq q
        · rw [(hΦ_on q _ hus).1, hq_step]
        · have heq_u : discCoreMap4D (A.F (iq q)) ((g2q q).symm u) = discCoreMap4D (A.F (iq q)) u := by
            rw [← hq_step, (hΦq_out q _ hus).1]
          rw [heq_u]
          refine (hΦ_off _ fun q' hq' => ?_).1
          by_cases he : q' = q
          · exact hus (heq_u.symm ▸ he ▸ hq')
          · exact hu_no (mem_iUnion.mpr ⟨⟨q', he⟩, hq'⟩)
      exact swarmW10B2_isManifoldTransverseAt_congr EventuallyEq.rfl hevg htr2 hEq
    · have htr0 := F.whole_F_tr k i p hp y
      have htr1 := swarmW10B2_isManifoldTransverseAt_postcomp_diffeo Φ hW_md (hF_md y.1) htr0
      have hevg : Φ ∘ discCoreMap4D (A.F i) =ᶠ[𝓝 y.1] discCoreMap4D (A.F i) := by
        filter_upwards [(hF_md y.1).continuousAt.preimage_mem_nhds
          (hSupp_cpt.isClosed.isOpen_compl.mem_nhds hm)] with u hu
        exact (hΦ_fix _ hu).1
      exact swarmW10B2_isManifoldTransverseAt_congr EventuallyEq.rfl hevg htr1 hEq
  · -- Transversality to ALL `A.G i` (`Supp` is disjoint from `⋃ i, range (A.G i).core`!)
    intro i s p hp u hu hEq
    have hG_not : sphereLocalCoreMap4D (A.G i) s u ∉ Supp := fun hm =>
      Set.disjoint_left.mp hSupp_KG hm (Or.inr (mem_iUnion.mpr ⟨i, sphereLocalParam4D s u,
        ((A.G i).extMap_eq _ ⟨0, mem_closedBall_self zero_le_one⟩).symm⟩))
    have hW_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ W.wCore p :=
      (swarmW04_wCore_contMDiffOn W).contMDiffAt
        ((Metric.isOpen_thickening.preimage swarmW04_contDiff_lensLift.continuous).mem_nhds
          (Metric.self_subset_thickening W.hrW_pos _ ⟨rfl, rfl, hp.1.le, hp.2.1.le, hp.2.2.le⟩))
    have hG_md : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalCoreMap4D (A.G i) s) u :=
      ((A.G i).contMDiff_extMap.comp (contDiff_sphereLocalParam4D s |>.prodMk contDiff_const).contMDiff).contMDiffAt
    have htr1 := swarmW10B2_isManifoldTransverseAt_postcomp_diffeo Φ hW_md hG_md
      (F.whole_G_tr k i s p hp u hu)
    have hevg : Φ ∘ sphereLocalCoreMap4D (A.G i) s =ᶠ[𝓝 u] sphereLocalCoreMap4D (A.G i) s := by
      filter_upwards [hG_md.continuousAt.preimage_mem_nhds
        (hSupp_cpt.isClosed.isOpen_compl.mem_nhds hG_not)] with v hv
      exact (hΦ_fix _ hv).1
    exact swarmW10B2_isManifoldTransverseAt_congr EventuallyEq.rfl hevg htr1 hEq
  · -- `whole_avoid_dp`
    intro p hp a b hab hEq hhit
    by_cases hm : W.wCore p ∈ Supp
    · obtain ⟨q, hq⟩ := mem_iUnion.mp hm
      have hΦp_S : Φ (W.wCore p) ∈ Sq q := by
        rw [(hΦ_on q _ hq).1]
        exact (Φq q).image_subset_of_supported (fun x hx => (hΦq_out q x hx).1) subset_rfl ⟨_, hq, rfl⟩
      rw [hhit] at hΦp_S
      rcases a with ⟨j, u⟩ | ⟨j, u⟩
      · have hj : iq q = j := by
          by_contra hne; exact Set.disjoint_left.mp (hSq_othF q j (Ne.symm hne)) hΦp_S ⟨u, rfl⟩
        subst hj
        have hu_b : u.1 ∈ Metric.ball (yq q).1 (ryq q) := by
          by_contra hnot; exact Set.disjoint_left.mp (hSq_restF q) hΦp_S ⟨u, hnot, rfl⟩
        exact hball_nodp q u.1 hu_b (Sum.inl (iq q, u)) b hab hEq (discCoreMap4D_eq_core _ u)
      · exact Set.disjoint_left.mp (hSq_KG q) hΦp_S (Or.inr (mem_iUnion.mpr ⟨j, u, rfl⟩))
    · rw [(hΦ_fix _ hm).1] at hhit
      exact F.whole_avoid_dp k p hp a b hab hEq hhit

/-- **Clean Boundary Margin Corollary**:
Given the arc-avoiding diffeomorphisms `Φ k` for `F : SwarmW04GWholeFamily A`, yields for every pair
`k : F.D.κ` a positive margin `δ_clean k > 0` such that
`(F.W k).Ψ_W '' Metric.thickening (δ_clean k) parabLensBdry4D ⊆ interior (F.N k)` avoids:
1. all foreign shifted Whitney cores `Φ l '' ((F.W l).wCore '' parabLens2D)` (`l ≠ k`),
2. own interior `F'`-hits (`stage3WhitneyObstacle P A.F`),
3. own self-double points of `(F.W k).wCore`,
4. `K ∪ ⋃ P.boundary` and all `A.G i` cores. -/
theorem swarmW10_exists_clean_bdry_margin (F : SwarmW04GWholeFamily A)
    (Φ : F.D.κ → SmoothDiffeo4D M) (Supp : F.D.κ → Set M)
    (hSupp_W : ∀ k, Supp k ⊆ (F.W k).Ψ_W '' Metric.thickening (F.W k).r_W parabLens4D)
    (hSupp_Nk : ∀ k, Disjoint (Supp k) (F.N k))
    (hΦ_fix : ∀ k x, x ∉ Supp k → Φ k x = x ∧ (Φ k).toHomeomorph.symm x = x)
    (hΦ_off : ∀ k, ∀ p ∈ parabLensInt2D, ∀ l (s : Bool) (t : unitInterval),
      Φ k ((F.W k).wCore p) ≠ F.D.sideArc l s t) :
    ∀ k : F.D.κ, ∃ δ_clean : ℝ, 0 < δ_clean ∧
      δ_clean ≤ (F.W k).r_top ∧ δ_clean ≤ F.ρ_cl k ∧ δ_clean ≤ (F.W k).r_W ∧
      (F.W k).Ψ_W '' Metric.thickening δ_clean parabLensBdry4D ⊆ interior (F.N k) ∧
      (∀ l, l ≠ k → Disjoint ((F.W k).Ψ_W '' Metric.thickening δ_clean parabLensBdry4D)
        (Φ l '' ((F.W l).wCore '' parabLens2D))) ∧
      (∀ p ∈ parabLensInt2D, p ∈ Metric.thickening δ_clean parabLensBdry2D →
        (F.W k).wCore p ∉ stage3WhitneyObstacle P A.F) ∧
      (∀ p ∈ Metric.thickening δ_clean parabLensBdry2D, p ∈ parabLens2D →
        ∀ q ∈ parabLens2D, p ≠ q → (F.W k).wCore p ≠ (F.W k).wCore q) := by
  classical
  intro k
  obtain ⟨δ_F, hδF0, hδF_top, hδF_cl, hsub_N, hcleanF, _⟩ := swarmW10_whole_exists_cleanF_margin F k
  obtain ⟨δ_dp, hδdp0, hdp_sep⟩ := swarmW04G_exists_dp_margin (F.W k)
  let W_img (l : F.D.κ) : Set M := Φ l '' ((F.W l).wCore '' parabLens2D)
  have hW_img_sub (l : F.D.κ) : W_img l ⊆ (F.W l).Ψ_W '' Metric.thickening (F.W l).r_W parabLens4D := by
    have hcore_sub : (F.W l).wCore '' parabLens2D ⊆
        (F.W l).Ψ_W '' Metric.thickening (F.W l).r_W parabLens4D := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨swarmW04LensLift p, Metric.self_subset_thickening (F.W l).hrW_pos _
        ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩, rfl⟩
    exact (Φ l).image_subset_of_supported (fun x hx => (hΦ_fix l x hx).1) (hSupp_W l) |>.trans subset_rfl
      |> fun h => (Set.image_mono hcore_sub).trans h
  have hW_img_cpt (l : F.D.κ) : IsCompact (W_img l) := by
    have hLens_sub : parabLens2D ⊆ swarmW04LensLift ⁻¹' Metric.thickening (F.W l).r_W parabLens4D :=
      fun p hp => Metric.self_subset_thickening (F.W l).hrW_pos _ ⟨rfl, rfl, hp.1, hp.2.1, hp.2.2⟩
    exact (isCompact_parabLens2D.image_of_continuousOn
      ((swarmW04_wCore_contMDiffOn (F.W l)).continuousOn.mono hLens_sub)).image (Φ l).continuous
  let Foreign : Set M := ⋃ l : {l : F.D.κ // l ≠ k}, W_img l.1
  have hFor_cl : IsClosed Foreign := by
    have hlf : LocallyFinite (fun l : F.D.κ => W_img l) :=
      F.W_lf.subset fun l => (hW_img_sub l).trans (F.W_env_sub l)
    exact (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun l => (hW_img_cpt l.1).isClosed
  have hbdry_sub : (F.W k).Ψ_W '' parabLensBdry4D ⊆ Foreignᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hmem
    obtain ⟨⟨l, hlk⟩, _, ⟨p, hp, rfl⟩, hpEq⟩ := mem_iUnion.mp hmem
    have hz_in_img : (F.W k).Ψ_W z ∈ F.D.image k := by
      let pz : Euc 2 := WithLp.toLp 2 ![z 1, z 2]
      have hz_lift : z = swarmW04LensLift pz := by
        ext j; fin_cases j <;> simp [pz, swarmW04LensLift, hz.1, hz.2.1]
      have ht_mem : (z 1 + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
        have hab := abs_le.mp hz.2.2.1; constructor <;> linarith
      let t : unitInterval := ⟨(z 1 + 1) / 2, ht_mem⟩
      rcases hz.2.2.2 with hF | hG
      · obtain ⟨p', _, _, hp'w⟩ := swarmW10_sideArc_mem_bdry F k true t
        have : p' = pz := by
          ext j; fin_cases j
          · change -1 + 2 * ((z 1 + 1) / 2) = z 1; ring
          · have h0 : p' 0 = z 1 := by change -1 + 2 * ((z 1 + 1) / 2) = z 1; ring
            change p' 0 ^ 2 - 1 = z 2; rw [h0, hF]
        left; refine ⟨t, ?_⟩
        rw [hz_lift, ← this]; exact hp'w.symm
      · obtain ⟨p', _, _, hp'w⟩ := swarmW10_sideArc_mem_bdry F k false t
        have : p' = pz := by
          ext j; fin_cases j
          · change -1 + 2 * ((z 1 + 1) / 2) = z 1; ring
          · have h0 : p' 0 = z 1 := by change -1 + 2 * ((z 1 + 1) / 2) = z 1; ring
            change 1 - p' 0 ^ 2 = z 2; rw [h0, hG]
        right; refine ⟨t, ?_⟩
        rw [hz_lift, ← this]; exact hp'w.symm
    by_cases hp_bdry : p ∈ parabLensBdry2D
    · have hp_in_Nl : (F.W l).wCore p ∈ interior (F.N l) := by
        have ht_mem : (p 0 + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
          have hab := abs_le.mp hp_bdry.1; constructor <;> linarith
        let t : unitInterval := ⟨(p 0 + 1) / 2, ht_mem⟩
        apply F.image_sub l
        rcases hp_bdry.2 with hF | hG
        · left; refine ⟨t, ?_⟩
          obtain ⟨p', _, _, hp'w⟩ := swarmW10_sideArc_mem_bdry F l true t
          have : p' = p := by
            ext j; fin_cases j
            · change -1 + 2 * ((p 0 + 1) / 2) = p 0; ring
            · have h0 : p' 0 = p 0 := by change -1 + 2 * ((p 0 + 1) / 2) = p 0; ring
              change p' 0 ^ 2 - 1 = p 1; rw [h0, hF]
          rw [← this]; exact hp'w.symm
        · right; refine ⟨t, ?_⟩
          obtain ⟨p', _, _, hp'w⟩ := swarmW10_sideArc_mem_bdry F l false t
          have : p' = p := by
            ext j; fin_cases j
            · change -1 + 2 * ((p 0 + 1) / 2) = p 0; ring
            · have h0 : p' 0 = p 0 := by change -1 + 2 * ((p 0 + 1) / 2) = p 0; ring
              change 1 - p' 0 ^ 2 = p 1; rw [h0, hG]
          rw [← this]; exact hp'w.symm
      have hfix := (hΦ_fix l _ (fun hs => Set.disjoint_left.mp (hSupp_Nk l) hs (interior_subset hp_in_Nl))).1
      rw [hfix] at hpEq
      exact Set.disjoint_left.mp (F.N_pw hlk) (interior_subset hp_in_Nl)
        (hpEq ▸ interior_subset (F.image_sub k hz_in_img))
    · have hp_int : p ∈ parabLensInt2D :=
        ⟨lt_of_le_of_ne hp.1 fun h1 => hp_bdry ⟨hp.1, Or.inl (by
            have hsq : p 0 ^ 2 = 1 := by rw [← sq_abs (p 0), h1]; norm_num
            linarith [hp.2.1, hp.2.2])⟩,
         lt_of_le_of_ne hp.2.1 fun h1 => hp_bdry ⟨hp.1, Or.inl h1.symm⟩,
         lt_of_le_of_ne hp.2.2 fun h1 => hp_bdry ⟨hp.1, Or.inr h1⟩⟩
      rcases hz_in_img with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact hΦ_off l p hp_int k true t (hpEq.trans ht.symm)
      · exact hΦ_off l p hp_int k false t (hpEq.trans ht.symm)
  have hU_pre_open : IsOpen (Metric.thickening (F.W k).r_W parabLens4D ∩ (F.W k).Ψ_W ⁻¹' Foreignᶜ) :=
    (F.W k).contMDiffOn_Ψ.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hFor_cl.isOpen_compl
  have hbdry_pre : parabLensBdry4D ⊆ Metric.thickening (F.W k).r_W parabLens4D ∩ (F.W k).Ψ_W ⁻¹' Foreignᶜ :=
    fun z hz => ⟨Metric.self_subset_thickening (F.W k).hrW_pos _
      ⟨hz.1, hz.2.1, hz.2.2.1, by rcases hz.2.2.2 with h | h <;> linarith [sq_nonneg (z 1),
        show z 1 ^ 2 ≤ 1 by rw [← sq_abs (z 1)]; nlinarith [hz.2.2.1, abs_nonneg (z 1)]],
        by rcases hz.2.2.2 with h | h <;> linarith [sq_nonneg (z 1),
        show z 1 ^ 2 ≤ 1 by rw [← sq_abs (z 1)]; nlinarith [hz.2.2.1, abs_nonneg (z 1)]]⟩,
      hbdry_sub ⟨z, hz, rfl⟩⟩
  obtain ⟨δ_for, hδfor0, hδfor_sub⟩ :=
    isCompact_parabLensBdry4D.exists_thickening_subset_open hU_pre_open hbdry_pre
  let δ_c : ℝ := min (min δ_F δ_dp) (min δ_for (F.W k).r_W)
  refine ⟨δ_c, lt_min (lt_min hδF0 hδdp0) (lt_min hδfor0 (F.W k).hrW_pos),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hδF_top,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hδF_cl,
    (min_le_right _ _).trans (min_le_right _ _),
    (Set.image_mono (Metric.thickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _)).trans hsub_N,
    fun l hlk => Set.disjoint_left.mpr fun _ ⟨z, hz, rfl⟩ hmem =>
      (hδfor_sub (Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _ hz)).2
        (mem_iUnion.mpr ⟨⟨l, hlk⟩, hmem⟩),
    fun p hp hth => hcleanF p hp (Metric.thickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _ hth),
    fun p hth hp q hq hne => hdp_sep p
      (Metric.thickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _ hth) hp q hq hne⟩

end ArcAvoidDiffeos

/-! ## Section 2: Parabolic Lens Erosion Convexity & `swarmW04GCoreParam` Coverage -/

section CoreParamCoverage

lemma swarmW10_parabGauge_lt_iff (p : Euc 2) :
    p 0 ^ 2 + |p 1| < 1 ↔ p ∈ parabLensInt2D := by
  constructor
  · intro h
    have h0sq : p 0 ^ 2 < 1 := by linarith [abs_nonneg (p 1)]
    have h0 : |p 0| < 1 := by rw [← sq_abs (p 0)] at h0sq; nlinarith [abs_nonneg (p 0)]
    have h1 := abs_lt.mp (show |p 1| < 1 - p 0 ^ 2 by linarith)
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨_, hlo, hhi⟩
    have h1 : |p 1| < 1 - p 0 ^ 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith

lemma swarmW10_parabGauge_le_iff (p : Euc 2) :
    p 0 ^ 2 + |p 1| ≤ 1 ↔ p ∈ parabLens2D := by
  constructor
  · intro h
    have h0sq : p 0 ^ 2 ≤ 1 := by linarith [abs_nonneg (p 1)]
    have h0 : |p 0| ≤ 1 := by rw [← sq_abs (p 0)] at h0sq; nlinarith [abs_nonneg (p 0)]
    have h1 := abs_le.mp (show |p 1| ≤ 1 - p 0 ^ 2 by linarith)
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨_, hlo, hhi⟩
    have h1 : |p 1| ≤ 1 - p 0 ^ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

lemma swarmW10_convex_parabLensInt2D : Convex ℝ parabLensInt2D := by
  intro x hx y hy a b ha hb hab
  rw [← swarmW10_parabGauge_lt_iff] at hx hy ⊢
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 = a * b * (x 0 - y 0) ^ 2 := by
      have hb' : b = 1 - a := by linarith
      rw [hb']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have habs : |a * x 1 + b * y 1| ≤ a * |x 1| + b * |y 1| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  change (a * x 0 + b * y 0) ^ 2 + |a * x 1 + b * y 1| < 1
  nlinarith

lemma swarmW10_parabLens_erosion_iff_ball_subset {δ : ℝ} (hδ : 0 < δ) (x : Euc 2) :
    x ∈ parabLens2D \ Metric.thickening δ parabLensBdry2D ↔
      Metric.ball x δ ⊆ parabLensInt2D := by
  constructor
  · rintro ⟨hx, hnt⟩ z hz
    by_contra hnot
    have hx_int : x ∈ parabLensInt2D := by
      have hnb : x ∉ parabLensBdry2D := fun hb => hnt (Metric.self_subset_thickening hδ _ hb)
      have hle := (swarmW10_parabGauge_le_iff x).mpr hx
      rw [← swarmW10_parabGauge_lt_iff]
      refine lt_of_le_of_ne hle fun heq => hnb ?_
      refine ⟨hx.1, ?_⟩
      rcases le_or_gt 0 (x 1) with hp | hn
      · rw [abs_of_nonneg hp] at heq; exact Or.inr (by linarith)
      · rw [abs_of_neg hn] at heq; exact Or.inl (by linarith)
    let g : ℝ → ℝ := fun t => ((1 - t) • x + t • z) 0 ^ 2 + |((1 - t) • x + t • z) 1|
    have hg_cont : Continuous g := by
      have hc : Continuous (fun t : ℝ => (1 - t) • x + t • z) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hc).pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp hc).abs
    have hg0 : g 0 < 1 := by
      have : (1 - (0 : ℝ)) • x + (0 : ℝ) • z = x := by simp
      dsimp only [g]; rw [this]; exact (swarmW10_parabGauge_lt_iff x).mpr hx_int
    have hg1 : 1 ≤ g 1 := by
      have : (1 - (1 : ℝ)) • x + (1 : ℝ) • z = z := by simp
      dsimp only [g]; rw [this]; exact not_lt.mp ((not_congr (swarmW10_parabGauge_lt_iff z)).mpr hnot)
    obtain ⟨t, ht_Icc, hgt⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0.le, hg1⟩
    let pt : Euc 2 := (1 - t) • x + t • z
    have hpt_bdry : pt ∈ parabLensBdry2D := by
      have h0sq : pt 0 ^ 2 ≤ 1 := by linarith [abs_nonneg (pt 1), hgt]
      have h0 : |pt 0| ≤ 1 := by rw [← sq_abs (pt 0)] at h0sq; nlinarith [abs_nonneg (pt 0)]
      refine ⟨h0, ?_⟩
      rcases le_or_gt 0 (pt 1) with hp | hn
      · rw [abs_of_nonneg hp] at hgt; exact Or.inr (by linarith)
      · rw [abs_of_neg hn] at hgt; exact Or.inl (by linarith)
    have hdist : dist x pt < δ := by
      rw [dist_eq_norm]
      have : x - pt = t • (x - z) := by dsimp only [pt]; module
      rw [this, norm_smul, Real.norm_of_nonneg ht_Icc.1]
      have hxz : ‖x - z‖ < δ := by simpa [dist_eq_norm, dist_comm] using Metric.mem_ball.mp hz
      nlinarith [ht_Icc.2, norm_nonneg (x - z)]
    exact hnt (Metric.mem_thickening_iff.mpr ⟨pt, hpt_bdry, hdist⟩)
  · intro hball
    have hx_int : x ∈ parabLensInt2D := hball (Metric.mem_ball_self hδ)
    refine ⟨parabLensInt2D_subset_parabLens2D hx_int, fun hth => ?_⟩
    rcases Metric.mem_thickening_iff.mp hth with ⟨q, hq, hd⟩
    have hqi := hball (Metric.mem_ball.mpr (by rwa [dist_comm]))
    rcases hq.2 with hF | hG
    · linarith [hqi.2.1]
    · linarith [hqi.2.2]

lemma swarmW10_convex_parabLens_erosion {δ : ℝ} (hδ : 0 < δ) :
    Convex ℝ (parabLens2D \ Metric.thickening δ parabLensBdry2D) := by
  intro x hx y hy a b ha hb hab
  rw [swarmW10_parabLens_erosion_iff_ball_subset hδ] at hx hy ⊢
  intro z hz
  let d : Euc 2 := z - (a • x + b • y)
  have hd : ‖d‖ < δ := by simpa [d, dist_eq_norm] using Metric.mem_ball.mp hz
  have hz_eq : z = a • (x + d) + b • (y + d) := by
    dsimp only [d]; rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]; abel
  rw [hz_eq]
  exact swarmW10_convex_parabLensInt2D
    (hx (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hd))
    (hy (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hd))
    ha hb hab

lemma swarmW10_coreParam_zero {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    swarmW04GCoreParam r_e 0 = 0 := by
  obtain ⟨hα, _, hα₂, _, _, _, _, _, _⟩ := close2Params_pos hr hr4
  unfold swarmW04GCoreParam close2Psi2
  have hrad0 : close2RadU ((1 / 2 : ℝ) • (0 : Euc 2)) = 0 := by
    rw [smul_zero]; unfold close2RadU; simp
  rw [hrad0, close2Psi2Pre_zero hα]
  have hoc0 : close2OuterCompress (close2Alpha2 r_e) 0 = 0 := by
    unfold close2OuterCompress
    rw [show (0 : Euc 2) 0 = 0 from rfl, show (0 : Euc 2) 1 = 0 from rfl,
      close2OuterCompress1_eq_self (by nlinarith)]
    ext i; fin_cases i <;> rfl
  rw [hoc0]
  unfold close2InnerPush
  ext i; fin_cases i <;> simp

/-- **Core-Param Coverage Theorem**:
For `0 < r_e ≤ 1/4`, `swarmW04GCoreParam r_e '' Metric.ball 0 (3 / 8)` covers ALL of
`parabLens2D \ Metric.thickening (r_e / 2) parabLensBdry2D`! -/
theorem swarmW10_parabLens_sub_thickening_subset_coreParam_ball {r_e : ℝ}
    (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) :
    parabLens2D \ Metric.thickening (r_e / 2) parabLensBdry2D ⊆
      swarmW04GCoreParam r_e '' Metric.ball (0 : Euc 2) (3 / 8) := by
  let K_er : Set (Euc 2) := parabLens2D \ Metric.thickening (r_e / 2) parabLensBdry2D
  let U_img : Set (Euc 2) := swarmW04GCoreParam r_e '' Metric.ball (0 : Euc 2) (3 / 8)
  have hKer_conn : IsPreconnected K_er :=
    (swarmW10_convex_parabLens_erosion (by linarith : 0 < r_e / 2)).isPreconnected
  have hU_open : IsOpen U_img := by
    obtain ⟨e, _, _, he_tgt, he_symm, _⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_univ
        (swarmW04G_contDiff_coreParam hr hr4).contMDiff.contMDiffOn
        (swarmW04G_injective_coreParam hr hr4).injOn
        (fun u _ => by
          have hc : chartAt (Euc 2) (swarmW04GCoreParam r_e u) = OpenPartialHomeomorph.refl (Euc 2) := rfl
          simpa [hc] using (swarmW04G_bijective_fderiv_coreParam hr hr4 u).2)
    have hEq : U_img = e.symm '' Metric.ball (0 : Euc 2) (3 / 8) := by
      ext y; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, he_symm u trivial⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (he_symm u trivial).symm⟩
    rw [hEq]
    exact (e.symm.isOpen_image_iff_of_subset_source (by simp [he_tgt])).mpr Metric.isOpen_ball
  let C_img : Set (Euc 2) := swarmW04GCoreParam r_e '' Metric.closedBall (0 : Euc 2) (3 / 8)
  have hC_cl : IsClosed C_img :=
    ((isCompact_closedBall (0 : Euc 2) (3 / 8)).image
      (swarmW04G_contDiff_coreParam hr hr4).continuous).isClosed
  have hSph_out : ∀ u : Euc 2, ‖u‖ = 3 / 8 → swarmW04GCoreParam r_e u ∉ K_er := fun u hu hmem => by
    have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hu]; norm_num
    obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening hr hr4 (norm_close2RadU_quarter_ge h12)
    exact hmem.2 (Metric.mem_thickening_iff.mpr ⟨q, hq, hd⟩)
  have h0_mem : (0 : Euc 2) ∈ K_er ∩ U_img := by
    refine ⟨⟨⟨by simp, by norm_num, by norm_num⟩, fun hth => ?_⟩,
      ⟨0, Metric.mem_ball_self (by norm_num), swarmW10_coreParam_zero hr hr4⟩⟩
    rcases Metric.mem_thickening_iff.mp hth with ⟨q, hq, hd⟩
    rw [dist_zero_left] at hd
    have hq0 : |q 0| < 1 / 8 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le q 0) (by linarith)
    have hq1 : |q 1| < 1 / 8 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le q 1) (by linarith)
    have hq0sq : q 0 ^ 2 < 1 / 64 := by rw [← sq_abs (q 0)]; nlinarith [abs_nonneg (q 0)]
    rcases hq.2 with hF | hG
    · linarith [(abs_lt.mp hq1).1]
    · linarith [(abs_lt.mp hq1).2]
  have hdisj : K_er ∩ (U_img ∩ C_imgᶜ) = ∅ := by
    ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨u, hu, rfl⟩, hnc⟩
    exact hnc ⟨u, Metric.ball_subset_closedBall hu, rfl⟩
  have hcov : K_er ⊆ U_img ∪ C_imgᶜ := by
    intro y hy
    by_cases hC : y ∈ C_img
    · rcases hC with ⟨u, hu, rfl⟩
      rw [mem_closedBall_zero_iff] at hu
      left; exact ⟨u, mem_ball_zero_iff.mpr (lt_of_le_of_ne hu fun heq => hSph_out u heq hy), rfl⟩
    · exact Or.inr hC
  have hnot_out : ¬(K_er ∩ C_imgᶜ).Nonempty := fun hne => by
    have h := hKer_conn U_img C_imgᶜ hU_open hC_cl.isOpen_compl hcov ⟨0, h0_mem⟩ hne
    rw [hdisj] at h; exact h.ne_empty rfl
  intro y hy
  rcases hcov hy with hU | hnc
  · exact hU
  · exact False.elim (hnot_out ⟨y, hy, hnc⟩)

end CoreParamCoverage

/-! ## Section 3: Corner-to-Annulus 2D Diffeomorphism -/

section CornerAnnulusDiffeo

/-- **Corner-to-Annulus 2D Diffeomorphism**:
Given `0 < r_e ≤ 1/4`, `r_e / 2 ≤ δ_clean`, and an `EmbeddedDisc2D` `E_cor` inside
`{u ∈ ball 0 (3/8) | swarmW04GCoreParam r_e u ∈ thickening δ_clean parabLensBdry2D}`
(containing the corner preimage of `body ∪ puncture`), constructs `r_cor ∈ (0, 3/8)` and a global
`C^∞` diffeomorphism `ψ : Euc 2 ≃ₜ Euc 2` fixing `{3/8 ≤ ‖u‖}` verbatim such that:
1. `ψ '' E_cor.disc ⊆ {u | r_cor < ‖u‖ ∧ ‖u‖ < 3 / 8}` (so precomposing by `ψ.symm` places `E_cor`
   strictly inside the open annulus `{r_cor < ‖u‖ < 3/8}`!),
2. for ALL `u ∈ ClosedD2` with `r_cor ≤ ‖u‖`,
   `swarmW04GCoreParam r_e (ψ.symm u) ∈ Metric.thickening δ_clean parabLensBdry2D`! -/
theorem swarmW10_exists_corner_annulus_diffeo {r_e δ_clean : ℝ}
    (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4) (hδ : 0 < δ_clean) (hre_δ : r_e / 2 ≤ δ_clean)
    (E_cor : EmbeddedDisc2D)
    (hE_sub : E_cor.disc ⊆ Metric.ball (0 : Euc 2) (3 / 8))
    (hE_thin : ∀ u ∈ E_cor.disc, swarmW04GCoreParam r_e u ∈ Metric.thickening δ_clean parabLensBdry2D) :
    ∃ (r_cor : ℝ) (ψ : Euc 2 ≃ₜ Euc 2),
      0 < r_cor ∧ r_cor < 3 / 8 ∧
      ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
      (∀ u : Euc 2, 3 / 8 ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u) ∧
      (∀ u ∈ E_cor.disc, r_cor < ‖ψ u‖ ∧ ‖ψ u‖ < 3 / 8) ∧
      (∀ u : Euc 2, r_cor ≤ ‖u‖ → ‖u‖ ≤ 1 →
        swarmW04GCoreParam r_e (ψ.symm u) ∈ Metric.thickening δ_clean parabLensBdry2D) := by
  classical
  let φ := swarmW04GCoreParam r_e
  have hφ_cd : ContDiff ℝ ∞ φ := swarmW04G_contDiff_coreParam hr hr4
  have hφ_inj : Function.Injective φ := swarmW04G_injective_coreParam hr hr4
  have hφ_bij : ∀ u, Function.Bijective (fderiv ℝ φ u) :=
    fun u => (swarmW04G_bijective_fderiv_coreParam hr hr4 u).2
  have hge38_thin : ∀ u : Euc 2, 3 / 8 ≤ ‖u‖ → φ u ∈ Metric.thickening δ_clean parabLensBdry2D := by
    intro u hu
    have h12 : (3 / 16 : ℝ) ≤ ‖(1 / 2 : ℝ) • u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    obtain ⟨q, hq, hd⟩ := close2Psi2_mem_thickening hr hr4 (norm_close2RadU_quarter_ge h12)
    exact Metric.mem_thickening_iff.mpr ⟨q, hq, lt_of_lt_of_le hd hre_δ⟩
  let K_bad : Set (Euc 2) := {u ∈ Metric.closedBall (0 : Euc 2) (3 / 8) |
    φ u ∉ Metric.thickening δ_clean parabLensBdry2D}
  have hKbad_cpt : IsCompact K_bad :=
    (isCompact_closedBall _ _).inter_right
      (Metric.isOpen_thickening.preimage hφ_cd.continuous).isClosed_compl
  have hKbad_lt : ∀ u ∈ K_bad, ‖u‖ < 3 / 8 := fun u ⟨hu_cb, hu_nt⟩ =>
    lt_of_le_of_ne (mem_closedBall_zero_iff.mp hu_cb) fun heq => hu_nt (hge38_thin u heq.ge)
  -- Pick `r_cor ∈ (0, 3/8)` strictly above `sup_{u ∈ K_bad} ‖u‖`
  obtain ⟨r_cor, hrc_pos, hrc_lt, hKbad_rc⟩ :
      ∃ r_cor : ℝ, 0 < r_cor ∧ r_cor < 3 / 8 ∧ ∀ u ∈ K_bad, ‖u‖ < r_cor := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨um, hum_mem, hum_max⟩ := hKbad_cpt.exists_isMaxOn hne continuous_norm.continuousOn
      have hlt : ‖um‖ < 3 / 8 := hKbad_lt um hum_mem
      refine ⟨(max (1 / 16) ‖um‖ + 3 / 8) / 2, by linarith [le_max_left (1 / 16 : ℝ) ‖um‖],
        by linarith [max_lt (show (1 / 16 : ℝ) < 3 / 8 by norm_num) hlt],
        fun u hu => lt_of_le_of_lt (hum_max hu) (by linarith [le_max_right (1 / 16 : ℝ) ‖um‖,
          max_lt (show (1 / 16 : ℝ) < 3 / 8 by norm_num) hlt])⟩
    · exact ⟨1 / 4, by norm_num, by norm_num, fun u hu => False.elim (hne ⟨u, hu⟩)⟩
  let U_thin : Set (Euc 2) := Metric.ball (0 : Euc 2) (3 / 8) ∩ φ ⁻¹' Metric.thickening δ_clean parabLensBdry2D
  have hUthin_open : IsOpen U_thin :=
    Metric.isOpen_ball.inter (Metric.isOpen_thickening.preimage hφ_cd.continuous)
  have hE_Uthin : E_cor.disc ⊆ U_thin := fun u hu => ⟨hE_sub hu, hE_thin u hu⟩
  -- Build a global open inverse `e` of `φ` on `Euc 2`
  obtain ⟨e, he_src, _, he_tgt, he_symm, _⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_univ
      hφ_cd.contMDiff.contMDiffOn hφ_inj.injOn
      (fun u _ => by
        have hc : chartAt (Euc 2) (φ u) = OpenPartialHomeomorph.refl (Euc 2) := rfl
        simpa [hc] using hφ_bij u)
  have he_src_eq : e.source = Set.range φ := by
    ext y; constructor
    · intro hy; exact ⟨e y, (he_symm _ (he_tgt ▸ e.map_source hy)).trans (e.left_inv hy)⟩
    · rintro ⟨u, rfl⟩; rw [← he_symm u trivial]; exact e.map_target (he_tgt ▸ trivial)
  have he_inv : ∀ u : Euc 2, e (φ u) = u := fun u => by
    have := e.right_inv (show u ∈ e.target by rw [he_tgt]; trivial)
    rwa [he_symm u trivial] at this
  have hEc_mem : E_cor.center ∈ E_cor.disc := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  have hEc_ball : E_cor.center ∈ Metric.ball (0 : Euc 2) (3 / 8) := hE_sub hEc_mem
  have hEc_thin : φ E_cor.center ∈ Metric.thickening δ_clean parabLensBdry2D := hE_thin _ hEc_mem
  have hEc_int : φ E_cor.center ∈ parabLensInt2D :=
    swarmW04G_coreParam_mem_intLens hr hr4 (le_of_lt (lt_trans (mem_ball_zero_iff.mp hEc_ball) (by norm_num)))
  let r_mid : ℝ := (r_cor + 3 / 8) / 2
  have hrm_gt : r_cor < r_mid := by dsimp only [r_mid]; linarith
  have hrm_lt : r_mid < 3 / 8 := by dsimp only [r_mid]; linarith
  -- Connect `E_cor.center` to a point `u_tgt` with `r_cor < ‖u_tgt‖ < 3/8` inside `U_thin`!
  obtain ⟨γ, hγ_in, hγ0, hγ1_lo, hγ1_hi⟩ :
      ∃ γ : C(Set.Icc (0 : ℝ) 1, Euc 2),
        (∀ t, γ t ∈ U_thin) ∧
        γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = E_cor.center ∧
        r_cor < ‖γ ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ ∧
        ‖γ ⟨1, right_mem_Icc.mpr zero_le_one⟩‖ < 3 / 8 := by
    by_cases halr : r_cor < ‖E_cor.center‖
    · exact ⟨ContinuousMap.const _ E_cor.center, fun _ => ⟨hEc_ball, hEc_thin⟩, rfl,
        halr, mem_ball_zero_iff.mp hEc_ball⟩
    · push Not at halr
      rcases Metric.mem_thickening_iff.mp hEc_thin with ⟨q, hq_bdry, hdist_q⟩
      let seg : ℝ → Euc 2 := fun t => (1 - t) • φ E_cor.center + t • q
      have hseg_cont : Continuous seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
      have hseg_thin : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ Metric.thickening δ_clean parabLensBdry2D := by
        intro t ht
        refine Metric.mem_thickening_iff.mpr ⟨q, hq_bdry, ?_⟩
        rw [dist_eq_norm]
        have : seg t - q = (1 - t) • (φ E_cor.center - q) := by dsimp only [seg]; module
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        have hd' : ‖φ E_cor.center - q‖ < δ_clean := by rwa [← dist_eq_norm]
        nlinarith [ht.1, norm_nonneg (φ E_cor.center - q)]
      let B_img : Set (Euc 2) := φ '' Metric.ball (0 : Euc 2) (3 / 8)
      have hBimg_open : IsOpen B_img := by
        have hEq : B_img = e.symm '' Metric.ball (0 : Euc 2) (3 / 8) := by
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, he_symm u trivial⟩
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (he_symm u trivial).symm⟩
        rw [hEq]
        exact (e.symm.isOpen_image_iff_of_subset_source (by simp [he_tgt])).mpr Metric.isOpen_ball
      have hq_not_B : q ∉ B_img := by
        rintro ⟨u, hu, huq⟩
        have hint := swarmW04G_coreParam_mem_intLens hr hr4
          (le_of_lt (lt_trans (mem_ball_zero_iff.mp hu) (by norm_num)))
        rw [show swarmW04GCoreParam r_e u = q from huq] at hint
        rcases hq_bdry.2 with hF | hG
        · linarith [hint.2.1]
        · linarith [hint.2.2]
      let S_out : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | seg t ∉ B_img}
      have hSout_ne : S_out.Nonempty := ⟨1, ⟨right_mem_Icc.mpr zero_le_one, by simpa [seg] using hq_not_B⟩⟩
      have hSout_cl : IsClosed S_out :=
        isClosed_Icc.inter (hBimg_open.preimage hseg_cont).isClosed_compl
      let t₁ : ℝ := sInf S_out
      have ht₁_mem : t₁ ∈ S_out := hSout_cl.csInf_mem hSout_ne ⟨0, fun t ht => ht.1.1⟩
      have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 =>
        ht₁_mem.2 (by rw [← h0]; simpa [seg] using ⟨E_cor.center, hEc_ball, rfl⟩)
      have hlt_in : ∀ t, 0 ≤ t → t < t₁ → seg t ∈ B_img := fun t ht0 htt1 => by
        by_contra hnot
        exact not_le_of_gt htt1 (csInf_le ⟨0, fun s hs => hs.1.1⟩ ⟨⟨ht0, htt1.le.trans ht₁_mem.1.2⟩, hnot⟩)
      -- Since `seg t ∈ φ '' closedBall 0 (3/8)` for `t < t₁`, by continuity `seg t₁ ∈ φ '' closedBall 0 (3/8)`!
      have hC_cl : IsClosed (φ '' Metric.closedBall (0 : Euc 2) (3 / 8)) :=
        ((isCompact_closedBall _ _).image hφ_cd.continuous).isClosed
      have ht₁_C : seg t₁ ∈ φ '' Metric.closedBall (0 : Euc 2) (3 / 8) := by
        have hseq : Filter.Tendsto (fun n : ℕ => seg (t₁ - t₁ / (n + 2 : ℝ))) Filter.atTop (𝓝 (seg t₁)) := by
          refine (hseg_cont.continuousAt.tendsto).comp ?_
          have h0 : Filter.Tendsto (fun n : ℕ => t₁ / (n + 2 : ℝ)) Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
          simpa using tendsto_const_nhds.sub h0
        refine hC_cl.mem_of_tendsto hseq (Filter.Eventually.of_forall fun n => ?_)
        have hn_pos : (0 : ℝ) < n + 2 := by positivity
        have hdiv_pos : 0 < t₁ / (n + 2 : ℝ) := div_pos ht₁_pos hn_pos
        have hdiv_le : t₁ / (n + 2 : ℝ) ≤ t₁ := by
          rw [div_le_iff₀ hn_pos]; nlinarith
        obtain ⟨u, hu, huEq⟩ := hlt_in (t₁ - t₁ / (n + 2 : ℝ)) (by linarith) (by linarith)
        exact ⟨u, Metric.ball_subset_closedBall hu, huEq⟩
      obtain ⟨u₁, hu₁_cb, hu₁_eq⟩ := ht₁_C
      have hu₁_norm : ‖u₁‖ = 3 / 8 :=
        le_antisymm (mem_closedBall_zero_iff.mp hu₁_cb) (by
          by_contra hlt; push Not at hlt
          exact ht₁_mem.2 ⟨u₁, mem_ball_zero_iff.mpr hlt, hu₁_eq⟩)
      have he_seg_cont : ContinuousOn (fun t : ℝ => ‖e (seg t)‖) (Set.Icc 0 t₁) := by
        refine (e.continuousOn.comp hseg_cont.continuousOn fun t ht => ?_).norm
        rw [he_src_eq]
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact ⟨u₁, hu₁_eq⟩
        · obtain ⟨u, _, huEq⟩ := hlt_in t ht.1 hlt; exact ⟨u, huEq⟩
      have hval0 : ‖e (seg 0)‖ = ‖E_cor.center‖ := by
        have : seg 0 = φ E_cor.center := by simp [seg]
        rw [this, he_inv]
      have hval1 : ‖e (seg t₁)‖ = 3 / 8 := by rw [← hu₁_eq, he_inv, hu₁_norm]
      obtain ⟨t_s, hts_Icc, hts_eq⟩ := intermediate_value_Icc ht₁_pos.le he_seg_cont
        ⟨by rw [hval0]; linarith, by rw [hval1]; exact hrm_lt.le⟩
      have hts_lt : t_s < t₁ := lt_of_le_of_ne hts_Icc.2 fun heq => by
        rw [heq, hval1] at hts_eq; linarith
      let γ : C(Set.Icc (0 : ℝ) 1, Euc 2) := {
        toFun := fun τ => e (seg ((τ : ℝ) * t_s))
        continuous_toFun := by
          have hm : Continuous (fun τ : Set.Icc (0 : ℝ) 1 => seg ((τ : ℝ) * t_s)) :=
            hseg_cont.comp (continuous_subtype_val.mul continuous_const)
          refine e.continuousOn.comp_continuous hm fun τ => ?_
          rw [he_src_eq]
          have h0 : 0 ≤ (τ : ℝ) * t_s := mul_nonneg τ.2.1 hts_Icc.1
          have hlt : (τ : ℝ) * t_s < t₁ := lt_of_le_of_lt
            (by nlinarith [τ.2.2, hts_Icc.1]) hts_lt
          obtain ⟨u, _, huEq⟩ := hlt_in _ h0 hlt; exact ⟨u, huEq⟩ }
      refine ⟨γ, fun τ => ?_, ?_, ?_, ?_⟩
      · have h0 : 0 ≤ (τ : ℝ) * t_s := mul_nonneg τ.2.1 hts_Icc.1
        have hlt : (τ : ℝ) * t_s < t₁ := lt_of_le_of_lt (by nlinarith [τ.2.2, hts_Icc.1]) hts_lt
        obtain ⟨u, hu, huEq⟩ := hlt_in _ h0 hlt
        change e (seg ((τ : ℝ) * t_s)) ∈ U_thin
        rw [← huEq, he_inv]
        exact ⟨hu, huEq ▸ hseg_thin _ ⟨h0, hlt.le.trans ht₁_mem.1.2⟩⟩
      · change e (seg ((0 : ℝ) * t_s)) = E_cor.center
        rw [zero_mul, show seg 0 = φ E_cor.center by simp [seg], he_inv]
      · change r_cor < ‖e (seg ((1 : ℝ) * t_s))‖; rw [one_mul, hts_eq]; exact hrm_gt
      · change ‖e (seg ((1 : ℝ) * t_s))‖ < 3 / 8; rw [one_mul, hts_eq]; exact hrm_lt
  let u_tgt := γ ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let r_tgt : ℝ := min (‖u_tgt‖ - r_cor) (3 / 8 - ‖u_tgt‖) / 2
  have hrtgt_pos : 0 < r_tgt := by
    dsimp only [r_tgt]; linarith [lt_min (sub_pos.mpr hγ1_lo) (sub_pos.mpr hγ1_hi)]
  obtain ⟨ψ, hψ_cd, hψ_scd, hψ_in, hψ_out⟩ :=
    swarmW10_move_embeddedDisc_along_path hUthin_open E_cor hE_Uthin γ hγ_in hγ0 hrtgt_pos
  refine ⟨r_cor, ψ, hrc_pos, hrc_lt, hψ_cd, hψ_scd,
    fun u hu => hψ_out u (fun hmem => not_lt_of_ge hu (mem_ball_zero_iff.mp hmem.1)),
    fun u hu => ?_,
    fun u hu_ge _ => ?_⟩
  · have hb := Metric.mem_ball.mp (hψ_in ⟨u, hu, rfl⟩)
    have hd : |‖ψ u‖ - ‖u_tgt‖| ≤ dist (ψ u) u_tgt := abs_norm_sub_norm_le (ψ u) u_tgt
    have h1 := (abs_le.mp (hd.trans hb.le)).1
    have h2 := (abs_le.mp (hd.trans hb.le)).2
    have hlt1 : r_tgt < ‖u_tgt‖ - r_cor := by
      dsimp only [r_tgt]; linarith [min_le_left (‖u_tgt‖ - r_cor) (3 / 8 - ‖u_tgt‖), sub_pos.mpr hγ1_lo]
    have hlt2 : r_tgt < 3 / 8 - ‖u_tgt‖ := by
      dsimp only [r_tgt]; linarith [min_le_right (‖u_tgt‖ - r_cor) (3 / 8 - ‖u_tgt‖), sub_pos.mpr hγ1_hi]
    exact ⟨by linarith, by linarith⟩
  · by_cases h38 : 3 / 8 ≤ ‖u‖
    · rw [(hψ_out u (fun hmem => not_lt_of_ge h38 (mem_ball_zero_iff.mp hmem.1))).2]
      exact hge38_thin u h38
    · push Not at h38
      have hψu_mem : ψ.symm u ∈ Metric.ball (0 : Euc 2) (3 / 8) := by
        by_contra hnot
        have hge' : 3 / 8 ≤ ‖ψ.symm u‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hnot)
        have h1 := (hψ_out (ψ.symm u) (fun hm => not_lt_of_ge hge' (mem_ball_zero_iff.mp hm.1))).1
        rw [ψ.apply_symm_apply] at h1
        linarith [h1 ▸ hge']
      by_contra hnt
      have hbad : ψ.symm u ∈ K_bad := ⟨Metric.ball_subset_closedBall hψu_mem, hnt⟩
      have hfix := (hψ_out (ψ.symm u) (fun hm => hnt hm.2)).1
      rw [ψ.apply_symm_apply] at hfix
      have := hKbad_rc (ψ.symm u) hbad
      rw [hfix] at this
      linarith

/-- Builds an explicit `EmbeddedDisc2D` inside `ball 0 (3/8)` covering the `swarmW04GCoreParam r_e`-preimage
of `close2CornerEmbedUnit true '' (ε_c • {z ∈ ModelWhitneyQuarter | (z 0 - 1)^2 + (z 2 - 1)^2 ≤ rad^2})`
for any `0 < rad < 1/2`, staying strictly inside `Metric.thickening δ_clean parabLensBdry2D`! -/
theorem swarmW10_exists_corner_embeddedDisc {r_e ε_c δ_clean rad : ℝ}
    (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    (hε0 : 0 < ε_c) (hε64 : ε_c ≤ 1 / 64)
    (hrad0 : 0 < rad) (hrad_lt : rad < 1 / 2)
    (hδ_eps : 16 * ε_c ≤ δ_clean)
    (hre_eps : r_e ≤ (1 - 2 * rad) * ε_c / 4) :
    ∃ E_cor : EmbeddedDisc2D,
      E_cor.disc ⊆ Metric.ball (0 : Euc 2) (3 / 8) ∧
      (∀ u ∈ E_cor.disc, swarmW04GCoreParam r_e u ∈ Metric.thickening δ_clean parabLensBdry2D) ∧
      (∀ z : Euc4, z ∈ DiffTop.ModelWhitneyQuarter →
        (z 0 - 1) ^ 2 + (z 2 - 1) ^ 2 ≤ rad ^ 2 →
        ∃ u ∈ E_cor.disc, swarmW04LensLift (swarmW04GCoreParam r_e u) =
          close2CornerEmbedUnit true (ε_c • z)) := by
  classical
  let φ := swarmW04GCoreParam r_e
  have hφ_cd : ContDiff ℝ ∞ φ := swarmW04G_contDiff_coreParam hr hr4
  have hφ_inj : Function.Injective φ := swarmW04G_injective_coreParam hr hr4
  have hφ_bij : ∀ u, Function.Bijective (fderiv ℝ φ u) :=
    fun u => (swarmW04G_bijective_fderiv_coreParam hr hr4 u).2
  obtain ⟨e, _, _, he_tgt, he_symm, he_atlas⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_univ
      hφ_cd.contMDiff.contMDiffOn hφ_inj.injOn
      (fun u _ => by
        have hc : chartAt (Euc 2) (φ u) = OpenPartialHomeomorph.refl (Euc 2) := rfl
        simpa [hc] using hφ_bij u)
  have he_src_eq : e.source = Set.range φ := by
    ext y; constructor
    · intro hy; exact ⟨e y, (he_symm _ (he_tgt ▸ e.map_source hy)).trans (e.left_inv hy)⟩
    · rintro ⟨u, rfl⟩; rw [← he_symm u trivial]; exact e.map_target (he_tgt ▸ trivial)
  have he_inv : ∀ u : Euc 2, e (φ u) = u := fun u => by
    have := e.right_inv (show u ∈ e.target by rw [he_tgt]; trivial)
    rwa [he_symm u trivial] at this
  have he_right : ∀ y ∈ Set.range φ, φ (e y) = y := fun y hy => by
    obtain ⟨u, rfl⟩ := hy; rw [he_inv]
  have he_cd : ContDiffOn ℝ ∞ e (Set.range φ) := by
    rw [← he_src_eq]
    exact contMDiffOn_iff_contDiffOn.mp (contMDiffOn_of_mem_maximalAtlas he_atlas)
  -- Explicit 2D corner-quarter parametrization `cor2 : ball 0 2 → parabLens2D`
  let cor2 : Euc 2 → Euc 2 := fun u =>
    let z0 := 1 + rad * u 0
    let z2 := 1 + rad * u 1
    WithLp.toLp 2 ![Real.sqrt (1 - ε_c * (z0 + z2)), ε_c * (z2 - z0)]
  let cor2Inv : Euc 2 → Euc 2 := fun p =>
    let z0 := ((1 - p 0 ^ 2) - p 1) / (2 * ε_c)
    let z2 := ((1 - p 0 ^ 2) + p 1) / (2 * ε_c)
    WithLp.toLp 2 ![rad⁻¹ * (z0 - 1), rad⁻¹ * (z2 - 1)]
  have hcor2_er : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      cor2 u ∈ parabLens2D \ Metric.thickening (r_e / 2) parabLensBdry2D ∧
      cor2 u ∈ Metric.thickening δ_clean parabLensBdry2D ∧
      0 < 1 - ε_c * ((1 + rad * u 0) + (1 + rad * u 1)) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu
    have hu0 : |u 0| < 2 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le u 0) hu
    have hu1 : |u 1| < 2 := lt_of_le_of_lt (by simpa using PiLp.norm_apply_le u 1) hu
    set z0 := 1 + rad * u 0
    set z2 := 1 + rad * u 1
    have hz0_lo : 1 - 2 * rad < z0 := by nlinarith [(abs_lt.mp hu0).1]
    have hz2_lo : 1 - 2 * rad < z2 := by nlinarith [(abs_lt.mp hu1).1]
    have hz0_hi : z0 < 2 := by nlinarith [(abs_lt.mp hu0).2]
    have hz2_hi : z2 < 2 := by nlinarith [(abs_lt.mp hu1).2]
    have hrad_pos : 0 < 1 - ε_c * (z0 + z2) := by nlinarith
    have hsq : (cor2 u) 0 ^ 2 = 1 - ε_c * (z0 + z2) := Real.sq_sqrt hrad_pos.le
    have hgap : (cor2 u) 0 ^ 2 + |(cor2 u) 1| ≤ 1 - 2 * (1 - 2 * rad) * ε_c := by
      rw [hsq]
      change 1 - ε_c * (z0 + z2) + |ε_c * (z2 - z0)| ≤ _
      rw [abs_mul, abs_of_pos hε0]
      rcases le_or_gt 0 (z2 - z0) with h | h
      · rw [abs_of_nonneg h]; nlinarith
      · rw [abs_of_neg h]; nlinarith
    have hmem_lens : cor2 u ∈ parabLens2D :=
      (swarmW10_parabGauge_le_iff _).mpr (by nlinarith)
    have hnot_th : cor2 u ∉ Metric.thickening (r_e / 2) parabLensBdry2D := by
      intro hth
      rcases Metric.mem_thickening_iff.mp hth with ⟨q, hq, hd⟩
      have hq_g : q 0 ^ 2 + |q 1| = 1 := by
        rcases hq.2 with hF | hG
        · have h0sq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs (q 0)]; nlinarith [hq.1, abs_nonneg (q 0)]
          rw [hF, abs_of_nonpos (by linarith)]; ring
        · have h0sq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs (q 0)]; nlinarith [hq.1, abs_nonneg (q 0)]
          rw [hG, abs_of_nonneg (by linarith)]; ring
      have hd0 : |(cor2 u) 0 - q 0| < r_e / 2 :=
        lt_of_le_of_lt (by simpa [dist_eq_norm] using PiLp.norm_apply_le (cor2 u - q) 0) hd
      have hd1 : |(cor2 u) 1 - q 1| < r_e / 2 :=
        lt_of_le_of_lt (by simpa [dist_eq_norm] using PiLp.norm_apply_le (cor2 u - q) 1) hd
      have hc0_le : |(cor2 u) 0| ≤ 1 := hmem_lens.1
      have hq0_le : |q 0| ≤ 1 := hq.1
      have hdiff0 : |q 0 ^ 2 - (cor2 u) 0 ^ 2| ≤ 2 * (r_e / 2) := by
        rw [show q 0 ^ 2 - (cor2 u) 0 ^ 2 = (q 0 + (cor2 u) 0) * (q 0 - (cor2 u) 0) by ring,
          abs_mul, abs_sub_comm]
        have hs : |q 0 + (cor2 u) 0| ≤ 2 :=
          (abs_add_le _ _).trans (by linarith)
        nlinarith [abs_nonneg (q 0 + (cor2 u) 0), abs_nonneg ((cor2 u) 0 - q 0)]
      have hdiff1 : ||q 1| - |(cor2 u) 1|| ≤ r_e / 2 :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans (by rw [abs_sub_comm]; exact hd1.le)
      linarith [(abs_le.mp hdiff0).2, (abs_le.mp hdiff1).2]
    have hthin : cor2 u ∈ Metric.thickening δ_clean parabLensBdry2D := by
      let z4 : Euc4 := WithLp.toLp 2 ![z0, 0, z2, 0]
      have hz4_cb : z4 ∈ Metric.closedBall (0 : Euc4) 4 := by
        rw [mem_closedBall_zero_iff]
        have hsq4 : ‖z4‖ ^ 2 ≤ 16 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [z4, Real.norm_eq_abs, sq_abs]; nlinarith
        nlinarith [norm_nonneg z4]
      have hbd := (close2CornerEmbedUnit_scaled_bounds true hε0 hε64 hz4_cb).2.1
      rcases Metric.mem_thickening_iff.mp hbd with ⟨q4, hq4, hd4⟩
      let q2 : Euc 2 := WithLp.toLp 2 ![q4 1, q4 2]
      refine Metric.mem_thickening_iff.mpr ⟨q2, ⟨hq4.2.2.1, hq4.2.2.2⟩, lt_of_lt_of_le ?_ hδ_eps⟩
      have hce : close2CornerEmbedUnit true (ε_c • z4) = swarmW04LensLift (cor2 u) := by
        ext i; fin_cases i
        · simp [close2CornerEmbedUnit, mkEuc4, z4, swarmW04LensLift]
        · simp [close2CornerEmbedUnit, mkEuc4, z4, swarmW04LensLift, cor2, mul_add]
        · simp [close2CornerEmbedUnit, mkEuc4, z4, swarmW04LensLift, cor2, mul_sub]
        · simp [close2CornerEmbedUnit, mkEuc4, z4, swarmW04LensLift]
      rw [hce] at hd4
      have hle : dist (cor2 u) q2 ≤ dist (swarmW04LensLift (cor2 u)) q4 := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq' : ‖cor2 u - q2‖ ^ 2 ≤ ‖swarmW04LensLift (cor2 u) - q4‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
          simp [swarmW04LensLift, q2, Real.norm_eq_abs, sq_abs]
          nlinarith [sq_nonneg (q4 0), sq_nonneg (q4 3)]
        nlinarith [norm_nonneg (cor2 u - q2), norm_nonneg (swarmW04LensLift (cor2 u) - q4)]
      exact lt_of_le_of_lt hle hd4
    exact ⟨⟨hmem_lens, hnot_th⟩, hthin, hrad_pos⟩
  have hcor2_cd : ContDiffOn ℝ ∞ cor2 (Metric.ball (0 : Euc 2) 2) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun i => ?_)
    have h0 : ContDiff ℝ ∞ (fun u : Euc 2 => 1 + rad * u 0) :=
      contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff)
    have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => 1 + rad * u 1) :=
      contDiff_const.add (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff)
    fin_cases i
    · change ContDiffOn ℝ ∞ (fun u : Euc 2 => Real.sqrt (1 - ε_c * ((1 + rad * u 0) + (1 + rad * u 1)))) _
      refine ContDiffOn.sqrt ((contDiff_const.sub (contDiff_const.mul (h0.add h1))).contDiffOn) ?_
      intro u hu; exact (hcor2_er u hu).2.2.ne'
    · exact (contDiff_const.mul (h1.sub h0)).contDiffOn
  have hcor2Inv_cd : ContDiff ℝ ∞ cor2Inv := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    have h0 : ContDiff ℝ ∞ (fun p : Euc 2 => ((1 - p 0 ^ 2) - p 1) / (2 * ε_c)) :=
      ((contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.pow 2)).sub
        (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff).div_const _
    have h1 : ContDiff ℝ ∞ (fun p : Euc 2 => ((1 - p 0 ^ 2) + p 1) / (2 * ε_c)) :=
      ((contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff.pow 2)).add
        (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff).div_const _
    fin_cases i
    · exact contDiff_const.mul (h0.sub contDiff_const)
    · exact contDiff_const.mul (h1.sub contDiff_const)
  have hcor2_left : ∀ u ∈ Metric.ball (0 : Euc 2) 2, cor2Inv (cor2 u) = u := fun u hu => by
    have hrad_pos := (hcor2_er u hu).2.2
    ext i; fin_cases i
    · change rad⁻¹ * (((1 - Real.sqrt (1 - ε_c * ((1 + rad * u 0) + (1 + rad * u 1))) ^ 2) -
        ε_c * ((1 + rad * u 1) - (1 + rad * u 0))) / (2 * ε_c) - 1) = u 0
      rw [Real.sq_sqrt hrad_pos.le]; field_simp [hε0.ne', hrad0.ne']; ring
    · change rad⁻¹ * (((1 - Real.sqrt (1 - ε_c * ((1 + rad * u 0) + (1 + rad * u 1))) ^ 2) +
        ε_c * ((1 + rad * u 1) - (1 + rad * u 0))) / (2 * ε_c) - 1) = u 1
      rw [Real.sq_sqrt hrad_pos.le]; field_simp [hε0.ne', hrad0.ne']; ring
  have hcor2_right : ∀ p : Euc 2, 0 < p 0 → cor2Inv p ∈ Metric.ball (0 : Euc 2) 2 →
      cor2 (cor2Inv p) = p := fun p hp0 _ => by
    ext i; fin_cases i
    · change Real.sqrt (1 - ε_c * ((1 + rad * (rad⁻¹ * (((1 - p 0 ^ 2) - p 1) / (2 * ε_c) - 1))) +
        (1 + rad * (rad⁻¹ * (((1 - p 0 ^ 2) + p 1) / (2 * ε_c) - 1))))) = p 0
      have harg : 1 - ε_c * ((1 + rad * (rad⁻¹ * (((1 - p 0 ^ 2) - p 1) / (2 * ε_c) - 1))) +
          (1 + rad * (rad⁻¹ * (((1 - p 0 ^ 2) + p 1) / (2 * ε_c) - 1)))) = p 0 ^ 2 := by
        field_simp [hε0.ne', hrad0.ne']; ring
      rw [harg, Real.sqrt_sq hp0.le]
    · change ε_c * ((1 + rad * (rad⁻¹ * (((1 - p 0 ^ 2) + p 1) / (2 * ε_c) - 1))) -
        (1 + rad * (rad⁻¹ * (((1 - p 0 ^ 2) - p 1) / (2 * ε_c) - 1)))) = p 1
      field_simp [hε0.ne', hrad0.ne']; ring
  let V_p : Set (Euc 2) := {p : Euc 2 | 0 < p 0 ∧ cor2Inv p ∈ Metric.ball (0 : Euc 2) 2}
  have hVp_open : IsOpen V_p :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).inter
      (Metric.isOpen_ball.preimage hcor2Inv_cd.continuous)
  have hVp_eq : cor2 '' Metric.ball (0 : Euc 2) 2 = V_p := by
    ext p; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.sqrt_pos.mpr (hcor2_er u hu).2.2, by rwa [hcor2_left u hu]⟩
    · rintro ⟨hp0, hinv⟩
      exact ⟨cor2Inv p, hinv, hcor2_right p hp0 hinv⟩
  have hcor2_in_rng : ∀ u ∈ Metric.ball (0 : Euc 2) 2,
      cor2 u ∈ φ '' Metric.ball (0 : Euc 2) (3 / 8) := fun u hu =>
    swarmW10_parabLens_sub_thickening_subset_coreParam_ball hr hr4 (hcor2_er u hu).1
  let openImg : Set (Euc 2) := φ ⁻¹' V_p
  have hImg_open : IsOpen openImg := hVp_open.preimage hφ_cd.continuous
  have hImg_eq : (e ∘ cor2) '' Metric.ball (0 : Euc 2) 2 = openImg := by
    ext w; constructor
    · rintro ⟨u, hu, rfl⟩
      change φ (e (cor2 u)) ∈ V_p
      obtain ⟨v, _, hv⟩ := hcor2_in_rng u hu
      rw [he_right _ ⟨v, hv⟩, ← hVp_eq]; exact ⟨u, hu, rfl⟩
    · intro hw
      have hmem : φ w ∈ cor2 '' Metric.ball (0 : Euc 2) 2 := hVp_eq.symm ▸ hw
      obtain ⟨u, hu, huEq⟩ := hmem
      exact ⟨u, hu, by change e (cor2 u) = w; rw [huEq, he_inv]⟩
  let E_cor : EmbeddedDisc2D := {
    φ := e ∘ cor2
    φ_inv := cor2Inv ∘ φ
    openImg := openImg
    isOpen_img := hImg_open
    cd_φ := he_cd.comp hcor2_cd fun u hu => by
      obtain ⟨v, _, hv⟩ := hcor2_in_rng u hu; exact ⟨v, hv⟩
    cd_inv := (hcor2Inv_cd.comp hφ_cd).contDiffOn
    maps_to := hImg_eq
    left_inv := fun u hu => by
      change cor2Inv (φ (e (cor2 u))) = u
      obtain ⟨v, _, hv⟩ := hcor2_in_rng u hu
      rw [he_right _ ⟨v, hv⟩, hcor2_left u hu]
    right_inv := fun w hw => by
      have hmem : φ w ∈ cor2 '' Metric.ball (0 : Euc 2) 2 := hVp_eq.symm ▸ hw
      obtain ⟨u, hu, huEq⟩ := hmem
      change e (cor2 (cor2Inv (φ w))) = w
      rw [← huEq, hcor2_left u hu, huEq, he_inv] }
  refine ⟨E_cor, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
    obtain ⟨v, hv_ball, hv_eq⟩ := hcor2_in_rng u hu2
    change e (cor2 u) ∈ Metric.ball (0 : Euc 2) (3 / 8)
    rwa [← hv_eq, he_inv]
  · rintro _ ⟨u, hu, rfl⟩
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu
    obtain ⟨v, _, hv_eq⟩ := hcor2_in_rng u hu2
    change φ (e (cor2 u)) ∈ Metric.thickening δ_clean parabLensBdry2D
    rw [he_right _ ⟨v, hv_eq⟩]; exact (hcor2_er u hu2).2.1
  · intro z hzQ hztub
    let u : Euc 2 := WithLp.toLp 2 ![rad⁻¹ * (z 0 - 1), rad⁻¹ * (z 2 - 1)]
    have hu_cb : u ∈ Metric.closedBall (0 : Euc 2) 1 := by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖u‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [u, Real.norm_eq_abs, sq_abs]
        rw [show (rad⁻¹ * (z 0 - 1)) ^ 2 + (rad⁻¹ * (z 2 - 1)) ^ 2 =
            ((z 0 - 1) ^ 2 + (z 2 - 1) ^ 2) / rad ^ 2 by field_simp [hrad0.ne']]
        exact (div_le_one (sq_pos_of_pos hrad0)).mpr hztub
      nlinarith [norm_nonneg u]
    have hu2 : u ∈ Metric.ball (0 : Euc 2) 2 := Metric.closedBall_subset_ball (by norm_num) hu_cb
    obtain ⟨v, _, hv_eq⟩ := hcor2_in_rng u hu2
    refine ⟨e (cor2 u), ⟨u, hu_cb, rfl⟩, ?_⟩
    rw [show swarmW04GCoreParam r_e (e (cor2 u)) = cor2 u from he_right _ ⟨v, hv_eq⟩]
    ext i; fin_cases i
    · simp [swarmW04LensLift, close2CornerEmbedUnit, mkEuc4, hzQ.2.2.2]
    · simp only [swarmW04LensLift, close2CornerEmbedUnit, mkEuc4, cor2, u, ↓reduceIte, one_mul,
        PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      congr 1; field_simp [hrad0.ne']; ring
    · simp only [swarmW04LensLift, close2CornerEmbedUnit, mkEuc4, cor2, u,
        PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hrad0.ne']; ring
    · simp [swarmW04LensLift, close2CornerEmbedUnit, mkEuc4, hzQ.2.1]

end CornerAnnulusDiffeo

/-! ## Section 4: Meridian Arc-Avoidance & Local-Quarter `SwarmW07CliffordPackage` Builder -/

section MeridianArcAvoidAndCliffordBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

omit [SecondCountableTopology M] in
/-- Both shifted model meridians `swarmModelMeridianA` and `swarmModelMeridianB`, lifted through
any `Close2CollarCornerItem` corner chart on `F : SwarmW04GWholeFamily A`, have their ENTIRE 4D
framings globally disjoint from EVERY Whitney guide arc `F.D.sideArc l s`! -/
theorem swarmW10_corner_meridian_hits_off_arcs (F : SwarmW04GWholeFamily A) (k : F.D.κ)
    (item : Close2CollarCornerItem F.D k (F.N k) (F.ρ_c k) (F.Φ_col k) (F.W k))
    (p : StandardHandle) (l : F.D.κ) (s : Bool) (t : unitInterval) :
    item.cornerChart.chart.scaledEmbed (swarmModelMeridianA.framing p) ≠ F.D.sideArc l s t ∧
    item.cornerChart.chart.scaledEmbed (swarmModelMeridianB.framing p) ≠ F.D.sideArc l s t := by
  have hA4 : swarmModelMeridianA.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩))
  have hB4 : swarmModelMeridianB.framing p ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
  have hside_Nl : F.D.sideArc l s t ∈ F.N l :=
    interior_subset (F.image_sub l (by cases s <;> [exact Or.inr ⟨t, rfl⟩; exact Or.inl ⟨t, rfl⟩]))
  constructor
  · intro hEq
    by_cases hlk : l = k
    · subst hlk
      obtain ⟨pb, hpb_bdry, hpb_Φ, _⟩ := swarmW10_sideArc_mem_bdry F l s t
      rw [item.corner_scaledEmbed_eq _ hA4, ← hpb_Φ] at hEq
      have h1 : close2CornerEmbedUnit true (item.ε_c • swarmModelMeridianA.framing p) ∈
          Metric.thickening (F.ρ_c l) parabLensBdry4D :=
        item.corner_mapsTo_thickening hA4
      have h2 : swarmW04LensLift pb ∈ Metric.thickening (F.ρ_c l) parabLensBdry4D :=
        Metric.self_subset_thickening (F.ρ_c_pos l) _ ⟨rfl, rfl, hpb_bdry.1, hpb_bdry.2⟩
      have he := congrArg (fun v : Euc4 => v 0) (F.Φ_inj l h1 h2 hEq)
      change item.ε_c * (swarmModelMeridianA.framing p) 3 = 0 at he
      linarith [mul_pos item.hε_c_pos (swarmModelMeridianA_framing_pos p).2]
    · have hmem_Nk : item.cornerChart.chart.scaledEmbed (swarmModelMeridianA.framing p) ∈ F.N k :=
        interior_subset (item.corner_imgBall_sub_N
          (item.cornerChart.chart.scaledEmbed_subset_imgBall item.cornerChart.scale_four.le ⟨_, hA4, rfl⟩))
      exact Set.disjoint_left.mp (F.N_pw hlk) hside_Nl (hEq ▸ hmem_Nk)
  · intro hEq
    by_cases hlk : l = k
    · subst hlk
      obtain ⟨pb, hpb_bdry, hpb_Φ, _⟩ := swarmW10_sideArc_mem_bdry F l s t
      rw [item.corner_scaledEmbed_eq _ hB4, ← hpb_Φ] at hEq
      have h1 : close2CornerEmbedUnit true (item.ε_c • swarmModelMeridianB.framing p) ∈
          Metric.thickening (F.ρ_c l) parabLensBdry4D :=
        item.corner_mapsTo_thickening hB4
      have h2 : swarmW04LensLift pb ∈ Metric.thickening (F.ρ_c l) parabLensBdry4D :=
        Metric.self_subset_thickening (F.ρ_c_pos l) _ ⟨rfl, rfl, hpb_bdry.1, hpb_bdry.2⟩
      have he := congrArg (fun v : Euc4 => v 3) (F.Φ_inj l h1 h2 hEq)
      change item.ε_c * (swarmModelMeridianB.framing p) 1 = 0 at he
      linarith [mul_pos item.hε_c_pos (swarmModelMeridianB_framing_pos p).2]
    · have hmem_Nk : item.cornerChart.chart.scaledEmbed (swarmModelMeridianB.framing p) ∈ F.N k :=
        interior_subset (item.corner_imgBall_sub_N
          (item.cornerChart.chart.scaledEmbed_subset_imgBall item.cornerChart.scale_four.le ⟨_, hB4, rfl⟩))
      exact Set.disjoint_left.mp (F.N_pw hlk) hside_Nl (hEq ▸ hmem_Nk)

private def swarmW10Subspace02 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 1 = 0 ∧ z 3 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ h := ⟨by simp [h.1], by simp [h.2]⟩

private def swarmW10Subspace13 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 0 = 0 ∧ z 2 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ h := ⟨by simp [h.1], by simp [h.2]⟩

private lemma swarmW10_finrank_subspace02 : Module.finrank ℝ swarmW10Subspace02 = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW10Subspace02 := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, 0, u 1, 0], ⟨rfl, rfl⟩⟩
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 2]
    left_inv := fun u => by ext i; fin_cases i <;> rfl
    right_inv := fun z => by apply Subtype.ext; ext i; fin_cases i <;> simp [z.2.1, z.2.2]
    map_add' := fun u v => by apply Subtype.ext; ext i; fin_cases i <;> simp
    map_smul' := fun c u => by apply Subtype.ext; ext i; fin_cases i <;> simp }
  rw [← e.finrank_eq]; simp [Euc]

private lemma swarmW10_sup_02_13 : swarmW10Subspace02 ⊔ swarmW10Subspace13 = ⊤ := by
  rw [eq_top_iff]; intro z _
  exact Submodule.add_mem_sup
    (show (WithLp.toLp 2 ![z 0, 0, z 2, 0] : Euc4) ∈ swarmW10Subspace02 from ⟨rfl, rfl⟩)
    (show (WithLp.toLp 2 ![0, z 1, 0, z 3] : Euc4) ∈ swarmW10Subspace13 from ⟨rfl, rfl⟩)
    |> fun h => by
      convert h using 1; ext i; fin_cases i <;> simp

omit [SecondCountableTopology M] in
/-- **Local-Quarter `body_transverse`**: proves `IsManifoldTransverseAt 4` between `S.whitney k`
and `cliffordParam 1` at `q k` from local inclusion into `ModelWhitneyQuarter` on `cliffordTubularNhd 1`
(without needing the unsatisfiable global `closedBall 0 4` equality at the double point `0`!). -/
theorem swarmW10_body_transverse_of_local_quarter
    {δ_3 : ControlRadius} (S : Stage3CleanDualOutput P δ_3) {K' : Set M}
    (C : SmoothChart4D M K') (hR : 4 * C.scale < C.radius) (k : S.κ)
    (hq_mem : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈ Set.range (S.whitney k).core)
    (hQNF_loc : Set.range (S.whitney k).core ∩ C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 ⊆
      C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
    (hq_not_bdy : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∉ Set.range (S.b_W k).map) :
    ∃ x : ClosedD2, (S.whitney k).core x = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0 := by
  let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
  have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 :=
    DiffTop.cliffordTorus_subset_tubularNhd zero_lt_one (DiffTop.cliffordParam_mem_torus 1 (0, 0))
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub
  obtain ⟨x, hx⟩ := hq_mem
  have hx_open : (x : Euc 2) ∈ OpenD2 := by
    by_contra hnot
    exact hq_not_bdy (hx ▸ swarmW03_core_mem_boundary_of_not_open (S.whitney k) x hnot)
  let invC : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have h4lt : (4 : ℝ) < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball h4lt.le
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, invC (C.scaledEmbed z) = z := fun z hz => by
    have haff : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz)))
    dsimp only [invC, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv haff]; dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hsrc : C.scaledEmbed z₀ ∈ C.e.source :=
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz₀_ball4))))
  let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hEq : γ = fun u : Euc 2 => WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
      funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff
    · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff
    · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff
    · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff
  have hC_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.scaledEmbed (Metric.ball (0 : Euc4) 4) :=
    (OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on
  have hCγ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ γ) 0 :=
    (hC_sm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz₀_ball4)).comp 0 hγ_cd.contMDiff.contMDiffAt
  have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (S.whitney k)) x.1 :=
    (swarmW03_contMDiff_discCoreMap4D (S.whitney k)).contMDiffAt
  have hW_eq : discCoreMap4D (S.whitney k) x.1 = C.scaledEmbed z₀ := (discCoreMap4D_eq_core _ x).trans hx
  refine ⟨x, hx, ?_⟩
  change IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k)) (C.scaledEmbed ∘ γ) x.1 0
  rw [isManifoldTransverseAt_iff_chart hW_sm hCγ_sm C.e_mem_atlas (hW_eq ▸ hsrc) hsrc]
  let L_sc : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.smulRight (inv_ne_zero C.scale_pos.ne')
  have hA_hfd (w : Euc4) : HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center))
      ((C.scale⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Euc4) w :=
    ((hasFDerivAt_id w).sub_const C.center).const_smul C.scale⁻¹
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z₀) :=
    (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
  have heW_diff : DifferentiableAt ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1 :=
    (contMDiffAt_iff_contDiffAt.mp ((hW_eq ▸ he_sm).comp x.1 hW_sm)).differentiableAt (by simp)
  have heγ_diff : DifferentiableAt ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0 :=
    (contMDiffAt_iff_contDiffAt.mp (he_sm.comp 0 hCγ_sm)).differentiableAt (by simp)
  have hsc_bij : Function.Bijective ((C.scale⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Euc4) :=
    ⟨fun a b h => smul_right_injective Euc4 (inv_ne_zero C.scale_pos.ne') (by simpa using h),
     fun y => ⟨C.scale • y, by simp [smul_smul, inv_mul_cancel₀ C.scale_pos.ne']⟩⟩
  have hev_γ : invC ∘ (C.scaledEmbed ∘ γ) =ᶠ[𝓝 (0 : Euc 2)] γ := by
    filter_upwards [(Metric.isOpen_ball.preimage hγ_cd.continuous).mem_nhds hz₀_ball4] with u hu
    exact hinv_left (γ u) hu
  have hγ_e0 : fderiv ℝ γ 0 (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
    have hd := (hγ_cd.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) |>.const_add 0)
    have hd2 : HasDerivAt (fun t : ℝ => γ (0 + t • EuclideanSpace.single 0 1))
        (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) 0 := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    simpa using hd.unique hd2
  have hγ_e1 : fderiv ℝ γ 0 (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
    have hd := (hγ_cd.differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) |>.const_add 0)
    have hd2 : HasDerivAt (fun t : ℝ => γ (0 + t • EuclideanSpace.single 1 1))
        (WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1]) 0 := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
      fin_cases i
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
      · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
    simpa using hd.unique hd2
  have hγ_rng : LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap = swarmW10Subspace13 := by
    rw [hev_γ.fderiv_eq]
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv, map_add, map_smul, map_smul, hγ_e0, hγ_e1]; exact ⟨by simp, by simp⟩
    · intro w hw
      refine ⟨WithLp.toLp 2 ![w 1, w 3], ?_⟩
      have hv : (WithLp.toLp 2 ![w 1, w 3] : Euc 2) =
          w 1 • EuclideanSpace.single 0 1 + w 3 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      change fderiv ℝ γ 0 (WithLp.toLp 2 ![w 1, w 3]) = w
      rw [hv, map_add, map_smul, map_smul, hγ_e0, hγ_e1]; ext i; fin_cases i <;> simp [hw.1, hw.2]
  have hW_inv_inj : Function.Injective (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1) := by
    let c := chartAt Euc4 (discCoreMap4D (S.whitney k) x.1)
    have hbij_4 := S.whitney_bij_fderiv k (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hdisc_inj : Function.Injective (fderiv ℝ (c ∘ discCoreMap4D (S.whitney k)) x.1) := by
      have hcomp : c ∘ discCoreMap4D (S.whitney k) =
          (c ∘ (S.whitney k).extMap) ∘ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) := rfl
      have hfd1 : DifferentiableAt ℝ (c ∘ (S.whitney k).extMap) (euc2ProdToEuc4 (x.1, 0)) := by
        have hm := (S.whitney k).contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
          (c.open_source.mem_nhds (mem_chart_source _ _))
        exact ((contMDiffAt_iff.mp (S.whitney k).contMDiff_extMap.contMDiffAt).2.contDiffAt
          (by simpa [extChartAt] using hm)).differentiableAt (by simp)
      have hfd2 := (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) x.1
      rw [hcomp, (hfd1.hasFDerivAt.comp x.1 hfd2.hasFDerivAt).fderiv]
      intro u₁ u₂ hu
      have hlin : fderiv ℝ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) x.1 u₁ =
          fderiv ℝ (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) x.1 u₂ := hbij_4.1 hu
      have h1 : ∀ u : Euc 2, fderiv ℝ (fun t : Euc 2 => euc2ProdToEuc4 (t, 0)) x.1 u =
          euc2ProdToEuc4 (u, 0) := fun u => by
        have h : HasFDerivAt (fun t : Euc 2 => euc2ProdToEuc4 (t, 0))
            (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod 0)) x.1 :=
          euc2ProdToEuc4CLM.hasFDerivAt.comp x.1 ((hasFDerivAt_id x.1).prodMk (hasFDerivAt_const 0 x.1))
        rw [h.fderiv]; rfl
      rw [h1, h1] at hlin
      exact congrArg Prod.fst ((euc4ToEuc2Prod_euc2ProdToEuc4 _).symm.trans
        ((congrArg euc4ToEuc2Prod hlin).trans (euc4ToEuc2Prod_euc2ProdToEuc4 _)))
    have ht_cd : ContDiffAt ℝ ∞ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
          (C.e.open_target.mem_nhds (C.e.map_source (hW_eq ▸ hsrc)))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1))) := by
        rw [C.e.left_inv (hW_eq ▸ hsrc)]
        exact (contMDiffOn_of_mem_maximalAtlas (chart_mem_maximalAtlas _ _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hev : c ∘ discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
        (c ∘ C.e.symm) ∘ (C.e ∘ discCoreMap4D (S.whitney k)) := by
      filter_upwards [hW_sm.continuousAt.preimage_mem_nhds (C.e.open_source.mem_nhds (hW_eq ▸ hsrc))] with u hu
      change c (discCoreMap4D (S.whitney k) u) = c (C.e.symm (C.e (discCoreMap4D (S.whitney k) u)))
      rw [C.e.left_inv hu]
    have hfd_c : fderiv ℝ (c ∘ discCoreMap4D (S.whitney k)) x.1 =
        (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1))).comp
          (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := by
      rw [hev.fderiv_eq]; exact ((ht_cd.differentiableAt (by simp)).hasFDerivAt.comp x.1 heW_diff.hasFDerivAt).fderiv
    have hce_inj : Function.Injective (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := fun u₁ u₂ hu => by
      apply hdisc_inj; rw [hfd_c]; exact congrArg _ hu
    rw [((hA_hfd _).comp x.1 heW_diff.hasFDerivAt).fderiv]
    exact hsc_bij.1.comp hce_inj
  have hW_rng : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap =
      swarmW10Subspace02 := by
    have hinv_diff : DifferentiableAt ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 :=
      ((hA_hfd _).comp x.1 heW_diff.hasFDerivAt).differentiableAt
    have hopen_tub : IsOpen (C.scaledEmbed '' DiffTop.cliffordTubularNhd 1) :=
      C.scaledEmbed_isOpen_of_subset_ball (DiffTop.isOpen_cliffordTubularNhd 1)
        (close2_cliffordTubularNhd_one_subset_ball4.trans hB4_sub)
    have hle : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ≤
        swarmW10Subspace02 := by
      rintro _ ⟨v, rfl⟩
      have hnhds := hW_sm.continuousAt.preimage_mem_nhds (hopen_tub.mem_nhds (hW_eq ▸ ⟨z₀, hz₀_tub, rfl⟩))
      have hfilt : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
          t⁻¹ • (invC (discCoreMap4D (S.whitney k) (x.1 + t • v)) - z₀) ∈
            (swarmW10Subspace02 : Set Euc4) := by
        have hcont_t : ContinuousAt (fun t : ℝ => x.1 + t • v) 0 :=
          continuousAt_const.add (continuousAt_id.smul continuousAt_const)
        have hm1 : (fun t : ℝ => x.1 + t • v) ⁻¹' (OpenD2 ∩ (discCoreMap4D (S.whitney k)) ⁻¹'
            (C.scaledEmbed '' DiffTop.cliffordTubularNhd 1)) ∈ 𝓝 (0 : ℝ) :=
          hcont_t.preimage_mem_nhds (by
            simpa using Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx_open) hnhds)
        filter_upwards [nhdsWithin_le_nhds hm1] with t ⟨ht_od, z, hz_tub, huz⟩
        have hmemQ : C.scaledEmbed z ∈ C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4) :=
          hQNF_loc ⟨⟨⟨x.1 + t • v, Metric.ball_subset_closedBall ht_od⟩,
            (discCoreMap4D_eq_core _ _).symm.trans huz⟩, ⟨z, hz_tub, rfl⟩⟩
        obtain ⟨z', ⟨hz'Q, hz'4⟩, hzz'⟩ := hmemQ
        have hz_eq_z' : z = z' := C.scaledEmbed_injOn hR
          (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz_tub)) hz'4 hzz'.symm
        subst hz_eq_z'
        rw [huz, hinv_left z (close2_cliffordTubularNhd_one_subset_ball4 hz_tub)]
        exact swarmW10Subspace02.smul_mem t⁻¹
          ⟨by simp [z₀, DiffTop.cliffordParam, hz'Q.2.1], by simp [z₀, DiffTop.cliffordParam, hz'Q.2.2.2]⟩
      have htend : Filter.Tendsto (fun t : ℝ => t⁻¹ • (invC (discCoreMap4D (S.whitney k) (x.1 + t • v)) - z₀))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (𝓝 (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 v)) := by
        have hda : HasDerivAt (fun t : ℝ => invC (discCoreMap4D (S.whitney k) (x.1 + t • v)))
            (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 v) 0 := by
          simpa using hinv_diff.hasFDerivAt.comp_hasDerivAt 0
            (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1)
        have h0 : invC (discCoreMap4D (S.whitney k) (x.1 + (0 : ℝ) • v)) = z₀ := by
          rw [zero_smul, add_zero, hW_eq, hinv_left z₀ hz₀_ball4]
        simpa [hasDerivAt_iff_tendsto_slope_zero, h0, slope_def_module] using hda.tendsto_slope_zero
      exact (Submodule.closed_of_finiteDimensional swarmW10Subspace02).mem_of_tendsto htend hfilt
    exact Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj hW_inv_inj, swarmW10_finrank_subspace02]; simp [Euc])
  have hsup_inv : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap = ⊤ := by
    rw [hW_rng, hγ_rng]; exact swarmW10_sup_02_13
  rw [eq_top_iff]; intro w _
  have hmem : ((C.scale⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Euc4) w ∈
      LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap := hsup_inv ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, hsum⟩
  rw [((hA_hfd _).comp x.1 heW_diff.hasFDerivAt).fderiv,
      ((hA_hfd _).comp 0 heγ_diff.hasFDerivAt).fderiv] at hsum
  have hsum' : ((C.scale⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Euc4)
      (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1 u₁ +
        fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0 u₂) =
      ((C.scale⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Euc4) w := by
    simpa [map_add] using hsum
  exact Submodule.mem_sup.mpr ⟨_, ⟨u₁, rfl⟩, _, ⟨u₂, rfl⟩, hsc_bij.1 hsum'⟩

/-- **Local-Quarter Builder for `SwarmW07CliffordPackage`**:
Avoids the unsatisfiable global `closedBall 0 4` equality at the corner double point `0`! -/
def swarmW10_build_cliffordPackage_of_local_quarter
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (cornerSide : S.κ → Bool)
    (CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) cornerSide)
    (hq_mem : ∀ k, (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∈
      Set.range (S.whitney k).core)
    (hQNF_loc : ∀ k, Set.range (S.whitney k).core ∩
        (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 ⊆
      (CC.chart k).chart.scaledEmbed ''
        (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4))
    (hQNF_foreign : ∀ k l, k ≠ l →
      Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
        (Set.range (S.whitney l).core))
    (hCollar_clear : ∀ k l,
      Disjoint ((CC.cliffordModel k).model.toThickened.thickening ∪
          Set.range (CC.cliffordModel k).punctureCap.disc.framing)
        (Set.range (S.outerCollar l).collarMap)) :
    SwarmW07CliffordPackage S cornerSide := by
  let L (k : S.κ) := CC.cliffordModel k
  let q (k : S.κ) : M := (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  have hbody_hit (k : S.κ) : (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core = {q k} := by
    ext y; constructor
    · rintro ⟨hyS, hyW⟩
      have hyT : y ∈ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
        (L k).body_in_tubNhd ((L k).model.toThickened.coreSurface_subset hyS)
      obtain ⟨z, ⟨hzQ, hz4⟩, rfl⟩ := hQNF_loc k ⟨hyW, hyT⟩
      have hz_tor : (CC.chart k).chart.scaledEmbed z ∈
          (CC.chart k).chart.scaledEmbed '' DiffTop.CliffordTorus 1 := by
        rw [← (L k).body_eq] at *; exact (L k).coreSurface_subset_torus hyS
      obtain ⟨z', hz'T, hzz'⟩ := hz_tor
      have hz'4 : z' ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4
          (DiffTop.cliffordTorus_subset_tubularNhd zero_lt_one hz'T))
      have heq : z = z' := (CC.chart k).chart.scaledEmbed_injOn (CC.chart k).scale_four hz4 hz'4 hzz'.symm
      rw [heq] at hzQ
      have huniq : z' = DiffTop.cliffordParam 1 (0, 0) :=
        DiffTop.cliffordTorus_inter_whitneyQuarter_unique zero_lt_one hz'T hzQ
      rw [heq, huniq]; rfl
    · rintro rfl
      exact ⟨(L k).q_mem_coreSurface, hq_mem k⟩
  have hq_not_bdy (k : S.κ) : q k ∉ Set.range (S.b_W k).map := by
    rintro ⟨p, hp⟩
    exact Set.disjoint_left.mp (hCollar_clear k k)
      (Or.inl ((L k).model.toThickened.coreSurface_subset (L k).q_mem_coreSurface))
      ⟨_, ((S.outerCollar k).seam_eq p).trans hp⟩
  have hbody_sub_img (k : S.κ) : (L k).model.toThickened.thickening ⊆ (CC.chart k).chart.imgBall :=
    (L k).body_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
        ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hpunc_sub_img (k : S.κ) : Set.range (L k).punctureCap.disc.framing ⊆ (CC.chart k).chart.imgBall :=
    (L k).puncture_in_ball2.trans
      ((Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
        ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  exact {
    CC := CC
    clifford := fun k => swarmW07CliffordData (CC.chart k).chart (CC.chart k).scale_four
    clifford_torus := fun _ => rfl
    clifford_tubNhd := fun _ => rfl
    clifford_capA := fun _ => rfl
    clifford_capB := fun _ => rfl
    lift := L
    lift_eq_canonical := fun _ => rfl
    q := q
    q_eq := fun _ => rfl
    q_core := hq_mem
    q_clean := fun k l hkl => Set.disjoint_left.mp
      ((hQNF_foreign k l hkl).mono_left (L k).body_in_ball2)
      ((L k).model.toThickened.coreSurface_subset (L k).q_mem_coreSurface)
    body_hit := hbody_hit
    body_off_diag := fun k l hkl =>
      (hQNF_foreign k l hkl).mono_left ((L k).model.toThickened.coreSurface_subset.trans (L k).body_in_ball2)
    body_foreign_whitney_clear := fun k l hkl => (hQNF_foreign k l hkl).mono_left (L k).body_in_ball2
    body_own_whitney_model := fun k => by
      rintro y ⟨hyW, hyBP⟩
      refine hQNF_loc k ⟨hyW, ?_⟩
      rcases hyBP with hyB | hyP
      · exact (L k).body_in_tubNhd hyB
      · exact (L k).puncture_in_tubNhd hyP
    body_transverse := fun k => by
      obtain ⟨x, hx, htr⟩ := swarmW10_body_transverse_of_local_quarter S
        (CC.chart k).chart (CC.chart k).scale_four k (hq_mem k) (hQNF_loc k) (hq_not_bdy k)
      exact ⟨x, hx, rfl, htr⟩
    body_pw := fun k l hkl => (CC.pairwise_disjoint hkl).mono (hbody_sub_img k) (hbody_sub_img l)
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_iUnion_right]; intro l
      by_cases hlk : l = k
      · subst hlk
        rw [Set.disjoint_left]; intro y hyP hyW
        exact Set.disjoint_left.mp (L l).puncture_disjoint_whitney hyP
          (hQNF_loc l ⟨hyW, (L l).puncture_in_tubNhd hyP⟩)
      · exact (hQNF_foreign k l (Ne.symm hlk)).mono_left (L k).puncture_in_ball2
    puncture_foreign_clear := fun k l hkl =>
      (CC.pairwise_disjoint hkl).mono (hpunc_sub_img k)
        (Set.union_subset (hbody_sub_img l) (hpunc_sub_img l))
    body_collar_clear := fun k l => (hCollar_clear k l).mono_left Set.subset_union_left
    puncture_collar_clear := fun k l => (hCollar_clear k l).mono_left Set.subset_union_right
    meridianA_unique_hit := fun k => swarmW07_meridianA_unique_sheet_hit CC k
    meridianB_unique_hit := fun k => swarmW07_meridianB_unique_sheet_hit CC k }

end MeridianArcAvoidAndCliffordBuilder

#print axioms swarmW10_exists_arcAvoiding_diffeos
#print axioms swarmW10_exists_clean_bdry_margin
#print axioms swarmW10_parabLens_sub_thickening_subset_coreParam_ball
#print axioms swarmW10_exists_corner_annulus_diffeo
#print axioms swarmW10_exists_corner_embeddedDisc
#print axioms swarmW10_corner_meridian_hits_off_arcs
#print axioms swarmW10_body_transverse_of_local_quarter
#print axioms swarmW10_build_cliffordPackage_of_local_quarter

end Poincare4DModern.Core
