import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckCapIntersectionV2_4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckNorthPushV2_4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckPush2V2_4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckDentV2_4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local instance : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

set_option maxHeartbeats 4000000 in
/-- **4D Middle-Level Single-Slide Geometric Engine (`exists_single_slide_mid_map_v2_4d`)**:
Given regular embedded `att_a`, `att_b2` (with `att_b2` already polar-concentrated so all intersections with `T i`
have `w.1 2 < -7/8` and `Set.range att_b2.framing ⊆ U_blk` disjoint from `att_a.core` and `Z_other`),
runs Global Pushoff Persistence + Theorem A + Extended Belt Chart + Theorem B + `Φ_3 = Φ_dent.comp Φ_exp`,
and builds the slid framed sphere `att_a'` with exact algebraic intersection additivity/subtraction and the
exact 2-case `beltMap` bridge needed by `slideUpperHalf_5d`! -/
lemma exists_single_slide_mid_map_v2_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (att_a att_b2 : AnnularCInfFramedSphere M ∅)
    (ha_inj : Function.Injective att_a.framing) (ha_reg : att_a.IsRegular)
    (hb_inj : Function.Injective att_b2.framing) (hb_reg : att_b2.IsRegular)
    (hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing))
    {U_blk Z_other : Set M} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (ha_U : Set.range att_a.core ⊆ U_blk) (hb_U : Set.range att_b2.framing ⊆ U_blk)
    (hZ_cl : IsClosed Z_other) (hZ_tr : IsSmooth2DTrace Z_other)
    (hZ_disj_a : Disjoint (Set.range att_a.core) Z_other)
    (hZ_disj_b : Disjoint (Set.range att_b2.framing) Z_other)
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a.core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_a.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hsouth_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ))
    (pos : Bool) :
    ∃ (Ψ_12 : ManifoldSmoothIsotopy4D M) (K_12 : Set M)
      (cT_b2' : ℝ) (Φ_3 : SmoothAmbientIsotopy4D beltEucDom)
      (ρ_a : ℝ) (att_a' : AnnularCInfFramedSphere M ∅)
      (hρ_a_pos : 0 < ρ_a) (hρ_a_le : 2 * ρ_a ≤ 1),
      IsCompact K_12 ∧ K_12 ⊆ U_blk ∧ Disjoint K_12 Z_other ∧
      0 < cT_b2' ∧ 4 * cT_b2' ≤ 1 ∧
      Disjoint K_12 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p) ∧
      (∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
        Φ_3.toAmbient.homeo t x = x) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      Set.range att_a'.framing ⊆ U_blk ∧
      Disjoint (Set.range att_a'.framing) Z_other ∧
      Disjoint (Set.range att_a'.framing) (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∧
      (∀ (θ : SphereS2) (v : ClosedD2),
        let p₀ := att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_a_pos]
          nlinarith [mem_closedBall_zero_iff.mp v.2, hρ_a_le])⟩)
        let p₂ := Ψ_12.toGlobal.homeo 1 p₀
        p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) ∧
        ((att_a'.framing (θ, v) = p₂ ∧
            ∀ (x : Euc4), x ∈ beltAnnDom → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
              let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
              p₂ ≠ att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) ∨
         (∃ x ∈ beltAnnDom, Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
            let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
            let y := Φ_3.toAmbient.homeo 1 x
            let Y' : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
            p₂ = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) ∧
            att_a'.framing (θ, v) =
              att_b2.extMap (‖Y'‖⁻¹ • Y', (2 * cT_b2' * ‖Y'‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)])))) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) att_a (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) * annularSphereAlgInter orient (T i) att_b2 (hT_fin_b i)) := by
  classical
  -- Step 1: Global parallel-pushoff persistence for `att_b2` against `T`:
  obtain ⟨ρ_tr, hρtr_pos, hρtr_spec⟩ :=
    exists_global_annular_pushoff_persistence_4d orient att_b2 hb_reg T hT_fin_b hT_tr_b hsouth_b
  let r_q : ℝ := min (1 / 4) (ρ_tr / 4)
  have hrq_pos : 0 < r_q := lt_min (by norm_num) (by positivity)
  have hrq_le : r_q ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hrq_lt_tr : r_q < ρ_tr := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Step 2: Run Theorem A (`exists_push_to_north_ray_v2_4d`) avoiding `Z_extra := (⋃ i, range (T i).core) ∪ Z_other`!
  let Z_T : Set M := ⋃ i : Fin m, Set.range (T i).core
  let Z_extra : Set M := Z_T ∪ Z_other
  have hZT_cl : IsClosed Z_T := isClosed_iUnion_of_finite fun i => (isCompact_range (T i).core.continuous).isClosed
  have hZex_cl : IsClosed Z_extra := hZT_cl.union hZ_cl
  have hZT_tr : IsSmooth2DTrace Z_T := by
    have heq : Z_T = ⋃ i ∈ (Finset.univ : Finset (Fin m)), Set.range (T i).core := by simp [Z_T]
    rw [heq]
    exact isSmooth2DTrace_biUnion_finset Finset.univ fun i _ => (T i).isSmooth2DTrace_core
  have hZex_tr : IsSmooth2DTrace Z_extra := hZT_tr.union hZ_tr
  let F_bad_a : Set SphereS2 := ⋃ i : Fin m, Prod.snd '' {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a.core p.2}
  have hFbad_fin : F_bad_a.Finite := Set.finite_iUnion fun i => (hT_fin_a i).image Prod.snd
  have hFbad_cov : ∀ θ : SphereS2, att_a.core θ ∈ Z_extra → θ ∈ F_bad_a := fun θ hmem => by
    rcases hmem with hT | hZ
    · rcases mem_iUnion.mp hT with ⟨i, x, hx⟩
      exact mem_iUnion.mpr ⟨i, (x, θ), hx, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hZ_disj_a ⟨θ, rfl⟩ hZ)
  have hdisj_ab_core : Disjoint (Set.range att_a.core) (Set.range att_b2.core) :=
    hdisj_ab.mono_right (show Set.range att_b2.core ⊆ Set.range att_b2.framing from by
      rintro _ ⟨θ, rfl⟩
      exact ⟨(θ, (0 : ClosedD2)), rfl⟩)
  have hq_good : let q₀ := att_b2.framing (northPoleS2, ⟨WithLp.toLp 2 ![r_q, 0], by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [abs_of_pos hrq_pos]; linarith⟩)
      q₀ ∈ U_blk ∧ q₀ ∉ Z_extra ∧ q₀ ∉ Set.range att_a.core ∧ q₀ ∉ Set.range att_b2.core := by
    intro q₀
    have hq_rng : q₀ ∈ Set.range att_b2.framing := ⟨_, rfl⟩
    refine ⟨hb_U hq_rng, ?_, fun h => Set.disjoint_left.mp hdisj_ab h hq_rng, fun ⟨θ, hθ⟩ => ?_⟩
    · rintro (hT | hZ)
      · rcases mem_iUnion.mp hT with ⟨i, x, hx⟩
        let v_q : Euc 2 := WithLp.toLp 2 ![r_q, 0]
        have hvq_norm : ‖v_q‖ = r_q := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [v_q, Real.sqrt_sq_eq_abs, abs_of_pos hrq_pos]
        obtain ⟨_, hpers⟩ := hρtr_spec v_q (by rw [hvq_norm]; exact hrq_lt_tr) (1 / 4) (by norm_num)
          (by rw [hvq_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)])
        obtain ⟨_, hsouth, _, _⟩ := hpers i
        have hhit : (T i).core x = (att_b2.shiftFrameStep2 v_q (1 / 4) (by norm_num)
            (by rw [hvq_norm]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)])).core northPoleS2 := by
          rw [hx]; change q₀ = att_b2.framing (northPoleS2, ⟨v_q + (1 / 4 : ℝ) • 0, _⟩)
          dsimp only [q₀]
          apply congrArg (fun p : SphereS2 × ClosedD2 => att_b2.framing p)
          exact Prod.ext rfl (Subtype.ext (by simp [v_q]))
        have hlt := hsouth x northPoleS2 hhit
        simp [northPoleS2] at hlt; linarith
      · exact Set.disjoint_left.mp hZ_disj_b hq_rng hZ
    · have hEq := hb_inj hθ
      have hv0 := congrArg (fun p : SphereS2 × ClosedD2 => p.2.1 0) hEq
      simp at hv0; linarith
  obtain ⟨Ψ_1, K_1, t_min, r_clear, hK1_cpt, hK1_U, hK1_Zex, hK1_bcore, hΨ1_fix,
    hrc_pos, hrc_lt_tmin, htmin_le_rq, hq_tmin_hit, hq_ray_miss, hrc_disj⟩ :=
    exists_push_to_north_ray_v2_4d att_a att_b2 ha_inj ha_reg hb_inj hdisj_ab_core
      hU_open hU_path hZex_cl hZex_tr ha_U hFbad_fin hFbad_cov hrq_pos hrq_le hq_good
  rw [annularNorthRayStep2_eq_framing att_b2 t_min (by linarith) (by linarith)] at hq_tmin_hit
  -- Shrink `cT_b2'` so `att_b2.framing '' {‖v‖ ≤ 2 * cT_b2'}` avoids `K_1` AND `4 * cT_b2' ≤ r_clear / 2`!
  have hK1_b_rad : ∃ r_k1 > 0, Disjoint K_1 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_k1})) := by
    haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    let O : Set (SphereS2 × ClosedD2) := att_b2.framing ⁻¹' K_1ᶜ
    have hO_op : IsOpen O := hK1_cpt.isClosed.isOpen_compl.preimage att_b2.framing.continuous
    let S₀ : Set (SphereS2 × ClosedD2) := Set.range (fun θ : SphereS2 => (θ, (0 : ClosedD2)))
    have hS₀_cpt : IsCompact S₀ := isCompact_range (continuous_id.prodMk continuous_const)
    have hS₀_sub : S₀ ⊆ O := by
      rintro _ ⟨θ, rfl⟩ hk
      exact Set.disjoint_left.mp hK1_bcore hk ⟨θ, rfl⟩
    obtain ⟨ε, hε, hεsub⟩ := hS₀_cpt.exists_thickening_subset_open hO_op hS₀_sub
    refine ⟨ε / 2, half_pos hε, ?_⟩
    rw [Set.disjoint_left]
    rintro _ hK ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
    have hO : (θ, v) ∈ O := hεsub (Metric.mem_thickening_iff.mpr ⟨(θ, 0), ⟨θ, rfl⟩, by
      rw [Prod.dist_eq, dist_self, Subtype.dist_eq]
      change max 0 (dist v.1 (0 : Euc 2)) < ε
      rw [dist_zero_right, max_eq_right (norm_nonneg _)]
      change ‖v.1‖ ≤ ε / 2 at hv
      linarith⟩)
    exact hO hK
  obtain ⟨r_k1, hrk1_pos, hrk1_disj⟩ := hK1_b_rad
  let cT_b2' : ℝ := min (r_clear / 8) (r_k1 / 4)
  have hcT_pos : 0 < cT_b2' := lt_min (by positivity) (by positivity)
  have hcT_le_rc : cT_b2' ≤ r_clear / 8 := min_le_left _ _
  have hcT_le_rk1 : cT_b2' ≤ r_k1 / 4 := min_le_right _ _
  have hcT4_le1 : 4 * cT_b2' ≤ 1 := by linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
  -- Step 3: Extended belt chart `e_big` (`R_big := t_min / (2 * cT_b2') + 1 > 2`)!
  let y_min : ℝ := t_min / (2 * cT_b2')
  let R_big : ℝ := y_min + 1
  have hy_gt2 : 2 < y_min := by
    dsimp only [y_min]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hR_gt : y_min < R_big := by dsimp only [R_big]; linarith
  have h2cTR_eq : 2 * cT_b2' * R_big = t_min + 2 * cT_b2' := by
    dsimp only [R_big, y_min]; field_simp [hcT_pos.ne'] <;> ring
  have h2cTR_le1 : 2 * cT_b2' * R_big ≤ 1 := by
    rw [h2cTR_eq]; linarith [min_le_left (1 / 4 : ℝ) (ρ_tr / 4)]
  have h2cTR_lt_tr : 2 * cT_b2' * R_big < ρ_tr := by
    rw [h2cTR_eq]; linarith [min_le_right (1 / 4 : ℝ) (ρ_tr / 4)]
  obtain ⟨e_big, he_big, he_tgt, he_symm⟩ :=
    exists_extendedBeltSmoothChart att_b2 hb_inj (R := R_big) (cT_b := cT_b2') (ρ_reg := ρ_tr)
      (by linarith) hcT_pos h2cTR_le1 h2cTR_lt_tr
      (fun v₀ r₀ hr₀ hball hv₀ => (hρtr_spec v₀ hv₀ r₀ hr₀ hball).1)
  have he_symm_ext : ∀ (x : Euc4), x ∈ beltAnnDomOf R_big →
      let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
      e_big.symm x = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) :=
    fun x hx => by
      have h1 := he_symm x hx
      dsimp only at h1 ⊢
      rw [h1, ← att_b2.extMap_eq]
  -- Helper: `e_big.symm x ∈ Set.range att_b2.framing` for ALL `x ∈ beltAnnDomOf R_big`!
  have he_in_b2 : ∀ x ∈ beltAnnDomOf R_big, e_big.symm x ∈ Set.range att_b2.framing := fun x hx => by
    rw [he_symm x hx]; exact ⟨_, rfl⟩
  -- Check Theorem B hypotheses on `e_big`:
  have hq_hit_B : e_big.symm (WithLp.toLp 2 ![0, 0, y_min, 0]) ∈ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := by
    have hdom : WithLp.toLp 2 ![(0 : ℝ), 0, y_min, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y_min ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y_min ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    rw [he_symm _ hdom]
    convert hq_tmin_hit using 2
    apply Prod.ext <;> apply Subtype.ext <;> ext i
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y_min] : Euc 3)‖ = y_min := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < y_min)]
      fin_cases i <;> simp [northPoleS2, hnorm, PiLp.smul_apply]
      exact inv_mul_cancel₀ (by linarith)
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y_min] : Euc 3)‖ = y_min := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < y_min)]
      fin_cases i
      · simp [hnorm, PiLp.smul_apply, y_min]; field_simp [hcT_pos.ne']
      · simp [hnorm, PiLp.smul_apply]
  have hA3_out2_B : ∀ x ∈ beltAnnDomOf R_big, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 4 →
      e_big.symm x ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := fun x hx hx4 hmem => by
    rw [he_symm x hx] at hmem
    apply Set.disjoint_left.mp hrc_disj hmem
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖) •
      WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]‖ ≤ r_clear
    have hY_le2 : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ≤ 2 := by
      have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs] <;> ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
    nlinarith
  have hA3_ray_B : ∀ y : ℝ, 2 ≤ y → y < y_min →
      e_big.symm (WithLp.toLp 2 ![0, 0, y, 0]) ∉ Ψ_1.toGlobal.homeo 1 '' Set.range att_a.core := fun y hy2 hylt hmem => by
    have hdom : WithLp.toLp 2 ![(0 : ℝ), 0, y, 0] ∈ beltAnnDomOf R_big :=
      ⟨by change (1 / 4 : ℝ) < 0 ^ 2 + 0 ^ 2 + y ^ 2; nlinarith,
       by change (0 : ℝ) ^ 2 + 0 ^ 2 + y ^ 2 < R_big ^ 2; nlinarith,
       by change |(0 : ℝ)| < Real.pi / 2; rw [abs_zero]; positivity⟩
    rw [he_symm _ hdom] at hmem
    have ht_lt : 2 * cT_b2' * y < t_min := by
      have h1 : y < t_min / (2 * cT_b2') := hylt
      rw [lt_div_iff₀ (by positivity)] at h1; linarith
    apply hq_ray_miss (2 * cT_b2' * y) (by positivity) ht_lt
    rw [annularNorthRayStep2_eq_framing att_b2 _ (by positivity) (by linarith)]
    convert hmem using 2
    apply Prod.ext <;> apply Subtype.ext <;> ext i
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y] : Euc 3)‖ = y := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < y)]
      fin_cases i <;> simp [northPoleS2, hnorm, PiLp.smul_apply]
      exact (inv_mul_cancel₀ (by linarith)).symm
    · have hnorm : ‖(WithLp.toLp 2 ![(0 : ℝ), 0, y] : Euc 3)‖ = y := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [Real.sqrt_sq_eq_abs, abs_of_pos (by linarith : 0 < y)]
      fin_cases i <;> simp [hnorm, PiLp.smul_apply]
  -- Step 4: Run Theorem B (`exists_push2_in_extendedBelt_4d_v2`)!
  obtain ⟨Φ_2, K_2_euc, θ_min, h_cap, hK2_cpt, hK2_sub, hK2_geom, hΦ2_fix,
    hhcap_cd, hΦ2_cap, hhcap_bij, hhcap_hemi, hhcap_det0, hΦ2_dich⟩ :=
    exists_push2_in_extendedBelt_4d_v2 att_a ha_inj ha_reg Ψ_1 pos e_big he_big hy_gt2 hR_gt he_tgt
      hq_hit_B hA3_out2_B hA3_ray_B
  let Ψ_2 : ManifoldSmoothIsotopy4D M := Φ_2.liftToManifold e_big he_big (by rw [he_tgt])
  let Ψ_12 : ManifoldSmoothIsotopy4D M := Ψ_1.trans Ψ_2
  let K_2 : Set M := e_big.symm '' K_2_euc
  let K_12 : Set M := K_1 ∪ K_2
  have hK2_M_cpt : IsCompact K_2 := hK2_cpt.image_of_continuousOn (e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hK2_sub))
  have hK12_cpt : IsCompact K_12 := hK1_cpt.union hK2_M_cpt
  have hK2_in_b2 : K_2 ⊆ Set.range att_b2.framing := by rintro _ ⟨x, hx, rfl⟩; exact he_in_b2 x (hK2_sub hx)
  have hK12_U : K_12 ⊆ U_blk := Set.union_subset hK1_U (hK2_in_b2.trans hb_U)
  have hK12_Zother : Disjoint K_12 Z_other :=
    Set.disjoint_union_left.mpr ⟨hK1_Zex.mono_right Set.subset_union_right, hZ_disj_b.mono_left hK2_in_b2⟩
  have hK2_disj_tube : Disjoint K_2 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ ⟨⟨θ, v⟩, ⟨_, hv⟩, hEq⟩
    rw [he_symm x (hK2_sub hxK)] at hEq
    have hv_eq := congrArg (fun p : SphereS2 × ClosedD2 => ‖p.2.1‖) (hb_inj hEq)
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    have hY_gt1 : 1 < ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ := by
      have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs] <;> ring
      nlinarith [(hK2_geom x hxK).1, sq_nonneg (x 0), sq_nonneg (x 1), norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
    dsimp only at hv_eq
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
    change ‖v.1‖ ≤ 2 * cT_b2' at hv
    have hlt := mul_lt_mul_of_pos_left hY_gt1 (show 0 < 2 * cT_b2' by positivity)
    linarith
  have hK12_disj_tube : Disjoint K_12 (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) := by
    have hsub : (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'} : Set (SphereS2 × ClosedD2)) ⊆
        Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ r_k1} := by
      intro p hp
      have hv : ‖p.2.1‖ ≤ 2 * cT_b2' := hp.2
      exact ⟨mem_univ _,by change ‖p.2.1‖ ≤ r_k1; linarith⟩
    exact Set.disjoint_union_left.mpr ⟨hrk1_disj.mono_right (Set.image_mono hsub), hK2_disj_tube⟩
  have hΨ2_fix : ∀ t p, p ∉ K_2 → Ψ_2.toGlobal.homeo t p = p := fun t p hp => by
    by_cases hps : p ∈ e_big.source
    · change (DiffTop.extendIsotopyOfChart e_big (by rw [he_tgt]) Φ_2.toAmbient).homeo t p = p
      rw [DiffTop.extendIsotopyOfChart_apply_source e_big (by rw [he_tgt]) Φ_2.toAmbient t hps]
      rw [hΦ2_fix t (e_big p) (fun h => hp ⟨e_big p, h, e_big.left_inv hps⟩), e_big.left_inv hps]
    · exact DiffTop.extendIsotopyOfChart_apply_outside e_big (by rw [he_tgt]) Φ_2.toAmbient t
        fun ⟨x, hx, hxp⟩ => hps (hxp ▸ e_big.map_target (by rwa [he_tgt]))
  have hΨ12_fix : ∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p := fun t p hp => by
    change Ψ_2.toGlobal.homeo t (Ψ_1.toGlobal.homeo t p) = p
    rw [hΨ1_fix t p (fun h => hp (Or.inl h)), hΨ2_fix t p (fun h => hp (Or.inr h))]
  have hΨ12_one : ∀ p : M, Ψ_12.toGlobal.homeo 1 p = Ψ_2.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 p) := fun p => by
    rfl
  -- Crucial: `K_2` is ALSO disjoint from `Z_T = ⋃ i, range (T i).core` (since `x 2 ≥ 5/4 > 0` gives `θ.1 2 > 0 > -3/4`!)
  have hK2_disj_ZT : Disjoint K_2 Z_T := by
    rw [Set.disjoint_left]; rintro _ ⟨x, hxK, rfl⟩ hZT
    rcases mem_iUnion.mp hZT with ⟨i, θT, hEq⟩
    rw [he_symm x (hK2_sub hxK)] at hEq
    let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
    have hY_sq : ‖Y‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs] <;> ring
    have hY_pos : 0 < ‖Y‖ := by nlinarith [norm_nonneg Y, (hK2_sub hxK).1]
    have hY_ltR : ‖Y‖ < R_big := by nlinarith [norm_nonneg Y, (hK2_sub hxK).2.1]
    let v : Euc 2 := (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    have hv_norm : ‖v‖ = 2 * cT_b2' * ‖Y‖ := by
      dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu1, mul_one]
    have hv_lt_tr : ‖v‖ < ρ_tr := by rw [hv_norm]; nlinarith
    have hv_lt1 : ‖v‖ < 1 := by rw [hv_norm]; nlinarith
    let r_v : ℝ := (1 - ‖v‖) / 2
    have hrv_pos : 0 < r_v := by dsimp only [r_v]; linarith
    obtain ⟨_, hpers⟩ := hρtr_spec v hv_lt_tr r_v hrv_pos (by dsimp only [r_v]; linarith)
    obtain ⟨_, hsouth, _, _⟩ := hpers i
    let w : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
    have hhit : (T i).core θT = (att_b2.shiftFrameStep2 v r_v hrv_pos (by dsimp only [r_v]; linarith)).core w := by
      rw [hEq]; change att_b2.framing (w, ⟨v, _⟩) = att_b2.framing (w, ⟨v + r_v • 0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
    have hlt := hsouth θT w hhit
    have hw2_pos : 0 < w.1 2 := by
      change 0 < ‖Y‖⁻¹ * x 2; exact mul_pos (inv_pos.mpr hY_pos) (by linarith [(hK2_geom x hxK).1])
    linarith
  -- Step 5: Construct `Φ_3 := Φ_dent.comp Φ_exp` and the glued local `C^∞` diffeomorphism `F_3` on `O_out ∪ O_belt`!
  obtain ⟨Φ_3, h3_out, h3_cap, h3_skirt, h3_upper⟩ := dent_beltExpand_exact_geometry_4d_v2
  let K_3_euc : Set Euc4 := {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK3_euc_sub_dom : K_3_euc ∩ beltAnnDom ⊆ beltAnnDomOf R_big := fun x ⟨_, hdom⟩ =>
    ⟨hdom.1, by nlinarith [hdom.2.1], hdom.2.2⟩
  let K_3_ann : Set Euc4 := {x : Euc4 | (1 / 2 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  -- Note: `K_3_M := att_b2.framing '' {q | ‖q.2.1‖ ≤ 2 * cT_b2' * (7 / 4)}` is compact; even simpler,
  -- `K_3_b := att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | cT_b2' ≤ ‖v.1‖ ∧ ‖v.1‖ ≤ 2 * cT_b2' * (7 / 4)})`?
  -- Better: `K_3_M := e_big.symm '' (K_3_euc ∩ {x | (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2})` vs `C_b`!
  -- Actually `K_3_M := (att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})) ∪ (e_big.symm '' {x | (3/4)^2 ≤ x₀²+x₁²+x₂² ≤ (99/64)^2 ∧ |x₃| ≤ π/4})`!
  let K_3_hi : Set Euc4 := {x : Euc4 | (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}
  have hK3hi_sub : K_3_hi ⊆ beltAnnDom := fun x ⟨h1, h2, h3⟩ =>
    ⟨by nlinarith, by nlinarith, by linarith [Real.pi_pos]⟩
  have hK3hi_subR : K_3_hi ⊆ beltAnnDomOf R_big := fun x hx =>
    ⟨(hK3hi_sub hx).1, by nlinarith [(hK3hi_sub hx).2.1], (hK3hi_sub hx).2.2⟩
  have hK3hi_cpt : IsCompact K_3_hi := by
    have hcl : IsClosed K_3_hi :=
      (isClosed_le continuous_const ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2))).inter
      ((isClosed_le ((((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
        ((PiLp.continuous_apply 2 _ 2).pow 2)) continuous_const).inter
       (isClosed_le (PiLp.continuous_apply 2 _ 3).abs continuous_const))
    refine (isCompact_closedBall (0 : Euc4) (2 + Real.pi)).of_isClosed_subset hcl fun x ⟨_, h2, h3⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + x 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [Real.norm_eq_abs, sq_abs] <;> ring
    have h3s : x 3 ^ 2 ≤ (Real.pi / 4) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x 3), Real.pi_pos]
    have hs : ‖x‖ ^ 2 ≤ (2 + Real.pi) ^ 2 := by
      nlinarith [Real.pi_pos, sq_nonneg Real.pi]
    exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hs
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let B_tube : Set M := att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'})
  have hBtube_cpt : IsCompact B_tube :=
    (isCompact_univ.prod (isClosed_le (continuous_subtype_val.norm) continuous_const).isCompact).image att_b2.framing.continuous
  let K_3_M : Set M := B_tube ∪ e_big.symm '' K_3_hi
  have hK3M_cpt : IsCompact K_3_M :=
    hBtube_cpt.union (hK3hi_cpt.image_of_continuousOn (e_big.continuousOn_symm.mono (by rw [he_tgt]; exact hK3hi_subR)))
  let O_out : Set M := K_3_Mᶜ
  have hOout_open : IsOpen O_out := hK3M_cpt.isClosed.isOpen_compl
  let V_belt : Set Euc4 := beltAnnDom ∩ (Φ_3.toAmbient.homeo 1) ⁻¹' beltAnnDom
  have hVbelt_open : IsOpen V_belt := isOpen_beltAnnDom.inter (isOpen_beltAnnDom.preimage (Φ_3.toAmbient.homeo 1).continuous)
  have hAnn_subR : beltAnnDom ⊆ beltAnnDomOf R_big := fun x hx =>
    ⟨hx.1, by nlinarith [hx.2.1], hx.2.2⟩
  have hVbelt_subR : V_belt ⊆ beltAnnDomOf R_big := fun x hx => hAnn_subR hx.1
  let O_belt : Set M := e_big.source ∩ e_big ⁻¹' V_belt
  have hObelt_open : IsOpen O_belt := e_big.continuousOn.isOpen_inter_preimage e_big.open_source hVbelt_open
  let F_3 : M → M := fun p => if p ∈ O_belt then e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) else p
  -- The lower radial region of the extended chart lies inside the excluded tube.
  have hsmall_tube : ∀ x ∈ beltAnnDomOf R_big,
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (3 / 4 : ℝ) ^ 2 → e_big.symm x ∈ B_tube := by
    intro x hx hrad
    rw [he_symm x hx]
    refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
    change ‖(2 * cT_b2' * ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖) •
      (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ≤ 2 * cT_b2'
    have hY_le : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ≤ 3 / 4 := by
      have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 =
          x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)]
    have hu1 : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ = 1 := by
      have hsq : ‖(WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)] : Euc 2)]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one]
    exact mul_le_of_le_one_right (by positivity) (hY_le.trans (by norm_num))
  -- Every chart point outside K3 is fixed by the Euclidean map, even if it is
  -- not in O_belt. This single fact handles all cross-region injectivity cases.
  have hfix_chart_out : ∀ p ∈ O_out, p ∈ e_big.source →
      Φ_3.toAmbient.homeo 1 (e_big p) = e_big p := by
    intro p hp hps
    have hdom : e_big p ∈ beltAnnDomOf R_big := by rw [← he_tgt]; exact e_big.map_source hps
    have hnot3 : e_big p ∉ K_3_hi := fun hx =>
      hp (Or.inr ⟨e_big p, hx, e_big.left_inv hps⟩)
    have hgt34 : (3 / 4 : ℝ) ^ 2 < e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 := by
      by_contra hle
      exact hp (Or.inl ((e_big.left_inv hps) ▸ hsmall_tube (e_big p) hdom (le_of_not_gt hle)))
    have hout_x : (7 / 4 : ℝ) ^ 2 < e_big p 0 ^ 2 + e_big p 1 ^ 2 + e_big p 2 ^ 2 ∨
        Real.pi / 4 < |e_big p 3| := by
      by_contra hall; push Not at hall
      exact hnot3 ⟨hgt34.le, hall.1, hall.2⟩
    exact h3_out 1 (e_big p) hout_x
  have hF3_eq_id_out : ∀ p ∈ O_out, F_3 p = p := fun p hp => by
    dsimp only [F_3]; split_ifs with hB
    · rw [hfix_chart_out p hp hB.1, e_big.left_inv hB.1]
    · rfl
  let O_3 : Set M := O_out ∪ O_belt
  have hO3_open : IsOpen O_3 := hOout_open.union hObelt_open
  have hF3_on_chart : ∀ p ∈ O_3, p ∈ e_big.source →
      F_3 p = e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) := by
    intro p hp hps
    by_cases hB : p ∈ O_belt
    · dsimp only [F_3]; rw [if_pos hB]
    · have hout := hp.resolve_right hB
      rw [hF3_eq_id_out p hout, hfix_chart_out p hout hps, e_big.left_inv hps]
  have hF3_chart_target : ∀ p ∈ O_3, p ∈ e_big.source →
      Φ_3.toAmbient.homeo 1 (e_big p) ∈ e_big.target := by
    intro p hp hps
    by_cases hB : p ∈ O_belt
    · rw [he_tgt]; exact hAnn_subR hB.2.2
    · rw [hfix_chart_out p (hp.resolve_right hB) hps]
      exact e_big.map_source hps
  have hF3_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 O_3 := fun p hp => by
    rcases hp with hout | hbelt
    · refine (contMDiffAt_id.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hOout_open.mem_nhds hout] with q hq; exact hF3_eq_id_out q hq
    · have hev : F_3 =ᶠ[𝓝 p] fun q => e_big.symm (Φ_3.toAmbient.homeo 1 (e_big q)) := by
        filter_upwards [hObelt_open.mem_nhds hbelt] with q hq
        dsimp only [F_3]; rw [if_pos hq]
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big p :=
        (contMDiffOn_of_mem_maximalAtlas he_big).contMDiffAt (e_big.open_source.mem_nhds hbelt.1)
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_3.toAmbient.homeo 1) (e_big p) :=
        Φ_3.contDiff_one.contMDiff.contMDiffAt
      have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_big).contMDiffAt
          (e_big.open_target.mem_nhds (hF3_chart_target p (Or.inr hbelt) hbelt.1))
      exact ((h3.comp p (h2.comp p h1)).congr_of_eventuallyEq hev).contMDiffWithinAt
  have hF3_inj : Set.InjOn F_3 O_3 := fun p₁ hp₁ p₂ hp₂ hEq => by
    by_cases hs1 : p₁ ∈ e_big.source <;> by_cases hs2 : p₂ ∈ e_big.source
    · rw [hF3_on_chart p₁ hp₁ hs1, hF3_on_chart p₂ hp₂ hs2] at hEq
      exact e_big.injOn hs1 hs2 ((Φ_3.toAmbient.homeo 1).injective
        (e_big.symm.injOn (hF3_chart_target p₁ hp₁ hs1) (hF3_chart_target p₂ hp₂ hs2) hEq))
    · have hf2 : F_3 p₂ = p₂ := hF3_eq_id_out p₂ (hp₂.resolve_right fun h => hs2 h.1)
      have hf1s : F_3 p₁ ∈ e_big.source := by
        rw [hF3_on_chart p₁ hp₁ hs1]
        exact e_big.map_target (hF3_chart_target p₁ hp₁ hs1)
      rw [hEq, hf2] at hf1s
      exact (hs2 hf1s).elim
    · have hf1 : F_3 p₁ = p₁ := hF3_eq_id_out p₁ (hp₁.resolve_right fun h => hs1 h.1)
      have hf2s : F_3 p₂ ∈ e_big.source := by
        rw [hF3_on_chart p₂ hp₂ hs2]
        exact e_big.map_target (hF3_chart_target p₂ hp₂ hs2)
      rw [← hEq, hf1] at hf2s
      exact (hs1 hf2s).elim
    · rw [hF3_eq_id_out p₁ (hp₁.resolve_right fun h => hs1 h.1),
        hF3_eq_id_out p₂ (hp₂.resolve_right fun h => hs2 h.1)] at hEq
      exact hEq
  have hF3_imm : ∀ p ∈ O_3, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_3 p) ∘ F_3 ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) := fun p hp => by
    let chp := chartAt Euc4 p
    let chq := chartAt Euc4 (F_3 p)
    rcases hp with hout | hbelt
    · have hFp : F_3 p = p := hF3_eq_id_out p hout
      have hev : (chq ∘ F_3 ∘ chp.symm) =ᶠ[𝓝 (chp p)] id := by
        have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
        have h2 : ∀ᶠ z in 𝓝 (chp p), chp.symm z ∈ O_out :=
          (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))).eventually
            (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact hOout_open.mem_nhds hout)
        filter_upwards [h1, h2] with z hz1 hz2
        change chartAt Euc4 (F_3 p) (F_3 (chp.symm z)) = z
        rw [hFp, hF3_eq_id_out _ hz2]
        exact chp.right_inv hz1
      change Function.Bijective (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p))
      rw [hev.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]
      exact Function.bijective_id
    · -- In the belt chart the derivative is simply the product of the
      -- two chart-transition Jacobians and the Euclidean isotopy Jacobian.
      have hpch : p ∈ chp.source := mem_chart_source Euc4 p
      have hqch : F_3 p ∈ chq.source := mem_chart_source Euc4 (F_3 p)
      have ht_img : Φ_3.toAmbient.homeo 1 (e_big p) ∈ e_big.target :=
        hF3_chart_target p (Or.inr hbelt) hbelt.1
      have hFp_eq : F_3 p = e_big.symm (Φ_3.toAmbient.homeo 1 (e_big p)) :=
        hF3_on_chart p (Or.inr hbelt) hbelt.1
      have hq_src : F_3 p ∈ e_big.source := hFp_eq.symm ▸ e_big.map_target ht_img
      let τ₁ : Euc4 → Euc4 := e_big ∘ chp.symm
      let τ₂ : Euc4 → Euc4 := chq ∘ e_big.symm
      let A : Euc4 → Euc4 := Φ_3.toAmbient.homeo 1
      have hτ₁_pt : τ₁ (chp p) = e_big p := congrArg e_big (chp.left_inv hpch)
      have hτ₂_pt : (A ∘ τ₁) (chp p) = e_big (F_3 p) := by
        change Φ_3.toAmbient.homeo 1 (τ₁ (chp p)) = e_big (F_3 p)
        rw [hτ₁_pt, hFp_eq, e_big.right_inv ht_img]
      have hτ₁_cd : ContDiffAt ℝ ∞ τ₁ (chp p) :=
        chartTransition_contDiffAt (IsManifold.chart_mem_maximalAtlas p) he_big hpch hbelt.1
      have hτ₂_cd : ContDiffAt ℝ ∞ τ₂ (e_big (F_3 p)) :=
        chartTransition_contDiffAt he_big (IsManifold.chart_mem_maximalAtlas (F_3 p)) hq_src hqch
      have hτ₁_bij : Function.Bijective (fderiv ℝ τ₁ (chp p)) :=
        chartTransition_bijective_fderiv chp e_big (IsManifold.chart_mem_maximalAtlas p) he_big hpch hbelt.1
      have hτ₂_bij : Function.Bijective (fderiv ℝ τ₂ (e_big (F_3 p))) :=
        chartTransition_bijective_fderiv e_big chq he_big (IsManifold.chart_mem_maximalAtlas (F_3 p)) hq_src hqch
      have hA_bij : Function.Bijective (fderiv ℝ A (e_big p)) := Φ_3.bijective_fderiv_one (e_big p)
      have hev : (chq ∘ F_3 ∘ chp.symm) =ᶠ[𝓝 (chp p)] τ₂ ∘ (A ∘ τ₁) := by
        have hnh : ∀ᶠ z in 𝓝 (chp p), chp.symm z ∈ O_belt :=
          (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source hpch))).eventually
            (by rw [chp.left_inv hpch]; exact hObelt_open.mem_nhds hbelt)
        filter_upwards [hnh] with z hz
        change chq (F_3 (chp.symm z)) = chq (e_big.symm (Φ_3.toAmbient.homeo 1 (e_big (chp.symm z))))
        rw [hF3_on_chart _ (Or.inr hz) hz.1]
      have hA_diff : DifferentiableAt ℝ A (τ₁ (chp p)) :=
        Φ_3.contDiff_one.differentiable (by simp) _
      have hfd_inner : fderiv ℝ (A ∘ τ₁) (chp p) =
          (fderiv ℝ A (e_big p)).comp (fderiv ℝ τ₁ (chp p)) := by
        rw [fderiv_comp _ hA_diff (hτ₁_cd.differentiableAt (by simp)), hτ₁_pt]
      have hfd_outer : fderiv ℝ (τ₂ ∘ (A ∘ τ₁)) (chp p) =
          (fderiv ℝ τ₂ (e_big (F_3 p))).comp (fderiv ℝ (A ∘ τ₁) (chp p)) := by
        have hτ₂_diff : DifferentiableAt ℝ τ₂ ((A ∘ τ₁) (chp p)) := by
          rw [hτ₂_pt]; exact hτ₂_cd.differentiableAt (by simp)
        rw [fderiv_comp _ hτ₂_diff (hA_diff.comp _ (hτ₁_cd.differentiableAt (by simp))), hτ₂_pt]
      change Function.Bijective (fderiv ℝ (chq ∘ F_3 ∘ chp.symm) (chp p))
      rw [hev.fderiv_eq, hfd_outer, hfd_inner]
      exact hτ₂_bij.comp (hA_bij.comp hτ₁_bij)
  -- Step 6: Verify `F_sl := F_3 ∘ Ψ_12.homeo 1` maps `att_a.core` into `U_blk \ (Z_other ∪ B_tube)` inside open `W_safe`!
  let F_sl : M → M := F_3 ∘ Ψ_12.toGlobal.homeo 1
  let W_0 : Set M := (Ψ_12.toGlobal.homeo 1) ⁻¹' O_3
  have hW0_open : IsOpen W_0 := hO3_open.preimage (Ψ_12.toGlobal.homeo 1).continuous
  let W_safe : Set M := W_0 ∩ (F_sl ⁻¹' (U_blk \ (Z_other ∪ B_tube)))
  have hWsafe_open : IsOpen W_safe := by
    have hFsl_cont : ContinuousOn F_sl W_0 :=
      hF3_sm.continuousOn.comp (Ψ_12.toGlobal.homeo 1).continuous.continuousOn fun _ hx => hx
    exact hFsl_cont.isOpen_inter_preimage hW0_open (hU_open.sdiff (hZ_cl.union hBtube_cpt.isClosed))
  -- Check EVERY `θ : SphereS2` has `att_a.core θ ∈ W_safe` (and track its exact image!):
  have hcore_good : ∀ θ : SphereS2,
      let p₂ := Ψ_12.toGlobal.homeo 1 (att_a.core θ)
      p₂ ∈ O_3 ∧ F_sl (att_a.core θ) ∈ U_blk \ (Z_other ∪ B_tube) ∧
      ((p₂ ∈ O_out ∧ F_sl (att_a.core θ) = p₂) ∨
       (∃ x ∈ beltAnnDom, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧ |x 3| ≤ 1 / 4 ∧
          p₂ = e_big.symm x ∧ Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
          F_sl (att_a.core θ) = e_big.symm (Φ_3.toAmbient.homeo 1 x) ∧
          ((∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
              θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧
              Φ_3.toAmbient.homeo 1 x = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
                (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2, 0]) ∨
           ((3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
            (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
            |(Φ_3.toAmbient.homeo 1 x) 3| ≤ 1 / 4 ∧ 0 < (Φ_3.toAmbient.homeo 1 x) 2)))) := fun θ => by
    intro p₂
    have hp2_not_Btube : p₂ ∉ B_tube := fun hbt => by
      have hfix := hΨ12_fix 1 p₂ (fun hK => Set.disjoint_left.mp hK12_disj_tube hK hbt)
      have ha_eq : att_a.core θ = p₂ := (Ψ_12.toGlobal.homeo 1).injective (hfix.symm)
      exact Set.disjoint_left.mp hdisj_ab ⟨θ, ha_eq⟩ (by rcases hbt with ⟨q, _, hq⟩; exact ⟨q, hq⟩)
    have hp2_U : p₂ ∈ U_blk := by
      by_cases hK : att_a.core θ ∈ K_12
      · by_contra hnotU
        have hnotK : p₂ ∉ K_12 := fun h => hnotU (hK12_U h)
        have hEq := (Ψ_12.toGlobal.homeo 1).injective (hΨ12_fix 1 p₂ hnotK)
        exact hnotK (hEq ▸ hK)
      · rw [show p₂ = att_a.core θ from hΨ12_fix 1 (att_a.core θ) hK]; exact ha_U ⟨θ, rfl⟩
    have hp2_notZ : p₂ ∉ Z_other := fun hZ => by
      have hfix := hΨ12_fix 1 p₂ (fun hK => Set.disjoint_left.mp hK12_Zother hK hZ)
      have ha_eq : att_a.core θ = p₂ := (Ψ_12.toGlobal.homeo 1).injective hfix.symm
      exact Set.disjoint_left.mp hZ_disj_a ⟨θ, ha_eq⟩ hZ
    by_cases hp2_out : p₂ ∈ O_out
    · have hF_eq : F_sl (att_a.core θ) = p₂ := hF3_eq_id_out p₂ hp2_out
      refine ⟨Or.inl hp2_out, ?_, Or.inl ⟨hp2_out, hF_eq⟩⟩
      rw [hF_eq]; exact ⟨hp2_U, fun h => h.elim hp2_notZ hp2_not_Btube⟩
    · have hp2_K3 : p₂ ∈ K_3_M := by by_contra hnot; exact hp2_out hnot
      have hp2_hi : p₂ ∈ e_big.symm '' K_3_hi := hp2_K3.resolve_left hp2_not_Btube
      rcases hp2_hi with ⟨x, hx3, hpx⟩
      have hx_dom : x ∈ beltAnnDom := hK3hi_sub hx3
      have hx_domR : x ∈ beltAnnDomOf R_big := hK3hi_subR hx3
      have hHit : Ψ_2.toGlobal.homeo 1 (Ψ_1.toGlobal.homeo 1 (att_a.core θ)) = e_big.symm x := by
        rw [← hΨ12_one]; exact hpx.symm
      -- Notice `x ∈ K_2_euc`, so `|x 3| ≤ 1 / 4`! (Because `A_3` avoids `{‖Y‖ ≤ 2}`!)
      have hx_abs3 : |x 3| ≤ 1 / 4 := by
        have hxK2 : x ∈ K_2_euc := by
          by_contra hnotK2
          have hp2_notK2 : e_big.symm x ∉ K_2 := fun ⟨y, hy, hyEq⟩ =>
            hnotK2 ((e_big.symm.injOn (by change y ∈ e_big.target; rw [he_tgt]; exact hK2_sub hy) (by change x ∈ e_big.target; rw [he_tgt]; exact hx_domR) hyEq) ▸ hy)
          have hfix2 := hΨ2_fix 1 (e_big.symm x) hp2_notK2
          have h1 : Ψ_1.toGlobal.homeo 1 (att_a.core θ) = e_big.symm x :=
            (Ψ_2.toGlobal.homeo 1).injective (hHit.trans hfix2.symm)
          exact hA3_out2_B x hx_domR (by nlinarith [hx3.2.1]) ⟨att_a.core θ, ⟨θ, rfl⟩, h1⟩
        exact (hK2_geom x hxK2).2
      have hdich := hΦ2_dich θ x hx_domR hx3.2.1 hx3.2.2 hHit
      have h3_props : Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
          (3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
          ((∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256),
              θ.1 = sphereLocalParam4D θ_min (h_cap u) ∧
              Φ_3.toAmbient.homeo 1 x = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
                (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2, 0]) ∨
           ((3 / 2 : ℝ) ^ 2 ≤ (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ∧
            (Φ_3.toAmbient.homeo 1 x) 0 ^ 2 + (Φ_3.toAmbient.homeo 1 x) 1 ^ 2 +
              (Φ_3.toAmbient.homeo 1 x) 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧
            |(Φ_3.toAmbient.homeo 1 x) 3| ≤ 1 / 4 ∧ 0 < (Φ_3.toAmbient.homeo 1 x) 2)) := by
        rcases hdich with ⟨u, hu16, hθu, hxu⟩ | ⟨hx2_ge, hnot_dent⟩
        · rw [hxu]
          by_cases hu_ball : ‖u‖ < 3 / 256
          · have hu_m : u ∈ Metric.ball (0 : Euc 2) (3 / 256) := by rwa [Metric.mem_ball, dist_zero_right]
            have hcap := h3_cap u hu_m
            have hsph := capRayMap_mem_sphere (u := u) (by
              have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
              nlinarith [norm_nonneg u])
            have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
              have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
            rw [hcap]
            refine ⟨⟨by simp; nlinarith, by simp; nlinarith, by simp; positivity⟩, by simp; nlinarith,
              Or.inl ⟨u, hu_m, hθu, rfl⟩⟩
          · push Not at hu_ball
            have hsk := h3_skirt u hu16 hu_ball
            refine ⟨⟨by nlinarith [hsk.1], by nlinarith [hsk.2.1], by rw [hsk.2.2.1, abs_zero]; positivity⟩,
              hsk.1, Or.inr ⟨hsk.1, hsk.2.1, by rw [hsk.2.2.1, abs_zero]; norm_num, hsk.2.2.2⟩⟩
        · have hup := h3_upper x hx3.2.1 hx_abs3 hx2_ge hnot_dent
          refine ⟨⟨by nlinarith [hup.1], by nlinarith [hup.2.1], by rw [hup.2.2.1]; linarith [Real.two_le_pi]⟩,
            hup.1.le, Or.inr ⟨hup.1.le, hup.2.1, by rw [hup.2.2.1]; exact hx_abs3, hup.2.2.2.1⟩⟩
      have hp2_belt : p₂ ∈ O_belt := ⟨hpx ▸ e_big.map_target (by rw [he_tgt]; exact hx_domR), by
        change e_big p₂ ∈ V_belt
        rw [← hpx, e_big.right_inv (by rw [he_tgt]; exact hx_domR)]
        exact ⟨hx_dom, h3_props.1⟩⟩
      have hF_eq : F_sl (att_a.core θ) = e_big.symm (Φ_3.toAmbient.homeo 1 x) := by
        change F_3 p₂ = _; dsimp only [F_3]; rw [if_pos hp2_belt, ← hpx, e_big.right_inv (by rw [he_tgt]; exact hx_domR)]
      have hy_domR : Φ_3.toAmbient.homeo 1 x ∈ beltAnnDomOf R_big :=
        ⟨h3_props.1.1, by nlinarith [h3_props.1.2.1], h3_props.1.2.2⟩
      have hF_not_Btube : F_sl (att_a.core θ) ∉ B_tube := by
        rw [hF_eq, he_symm _ hy_domR]
        rintro ⟨⟨θ', v'⟩, ⟨_, hv'⟩, hEq⟩
        have hv_eq := congrArg (fun p : SphereS2 × ClosedD2 => ‖p.2.1‖) (hb_inj hEq)
        set y := Φ_3.toAmbient.homeo 1 x
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)]
        have hY_ge : 3 / 2 ≤ ‖(WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3)‖ := by
          have hsq : ‖(WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs] <;> ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![y 0, y 1, y 2] : Euc 3), h3_props.2.1]
        dsimp only at hv_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
        have hmul := mul_le_mul_of_nonneg_left hY_ge (show 0 ≤ 2*cT_b2' by positivity)
        change ‖v'.1‖ ≤ 2*cT_b2' at hv'
        change ‖v'.1‖ = 2*cT_b2' * ‖(WithLp.toLp 2 ![y 0,y 1,y 2] : Euc 3)‖ at hv_eq
        linarith [hmul,hcT_pos]
      refine ⟨Or.inr hp2_belt, ⟨hb_U (hF_eq ▸ he_in_b2 _ hy_domR),
        fun h => h.elim (fun hZ => Set.disjoint_left.mp hZ_disj_b (hF_eq ▸ he_in_b2 _ hy_domR) hZ) hF_not_Btube⟩,
        Or.inr ⟨x, hx_dom, hx3.2.1, hx_abs3, hpx.symm, h3_props.1, hF_eq, h3_props.2.2⟩⟩
  -- Shrink `ρ_a` so `att_a.framing '' (S² × closedBall 0 (2 * ρ_a)) ⊆ W_safe`!
  have hρa_ex : ∃ (ρ_a : ℝ) (hp : 0 < ρ_a) (hl : 2 * ρ_a ≤ 1),
      ∀ (θ : SphereS2) (v : Euc 2) (hv : ‖v‖ ≤ 2 * ρ_a),
      att_a.framing (θ, ⟨v, mem_closedBall_zero_iff.mpr (hv.trans hl)⟩) ∈ W_safe := by
    let O : Set (SphereS2 × ClosedD2) := att_a.framing ⁻¹' W_safe
    have hO_op : IsOpen O := hWsafe_open.preimage att_a.framing.continuous
    let S₀ := Set.range (fun θ : SphereS2 => (θ, (0 : ClosedD2)))
    have hS₀_cpt : IsCompact S₀ := isCompact_range (continuous_id.prodMk continuous_const)
    have hS₀_sub : S₀ ⊆ O := by
      rintro _ ⟨θ,rfl⟩
      exact ⟨(hcore_good θ).1, (hcore_good θ).2.1⟩
    obtain ⟨ε,hε,hFit⟩ := hS₀_cpt.exists_thickening_subset_open hO_op hS₀_sub
    let ρ := min (1/2 : ℝ) (ε/4)
    have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
    have hρle : 2*ρ ≤ 1 := by
      have : ρ ≤ 1/2 := min_le_left _ _
      linarith
    refine ⟨ρ,hρ,hρle,fun θ v hv => hFit ?_⟩
    apply Metric.mem_thickening_iff.mpr
    refine ⟨(θ,0),⟨θ,rfl⟩,?_⟩
    rw [Prod.dist_eq, dist_self, Subtype.dist_eq]
    change max 0 (dist v (0 : Euc 2)) < ε
    rw [dist_zero_right, max_eq_right (norm_nonneg _)]
    have : ρ ≤ ε/4 := min_le_right _ _
    linarith
  obtain ⟨ρ_a, hρa_pos, h2ρa_le1, hρa_W⟩ := hρa_ex
  -- Step 7: Build `att_a'` via `pushForwardAnnularSphere4D`!
  have hFsl_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_sl W_safe :=
    hF3_sm.comp Ψ_12.contMDiff_one.contMDiffOn fun _ hx => hx.1
  have hFsl_inj : Set.InjOn F_sl W_safe := fun p₁ hp₁ p₂ hp₂ hEq =>
    (Ψ_12.toGlobal.homeo 1).injective (hF3_inj hp₁.1 hp₂.1 hEq)
  have hFsl_imm : ∀ p ∈ W_safe,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F_sl p) ∘ F_sl ∘ (chartAt Euc4 p).symm) (chartAt Euc4 p p)) :=
    fun p hp => by
      let q := Ψ_12.toGlobal.homeo 1 p
      let chp := chartAt Euc4 p
      let chq := chartAt Euc4 q
      let chr := chartAt Euc4 (F_3 q)
      let G1 : Euc4 → Euc4 := chq ∘ Ψ_12.toGlobal.homeo 1 ∘ chp.symm
      let G2 : Euc4 → Euc4 := chr ∘ F_3 ∘ chq.symm
      have hev : (chr ∘ F_sl ∘ chp.symm) =ᶠ[𝓝 (chp p)] G2 ∘ G1 := by
        have hcont : ContinuousAt (fun z => Ψ_12.toGlobal.homeo 1 (chp.symm z)) (chp p) :=
          (Ψ_12.toGlobal.homeo 1).continuous.continuousAt.comp
            (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))
        have hqmem : ∀ᶠ z in 𝓝 (chp p), Ψ_12.toGlobal.homeo 1 (chp.symm z) ∈ chq.source := by
          apply hcont.eventually
          change ∀ᶠ y in 𝓝 (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))), y ∈ chq.source
          rw [chp.left_inv (mem_chart_source Euc4 p)]
          exact chq.open_source.mem_nhds (mem_chart_source Euc4 q)
        filter_upwards [hqmem] with z hz
        change chr (F_3 (Ψ_12.toGlobal.homeo 1 (chp.symm z))) = chr (F_3 (chq.symm (chq (Ψ_12.toGlobal.homeo 1 (chp.symm z)))))
        rw [chq.left_inv hz]
      have hG1_cd : ContDiffAt ℝ ∞ G1 (chp p) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp.symm (chp p) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
            (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_12.toGlobal.homeo 1) (chp.symm (chp p)) :=
          Ψ_12.contMDiff_one.contMDiffAt
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
            (chq.open_source.mem_nhds (by rw [chp.left_inv (mem_chart_source Euc4 p)]; exact mem_chart_source Euc4 q))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chp p) (h2.comp (chp p) h1))
      have hG1_pt : G1 (chp p) = chq q := by
        change chq (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))) = chq q; rw [chp.left_inv (mem_chart_source Euc4 p)]
      have hG2_cd : ContDiffAt ℝ ∞ G2 (chq q) := by
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq q) :=
          (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
            (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 q)))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_3 (chq.symm (chq q)) := by
          rw [chq.left_inv (mem_chart_source Euc4 q)]; exact hF3_sm.contMDiffAt (hO3_open.mem_nhds hp.1)
        have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chr (F_3 (chq.symm (chq q))) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (F_3 q))).contMDiffAt
            (chr.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 q)]; exact mem_chart_source Euc4 (F_3 q)))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chq q) (h2.comp (chq q) h1))
      have hG1_bij : Function.Bijective (fderiv ℝ G1 (chp p)) := by
        let G1inv : Euc4 → Euc4 := chp ∘ (Ψ_12.toGlobal.homeo 1).symm ∘ chq.symm
        have hinv_cd : ContDiffAt ℝ ∞ G1inv (chq q) := by
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chq.symm (chq q) :=
            (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q)).contMDiffAt
              (chq.open_target.mem_nhds (chq.map_source (mem_chart_source Euc4 q)))
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Ψ_12.toGlobal.homeo 1).symm (chq.symm (chq q)) :=
            Ψ_12.contMDiff_one_symm.contMDiffAt
          have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ chp ((Ψ_12.toGlobal.homeo 1).symm (chq.symm (chq q))) :=
            (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)).contMDiffAt
              (chp.open_source.mem_nhds (by rw [chq.left_inv (mem_chart_source Euc4 q), (Ψ_12.toGlobal.homeo 1).symm_apply_apply]; exact mem_chart_source Euc4 p))
          exact contMDiffAt_iff_contDiffAt.mp (h3.comp (chq q) (h2.comp (chq q) h1))
        have hleft : (G1inv ∘ G1) =ᶠ[𝓝 (chp p)] id := by
          have h1 : ∀ᶠ z in 𝓝 (chp p), z ∈ chp.target := chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))
          have h2 : ∀ᶠ z in 𝓝 (chp p), Ψ_12.toGlobal.homeo 1 (chp.symm z) ∈ chq.source := by
            have hc : ContinuousAt (fun z => Ψ_12.toGlobal.homeo 1 (chp.symm z)) (chp p) :=
              (Ψ_12.toGlobal.homeo 1).continuous.continuousAt.comp
                (chp.continuousOn_symm.continuousAt (chp.open_target.mem_nhds (chp.map_source (mem_chart_source Euc4 p))))
            apply hc.eventually
            change ∀ᶠ y in 𝓝 (Ψ_12.toGlobal.homeo 1 (chp.symm (chp p))), y ∈ chq.source
            rw [chp.left_inv (mem_chart_source Euc4 p)]
            exact chq.open_source.mem_nhds (mem_chart_source Euc4 q)
          filter_upwards [h1, h2] with z hz1 hz2
          dsimp only [Function.comp_apply, G1inv, G1]
          rw [chq.left_inv hz2, (Ψ_12.toGlobal.homeo 1).symm_apply_apply, chp.right_inv hz1]
          rfl
        have hcomp := fderiv_comp (chp p) (by rw [hG1_pt]; exact hinv_cd.differentiableAt (by simp))
          (hG1_cd.differentiableAt (by simp))
        have hid : fderiv ℝ (G1inv ∘ G1) (chp p) = ContinuousLinearMap.id ℝ Euc4 := by
          rw [hleft.fderiv_eq, (hasFDerivAt_id (chp p)).fderiv]
        have hinj : Function.Injective (fderiv ℝ G1 (chp p)) := fun a b hEq => by
          have h1 := congrArg (fderiv ℝ G1inv (G1 (chp p))) hEq
          change ((fderiv ℝ G1inv (G1 (chp p))).comp (fderiv ℝ G1 (chp p))) a =
            ((fderiv ℝ G1inv (G1 (chp p))).comp (fderiv ℝ G1 (chp p))) b at h1
          rw [← hcomp, hid] at h1; exact h1
        exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
      change Function.Bijective (fderiv ℝ (chr ∘ F_sl ∘ chp.symm) (chp p))
      rw [hev.fderiv_eq, fderiv_comp (chp p) (by rw [hG1_pt]; exact hG2_cd.differentiableAt (by simp))
        (hG1_cd.differentiableAt (by simp)), hG1_pt]
      exact (hF3_imm q hp.1).comp hG1_bij
  let pf := pushForwardAnnularSphere4D att_a ha_inj ha_reg hWsafe_open F_sl hFsl_sm hFsl_inj hFsl_imm
    hρa_pos h2ρa_le1 hρa_W
  let att_a' : AnnularCInfFramedSphere M ∅ := pf.1
  have hatt_a'_fr : ∀ (θ : SphereS2) (v : ClosedD2),
      att_a'.framing (θ, v) = F_sl (att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])⟩)) :=
    pf.2.1
  have hatt_a'_core : ∀ θ : SphereS2, att_a'.core θ = F_sl (att_a.core θ) := fun θ => by
    change att_a'.framing (θ, 0) = F_sl (att_a.framing (θ, 0))
    rw [hatt_a'_fr θ 0]
    apply congrArg F_sl
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_a.framing p)
    exact Prod.ext rfl (Subtype.ext (by change ρ_a • (0 : Euc 2) = 0; simp))
  -- Step 8: Verify algebraic intersection formula against every `T i` via `annularSphereAlgInter_single_slide_cap_v2_4d`!
  let v_sh : Euc 2 := WithLp.toLp 2 ![3 * cT_b2', 0]
  have hvsh_norm : ‖v_sh‖ = 3 * cT_b2' := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [v_sh, Real.sqrt_sq_eq_abs, abs_of_nonneg hcT_pos.le] <;> exact hcT_pos.le
  have hcT4_lt_tr : 4 * cT_b2' < ρ_tr := by
    have hlt := mul_lt_mul_of_pos_left (show 2 < R_big from hy_gt2.trans hR_gt)
      (show 0 < 2 * cT_b2' by positivity)
    linarith only [hlt, h2cTR_lt_tr]
  have hvsh_lt_tr : ‖v_sh‖ < ρ_tr := by
    rw [hvsh_norm]
    linarith only [hcT4_lt_tr, hcT_pos]
  have hvsh_ball : ‖v_sh‖ + cT_b2' ≤ 1 := by rw [hvsh_norm]; linarith
  let g_shift : AnnularCInfFramedSphere M ∅ := att_b2.shiftFrameStep2 v_sh cT_b2' hcT_pos hvsh_ball
  have hg_inj : Function.Injective g_shift.core := fun w₁ w₂ hEq =>
    congrArg Prod.fst (hb_inj hEq)
  have hcap_eq_g : ∀ u (hu : u ∈ Metric.ball (0 : Euc 2) (3 / 256)),
      att_a'.core ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩ =
        g_shift.core ⟨capRayMap u, capRayMap_mem_sphere (by
          rw [Metric.mem_ball, dist_zero_right] at hu
          have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg u])⟩ := fun u hu => by
    rw [hatt_a'_core]
    have hu16 : u ∈ Metric.closedBall (0 : Euc 2) (1 / 16) := by
      rw [Metric.mem_ball, dist_zero_right] at hu; rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have h2u : Ψ_12.toGlobal.homeo 1 (att_a.core ⟨sphereLocalParam4D θ_min (h_cap u),
        sphereLocalParam4D_mem_sphere θ_min (h_cap u)⟩) = e_big.symm (WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]) := by
      rw [hΨ12_one]; exact hΦ2_cap u hu16
    let xu : Euc4 := WithLp.toLp 2 ![u 0, u 1, 13 / 8, 0]
    have hxu_ann : xu ∈ beltAnnDom := by
      have hsq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [Metric.mem_ball, dist_zero_right] at hu
      change (1 / 4 : ℝ) < u 0 ^ 2 + u 1 ^ 2 + (13 / 8 : ℝ)^2 ∧
        u 0 ^ 2 + u 1 ^ 2 + (13 / 8 : ℝ)^2 < 2 ^ 2 ∧ |(0 : ℝ)| < Real.pi / 2
      refine ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)], ?_, by rw [abs_zero]; positivity⟩
      have hnu : ‖u‖ ^ 2 < (3 / 256 : ℝ) ^ 2 :=
        (sq_lt_sq₀ (norm_nonneg u) (by norm_num)).2 hu
      linarith only [hsq, hnu]
    have hxu_domR : xu ∈ beltAnnDomOf R_big := ⟨hxu_ann.1, by nlinarith [hxu_ann.2.1], hxu_ann.2.2⟩
    have hcap3 := h3_cap u hu
    change Φ_3.toAmbient.homeo 1 xu = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
      (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2, 0] at hcap3
    have hsph := capRayMap_mem_sphere (u := u) (by
      rw [Metric.mem_ball, dist_zero_right] at hu
      have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg u])
    have hsq1 : capRayMap u 0 ^ 2 + capRayMap u 1 ^ 2 + capRayMap u 2 ^ 2 = 1 := by
      have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp hsph)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1; simpa [Real.norm_eq_abs, sq_abs] using h1
    have h3u_ann : Φ_3.toAmbient.homeo 1 xu ∈ beltAnnDom := by
      rw [hcap3]; exact ⟨by simp; nlinarith, by simp; nlinarith, by simp; positivity⟩
    have h3u_domR : Φ_3.toAmbient.homeo 1 xu ∈ beltAnnDomOf R_big := ⟨h3u_ann.1, by nlinarith [h3u_ann.2.1], h3u_ann.2.2⟩
    have hbelt_u : e_big.symm xu ∈ O_belt := ⟨e_big.map_target (by rw [he_tgt]; exact hxu_domR), by
      change e_big (e_big.symm xu) ∈ V_belt
      rw [e_big.right_inv (by rw [he_tgt]; exact hxu_domR)]
      exact ⟨hxu_ann, h3u_ann⟩⟩
    change F_3 (Ψ_12.toGlobal.homeo 1 _) = _
    rw [h2u]; dsimp only [F_3]; rw [if_pos hbelt_u, e_big.right_inv (by rw [he_tgt]; exact hxu_domR),
        he_symm _ h3u_domR]
    change att_b2.framing _ = att_b2.framing
      (⟨capRayMap u, _⟩, ⟨v_sh + cT_b2' • (0 : Euc 2), _⟩)
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_b2.framing p)
    let Y : Euc 3 := WithLp.toLp 2 ![(Φ_3.toAmbient.homeo 1 xu) 0,(Φ_3.toAmbient.homeo 1 xu) 1,(Φ_3.toAmbient.homeo 1 xu) 2]
    have hYeq : Y = WithLp.toLp 2 ![(3 / 2 : ℝ) * capRayMap u 0,
        (3 / 2 : ℝ) * capRayMap u 1, (3 / 2 : ℝ) * capRayMap u 2] := by
      dsimp only [Y]
      rw [hcap3]
      rfl
    have hYs : Y = (3 / 2 : ℝ) • capRayMap u := by
      rw [hYeq]
      ext j
      fin_cases j <;> rfl
    have hnorm : ‖Y‖ = 3 / 2 := by
      rw [hYs,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0 : ℝ) < 3/2),
        mem_sphere_zero_iff_norm.mp hsph,mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ‖Y‖⁻¹ • Y = capRayMap u
      rw [hnorm,hYeq]
      ext j
      fin_cases j <;> simp [PiLp.smul_apply] <;> ring
    · apply Subtype.ext
      change (2*cT_b2'*‖Y‖) • WithLp.toLp 2 ![Real.cos ((Φ_3.toAmbient.homeo 1 xu) 3),
        Real.sin ((Φ_3.toAmbient.homeo 1 xu) 3)] = v_sh + cT_b2' • (0 : Euc 2)
      have hx3 : (Φ_3.toAmbient.homeo 1 xu) 3 = 0 := by rw [hcap3]; rfl
      rw [hnorm,hx3,Real.cos_zero,Real.sin_zero,smul_zero,add_zero]
      ext j
      fin_cases j <;> simp [v_sh,PiLp.smul_apply] <;> ring
  refine ⟨Ψ_12, K_12, cT_b2', Φ_3, ρ_a, att_a', hρa_pos, h2ρa_le1, hK12_cpt, hK12_U, hK12_Zother, hcT_pos, hcT4_le1,
    hK12_disj_tube, hΨ12_fix, h3_out, pf.2.2.1, pf.2.2.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨θ, v⟩, rfl⟩
    rw [hatt_a'_fr θ v]
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.1
  · rw [Set.disjoint_left]; rintro _ ⟨⟨θ, v⟩, rfl⟩ hZ
    rw [hatt_a'_fr θ v] at hZ
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.2 (Or.inl hZ)
  · rw [Set.disjoint_left]; rintro _ ⟨⟨θ, v⟩, rfl⟩ hB
    rw [hatt_a'_fr θ v] at hB
    exact (hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])).2.2 (Or.inr hB)
  · -- Exact 2-case `beltMap` bridge on `(θ, v) ∈ SphereS2 × ClosedD2`:
    intro θ v p₀ p₂
    have hp0_W : p₀ ∈ W_safe := hρa_W θ (ρ_a • v.1) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v.2])
    have hp2_not_Cb : p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) := fun ⟨⟨θ', w'⟩, ⟨_, hw'⟩, hEq⟩ => by
      change ‖w'.1‖ ≤ cT_b2' at hw'
      have hp2_Btube : p₂ ∈ B_tube := ⟨(θ', w'), ⟨trivial, by
        change ‖w'.1‖ ≤ 2*cT_b2'
        linarith [hcT_pos]⟩, hEq⟩
      rcases hp0_W.1 with hout | hbelt
      · exact hout (Or.inl hp2_Btube)
      · have h2 := he_symm (e_big p₂) (hVbelt_subR hbelt.2)
        rw [e_big.left_inv hbelt.1] at h2
        have hv_eq := congrArg (fun q : SphereS2 × ClosedD2 => ‖q.2.1‖) (hb_inj (h2.symm.trans hEq.symm))
        have hu1 : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ = 1 := by
          have hsq : ‖(WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (e_big p₂ 3), Real.sin (e_big p₂ 3)] : Euc 2)]
        have hY_gt : 1 / 2 < ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ := by
          have hsq : ‖(WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3)‖ ^ 2 =
              e_big p₂ 0 ^ 2 + e_big p₂ 1 ^ 2 + e_big p₂ 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs] <;> ring
          nlinarith [norm_nonneg (WithLp.toLp 2 ![e_big p₂ 0, e_big p₂ 1, e_big p₂ 2] : Euc 3), hbelt.2.1.1]
        dsimp only at hv_eq
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _)), hu1, mul_one] at hv_eq
        have hmul := mul_lt_mul_of_pos_left hY_gt (show 0 < 2*cT_b2' by positivity)
        linarith
    refine ⟨hp2_not_Cb, ?_⟩
    rcases hp0_W.1 with hout | hbelt
    · left
      refine ⟨by rw [hatt_a'_fr θ v]; exact hF3_eq_id_out p₂ hout, fun x hx_ann hx99 hx3 hEq => ?_⟩
      have hx_domR : x ∈ beltAnnDomOf R_big := ⟨hx_ann.1, by nlinarith [hx_ann.2.1], hx_ann.2.2⟩
      rw [← he_symm_ext x hx_domR] at hEq
      by_cases hx34 : (3 / 4 : ℝ) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
      · exact hout (Or.inr ⟨x, ⟨hx34, hx99, hx3⟩, hEq.symm⟩)
      · push Not at hx34
        apply hout
        left
        change p₂ ∈ B_tube
        rw [hEq]
        exact hsmall_tube x hx_domR hx34.le
    · right
      refine ⟨e_big p₂, hbelt.2.1, hbelt.2.2, ?_, ?_⟩
      · rw [← he_symm_ext (e_big p₂) (hVbelt_subR hbelt.2), e_big.left_inv hbelt.1]
      · rw [hatt_a'_fr θ v]; change F_3 p₂ = _; dsimp only [F_3]; rw [if_pos hbelt]
        exact he_symm_ext _ ⟨hbelt.2.2.1, by nlinarith [hbelt.2.2.2.1], hbelt.2.2.2.2⟩
  · -- Exact transversality & algebraic intersection additivity/subtraction for every `i : Fin m`!
    intro i
    obtain ⟨_, hpers⟩ := hρtr_spec v_sh hvsh_lt_tr cT_b2' hcT_pos hvsh_ball
    obtain ⟨hfin_g, hsouth_g, htr_g, halg_g⟩ := hpers i
    have hK12_disj_Ti : Disjoint K_12 (Set.range (T i).core) :=
      Set.disjoint_union_left.mpr
        ⟨hK1_Zex.mono_right (Set.subset_union_of_subset_left (Set.subset_iUnion (fun j => Set.range (T j).core) i) _),
         hK2_disj_ZT.mono_right (Set.subset_iUnion (fun j => Set.range (T j).core) i)⟩
    have horig_loc : ∀ x θ : SphereS2, (T i).core x = att_a.core θ →
        (∃ V_θ : Set SphereS2, IsOpen V_θ ∧ θ ∈ V_θ ∧ ∀ θ' ∈ V_θ, att_a'.core θ' = att_a.core θ') ∧
        ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u) := fun x θ hEq => by
      have ha_notK12 : att_a.core θ ∉ K_12 := fun h => Set.disjoint_left.mp hK12_disj_Ti h ⟨x, hEq⟩
      have ha_notK3 : att_a.core θ ∉ K_3_M := fun h => by
        rcases h with hbt | ⟨y, hy3, hyEq⟩
        · exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (by rcases hbt with ⟨q, _, hq⟩; exact ⟨q, hq⟩)
        · exact Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩ (hyEq ▸ he_in_b2 y (hK3hi_subR hy3))
      let V_M : Set M := K_12ᶜ ∩ O_out
      have hVM_op : IsOpen V_M := hK12_cpt.isClosed.isOpen_compl.inter hOout_open
      let V_θ : Set SphereS2 := att_a.core ⁻¹' V_M
      refine ⟨⟨V_θ, hVM_op.preimage att_a.core.continuous, ⟨ha_notK12, ha_notK3⟩, fun θ' hθ' => ?_⟩,
        fun u hu hθu => ?_⟩
      · rw [hatt_a'_core]
        change F_3 (Ψ_12.toGlobal.homeo 1 (att_a.core θ')) = att_a.core θ'
        rw [hΨ12_fix 1 (att_a.core θ') hθ'.1, hF3_eq_id_out (att_a.core θ') hθ'.2]
      · have hθ_sub : θ = ⟨sphereLocalParam4D θ_min (h_cap u), sphereLocalParam4D_mem_sphere θ_min _⟩ := Subtype.ext hθu
        have h1 : att_a'.core θ = att_a.core θ := by
          rw [hatt_a'_core]; change F_3 (Ψ_12.toGlobal.homeo 1 (att_a.core θ)) = att_a.core θ
          rw [hΨ12_fix 1 (att_a.core θ) ha_notK12, hF3_eq_id_out (att_a.core θ) ha_notK3]
        rw [hθ_sub, hcap_eq_g u hu] at h1
        apply Set.disjoint_left.mp hdisj_ab ⟨θ, rfl⟩
        rw [hθ_sub, ← h1]
        exact ⟨_, rfl⟩
    have hpart : ∀ x θ : SphereS2, (T i).core x = att_a'.core θ →
        ((T i).core x = att_a.core θ ∧ ∀ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 ≠ sphereLocalParam4D θ_min (h_cap u)) ∨
        (∃ u ∈ Metric.ball (0 : Euc 2) (3 / 256), θ.1 = sphereLocalParam4D θ_min (h_cap u)) := fun x θ hEq => by
      rw [hatt_a'_core] at hEq
      rcases (hcore_good θ).2.2 with ⟨_, hF_p2⟩ | ⟨x_e, hx_ann, hx99, hx3, hp2_eq, hy_ann, hF_y, hcap_or_pos⟩
      · rw [hF_p2] at hEq
        have hp2_notK12 : Ψ_12.toGlobal.homeo 1 (att_a.core θ) ∉ K_12 := fun h =>
          Set.disjoint_left.mp hK12_disj_Ti h ⟨x, hEq⟩
        have hfix := hΨ12_fix 1 (Ψ_12.toGlobal.homeo 1 (att_a.core θ)) hp2_notK12
        have ha_eq : att_a.core θ = Ψ_12.toGlobal.homeo 1 (att_a.core θ) := (Ψ_12.toGlobal.homeo 1).injective hfix.symm
        have horig : (T i).core x = att_a.core θ := hEq.trans ha_eq.symm
        exact Or.inl ⟨horig, (horig_loc x θ horig).2⟩
      · rcases hcap_or_pos with ⟨u, hu, hθu, _⟩ | ⟨hy32, hy99, hy3, hy2_pos⟩
        · exact Or.inr ⟨u, hu, hθu⟩
        · exfalso
          set y := Φ_3.toAmbient.homeo 1 x_e
          have hy_domR : y ∈ beltAnnDomOf R_big := ⟨hy_ann.1, by nlinarith [hy_ann.2.1], hy_ann.2.2⟩
          rw [hF_y, he_symm y hy_domR] at hEq
          let Y : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
          have hY_sq : ‖Y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Y, Real.norm_eq_abs, sq_abs] <;> ring
          have hY_pos : 0 < ‖Y‖ := by nlinarith [norm_nonneg Y, hy32]
          have hY_lt2 : ‖Y‖ < 2 := by nlinarith [norm_nonneg Y, hy99]
          let v : Euc 2 := (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)]
          have hu1 : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ = 1 := by
            have hsq : ‖(WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)‖ ^ 2 = 1 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)] : Euc 2)]
          have hv_norm : ‖v‖ = 2 * cT_b2' * ‖Y‖ := by
            dsimp only [v]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu1, mul_one]
          have hv_lt4 : ‖v‖ < 4 * cT_b2' := by
            rw [hv_norm]
            have hlt := mul_lt_mul_of_pos_left hY_lt2 (show 0 < 2 * cT_b2' by positivity)
            linarith only [hlt]
          have hv_lt_tr : ‖v‖ < ρ_tr := hv_lt4.trans hcT4_lt_tr
          have hv_lt1 : ‖v‖ < 1 := hv_lt4.trans_le hcT4_le1
          let r_v : ℝ := (1 - ‖v‖) / 2
          have hrv_pos : 0 < r_v := by dsimp only [r_v]; linarith
          obtain ⟨_, hpers_v⟩ := hρtr_spec v hv_lt_tr r_v hrv_pos (by dsimp only [r_v]; linarith)
          obtain ⟨_, hsouth_v, _, _⟩ := hpers_v i
          let w : SphereS2 := ⟨‖Y‖⁻¹ • Y, by
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hY_pos, inv_mul_cancel₀ hY_pos.ne']⟩
          have hhit : (T i).core x = (att_b2.shiftFrameStep2 v r_v hrv_pos (by dsimp only [r_v]; linarith)).core w := by
            rw [hEq]; change att_b2.framing (w, ⟨v, _⟩) = att_b2.framing (w, ⟨v + r_v • 0, _⟩)
            congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
          have hlt := hsouth_v x w hhit
          have hw2_pos : 0 < w.1 2 := by change 0 < ‖Y‖⁻¹ * y 2; exact mul_pos (inv_pos.mpr hY_pos) hy2_pos
          linarith
    obtain ⟨hfin', htr', halg'⟩ :=
      annularSphereAlgInter_single_slide_cap_v2_4d orient (T i) att_a g_shift att_a' hg_inj pos θ_min h_cap
        (hhcap_cd.mono (Metric.ball_subset_ball (by norm_num))) hhcap_bij hhcap_det0 hcap_eq_g
        (hT_fin_a i) (hT_tr_a i) hfin_g htr_g hsouth_g horig_loc hpart
    exact ⟨hfin', htr', by rw [halg', halg_g]⟩


#print axioms exists_single_slide_mid_map_v2_4d
end Poincare4DModern.Outer
