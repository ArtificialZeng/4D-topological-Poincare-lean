import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_UnconditionalStep3Bridge5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothDoubleTubeAlgebra5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The lifted Clifford model with the exact two arch-core parameters and no
other core hazards. The same model yields the unique equatorial disc hit. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

private lemma thinSuperEllipsoidExt_squash_mem_thinBox_canonical
    {m : ℕ} (hm : 1 ≤ m) {w : Euc 3} (hw : w ≠ 0) (v : Euc 2) :
    thinSuperEllipsoidExt m (1 / 4096) (unitVec3 w, radialBallSquash (1 + 1 / 16) (3 / 2) v) ∈
      {x : Euc4 | |x 0| < 1 / 4096 ∧ 13 / 8 - 1 / 4096 < x 1 ∧ x 1 < 3 + 1 / 4096 ∧
        x 2 ^ 2 + x 3 ^ 2 < (1 + 1 / 4096) ^ 2} := by
  set u := unitVec3 w
  have hu : u ∈ SphereS2 := unitVec3_mem_sphere hw
  set v' := radialBallSquash (1 + 1 / 16) (3 / 2) v
  have hv'_lt : ‖v'‖ < 3 / 2 :=
    mem_ball_zero_iff.mp (radialBallSquash_mem_ball (by norm_num) (by norm_num) v)
  have hv0 : |v' 0| ≤ 3 / 2 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v' (0 : Fin 2)).trans hv'_lt.le
  have hv1 : |v' 1| ≤ 3 / 2 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v' (1 : Fin 2)).trans hv'_lt.le
  set D := superEllipsoidDenom m u
  set s := 1 + ((1 / 4096 : ℝ) / 16) * v' 1
  have hid := superEllipsoid_unit_identity hm hu
  have hs_lo : 1 - 3 / 131072 ≤ s := by have := (abs_le.mp hv1).1; dsimp only [s]; nlinarith
  have hs_hi : s ≤ 1 + 3 / 131072 := by have := (abs_le.mp hv1).2; dsimp only [s]; nlinarith
  have hs_pos : 0 < s := by linarith
  have hu2_le : |u 2 / D| ≤ 1 := by
    have hpow : ((u 2 / D) ^ 2) ^ m ≤ 1 := by linarith [pow_nonneg (show 0 ≤ (u 0 / D) ^ 2 + (u 1 / D) ^ 2 by positivity) m]
    have hsq : (u 2 / D) ^ 2 ≤ 1 := by
      by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : m ≠ 0)]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hu01_le : (u 0 / D) ^ 2 + (u 1 / D) ^ 2 ≤ 1 := by
    have hpow : ((u 0 / D) ^ 2 + (u 1 / D) ^ 2) ^ m ≤ 1 := by linarith [pow_nonneg (sq_nonneg (u 2 / D)) m]
    by_contra hgt; push Not at hgt; linarith [one_lt_pow₀ hgt (by omega : m ≠ 0)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |((1 / 4096 : ℝ) / 8) * v' 0| < 1 / 4096
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 4096) / 8)]; nlinarith
  · change 13 / 8 - 1 / 4096 < 37 / 16 - (11 / 16 + (1 / 4096 : ℝ) / 2) * s * (u 2 / D)
    have h3 : (11 / 16 + (1 / 4096 : ℝ) / 2) * s * (u 2 / D) ≤ (11 / 16 + (1 / 4096 : ℝ) / 2) * s * 1 :=
      mul_le_mul_of_nonneg_left (abs_le.mp hu2_le).2 (by positivity)
    nlinarith
  · change 37 / 16 - (11 / 16 + (1 / 4096 : ℝ) / 2) * s * (u 2 / D) < 3 + 1 / 4096
    have h3 : (11 / 16 + (1 / 4096 : ℝ) / 2) * s * (-1) ≤ (11 / 16 + (1 / 4096 : ℝ) / 2) * s * (u 2 / D) :=
      mul_le_mul_of_nonneg_left (abs_le.mp hu2_le).1 (by positivity)
    nlinarith
  · change ((1 + (1 / 4096 : ℝ) / 2) * s * (u 0 / D)) ^ 2 +
        ((1 + (1 / 4096 : ℝ) / 2) * s * (u 1 / D)) ^ 2 < (1 + 1 / 4096) ^ 2
    have hfac : ((1 + (1 / 4096 : ℝ) / 2) * s * (u 0 / D)) ^ 2 +
          ((1 + (1 / 4096 : ℝ) / 2) * s * (u 1 / D)) ^ 2 =
        ((1 + (1 / 4096 : ℝ) / 2) * s) ^ 2 * ((u 0 / D) ^ 2 + (u 1 / D) ^ 2) := by ring
    rw [hfac]
    have hprod_lt : (1 + (1 / 4096 : ℝ) / 2) * s < 1 + 1 / 4096 := by nlinarith
    have hsq_lt : ((1 + (1 / 4096 : ℝ) / 2) * s) ^ 2 < (1 + 1 / 4096) ^ 2 := by nlinarith
    calc ((1 + (1 / 4096 : ℝ) / 2) * s) ^ 2 * ((u 0 / D) ^ 2 + (u 1 / D) ^ 2)
        ≤ ((1 + (1 / 4096 : ℝ) / 2) * s) ^ 2 * 1 := mul_le_mul_of_nonneg_left hu01_le (sq_nonneg _)
      _ < (1 + 1 / 4096) ^ 2 := by linarith

/-- Helper: build `C(Metric.closedBall (0 : Euc 3) 1, M)` from a straight-line homotopy `unitInterval × SphereS2 → M`
to a constant point `m₀` (clean radial contraction on `1/2 ≤ ‖x‖ ≤ 1`, constant `m₀` on `‖x‖ ≤ 1/2`). -/
private lemma ball3_nullhomotopy_of_homotopy_const_canonical
    {M : Type*} [TopologicalSpace M] {f : SphereS2 → M} {m₀ : M}
    (H : C(unitInterval × SphereS2, M))
    (h0 : ∀ w : SphereS2, H (0, w) = f w)
    (h1 : ∀ w : SphereS2, H (1, w) = m₀) :
    ∃ B : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, B ⟨w.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = f w := by
  let cl : ℝ → ℝ := fun t => max 0 (min 1 t)
  have hcl_c : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hcl_01 : ∀ t, 0 ≤ cl t ∧ cl t ≤ 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let g : Metric.closedBall (0 : Euc 3) 1 → M := fun x =>
    if hx : ‖x.1‖ ≤ 1 / 2 then m₀
    else H (⟨cl (2 - 2 * ‖x.1‖), (hcl_01 _).1, (hcl_01 _).2⟩,
      ⟨unitVec3 x.1, unitVec3_mem_sphere fun hzero => hx (by rw [hzero, norm_zero]; norm_num)⟩)
  have hg_cont : Continuous g := by
    let A : Set (Metric.closedBall (0 : Euc 3) 1) := {x | ‖x.1‖ ≤ 1 / 2}
    let B : Set (Metric.closedBall (0 : Euc 3) 1) := {x | 1 / 2 ≤ ‖x.1‖}
    have hn_c : Continuous (fun x : Metric.closedBall (0 : Euc 3) 1 => ‖x.1‖) :=
      continuous_norm.comp continuous_subtype_val
    have hcov : A ∪ B = Set.univ := by
      ext x; simp only [A, B, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_le hn_c continuous_const) (isClosed_le continuous_const hn_c)
    · exact continuousOn_const.congr fun x hx => dif_pos hx
    · rw [continuousOn_iff_continuous_domRestrict]
      have hne : ∀ x : B, x.1.1 ≠ 0 := fun x hzero => by
        have h : (1 / 2 : ℝ) ≤ ‖x.1.1‖ := x.2; rw [hzero, norm_zero] at h; linarith
      have ht_c : Continuous (fun x : B => (⟨cl (2 - 2 * ‖x.1.1‖), (hcl_01 _).1, (hcl_01 _).2⟩ : unitInterval)) :=
        Continuous.subtype_mk (hcl_c.comp (continuous_const.sub (continuous_const.mul (hn_c.comp continuous_subtype_val)))) _
      have hu_c : Continuous (fun x : B => (⟨unitVec3 x.1.1, unitVec3_mem_sphere (hne x)⟩ : SphereS2)) :=
        Continuous.subtype_mk
          (((hn_c.comp continuous_subtype_val).inv₀ (fun x => norm_ne_zero_iff.mpr (hne x))).smul
            (continuous_subtype_val.comp continuous_subtype_val)) _
      have hB_eq : B.domRestrict g = fun x : B =>
          H (⟨cl (2 - 2 * ‖x.1.1‖), (hcl_01 _).1, (hcl_01 _).2⟩,
            ⟨unitVec3 x.1.1, unitVec3_mem_sphere (hne x)⟩) := by
        funext x; change g x.1 = _; dsimp only [g]
        split_ifs with hle
        · have heq : ‖x.1.1‖ = 1 / 2 := le_antisymm hle x.2
          have ht1 : (⟨cl (2 - 2 * ‖x.1.1‖), (hcl_01 _).1, (hcl_01 _).2⟩ : unitInterval) = 1 :=
            Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖x.1.1‖)) = 1; rw [heq]; norm_num)
          rw [ht1, h1]
        · rfl
      rw [hB_eq]; exact H.continuous.comp (ht_c.prodMk hu_c)
  refine ⟨⟨g, hg_cont⟩, fun w => ?_⟩
  change g ⟨w.1, _⟩ = f w
  have hw_n : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
  dsimp only [g]
  have hnot : ¬ (‖w.1‖ ≤ 1 / 2) := by rw [hw_n]; norm_num
  rw [dif_neg hnot]
  have ht0 : (⟨cl (2 - 2 * ‖w.1‖), (hcl_01 _).1, (hcl_01 _).2⟩ : unitInterval) = 0 :=
    Subtype.ext (by change max 0 (min 1 (2 - 2 * ‖w.1‖)) = 0; rw [hw_n]; norm_num)
  have huw : (⟨unitVec3 w.1, unitVec3_mem_sphere fun hzero => hnot (by rw [hzero, norm_zero]; norm_num)⟩ : SphereS2) = w :=
    Subtype.ext (by change ‖w.1‖⁻¹ • w.1 = w.1; rw [hw_n, inv_one, one_smul])
  rw [ht0, huw, h0 w]

theorem liftThinSuperEllipsoidAnnular_canonical_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ χ : Type}
    {belt : ι₁ → AnnularCInfFramedSphere M ∅}
    {att : ι₂ → AnnularCInfFramedSphere M ∅}
    {perm : ι₁ ≃ ι₂} {p : ι₁ → M} {pairX : χ → ι₁} {pairY : χ → ι₂}
    (C : SmoothOuterCollarSystem r (step3CollarRadius δ_det)
      ι₁ ι₂ χ belt att perm p pairX pairY)
    (hφ_small_det : ∀ l : χ,
      HasControlDiameter r (chainControlRadius δ_det 4 (by omega))
        (C.φ l '' whitneyModelOuterThickOpen))
    (S_big : AnnularSphereCollarDualSystem r (step3CollarRadius δ_det) (ι₁ ⊕ ι₂) χ)
    (hSbig_colCore : ∀ l : χ, S_big.colCore l = C.φ l '' whitneyModelBigCollar)
    (discCInf : ∀ k : χ, CInfFramedDisc (C.b_int k))
    (hdisc_avoid_big : ∀ (k : χ) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 63 / 64 → (discCInf k).core u ∉ S_big.ObsAll)
    (hdisc_core_ext : ∀ k : χ, ∃ R_c > (1 : ℝ), ∀ u : Euc 2, 63 / 64 ≤ ‖u‖ → ‖u‖ ≤ R_c →
      discCoreMap4D (discCInf k) u = C.φ k (whitneyInnerCoreEuc4 u))
    (hdisc_core_col : ∀ (k : χ) (u : ClosedD2), 63 / 64 ≤ ‖(u : Euc 2)‖ →
      (discCInf k).core u = C.φ k (whitneyInnerCoreEuc4 u.1)) :
    ∃ (L : χ → AnnularCInfFramedSphere M ∅)
      (H_L : χ → C(Metric.closedBall (0 : Euc 3) 1, M)),
      (∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar) ∧
      (∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelOuterThickOpen) ∧
      (∀ k, HasControlDiameter r (chainControlRadius δ_det 4 (by omega)) (Set.range (L k).framing)) ∧
      (∀ k, Function.Injective (L k).framing) ∧
      (∀ k (w : SphereS2) (v : ClosedD2),
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
            (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)))) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), |w.1 2| ≤ 7 / 8 → (L k).framing (w, v) ∉ C.K_W) ∧
      (∀ k l, Disjoint (Set.range (L k).framing) (Set.range (C.b_int l).map)) ∧
      Pairwise (Disjoint on fun k => Set.range (L k).framing) ∧
      (∀ k, ∃ (u₀ : ClosedD2) (w₀ : SphereS2),
        w₀.1 2 = 0 ∧
        (∀ (u : ClosedD2) (w : SphereS2), (discCInf k).core u = (L k).core w ↔ u = u₀ ∧ w = w₀) ∧
        manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
          (annularSphereLocalCoreMap4D (L k) w₀) u₀.1 (sphereLocalCoord4D w₀) ≠ 0) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (Set.range (discCInf k₁).core) (Set.range (L k₂).core)) ∧
      (∀ k (w : SphereS2), H_L k ⟨w.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = (L k).core w) ∧
      (∀ k (w : SphereS2) (v : ClosedD2), (L k).framing (w,v) ∈ C.K_W →
        (L k).framing (w,v) ∈ Set.range (att (pairY k)).core) ∧
      ∃ (a b : SphereS2) (R : ℝ),
        1 < R ∧ R < 1+1/4096 ∧ a.1 0=0 ∧ b.1 0=0 ∧ a.1 1=b.1 1 ∧ a.1 2= -b.1 2 ∧ 0<a.1 2 ∧
        (∀ k, (L k).core a = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),-R]))) ∧
        (∀ k, (L k).core b = C.φ k (archSheet4D (WithLp.toLp 2 ![(0:ℝ),R]))) ∧
        (∀ k (w : SphereS2), (L k).core w ∈ Set.range (att (pairY k)).core ↔ w=a ∨ w=b) := by
  classical
  have hη_pos : (0 : ℝ) < 1 / 4096 := by norm_num
  have hη_lt : (1 / 4096 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨m, hm, hdisj_col, hdisj_B⟩ := exists_exp_thinSuperEllipsoid_disjoint_outerCollar hη_pos hη_lt
  let S_mod := thinSuperEllipsoidSphere4D m (1 / 4096) hm hη_pos hη_lt
  have hbig_sub_thick : whitneyModelBigCollar ⊆ whitneyModelOuterThickOpen := by
    rw [← whitneyBigCollarTubeParam_image_Q3Closed_one]
    exact (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
      lt_of_le_of_lt (show q3Gauge y ≤ 1 from hy) (by norm_num))).trans
      whitneyBigCollarTubeParam_image_open_subset_outerThickOpen
  let sqV : Euc 2 → Euc 2 := radialBallSquash (1 + 1 / 16) (3 / 2)
  have hsqV_cd : ContDiff ℝ ∞ sqV := contDiff_radialBallSquash (by norm_num) (by norm_num)
  have hsqV_id : ∀ v : Euc 2, ‖v‖ ≤ 1 + 1 / 16 → sqV v = v := fun v hv =>
    radialBallSquash_eq_self (by norm_num) (by norm_num) (mem_closedBall_zero_iff.mpr hv)
  let L_raw : χ → AnnularCInfFramedSphere M ∅ := fun k =>
    { framing :=
        { toFun := fun p => C.φ k (S_mod.framing p)
          continuous_toFun := by
            have h1 : Continuous (fun p : SphereS2 × ClosedD2 =>
                (⟨S_mod.framing p, hbig_sub_thick (thinBox_1_4096_subset_bigCollar
                  (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨p, rfl⟩))⟩ :
                  whitneyModelOuterThickOpen)) :=
              Continuous.subtype_mk S_mod.framing.continuous _
            exact (C.φ_open k).continuous.comp h1 }
      disjoint_K := Set.disjoint_empty _
      locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ hEq => by
        have ha : S_mod.framing a ∈ whitneyModelOuterThickOpen :=
          hbig_sub_thick (thinBox_1_4096_subset_bigCollar
            (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨a, rfl⟩))
        have hb : S_mod.framing b ∈ whitneyModelOuterThickOpen :=
          hbig_sub_thick (thinBox_1_4096_subset_bigCollar
            (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨b, rfl⟩))
        have hS : S_mod.framing a = S_mod.framing b := congrArg Subtype.val
          ((C.φ_open k).injective (show C.φ k (⟨_, ha⟩ : whitneyModelOuterThickOpen).1 =
            C.φ k (⟨_, hb⟩ : whitneyModelOuterThickOpen).1 from hEq))
        exact thinSuperEllipsoidSphere4D_framing_inj hm hη_pos hη_lt hS⟩
      extMap := fun p => C.φ k (thinSuperEllipsoidExt m (1 / 4096) (unitVec3 p.1, sqV p.2))
      contMDiffOn_extMap := by
        intro p hp
        have hcomp_cd : ContDiffAt ℝ ∞ (fun q : Euc 3 × Euc 2 =>
            thinSuperEllipsoidExt m (1 / 4096) (unitVec3 q.1, sqV q.2)) p :=
          (contDiff_thinSuperEllipsoidExt m (1 / 4096)).contDiffAt.comp p
            (((contDiffAt_unitVec3 hp.1).comp p contDiffAt_fst).prodMk
              (hsqV_cd.contDiffAt.comp p contDiffAt_snd))
        have hmem : thinSuperEllipsoidExt m (1 / 4096) (unitVec3 p.1, sqV p.2) ∈ whitneyModelOuterThickOpen :=
          hbig_sub_thick (thinBox_1_4096_subset_bigCollar
            (thinSuperEllipsoidExt_squash_mem_thinBox_canonical hm hp.1 p.2))
        exact (((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hmem)).comp p
          hcomp_cd.contMDiffAt).contMDiffWithinAt
      extMap_eq := fun w v => by
        have hw : unitVec3 w.1 = w.1 := by
          change ‖w.1‖⁻¹ • w.1 = w.1; rw [mem_sphere_zero_iff_norm.mp w.2, inv_one, one_smul]
        have hv : sqV v.1 = v.1 := hsqV_id v.1 (le_trans (mem_closedBall_zero_iff.mp v.2) (by norm_num))
        change C.φ k (thinSuperEllipsoidExt m (1 / 4096) (unitVec3 w.1, sqV v.1)) =
          C.φ k (thinSuperEllipsoidExt m (1 / 4096) (w.1, v.1))
        rw [hw, hv] }
  let L : χ → AnnularCInfFramedSphere M ∅ := fun k => (L_raw k).rotZ90.rotX90
  -- Helper: `rotZ90SphereS2 (rotX90SphereS2 w)` coordinate formula!
  have hrot_coord : ∀ w : SphereS2,
      (rotZ90SphereS2 (rotX90SphereS2 w)).1 0 = -w.1 2 ∧
      (rotZ90SphereS2 (rotX90SphereS2 w)).1 1 = w.1 0 ∧
      (rotZ90SphereS2 (rotX90SphereS2 w)).1 2 = -w.1 1 := fun w => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [rotZ90SphereS2, rotX90SphereS2, rotZ90Euc3CLE, rotX90Euc3CLE]
  -- Nullhomotopy `H_L k` via `thinSuperEllipsoidSphere4D_nullhomotopic_in_thinBox`!
  have hHL_ex : ∀ k : χ, ∃ B : C(Metric.closedBall (0 : Euc 3) 1, M),
      ∀ w : SphereS2, B ⟨w.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩ = (L k).core w := fun k => by
    obtain ⟨H_mod, hH0, hH1, _, hHbox⟩ := thinSuperEllipsoidSphere4D_nullhomotopic_in_thinBox hm hη_pos hη_lt
    let H_rot : C(unitInterval × SphereS2, M) :=
      { toFun := fun q => C.φ k (H_mod (q.1, rotZ90SphereS2 (rotX90SphereS2 q.2)))
        continuous_toFun := by
          have h1 : Continuous (fun q : unitInterval × SphereS2 =>
              (⟨H_mod (q.1, rotZ90SphereS2 (rotX90SphereS2 q.2)),
                hbig_sub_thick (thinBox_1_4096_subset_bigCollar (hHbox _))⟩ : whitneyModelOuterThickOpen)) :=
            Continuous.subtype_mk (H_mod.continuous.comp
              (continuous_fst.prodMk (rotZ90SphereS2.continuous.comp (rotX90SphereS2.continuous.comp continuous_snd)))) _
          exact (C.φ_open k).continuous.comp h1 }
    exact ball3_nullhomotopy_of_homotopy_const_canonical H_rot
      (fun w => by change C.φ k (H_mod (0, rotZ90SphereS2 (rotX90SphereS2 w))) = _; rw [hH0]; rfl)
      (fun w => by change C.φ k (H_mod (1, rotZ90SphereS2 (rotX90SphereS2 w))) = _; rw [hH1])
  choose H_L hHL_bdy using hHL_ex
  -- Range inclusions for `L k`:
  have hL_range_eq : ∀ k, Set.range (L k).framing = C.φ k '' Set.range S_mod.framing := fun k => by
    change Set.range (L_raw k).rotZ90.rotX90.framing = _
    rw [(L_raw k).rotZ90.rotX90_range_framing, (L_raw k).rotZ90_range_framing]
    ext m; constructor
    · rintro ⟨p, rfl⟩; exact ⟨S_mod.framing p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have hL_sub_big : ∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelBigCollar := fun k => by
    rw [hL_range_eq k]
    exact Set.image_mono ((thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt).trans
      thinBox_1_4096_subset_bigCollar)
  have hL_sub_thick : ∀ k, Set.range (L k).framing ⊆ C.φ k '' whitneyModelOuterThickOpen := fun k =>
    (hL_sub_big k).trans (Set.image_mono hbig_sub_thick)
  -- Full 4D `bijective_fderiv` for `L_raw k`, hence for `L k`!
  have hLraw_bij : ∀ k (w : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((L_raw k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L_raw k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := by
    intro k w v
    let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D w, v.1)
    let e := chartAt Euc4 ((L_raw k).framing (w, v))
    have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) ((L_raw k).framing (w, v))
    have hsrc : (L_raw k).framing (w, v) ∈ e.source := mem_chart_source Euc4 _
    have hS0 : sphereLocalFramedMap4D S_mod w z₀ = S_mod.framing (w, v) := by
      change thinSuperEllipsoidExt m (1 / 4096) (sphereLocalParam4D w (sphereLocalCoord4D w), v.1) = _
      rw [sphereLocalParam4D_apply_coord]; rfl
    have hS0_th : sphereLocalFramedMap4D S_mod w z₀ ∈ whitneyModelOuterThickOpen := by
      rw [hS0]
      exact hbig_sub_thick (thinBox_1_4096_subset_bigCollar
        (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨(w, v), rfl⟩))
    have hev : annularSphereLocalFramedMap4D (L_raw k) w =ᶠ[𝓝 z₀] C.φ k ∘ sphereLocalFramedMap4D S_mod w := by
      have hO : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1 + 1 / 16} :=
        isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_euc4ToEuc2Prod)) continuous_const
      have hz₀_O : z₀ ∈ {z : Euc4 | ‖(euc4ToEuc2Prod z).2‖ < 1 + 1 / 16} := by
        show ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))).2‖ < 1 + 1 / 16
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp v.2) (by norm_num)
      filter_upwards [hO.mem_nhds hz₀_O] with z hz
      have hsp_sph : sphereLocalParam4D w (euc4ToEuc2Prod z).1 ∈ SphereS2 := sphereLocalParam4D_mem_sphere w _
      have hu : unitVec3 (sphereLocalParam4D w (euc4ToEuc2Prod z).1) = sphereLocalParam4D w (euc4ToEuc2Prod z).1 := by
        change ‖_‖⁻¹ • _ = _; rw [mem_sphere_zero_iff_norm.mp hsp_sph, inv_one, one_smul]
      have hv' : sqV (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod z).2 := hsqV_id _ hz.le
      change C.φ k (thinSuperEllipsoidExt m (1 / 4096)
          (unitVec3 (sphereLocalParam4D w (euc4ToEuc2Prod z).1), sqV (euc4ToEuc2Prod z).2)) =
        C.φ k (thinSuperEllipsoidExt m (1 / 4096)
          (sphereLocalParam4D w (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2))
      rw [hu, hv']
    have hev_e : (e ∘ annularSphereLocalFramedMap4D (L_raw k) w) =ᶠ[𝓝 z₀]
        (e ∘ C.φ k) ∘ sphereLocalFramedMap4D S_mod w := hev.mono fun z hz => congrArg e hz
    have heφ_d : DifferentiableAt ℝ (e ∘ C.φ k) (sphereLocalFramedMap4D S_mod w z₀) := by
      have hcd : ContDiffAt ℝ ∞ (e ∘ C.φ k) (sphereLocalFramedMap4D S_mod w z₀) := contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds (hS0.symm ▸ hsrc))).comp _
          ((C.φ_sm k).contMDiffAt (isOpen_whitneyModelOuterThickOpen.mem_nhds hS0_th)))
      exact hcd.differentiableAt (by simp)
    have hS_d : DifferentiableAt ℝ (sphereLocalFramedMap4D S_mod w) z₀ := by
      have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D w) := contDiff_sphereLocalParam4D w
      have he4 : ContDiff ℝ ∞ euc4ToEuc2Prod :=
        ({ toFun := euc4ToEuc2Prod
           map_add' := fun a b => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
           map_smul' := fun c a => Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) } :
          Euc4 →ₗ[ℝ] (Euc 2 × Euc 2)).toContinuousLinearMap.contDiff
      have hcd : ContDiff ℝ ∞ (sphereLocalFramedMap4D S_mod w) :=
        (contDiff_thinSuperEllipsoidExt m (1 / 4096)).comp
          ((hp_cd.comp (contDiff_fst.comp he4)).prodMk (contDiff_snd.comp he4))
      exact hcd.differentiable (by simp) z₀
    rw [hev_e.fderiv_eq, (heφ_d.hasFDerivAt.comp z₀ hS_d.hasFDerivAt).fderiv]
    have hφb : Function.Bijective (fderiv ℝ (e ∘ C.φ k) (sphereLocalFramedMap4D S_mod w z₀)) := by
      rw [hS0]; exact C.φ_bij k (S_mod.framing (w, v)) (hS0 ▸ hS0_th)
    exact hφb.comp (bijective_fderiv_thinSuperEllipsoid_framing hm hη_pos hη_lt w v)
  have hL_bij : ∀ k (w : SphereS2) (v : ClosedD2),
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((L k).framing (w, v)) ∘ annularSphereLocalFramedMap4D (L k) w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w, v.1))) := fun k w v =>
    (L_raw k).rotZ90.rotX90_bijective_fderiv ((L_raw k).rotZ90_bijective_fderiv (hLraw_bij k)) w v
  -- Assemble all conclusions!
  refine ⟨L, H_L, hL_sub_big, hL_sub_thick,
    fun k => (hφ_small_det k).mono (hL_sub_thick k), ?_, hL_bij, ?_, ?_, ?_, ?_, ?_, hHL_bdy, ?_, ?_⟩
  · -- Global injectivity of `(L k).framing`
    intro k a b hEq
    have h1 : S_mod.framing (rotZ90SphereS2 (rotX90SphereS2 a.1), a.2) =
        S_mod.framing (rotZ90SphereS2 (rotX90SphereS2 b.1), b.2) := by
      have ha := hbig_sub_thick (thinBox_1_4096_subset_bigCollar
        (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨(rotZ90SphereS2 (rotX90SphereS2 a.1), a.2), rfl⟩))
      have hb := hbig_sub_thick (thinBox_1_4096_subset_bigCollar
        (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨(rotZ90SphereS2 (rotX90SphereS2 b.1), b.2), rfl⟩))
      exact congrArg Subtype.val ((C.φ_open k).injective
        (show C.φ k (⟨_, ha⟩ : whitneyModelOuterThickOpen).1 =
          C.φ k (⟨_, hb⟩ : whitneyModelOuterThickOpen).1 from hEq))
    have h2 := thinSuperEllipsoidSphere4D_framing_inj hm hη_pos hη_lt h1
    have hf := congrArg Prod.fst h2
    have hs := congrArg Prod.snd h2
    exact Prod.ext (rotX90SphereS2.injective (rotZ90SphereS2.injective hf)) hs
  · -- Middle-belt `C.K_W` avoidance (`|w.1 2| ≤ 7 / 8`)
    intro k w v hw_mid hmem
    let w' := rotZ90SphereS2 (rotX90SphereS2 w)
    have hx_th : S_mod.framing (w', v) ∈ whitneyModelOuterThickOpen :=
      hbig_sub_thick (thinBox_1_4096_subset_bigCollar
        (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨(w', v), rfl⟩))
    have hpt_eq : (L k).framing (w, v) = C.φ k (S_mod.framing (w', v)) := rfl
    rw [hpt_eq] at hmem
    rcases hmem with hS | hO
    · rcases mem_iUnion.mp hS with ⟨i, hi⟩
      cases i with
      | inl x =>
        by_cases hx : x = pairX k
        · subst hx
          have hB : C.φ k (S_mod.framing (w', v)) ∈
              C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
            rw [← C.φ_B_thick k]; exact ⟨hi, S_mod.framing (w', v), hx_th, rfl⟩
          rcases hB with ⟨z, ⟨hz_th, hz1, hz2⟩, hEq⟩
          have hz_eq : z = S_mod.framing (w', v) := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨S_mod.framing (w', v), hx_th⟩ : whitneyModelOuterThickOpen).1 from hEq))
          exact Set.disjoint_left.mp hdisj_B ⟨(w', v), rfl⟩ (hz_eq ▸ ⟨hz1, hz2⟩)
        · exact Set.disjoint_left.mp (C.φ_otherB_thick k x hx) hi ⟨S_mod.framing (w', v), hx_th, rfl⟩
      | inr y =>
        by_cases hy : y = pairY k
        · subst hy
          have hA : C.φ k (S_mod.framing (w', v)) ∈
              C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0} := by
            rw [← C.φ_A_thick k]; exact ⟨hi, S_mod.framing (w', v), hx_th, rfl⟩
          rcases hA with ⟨z, ⟨hz_th, hz1, hz3⟩, hEq⟩
          have hz_eq : z = S_mod.framing (w', v) := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨S_mod.framing (w', v), hx_th⟩ : whitneyModelOuterThickOpen).1 from hEq))
          rw [hz_eq] at hz1 hz3
          have hgt := thinSuperEllipsoid_arch_abs_x0_gt_7_8 hm hz1 hz3
          have hc0 : w'.1 0 = -w.1 2 := (hrot_coord w).1
          rw [hc0, abs_neg] at hgt
          linarith
        · exact Set.disjoint_left.mp (C.φ_otherA_thick k y hy) hi ⟨S_mod.framing (w', v), hx_th, rfl⟩
    · rcases mem_iUnion.mp hO with ⟨l, z, hz_open, hEq⟩
      have hz_th := whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz_open.1, hz_open.2.le⟩
      by_cases hlk : l = k
      · subst hlk
        have hz_eq : z = S_mod.framing (w', v) := congrArg Subtype.val
          ((C.φ_open l).injective (show C.φ l (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ l (⟨S_mod.framing (w', v), hx_th⟩ : whitneyModelOuterThickOpen).1 from hEq))
        exact Set.disjoint_left.mp hdisj_col ⟨(w', v), rfl⟩ (hz_eq ▸ ⟨hz_open.1, hz_open.2.le⟩)
      · exact Set.disjoint_left.mp (C.φ_pw hlk) ⟨z, hz_th, hEq⟩ ⟨S_mod.framing (w', v), hx_th, rfl⟩
  · -- Disjointness of `(L k).framing` from `(C.b_int l).map` for ALL `k, l`
    intro k l
    rw [Set.disjoint_left]
    rintro _ ⟨⟨w, v⟩, rfl⟩ ⟨q_b, hEq⟩
    let w' := rotZ90SphereS2 (rotX90SphereS2 w)
    have hx_th : S_mod.framing (w', v) ∈ whitneyModelOuterThickOpen :=
      hbig_sub_thick (thinBox_1_4096_subset_bigCollar
        (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨(w', v), rfl⟩))
    have hq_col := whitneyInnerParam_mem_outerCollar_of_attaching q_b
    have hq_th := whitneyModelOuterCollar_subset_outerThickOpen' hq_col
    by_cases hkl : k = l
    · subst hkl
      have hS_eq : S_mod.framing (w', v) = whitneyInnerParam q_b.1 := congrArg Subtype.val
        ((C.φ_open k).injective (show C.φ k (⟨_, hx_th⟩ : whitneyModelOuterThickOpen).1 =
          C.φ k (⟨_, hq_th⟩ : whitneyModelOuterThickOpen).1 from hEq.symm))
      exact Set.disjoint_left.mp hdisj_col ⟨(w', v), rfl⟩ (hS_eq ▸ hq_col)
    · exact Set.disjoint_left.mp (C.φ_pw hkl) ⟨_, hx_th, rfl⟩ ⟨_, hq_th, hEq⟩
  · -- Pairwise disjointness across `k : χ`
    intro k₁ k₂ hne
    exact (C.φ_pw hne).mono (hL_sub_thick k₁) (hL_sub_thick k₂)
  · -- Unique transverse intersection of `discCInf k` with `L k` at `(u₀, w₀)` with `|w₀.1 2| = 0 < 3 / 4`!
    intro k
    let u₀ : ClosedD2 := ⟨WithLp.toLp 2 ![0, 1 - 4 * (1 / 4096 : ℝ)], by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by norm_num)]; norm_num⟩
    let w₀ : SphereS2 := rotX90SphereS2.symm (rotZ90SphereS2.symm northPoleS2)
    have hw₀_rot : rotZ90SphereS2 (rotX90SphereS2 w₀) = northPoleS2 := by
      simp [w₀]
    have hw₀_2 : w₀.1 2 = 0 := by
      have h0 := (hrot_coord w₀).1
      rw [hw₀_rot] at h0
      have hnp0 : northPoleS2.1 0 = 0 := rfl
      linarith
    have hu₀_norm : ‖(u₀ : Euc 2)‖ = 1023 / 1024 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq (by norm_num)]; norm_num
    refine ⟨u₀, w₀, hw₀_2, ?_, ?_⟩
    · intro u w
      constructor
      · intro hEq
        have hu_gt : 63 / 64 < ‖(u : Euc 2)‖ := by
          by_contra hle; push Not at hle
          have hmem_big : (L k).core w ∈ S_big.ObsAll := by
            right; refine mem_iUnion.mpr ⟨k, ?_⟩
            rw [hSbig_colCore k]
            exact hL_sub_big k ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
          exact hdisc_avoid_big k u hle (hEq ▸ hmem_big)
        rw [hdisc_core_col k u hu_gt.le] at hEq
        have hu_th := whitneyInnerCoreEuc4_mem_outerThickOpen (u := u.1) (by linarith)
          (le_trans (mem_closedBall_zero_iff.mp u.2) (by norm_num))
        let w' := rotZ90SphereS2 (rotX90SphereS2 w)
        have hw_th : S_mod.core w' ∈ whitneyModelOuterThickOpen :=
          hbig_sub_thick (thinBox_1_4096_subset_bigCollar
            (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨(w', ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩))
        have hEq_mod : S_mod.core w' = whitneyInnerParam (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          have h1 : whitneyInnerCoreEuc4 u.1 = S_mod.core w' := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨_, hu_th⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨_, hw_th⟩ : whitneyModelOuterThickOpen).1 from hEq))
          exact h1.symm
        obtain ⟨hw'_eq, hu_eq⟩ := (thinSuperEllipsoidSphere4D_inter_innerDisc_unique hm hη_pos hη_lt w' u).mp hEq_mod
        refine ⟨hu_eq, ?_⟩
        exact rotX90SphereS2.injective (rotZ90SphereS2.injective (hw'_eq.trans hw₀_rot.symm))
      · rintro ⟨rfl, rfl⟩
        rw [hdisc_core_col k u₀ (by rw [hu₀_norm]; norm_num)]
        change C.φ k (whitneyInnerCoreEuc4 u₀.1) = C.φ k (S_mod.core (rotZ90SphereS2 (rotX90SphereS2 w₀)))
        rw [hw₀_rot]
        have hEq_mod := (thinSuperEllipsoidSphere4D_inter_innerDisc_unique hm hη_pos hη_lt northPoleS2 u₀).mpr ⟨rfl, rfl⟩
        exact congrArg (C.φ k) hEq_mod.symm
    · -- Nonzero transverse sign via `rotX90`, `rotZ90`, `localDiffeo`, and `whitneyInner_thinSuperEllipsoid_transverseSign_eq_one`!
      have hpt_rot : discCoreMap4D (discCInf k) u₀.1 = ((L_raw k).rotZ90).rotX90.core w₀ := by
        calc discCoreMap4D (discCInf k) u₀.1 = (discCInf k).core u₀ :=
              (discCInf k).extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
          _ = C.φ k (whitneyInnerCoreEuc4 u₀.1) := hdisc_core_col k u₀ (by rw [hu₀_norm]; norm_num)
          _ = C.φ k (S_mod.core northPoleS2) := congrArg (C.φ k)
              ((thinSuperEllipsoidSphere4D_inter_innerDisc_unique hm hη_pos hη_lt northPoleS2 u₀).mpr ⟨rfl, rfl⟩).symm
          _ = ((L_raw k).rotZ90).rotX90.core w₀ := by
              change C.φ k (S_mod.core northPoleS2) = C.φ k (S_mod.core (rotZ90SphereS2 (rotX90SphereS2 w₀)))
              rw [hw₀_rot]
      rw [manifoldTransverseSign4D_annular_rotX90_right orient (L_raw k).rotZ90 w₀ hpt_rot,
          manifoldTransverseSign4D_annular_rotZ90_right orient (L_raw k), hw₀_rot]
      obtain ⟨R_c, hRc_gt1, hD_ext⟩ := hdisc_core_ext k
      have hev_disc : discCoreMap4D (discCInf k) =ᶠ[𝓝 u₀.1] C.φ k ∘ whitneyInnerCoreEuc4 := by
        have hO : IsOpen {u : Euc 2 | 63 / 64 < ‖u‖ ∧ ‖u‖ < R_c} :=
          (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
        filter_upwards [hO.mem_nhds ⟨by rw [hu₀_norm]; norm_num, by rw [hu₀_norm]; linarith⟩] with u hu
        exact hD_ext u hu.1.le hu.2.le
      have hev_L : annularSphereLocalCoreMap4D (L_raw k) northPoleS2 =ᶠ[𝓝 (sphereLocalCoord4D northPoleS2)]
          C.φ k ∘ sphereLocalCoreMap4D S_mod northPoleS2 := by
        refine Filter.Eventually.of_forall fun u => ?_
        have hsp_sph : sphereLocalParam4D northPoleS2 u ∈ SphereS2 := sphereLocalParam4D_mem_sphere northPoleS2 u
        have hu : unitVec3 (sphereLocalParam4D northPoleS2 u) = sphereLocalParam4D northPoleS2 u := by
          change ‖_‖⁻¹ • _ = _; rw [mem_sphere_zero_iff_norm.mp hsp_sph, inv_one, one_smul]
        have hv0 : sqV 0 = 0 := hsqV_id 0 (by simp; norm_num)
        change C.φ k (thinSuperEllipsoidExt m (1 / 4096) (unitVec3 (sphereLocalParam4D northPoleS2 u), sqV 0)) =
          C.φ k (thinSuperEllipsoidExt m (1 / 4096) (sphereLocalParam4D northPoleS2 u, 0))
        rw [hu, hv0]
      have hsign_congr :
          manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
            (annularSphereLocalCoreMap4D (L_raw k) northPoleS2) u₀.1 (sphereLocalCoord4D northPoleS2) =
          manifoldTransverseSign4D orient (C.φ k ∘ whitneyInnerCoreEuc4)
            (C.φ k ∘ sphereLocalCoreMap4D S_mod northPoleS2) u₀.1 (sphereLocalCoord4D northPoleS2) := by
        have hpt : discCoreMap4D (discCInf k) u₀.1 = (C.φ k ∘ whitneyInnerCoreEuc4) u₀.1 := hev_disc.self_of_nhds
        unfold manifoldTransverseSign4D; rw [hpt]; dsimp only; congr 1
        unfold transverseSign transverseDiffMap
        let e := chartAt Euc4 ((C.φ k ∘ whitneyInnerCoreEuc4) u₀.1)
        have h1 : (e ∘ discCoreMap4D (discCInf k)) =ᶠ[𝓝 u₀.1] (e ∘ (C.φ k ∘ whitneyInnerCoreEuc4)) :=
          hev_disc.mono fun u hu => congrArg e hu
        have h2 : (e ∘ annularSphereLocalCoreMap4D (L_raw k) northPoleS2) =ᶠ[𝓝 (sphereLocalCoord4D northPoleS2)]
            (e ∘ (C.φ k ∘ sphereLocalCoreMap4D S_mod northPoleS2)) :=
          hev_L.mono fun u hu => congrArg e hu
        rw [h1.fderiv_eq, h2.fderiv_eq]
      rw [hsign_congr]
      have hpt_eq : whitneyInnerCoreEuc4 u₀.1 = sphereLocalCoreMap4D S_mod northPoleS2 (sphereLocalCoord4D northPoleS2) := by
        rw [sphereLocalCoreMap4D_apply_coord]
        exact ((thinSuperEllipsoidSphere4D_inter_innerDisc_unique hm hη_pos hη_lt northPoleS2 u₀).mpr ⟨rfl, rfl⟩).symm
      have hth_pt : whitneyInnerCoreEuc4 u₀.1 ∈ whitneyModelOuterThickOpen :=
        whitneyInnerCoreEuc4_mem_outerThickOpen (u := u₀.1) (by rw [hu₀_norm]; norm_num) (by rw [hu₀_norm]; norm_num)
      have hS_core_d : DifferentiableAt ℝ (sphereLocalCoreMap4D S_mod northPoleS2) (sphereLocalCoord4D northPoleS2) := by
        have hp_cd : ContDiff ℝ ∞ (sphereLocalParam4D northPoleS2) := contDiff_sphereLocalParam4D northPoleS2
        exact ((contDiff_thinSuperEllipsoidExt m (1 / 4096)).comp (hp_cd.prodMk contDiff_const)).differentiable (by simp) _
      refine manifoldTransverseSign4D_comp_localDiffeo_ne_zero orient isOpen_whitneyModelOuterThickOpen
        (C.φ_sm k) hpt_eq hth_pt (C.φ_bij k _ hth_pt)
        (contDiff_whitneyInnerCoreEuc4.differentiable (by simp) u₀.1) hS_core_d ?_
      rw [whitneyInner_thinSuperEllipsoid_transverseSign_eq_one hm hη_pos hη_lt]
      norm_num
  · -- Off-diagonal disjointness `discCInf k₁` vs `L k₂` (`k₁ ≠ k₂`)
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨w, hEq⟩
    by_cases hu : ‖(u : Euc 2)‖ ≤ 63 / 64
    · refine hdisc_avoid_big k₁ u hu ?_
      rw [← hEq]; right; refine mem_iUnion.mpr ⟨k₂, ?_⟩
      rw [hSbig_colCore k₂]
      exact hL_sub_big k₂ ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · push Not at hu
      rw [hdisc_core_col k₁ u hu.le] at hEq
      have hu_th := whitneyInnerCoreEuc4_mem_outerThickOpen (u := u.1) (by linarith)
        (le_trans (mem_closedBall_zero_iff.mp u.2) (by norm_num))
      have hm1 : C.φ k₁ (whitneyInnerCoreEuc4 u.1) ∈ C.φ k₁ '' whitneyModelOuterThickOpen := ⟨_, hu_th, rfl⟩
      have hm2 : C.φ k₁ (whitneyInnerCoreEuc4 u.1) ∈ C.φ k₂ '' whitneyModelOuterThickOpen := by
        rw [← hEq]; exact hL_sub_thick k₂ ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact Set.disjoint_left.mp (C.φ_pw hne) hm1 hm2
  · -- Every hazard of the entire lifted frame is on the one arch sheet.
    intro k w v hmem
    by_contra hnot
    let w' := rotZ90SphereS2 (rotX90SphereS2 w)
    have hx_th : S_mod.framing (w', v) ∈ whitneyModelOuterThickOpen :=
      hbig_sub_thick (thinBox_1_4096_subset_bigCollar
        (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt ⟨(w', v), rfl⟩))
    have hpt_eq : (L k).framing (w, v) = C.φ k (S_mod.framing (w', v)) := rfl
    rw [hpt_eq] at hmem
    rcases hmem with hS | hO
    · rcases mem_iUnion.mp hS with ⟨i, hi⟩
      cases i with
      | inl x =>
        by_cases hx : x = pairX k
        · subst hx
          have hB : C.φ k (S_mod.framing (w', v)) ∈
              C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
            rw [← C.φ_B_thick k]; exact ⟨hi, S_mod.framing (w', v), hx_th, rfl⟩
          rcases hB with ⟨z, ⟨hz_th, hz1, hz2⟩, hEq⟩
          have hz_eq : z = S_mod.framing (w', v) := congrArg Subtype.val
            ((C.φ_open k).injective (show C.φ k (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
              C.φ k (⟨S_mod.framing (w', v), hx_th⟩ : whitneyModelOuterThickOpen).1 from hEq))
          exact Set.disjoint_left.mp hdisj_B ⟨(w', v), rfl⟩ (hz_eq ▸ ⟨hz1, hz2⟩)
        · exact Set.disjoint_left.mp (C.φ_otherB_thick k x hx) hi ⟨S_mod.framing (w', v), hx_th, rfl⟩
      | inr y =>
        by_cases hy : y = pairY k
        · subst hy
          apply hnot
          rw [hpt_eq]
          exact hi
        · exact Set.disjoint_left.mp (C.φ_otherA_thick k y hy) hi ⟨S_mod.framing (w', v), hx_th, rfl⟩
    · rcases mem_iUnion.mp hO with ⟨l, z, hz_open, hEq⟩
      have hz_th := whitneyModelOuterCollar_subset_outerThickOpen' ⟨hz_open.1, hz_open.2.le⟩
      by_cases hlk : l = k
      · subst hlk
        have hz_eq : z = S_mod.framing (w', v) := congrArg Subtype.val
          ((C.φ_open l).injective (show C.φ l (⟨z, hz_th⟩ : whitneyModelOuterThickOpen).1 =
            C.φ l (⟨S_mod.framing (w', v), hx_th⟩ : whitneyModelOuterThickOpen).1 from hEq))
        exact Set.disjoint_left.mp hdisj_col ⟨(w', v), rfl⟩ (hz_eq ▸ ⟨hz_open.1, hz_open.2.le⟩)
      · exact Set.disjoint_left.mp (C.φ_pw hlk) ⟨z, hz_th, hEq⟩ ⟨S_mod.framing (w', v), hx_th, rfl⟩
  · -- The two exact arch-core hits and the symmetry of their rotated parameters.
    let wp := thinSuperEllipsoidArchPosPt m (1/4096) hm hη_pos
    let wn := thinSuperEllipsoidArchNegPt m (1/4096) hm hη_pos
    let R := thinSuperEllipsoidArchHitRadius m (1/4096)
    have hRp : 0<R := mul_pos (by norm_num) (thinSuperEllipsoidArchXVal_pos hm hη_pos)
    have hwp : S_mod.core wp = archSheet4D (WithLp.toLp 2 ![(0:ℝ),R]) :=
      thinSuperEllipsoidArchPosPt_core_eq hm hη_pos hη_lt
    have hwn : S_mod.core wn = archSheet4D (WithLp.toLp 2 ![(0:ℝ),-R]) :=
      thinSuperEllipsoidArchNegPt_core_eq hm hη_pos hη_lt
    obtain ⟨R',hR'lo,hR'hi,hExact⟩ :=
      thinSuperEllipsoidSphere4D_inter_archSheet_exact hm hη_pos hη_lt hdisj_col
    have hRR : R=R' := by
      have h := (hExact wp 0 R hwp).2
      rcases h with h|h
      · exact h
      · linarith
    have hRlo : 1<R := hRR.symm ▸ hR'lo
    have hRhi : R<1+1/4096 := hRR.symm ▸ hR'hi
    let a := rotX90SphereS2.symm (rotZ90SphereS2.symm wn)
    let b := rotX90SphereS2.symm (rotZ90SphereS2.symm wp)
    have hRa : rotZ90SphereS2 (rotX90SphereS2 a)=wn := by simp [a]
    have hRb : rotZ90SphereS2 (rotX90SphereS2 b)=wp := by simp [b]
    have hca := hrot_coord a
    have hcb := hrot_coord b
    rw [hRa] at hca
    rw [hRb] at hcb
    have hwn0p : wn.1 0 < 0 := by
      change -thinSuperEllipsoidArchXVal m (1/4096) /
        Real.sqrt (thinSuperEllipsoidArchXVal m (1/4096)^2 + thinSuperEllipsoidArchZ0 (1/4096)^2)<0
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (thinSuperEllipsoidArchXVal_pos hm hη_pos))
        (Real.sqrt_pos.mpr (by positivity [sq_pos_of_pos (thinSuperEllipsoidArchXVal_pos hm hη_pos)]))
    have hsym0 : wn.1 0 = -wp.1 0 := by simp [wp,wn,thinSuperEllipsoidArchPosPt,thinSuperEllipsoidArchNegPt,neg_div]
    have hsym2 : wn.1 2 = wp.1 2 := rfl
    have hwn1 : wn.1 1=0 := rfl
    have hwp1 : wp.1 1=0 := rfl
    have h0a : a.1 0=0 := hca.2.1.symm.trans hwn1
    have h0b : b.1 0=0 := hcb.2.1.symm.trans hwp1
    have h1ab : a.1 1=b.1 1 := by linarith [hca.2.2,hcb.2.2,hsym2]
    have h2ab : a.1 2= -b.1 2 := by linarith [hca.1,hcb.1,hsym0]
    have hapos : 0<a.1 2 := by linarith [hca.1]
    have hmodel : ∀ k (w : SphereS2),
        (L k).core w = C.φ k (S_mod.core (rotZ90SphereS2 (rotX90SphereS2 w))) := fun _ _ => rfl
    have hth : ∀ w : SphereS2, S_mod.core w ∈ whitneyModelOuterThickOpen := fun w =>
      hbig_sub_thick (thinBox_1_4096_subset_bigCollar
        (thinSuperEllipsoidSphere4D_subset_thinBox hm hη_pos hη_lt
          ⟨(w,⟨0,mem_closedBall_self zero_le_one⟩),rfl⟩))
    have hmodelinj : Function.Injective S_mod.core := by
      intro x y he
      let v : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
      have he' : S_mod.framing (x,v)=S_mod.framing (y,v) := he
      have hh := thinSuperEllipsoidSphere4D_framing_inj hm hη_pos hη_lt he'
      exact congrArg Prod.fst hh
    refine ⟨a,b,R,hRlo,hRhi,h0a,h0b,h1ab,h2ab,hapos,?_,?_,?_⟩
    · intro k; rw [hmodel,hRa,hwn]
    · intro k; rw [hmodel,hRb,hwp]
    · intro k w
      let w' := rotZ90SphereS2 (rotX90SphereS2 w)
      constructor
      · intro hA
        have hmem : C.φ k (S_mod.core w') ∈
            C.φ k '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2-2*z 0^2 ∧ z 3=0} := by
          rw [← C.φ_A_thick k]
          exact ⟨(hmodel k w) ▸ hA,⟨_,hth w',rfl⟩⟩
        obtain ⟨q,⟨hqth,hq1,hq3⟩,hqe⟩ := hmem
        have he : q=S_mod.core w' := congrArg Subtype.val ((C.φ_open k).injective
          (show C.φ k (⟨q,hqth⟩ : whitneyModelOuterThickOpen).1 =
            C.φ k (⟨S_mod.core w',hth w'⟩ : whitneyModelOuterThickOpen).1 from hqe))
        have hEqArch : S_mod.core w' = WithLp.toLp 2 ![(S_mod.core w') 0,
            2-2*((S_mod.core w') 0)^2,(S_mod.core w') 2,(0:ℝ)] := by
          rw [he] at hq1 hq3
          ext i; fin_cases i
          · rfl
          · exact hq1
          · rfl
          · exact hq3
        obtain ⟨hzero,htt⟩ := hExact w' (S_mod.core w' 0) (S_mod.core w' 2) hEqArch
        rw [← hRR] at htt
        rcases htt with hpos|hneg
        · have heq : S_mod.core w'=S_mod.core wp := by
            rw [hEqArch,hwp,hzero,hpos]
            rfl
          have hw := hmodelinj heq
          right
          apply rotX90SphereS2.injective
          apply rotZ90SphereS2.injective
          rw [hRb]; exact hw
        · have heq : S_mod.core w'=S_mod.core wn := by
            rw [hEqArch,hwn,hzero,hneg]
            rfl
          have hw := hmodelinj heq
          left
          apply rotX90SphereS2.injective
          apply rotZ90SphereS2.injective
          rw [hRa]; exact hw
      · intro hh
        have hm : S_mod.core w' 1=2-2*(S_mod.core w' 0)^2 ∧ S_mod.core w' 3=0 := by
          rcases hh with rfl|rfl
          · change S_mod.core (rotZ90SphereS2 (rotX90SphereS2 a)) 1=2-2*(S_mod.core (rotZ90SphereS2 (rotX90SphereS2 a)) 0)^2 ∧ S_mod.core (rotZ90SphereS2 (rotX90SphereS2 a)) 3=0
            simp only [hRa,hwn,archSheet4D,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_three]
            norm_num
          · change S_mod.core (rotZ90SphereS2 (rotX90SphereS2 b)) 1=2-2*(S_mod.core (rotZ90SphereS2 (rotX90SphereS2 b)) 0)^2 ∧ S_mod.core (rotZ90SphereS2 (rotX90SphereS2 b)) 3=0
            simp only [hRb,hwp,archSheet4D,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_three]
            norm_num
        have hi : C.φ k (S_mod.core w') ∈ C.φ k ''
            {z ∈ whitneyModelOuterThickOpen | z 1 = 2-2*z 0^2 ∧ z 3=0} := ⟨_,⟨hth w',hm⟩,rfl⟩
        rw [← C.φ_A_thick k] at hi
        exact (hmodel k w).symm ▸ hi.1

#print axioms liftThinSuperEllipsoidAnnular_canonical_4d

/-- Reparametrization of the boundary sphere preserves a chosen ball
nullhomotopy, by composing its radial contraction with the parameter map. -/
theorem exists_ballExtension_reparamS2
    {M : Type*} [TopologicalSpace M]
    (Φ : SmoothS2Diffeo) {f : SphereS2→M}
    (H : C(Metric.closedBall (0:Euc 3) 1,M))
    (hH : ∀ w : SphereS2, H ⟨w.1,mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩=f w) :
    ∃ H' : C(Metric.closedBall (0:Euc 3) 1,M),
      ∀ w : SphereS2, H' ⟨w.1,mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp w.2))⟩=f (Φ.toHomeomorph w) := by
  let B : unitInterval × SphereS2 → Metric.closedBall (0:Euc 3) 1 := fun q =>
    ⟨(1-q.1.1) • (Φ.toHomeomorph q.2).1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr q.1.2.2),
        mem_sphere_zero_iff_norm.mp (Φ.toHomeomorph q.2).2]
      linarith [q.1.2.1])⟩
  have hBc : Continuous B := Continuous.subtype_mk
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (Φ.toHomeomorph.continuous.comp continuous_snd))) _
  let F : C(unitInterval × SphereS2,M) := ⟨H ∘ B,H.continuous.comp hBc⟩
  have hF0 : ∀ w : SphereS2, F (0,w)=f (Φ.toHomeomorph w) := by
    intro w
    have he : B (0,w)=⟨(Φ.toHomeomorph w).1,mem_closedBall_zero_iff.mpr
      (le_of_eq (mem_sphere_zero_iff_norm.mp (Φ.toHomeomorph w).2))⟩ := by
      apply Subtype.ext
      change (1-(0:ℝ)) • (Φ.toHomeomorph w).1=(Φ.toHomeomorph w).1
      simp
    change H (B (0,w))=_; rw [he,hH]
  have hF1 : ∀ w : SphereS2, F (1,w)=H ⟨0,mem_closedBall_zero_iff.mpr (by simp)⟩ := by
    intro w
    have he : B (1,w)=⟨0,mem_closedBall_zero_iff.mpr (by simp)⟩ := by
      apply Subtype.ext
      change (1-(1:ℝ)) • (Φ.toHomeomorph w).1=0
      simp
    change H (B (1,w))=_; rw [he]
  exact ball3_nullhomotopy_of_homotopy_const_canonical F hF0 hF1

#print axioms exists_ballExtension_reparamS2

end Poincare4DModern.Outer
