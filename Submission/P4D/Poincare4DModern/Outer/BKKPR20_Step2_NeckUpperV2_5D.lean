import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckSlideHalf5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckSlideOutsideFields5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLiftSupport5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckSlideOutside5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SeamLocality5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckMiddleV2_4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLocality5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckPreparedHalves5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLiftEndpoint5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FinalRegularization5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckSlideFinalAssembly5D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local instance : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

set_option maxHeartbeats 9000000 in
theorem exists_single_annular_handle_slide_upperHalf_v2_5d
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    [DecidableEq κ]
    (orient : SmoothOrientation4D M_mid)
    (a b : κ) (hab : a ≠ b) (pos : Bool)
    (K_other : Finset κ) (ha_other : a ∉ K_other) (hb_other : b ∉ K_other)
    {U_blk : Set M_mid} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (hU_contains : ∀ k ∈ insert a (insert b K_other), Set.range (H.hiTube k) ⊆ U_blk)
    (hU_disj : ∀ k : κ, k ∉ insert a (insert b K_other) → Disjoint U_blk (Set.range (H.hiTube k)))
    (att : ∀ k ∈ insert a (insert b K_other), AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ)
    (hcT_pos : ∀ k ∈ insert a (insert b K_other), 0 < cT k)
    (hcT_le : ∀ k ∈ insert a (insert b K_other), 2 * cT k ≤ 1)
    (hatt_inj : ∀ k (hk : k ∈ insert a (insert b K_other)), Function.Injective (att k hk).framing)
    (hatt_reg : ∀ k (hk : k ∈ insert a (insert b K_other)), (att k hk).IsRegular)
    (hatt_tube : ∀ k (hk : k ∈ insert a (insert b K_other)) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube k (θ, w) = (att k hk).framing (θ, ⟨cT k • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos k hk)]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (hcT_pos k hk).le).trans
          (by linarith [hcT_le k hk]))⟩))
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M_mid ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 = (att a (Finset.mem_insert_self _ _)).core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2), (T i).core x = (att a (Finset.mem_insert_self _ _)).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att a (Finset.mem_insert_self _ _)) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att_a' : AnnularCInfFramedSphere M_mid ∅)
      (cT' : κ → ℝ)
      (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2 * cT' k ≤ 1),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiBelt3 k = H.hiBelt3 k) ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : M₁) (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : M₁),
        (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
        (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
        (∀ k ∈ insert a (insert b K_other), (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ insert a (insert b K_other), Set.range (H'.hiTube k) ⊆ U_blk) ∧
      (∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ, w) = att_a'.framing (θ, ⟨cT' a • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' a (Finset.mem_insert_self _ _)).1]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (hcT' a (Finset.mem_insert_self _ _)).1.le).trans
            (by linarith [(hcT' a (Finset.mem_insert_self _ _)).2]))⟩)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem hk)).framing (θ, ⟨cT' k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' k (Finset.mem_insert_of_mem hk)).1]
          exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) (hcT' k (Finset.mem_insert_of_mem hk)).1.le).trans
            (by linarith [(hcT' k (Finset.mem_insert_of_mem hk)).2]))⟩)) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter orient (T i)
                  (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i)) := by
  classical
  let S_blk : Finset κ := insert a (insert b K_other)
  have ha_S : a ∈ S_blk := Finset.mem_insert_self _ _
  have hb_S : b ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let att_a := att a ha_S
  let att_b := att b hb_S
  -- Step 1: Polar-concentrate `att_b` via `φ_b`, shift to `att_b2` (`range = range (H.hiTube b)`), and reparam `H → H_1`!
  let F_b : Set SphereS2 := ⋃ i : Fin m, Prod.snd '' {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b.core p.2}
  have hFb_fin : F_b.Finite := Set.finite_iUnion fun i => (hT_fin_b i).image Prod.snd
  obtain ⟨θ₀, hθ₀⟩ := exists_sphereS2_not_mem_finite hFb_fin
  obtain ⟨φ_b, _, hφb_south⟩ := exists_orientPreservingS2_push_finite_south hFb_fin hθ₀
  let att_b1 := att_b.reparamS2Step2 φ_b
  have hb1_inj : Function.Injective att_b1.framing :=
    AnnularCInfFramedSphere.reparamS2_framing_injStep2 (hatt_inj b hb_S) φ_b
  have hb1_reg : att_b1.IsRegular :=
    AnnularCInfFramedSphere.reparamS2_isRegularStep2 (hatt_reg b hb_S) φ_b
  let att_b2 := att_b1.shiftFrameStep2 0 (2 * cT b) (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_inj : Function.Injective att_b2.framing :=
    AnnularCInfFramedSphere.shiftFrame_framing_injStep2 hb1_inj 0 (2*cT b)
      (by linarith [hcT_pos b hb_S]) (by simpa using hcT_le b hb_S)
  have hb2_reg : att_b2.IsRegular :=
    AnnularCInfFramedSphere.shiftFrame_zero_isRegularStep2 hb1_reg (2 * cT b) (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_core : att_b2.core = att_b1.core := att_b1.shiftFrame_zero_coreStep2 _ _ _
  have hb2_map (θ : SphereS2) : annularLocalCoreMap4D att_b2 θ = annularLocalCoreMap4D att_b1 θ :=
    att_b1.shiftFrame_zero_localCoreMapStep2 _ _ _ θ
  have hb2_range : Set.range att_b2.framing = Set.range (H.hiTube b) := by
    ext p; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      let w : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp v.2]⟩
      refine ⟨(φ_b.toHomeo θ, w), (hatt_tube b hb_S (φ_b.toHomeo θ) w).trans ?_⟩
      change att_b.framing (φ_b.toHomeo θ, ⟨cT b • ((2 : ℝ) • v.1), _⟩) =
        att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • v.1, _⟩)
      apply congrArg (fun q : SphereS2 × ClosedD2 => att_b.framing q)
      exact Prod.ext rfl (Subtype.ext (by
        change cT b • ((2 : ℝ) • v.1) = (0 : Euc 2) + (2 * cT b) • v.1
        rw [zero_add, smul_smul]; congr 1; ring))
    · rintro ⟨⟨θ, w⟩, rfl⟩
      let v : ClosedD2 := ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩
      refine ⟨(φ_b.toHomeo.symm θ, v), ?_⟩
      refine Eq.trans ?_ (hatt_tube b hb_S θ w).symm
      change att_b.framing (φ_b.toHomeo (φ_b.toHomeo.symm θ), ⟨0 + (2 * cT b) • ((1 / 2 : ℝ) • w.1), _⟩) =
        att_b.framing (θ, ⟨cT b • w.1, _⟩)
      apply congrArg (fun q : SphereS2 × ClosedD2 => att_b.framing q)
      refine Prod.ext (φ_b.toHomeo.apply_symm_apply θ) (Subtype.ext ?_)
      change (0 : Euc 2) + (2 * cT b) • ((1 / 2 : ℝ) • w.1) = cT b • w.1
      rw [zero_add, smul_smul]; congr 1; ring
  have hT_b2_props : ∀ i : Fin m,
      ∃ hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite,
        (∀ x y : SphereS2, (T i).core x = att_b2.core y →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
            (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
        (∀ x y : SphereS2, (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ)) ∧
        annularSphereAlgInter orient (T i) att_b2 hfin2 = annularSphereAlgInter orient (T i) att_b (hT_fin_b i) := fun i => by
    obtain ⟨hfin1, halg1⟩ := annularSphereAlgInter_reparamS2_rightStep2 orient (T i) att_b φ_b (hT_fin_b i)
    have hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite := by rwa [hb2_core]
    refine ⟨hfin2, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
    · rw [hb2_map y]
      have hxy1 : (T i).core x = att_b.core (φ_b.toHomeo y) := by
        rw [hb2_core] at hxy
        exact hxy
      have hEq : annularLocalCoreMap4D (T i) x (sphereLocalCoord4D x) =
          att_b.core (φ_b.toHomeo y) :=
        (annularLocalCoreMap4D_apply_coord (T i) x).trans hxy1
      have h1 := manifoldTransverseSign4D_annular_reparamS2_rightStep2 orient att_b φ_b
        (annularLocalCoreMap4D (T i) x) (sphereLocalCoord4D x) y hEq
      change manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D att_b1 y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) = _ at h1
      rw [h1]
      exact hT_tr_b i x (φ_b.toHomeo y) hxy1
    · rw [hb2_core] at hxy
      have hxy1 : (T i).core x = att_b.core (φ_b.toHomeo y) := hxy
      exact hφb_south y (mem_iUnion.mpr ⟨i, (x, φ_b.toHomeo y), hxy1, rfl⟩)
    · have hc := step2AnnularAlgInter_congr_core orient (T i) att_b1 (T i) att_b2
        rfl hb2_core (fun _ => rfl) hb2_map hfin1 hfin2
      exact hc.trans halg1
  let φ_fn : κ → (unitSphere 3 ≃ₜ unitSphere 3) := fun k => if k = b then φ_b.toHomeo else Homeomorph.refl _
  obtain ⟨H_1, hH1bot, hH1r0, hH1H3, hH1tube, hH1range, hH1collar, hH1chart⟩ :=
    exists_step2_opaque_reparamUpperHalf_5d H φ_fn
  -- Step 2: Run 4D geometric engine `exists_single_slide_mid_map_v2_4d`!
  -- Avoid dependent binder inside biUnion using `dite`:
  let coreOf : κ → Set M_mid := fun k => if hk : k ∈ S_blk then Set.range (att k hk).core else ∅
  let Z_oth : Set M_mid := ⋃ k ∈ K_other, coreOf k
  have hZoth_cl : IsClosed Z_oth := isClosed_biUnion_finset fun k _ => by
    dsimp only [coreOf]
    split_ifs with hk
    · exact (isCompact_range (att k hk).core.continuous).isClosed
    · exact isClosed_empty
  have hZoth_tr : IsSmooth2DTrace Z_oth := by
    apply isSmooth2DTrace_biUnion_finset K_other
    intro k _
    dsimp only [coreOf]
    split_ifs with hk
    · exact (att k hk).isSmooth2DTrace_core
    · exact isSmooth2DTrace_empty
  have hcore_sub_tube : ∀ k (hk : k ∈ S_blk), Set.range (att k hk).core ⊆ Set.range (H.hiTube k) := fun k hk => by
    rintro _ ⟨θ, rfl⟩
    let z : Metric.closedBall (0 : Euc 2) 2 := ⟨0, mem_closedBall_self (by norm_num)⟩
    refine ⟨(θ, z), (hatt_tube k hk θ z).trans ?_⟩
    change (att k hk).framing (θ, _) = (att k hk).framing (θ, (0 : ClosedD2))
    exact congrArg (fun p : SphereS2 × ClosedD2 => (att k hk).framing p)
      (Prod.ext rfl (Subtype.ext (by change cT k • (0 : Euc 2) = 0; exact smul_zero _)))
  have hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing) := by
    rw [hb2_range]; exact (H.disjoint_hiTube hab).mono_left (hcore_sub_tube a ha_S)
  have hZoth_disj_a : Disjoint (Set.range att_a.core) Z_oth := by
    rw [Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hka : a ≠ k := fun h => ha_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hka) (hcore_sub_tube a ha_S hp) (hcore_sub_tube k _ hpk)
  have hZoth_disj_b : Disjoint (Set.range att_b2.framing) Z_oth := by
    rw [hb2_range, Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hkb : b ≠ k := fun h => hb_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hkb) hp (hcore_sub_tube k _ hpk)
  have hb_U : Set.range att_b2.framing ⊆ U_blk := by
    rw [hb2_range]
    exact hU_contains b hb_S
  obtain ⟨Ψ_12, K_12, cT_b2', Φ_3, ρ_a, att_a'_raw, hρa_pos, h2ρa_le1,
    hK12_cpt, hK12_U, hK12_Zoth, hcT'_pos, hcT'4, hK12_disj_btube, hΨ12_fix, h3_out,
    hatt_a'_inj_raw, hatt_a'_reg_raw, hatt_a'_U, hatt_a'_Zoth, hatt_a'_btube,
    hbridge, halg_raw⟩ :=
    exists_single_slide_mid_map_v2_4d orient att_a att_b2 (hatt_inj a ha_S) (hatt_reg a ha_S) hb2_inj hb2_reg
      hdisj_ab hU_open hU_path ((hcore_sub_tube a ha_S).trans (hU_contains a ha_S))
      hb_U hZoth_cl hZoth_tr hZoth_disj_a hZoth_disj_b T
      hT_fin_a hT_tr_a (fun i => (hT_b2_props i).choose) (fun i => (hT_b2_props i).choose_spec.1)
      (fun i => (hT_b2_props i).choose_spec.2.1) pos
  -- Step 3: Shrink `insert b K_other` on `H_1` so `b` has scale `cT_b2'` and `K_other` avoids `K_12 ∪ range att_a'_raw.framing`!
  haveI : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  haveI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_avoid : Set M_mid := K_12 ∪ Set.range att_a'_raw.framing
  have hKavoid_cpt : IsCompact K_avoid := hK12_cpt.union (isCompact_range att_a'_raw.framing.continuous)
  have hρk_ex : ∀ k : κ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      (∀ hk : k ∈ K_other, Disjoint K_avoid
        ((att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing ''
          (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * r * cT k}))) := fun k => by
    by_cases hk : k ∈ K_other
    · have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      have hdisj_core : Disjoint K_avoid (Set.range (att k hkS).core) :=
        Set.disjoint_union_left.mpr
          ⟨hK12_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩),
           hatt_a'_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩)⟩
      let O : Set (SphereS2 × ClosedD2) := (att k hkS).framing ⁻¹' K_avoidᶜ
      have hO_op : IsOpen O := hKavoid_cpt.isClosed.isOpen_compl.preimage (att k hkS).framing.continuous
      let C₀ := Set.range (fun θ : SphereS2 => (θ,(0 : ClosedD2)))
      have hC₀c : IsCompact C₀ := isCompact_range (continuous_id.prodMk continuous_const)
      have hC₀O : C₀ ⊆ O := by
        rintro _ ⟨θ,rfl⟩
        exact fun h => Set.disjoint_left.mp hdisj_core h ⟨θ,rfl⟩
      obtain ⟨ε,hε,hεO⟩ := hC₀c.exists_thickening_subset_open hO_op hC₀O
      let r := min (1/2 : ℝ) (ε/(4*cT k))
      have hr : 0 < r := lt_min (by norm_num) (div_pos hε (by linarith [hcT_pos k hkS]))
      have hrle : r ≤ 1/2 := min_le_left _ _
      refine ⟨r,hr,hrle,fun _ => ?_⟩
      apply Set.disjoint_left.mpr
      rintro x hx ⟨⟨θ,v⟩, ⟨_,hv⟩,rfl⟩
      have hFit : (θ,v) ∈ O := by
        apply hεO
        apply Metric.mem_thickening_iff.mpr
        refine ⟨(θ,0),⟨θ,rfl⟩,?_⟩
        rw [Prod.dist_eq,dist_self,Subtype.dist_eq]
        change max 0 (dist v.1 (0 : Euc 2)) < ε
        rw [dist_zero_right,max_eq_right (norm_nonneg _)]
        have h : r ≤ ε/(4*cT k) := min_le_right _ _
        have hmul := (le_div_iff₀ (show 0 < 4*cT k by linarith [hcT_pos k hkS])).mp h
        have hvle : ‖v.1‖ ≤ 2*r*cT k := hv
        nlinarith [hmul, hvle, hε]
      exact hFit hx
    · exact ⟨1 / 2, by norm_num, le_rfl, fun h => False.elim (hk h)⟩
  let S_shr2 : Set κ := insert b (K_other : Set κ)
  let ρ_2 : κ → ℝ := fun k => if k = b then 2 * cT_b2' else Classical.choose (hρk_ex k)
  have hρ2_pos : ∀ k, 0 < ρ_2 k := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).1
  have hρ2_le : ∀ k, ρ_2 k ≤ 1 / 2 := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).2.1
  obtain ⟨H_2, hH2bot, hH2r0, hH2belt, hH2tube_mem, hH2tube_inact, hH2range, hH2collar, hH2chart⟩ :=
    exists_step2_opaque_shrinkUpperHalf_5d H_1 S_shr2 ρ_2 hρ2_pos hρ2_le
  -- Step 4: Shrink `{a}` on `H_2` to `H_3` so `H_3.hiTube a` sits inside `att_a` radius `ρ_a`!
  let ρ_a_shr : ℝ := min (1 / 2) (ρ_a / (2 * cT a))
  have hρashr_pos : 0 < ρ_a_shr := lt_min (by norm_num) (div_pos hρa_pos (by linarith [hcT_pos a ha_S]))
  have hρashr_le : ρ_a_shr ≤ 1 / 2 := min_le_left _ _
  obtain ⟨H_3, hH3bot, hH3r0, hH3belt, hH3tube_mem, hH3tube_inact, hH3range, hH3collar, hH3chart⟩ :=
    exists_step2_opaque_shrinkUpperHalf_5d H_2 {a} (fun _ => ρ_a_shr) (fun _ => hρashr_pos) (fun _ => hρashr_le)
  let lam_a : ℝ := (2 * ρ_a_shr * cT a) / ρ_a
  have hlama_pos : 0 < lam_a := div_pos (by nlinarith [hρashr_pos, hcT_pos a ha_S]) hρa_pos
  have hlama_le1 : lam_a ≤ 1 := by
    dsimp only [lam_a]; rw [div_le_one hρa_pos]
    have h1 : ρ_a_shr ≤ ρ_a / (2 * cT a) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * cT a by linarith [hcT_pos a ha_S])
    rw [div_mul_cancel₀ _ (by linarith [hcT_pos a ha_S])] at h2; linarith
  let att_a' : AnnularCInfFramedSphere M_mid ∅ := att_a'_raw.shiftFrameStep2 0 lam_a hlama_pos (by simp; exact hlama_le1)
  have hatt_a'_inj : Function.Injective att_a'.framing :=
    AnnularCInfFramedSphere.shiftFrame_framing_injStep2 hatt_a'_inj_raw 0 lam_a hlama_pos
      (by simpa using hlama_le1)
  have hatt_a'_reg : att_a'.IsRegular := AnnularCInfFramedSphere.shiftFrame_zero_isRegularStep2 hatt_a'_reg_raw lam_a hlama_pos (by simp; exact hlama_le1)
  have hatt_a'_core : att_a'.core = att_a'_raw.core := att_a'_raw.shiftFrame_zero_coreStep2 lam_a hlama_pos (by simp; exact hlama_le1)
  -- Exact tube formulas on `H_3`:
  have hH3_tube_a : ∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube a (θ, w) = att_a.framing (θ, ⟨(ρ_a_shr * cT a) • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hρashr_pos (hcT_pos a ha_S))]
        have hscale : ρ_a_shr * cT a ≤ 1/2 := by
          calc ρ_a_shr*cT a ≤ (1/2 : ℝ)*cT a := mul_le_mul_of_nonneg_right hρashr_le (hcT_pos a ha_S).le
               _ ≤ 1/2 := by linarith [hcT_le a ha_S]
        calc (ρ_a_shr*cT a)*‖w.1‖ ≤ (1/2 : ℝ)*‖w.1‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
             _ ≤ 1 := by linarith [mem_closedBall_zero_iff.mp w.2])⟩) := fun θ w => by
    have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
    rw [hH3tube_mem a (Set.mem_singleton a), hH2tube_inact a ha_not2, hH1tube]
    change H.hiTube a (φ_fn a θ, _) = _
    have hφa : φ_fn a = Homeomorph.refl _ := if_neg hab
    rw [hφa]; dsimp only [Homeomorph.refl_apply]
    refine (hatt_tube a ha_S θ _).trans ?_
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_a.framing p)
    exact Prod.ext rfl (Subtype.ext (by
      change cT a • (ρ_a_shr • w.1) = (ρ_a_shr * cT a) • w.1
      rw [smul_smul,mul_comm (cT a) ρ_a_shr]))
  have hH3_tube_b : ∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube b (θ, w) = att_b2.framing (θ, ⟨cT_b2' • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT'4])⟩) := fun θ w => by
    rw [hH3tube_inact b hab.symm, hH2tube_mem b (Set.mem_insert b _), hH1tube]
    change H.hiTube b (φ_fn b θ, _) = _
    have hφb : φ_fn b = φ_b.toHomeo := if_pos rfl
    have hρb : ρ_2 b = 2 * cT_b2' := if_pos rfl
    rw [hφb]
    refine (hatt_tube b hb_S (φ_b.toHomeo θ) _).trans ?_
    change att_b.framing (φ_b.toHomeo θ, ⟨cT b • (ρ_2 b • w.1), _⟩) =
      att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • (cT_b2' • w.1), _⟩)
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_b.framing p)
    exact Prod.ext rfl (Subtype.ext (by
      change cT b • (ρ_2 b • w.1) = (0 : Euc 2) + (2 * cT b) • (cT_b2' • w.1)
      rw [hρb,zero_add,smul_smul,smul_smul]; congr 1; ring))
  have hH3_tube_other : ∀ k (hk : k ∈ K_other) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing
        (θ, ⟨(ρ_2 k * cT k) • w.1, mem_closedBall_zero_iff.mpr (by
          have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hρ2_pos k) (hcT_pos k hkS))]
          have hscale : ρ_2 k * cT k ≤ 1/2 := by
            calc ρ_2 k * cT k ≤ (1/2 : ℝ)*cT k := mul_le_mul_of_nonneg_right (hρ2_le k) (hcT_pos k hkS).le
                 _ ≤ 1/2 := by linarith [hcT_le k hkS]
          calc (ρ_2 k*cT k)*‖w.1‖ ≤ (1/2 : ℝ)*‖w.1‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
               _ ≤ 1 := by linarith [mem_closedBall_zero_iff.mp w.2])⟩) :=
    fun k hk θ w => by
      have hka : k ≠ a := fun h => ha_other (h ▸ hk)
      have hkb : k ≠ b := fun h => hb_other (h ▸ hk)
      rw [hH3tube_inact k hka, hH2tube_mem k (Set.mem_insert_of_mem b hk), hH1tube]
      change H.hiTube k (φ_fn k θ, _) = _
      have hφk : φ_fn k = Homeomorph.refl _ := if_neg hkb
      rw [hφk]; dsimp only [Homeomorph.refl_apply]
      have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      refine (hatt_tube k hkS θ _).trans ?_
      apply congrArg (fun p : SphereS2 × ClosedD2 => (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing p)
      exact Prod.ext rfl (Subtype.ext (by
        change cT k • (ρ_2 k • w.1) = (ρ_2 k * cT k) • w.1
        rw [smul_smul,mul_comm (cT k) (ρ_2 k)]))
  have hH3_tube_inact : ∀ k : κ, k ∉ S_blk → H_3.hiTube k = H.hiTube k := fun k hk => by
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => by
      rcases h with rfl | hK; exact hkb rfl; exact hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hK))
    funext q
    rw [hH3tube_inact k hka, hH2tube_inact k hk_not2, hH1tube]
    change H.hiTube k (φ_fn k q.1, q.2) = H.hiTube k q
    have hφk : φ_fn k = Homeomorph.refl _ := if_neg hkb
    rw [hφk] <;> rfl
  have hH3_C_sub_tube : ∀ k : κ, H_3.hi.C k ⊆ Set.range (H_3.hiTube k) := fun k p hp => by
    let q := (H_3.hi.attach3 k).symm ⟨p, hp⟩
    have hqEq : (H_3.hi.attach3 k q).1 = p := congrArg Subtype.val ((H_3.hi.attach3 k).apply_symm_apply ⟨p, hp⟩)
    rw [H_3.hiAtt_eq_hiTube k q] at hqEq
    exact ⟨_,hqEq⟩
  -- Define `T_new` for `slideUpperHalf_5d`!
  let T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun k q =>
    if k = a then att_a'.framing (q.1, ⟨(1 / 2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2])⟩)
    else H_3.hiTube k q
  have hT_cont : ∀ k, Continuous (T_new k) := fun k => by
    dsimp only [T_new]; split_ifs
    · let τ : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → SphereS2 × ClosedD2 :=
        fun q => (q.1, ⟨(1/2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
          nlinarith [mem_closedBall_zero_iff.mp q.2.2])⟩)
      have hτ₁ : Continuous (fun q : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) => (q.1 : SphereS2)) :=
        continuous_fst
      have hτ₂ : Continuous (fun q : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) =>
          (1/2 : ℝ) • q.2.1) := by
        have hval : Continuous (fun q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => q.2.1) :=
          continuous_subtype_val.comp continuous_snd
        exact hval.const_smul (1/2 : ℝ)
      have hτ : Continuous τ := hτ₁.prodMk (hτ₂.subtype_mk _)
      exact att_a'.framing.continuous.comp hτ
    · exact H_3.continuous_hiTube k
  have hT_inj : ∀ k, Function.Injective (T_new k) := fun k p₁ p₂ hEq => by
    dsimp only [T_new] at hEq; split_ifs at hEq
    · have h1 := hatt_a'_inj hEq
      have hv : (1 / 2 : ℝ) • p₁.2.1 = (1 / 2 : ℝ) • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1
      exact Prod.ext (congrArg (fun z : SphereS2 × ClosedD2 => z.1) h1) (Subtype.ext (smul_right_injective (Euc 2) (by norm_num) hv))
    · exact H_3.injective_hiTube k hEq
  have hT_range_a_sub : Set.range (T_new a) ⊆ Set.range att_a'_raw.framing := by
    rintro _ ⟨q, rfl⟩; dsimp only [T_new]; rw [if_pos rfl]
    exact att_a'_raw.shiftFrame_range_subsetStep2 0 lam_a hlama_pos (by simp; exact hlama_le1) ⟨_, rfl⟩
  have hH3_tube_disj_avoid : ∀ k : κ, k ≠ a → Disjoint K_avoid (Set.range (H_3.hiTube k)) := fun k hka => by
    by_cases hkb : k = b
    · subst k
      have hsub : Set.range (H_3.hiTube b) ⊆ att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'}) := by
        rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_b]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖cT_b2' • w.1‖ ≤ 2 * cT_b2'
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]; nlinarith [mem_closedBall_zero_iff.mp w.2]
      exact (Set.disjoint_union_left.mpr ⟨hK12_disj_btube, hatt_a'_btube⟩).mono_right hsub
    · by_cases hkO : k ∈ K_other
      · have hsub : Set.range (H_3.hiTube k) ⊆
            (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkO))).framing ''
              (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * ρ_2 k * cT k}) := by
          rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_other k hkO]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(ρ_2 k * cT k) • w.1‖ ≤ 2 * ρ_2 k * cT k
          have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkO)
          have hc : 0 < ρ_2 k * cT k := mul_pos (hρ2_pos k) (hcT_pos k hkS)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
          calc (ρ_2 k * cT k) * ‖w.1‖ ≤ (ρ_2 k * cT k) * 2 :=
                 mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) hc.le
               _ = 2 * ρ_2 k * cT k := by ring
        have hρ_eq : ρ_2 k = Classical.choose (hρk_ex k) := if_neg hkb
        rw [hρ_eq] at hsub
        exact ((Classical.choose_spec (hρk_ex k)).2.2 hkO).mono_right hsub
      · have hk_notS : k ∉ S_blk := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact hka rfl
          · rcases Finset.mem_insert.mp h1 with rfl | h2; exact hkb rfl; exact hkO h2
        rw [hH3_tube_inact k hk_notS]
        exact (hU_disj k hk_notS).mono_left (Set.union_subset hK12_U hatt_a'_U)
  have hT_disj : Pairwise (Disjoint on fun k => Set.range (T_new k)) := fun k₁ k₂ hne => by
    change Disjoint (Set.range (T_new k₁)) (Set.range (T_new k₂))
    by_cases h1 : k₁ = a
    · subst k₁
      have h2 : k₂ ≠ a := hne.symm
      have hT2 : T_new k₂ = H_3.hiTube k₂ := by funext q; dsimp only [T_new]; rw [if_neg h2]
      rw [hT2]
      exact (hH3_tube_disj_avoid k₂ h2).mono_left (hT_range_a_sub.trans Set.subset_union_right)
    · by_cases h2 : k₂ = a
      · subst h2
        have hT1 : T_new k₁ = H_3.hiTube k₁ := by funext q; dsimp only [T_new]; rw [if_neg h1]
        rw [hT1]
        exact (hH3_tube_disj_avoid k₁ h1).symm.mono_right (hT_range_a_sub.trans Set.subset_union_right)
      · have hT1 : T_new k₁ = H_3.hiTube k₁ := by funext q; dsimp only [T_new]; rw [if_neg h1]
        have hT2 : T_new k₂ = H_3.hiTube k₂ := by funext q; dsimp only [T_new]; rw [if_neg h2]
        rw [hT1, hT2]; exact H_3.disjoint_hiTube hne
  have hT_lf : LocallyFinite (fun k => Set.range (T_new k)) := fun m => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := H_3.locallyFinite_hiTube m
    refine ⟨U, hU_nhds, (hU_fin.insert a).subset fun k hk => ?_⟩
    by_cases hka : k = a
    · exact Set.mem_insert_iff.mpr (Or.inl hka)
    · refine Set.mem_insert_iff.mpr (Or.inr ?_)
      have hTk : T_new k = H_3.hiTube k := by funext q; dsimp only [T_new]; rw [if_neg hka]
      change (Set.range (T_new k) ∩ U).Nonempty at hk
      change (Set.range (H_3.hiTube k) ∩ U).Nonempty
      rw [hTk] at hk
      exact hk
  have hT_inact : ∀ k, k ∉ ({a} : Set κ) → T_new k = H_3.hiTube k := fun k hk => by
    funext q; dsimp only [T_new]; rw [if_neg (show k ≠ a from hk)]
  -- Step 5: Lift `Ψ_12` & `Φ_3` to `UpperHalfPeeledSlice H_3 {a}` and compose `Ψ_tot = Ψ_12_sl.trans Ψ_3`!
  have hK12_disj_C3 : Disjoint K_12 (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k) := by
    rw [Set.disjoint_iUnion_right]; intro k; rw [Set.disjoint_iUnion_right]; intro hk
    exact (hH3_tube_disj_avoid k hk).mono Set.subset_union_left (hH3_C_sub_tube k)
  let Ψ_12_sl : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    liftIsotopyToPeeledSlice H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3
  have hDisj_C3_b : ∀ k : κ, k ∉ ({a} : Set κ) → k ≠ b → Disjoint (Set.range att_b2.framing) (H_3.hi.C k) :=
    fun k hka hkb => by
      rw [hb2_range]
      have hsub : Set.range (H_3.hiTube k) ⊆ Set.range (H.hiTube k) :=
        (hH3range k).trans ((hH2range k).trans (hH1range k))
      exact (H.disjoint_hiTube hkb.symm).mono_right ((hH3_C_sub_tube k).trans hsub)
  let φ_belt : beltEucDom → UpperHalfPeeledSlice H_3 {a} :=
    (extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b) ∘
      beltEucToBallSphere
  have hφ_belt_emb : Topology.IsOpenEmbedding φ_belt :=
    (isOpenEmbedding_extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hb2_reg
      hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b).comp isOpenEmbedding_beltEucToBallSphere
  let Ψ_3 : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    extendIsotopyOfOpenEmbEuc4 isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient
  let Ψ_tot : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) := Ψ_12_sl.trans Ψ_3
  have hΨtot_one : ∀ z : UpperHalfPeeledSlice H_3 {a},
      Ψ_tot.homeo 1 z = Ψ_3.homeo 1 (Ψ_12_sl.homeo 1 z) := fun _ => rfl
  have hφ_belt_ann : ∀ (z : beltEucDom) (hz : z.1 ∈ beltAnnDom),
      (φ_belt z).1 = H_3.hi.botEmb (step2_beltPoint att_b2 cT_b2' z.1) :=
    fun z hz => step2_neckBelt_ann H_3 a hab.symm att_b2 hb2_inj hcT'_pos hcT'4
      hH3_tube_b hDisj_C3_b z hz.1
  have hφ_belt_low : ∀ z : beltEucDom,
      z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 ≤ (1/4 : ℝ) →
      (φ_belt z).1 ∈ H_3.hi.H3 b :=
    step2_neckBelt_low H_3 a hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b
  -- Verify `hΦ_tubes` for `Ψ_tot.symm` on `{a}`!
  have hΦ_tubes : ∀ (j : κ) (hj : j ∈ ({a} : Set κ)) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H_3.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H_3 {a},
        (Ψ_tot.symm.homeo 1 ⟨H_3.hi.botEmb (T_new j q), hmem⟩).1 = H_3.hi.botEmb (H_3.hiTube j q) := by
    intro j hj q
    have hj' : j = a := by simpa only [Set.mem_singleton_iff] using hj
    subst j
    let v_raw : ClosedD2 := ⟨(lam_a / 2) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2, hlama_le1])⟩
    have hT_eq_raw : T_new a q = att_a'_raw.framing (q.1, v_raw) := by
      dsimp only [T_new]; rw [if_pos rfl]
      change att_a'_raw.framing (q.1, ⟨0 + lam_a • ((1 / 2 : ℝ) • q.2.1), _⟩) = _
      apply congrArg (fun p : SphereS2 × ClosedD2 => att_a'_raw.framing p)
      exact Prod.ext rfl (Subtype.ext (by
        change (0 : Euc 2) + lam_a • ((1/2 : ℝ) • q.2.1) = (lam_a/2) • q.2.1
        rw [zero_add, smul_smul]
        congr 1
        ring))
    have hH3_eq_p0 : H_3.hiTube a q = att_a.framing (q.1, ⟨ρ_a • v_raw.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v_raw.2, h2ρa_le1])⟩) := by
      rw [hH3_tube_a]
      apply congrArg (fun p : SphereS2 × ClosedD2 => att_a.framing p)
      exact Prod.ext rfl (Subtype.ext (by
        change (ρ_a_shr * cT a) • q.2.1 = ρ_a • ((lam_a / 2) • q.2.1)
        rw [smul_smul]
        congr 1
        dsimp only [lam_a]
        field_simp [hρa_pos.ne'] <;> ring))
    have hbr := hbridge q.1 v_raw
    set p₀ := att_a.framing (q.1, ⟨ρ_a • v_raw.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]; nlinarith [mem_closedBall_zero_iff.mp v_raw.2, h2ρa_le1])⟩)
    set p₂ := Ψ_12.toGlobal.homeo 1 p₀
    have hmem_src : H_3.hi.botEmb (H_3.hiTube a q) ∈ UpperHalfPeeledSlice H_3 {a} :=
      botEmb_hiTube_mem_peeledSlice H_3 {a} rfl q
    have hstep1 : (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb p₂ := by
      have hnotC : H_3.hiTube a q ∈ (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k)ᶜ := fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hC⟩
        exact Set.disjoint_left.mp (H_3.disjoint_hiTube (fun h => hk h.symm)) ⟨q, rfl⟩ (hH3_C_sub_tube k hC)
      calc
        (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 =
          H_3.hi.botEmb (Ψ_12.toGlobal.homeo 1 (H_3.hiTube a q)) :=
            liftIsotopyToPeeledSlice_apply_bot H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix
              hK12_disj_C3 1 (H_3.hiTube a q) hnotC hmem_src
        _ = H_3.hi.botEmb p₂ := by rw [hH3_eq_p0]
    have hfwd : (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb (T_new a q) := by
      rw [hΨtot_one, hT_eq_raw]
      have hNoCore : H_3.hi.botEmb p₂ ∉ H_3.hi.H3 b :=
        step2_neckBot_not_H3 H_3 att_b2 hcT'_pos hcT'4 hH3_tube_b hbr.1
      exact step2_neckLift_endpoint5D H_3 a b φ_belt hφ_belt_emb
        (step2_beltPoint att_b2 cT_b2') hφ_belt_ann hφ_belt_low Φ_3 h3_out
        (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩)
        p₂ (att_a'_raw.framing (q.1, v_raw)) hstep1 hNoCore hbr.2
    refine ⟨hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2, ?_⟩
    have hsub : (⟨H_3.hi.botEmb (T_new a q), hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2⟩ :
        UpperHalfPeeledSlice H_3 {a}) = Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ := Subtype.ext hfwd.symm
    rw [hsub]
    change (Ψ_tot.symm.homeo 1 (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩)).1 = _
    have hsym_eq : Ψ_tot.symm.homeo 1 = (Ψ_tot.homeo 1).symm := rfl
    rw [hsym_eq, (Ψ_tot.homeo 1).symm_apply_apply]
  -- Step 6: Run `slideUpperHalf_5d` on `H_3` with `{a}` and `Ψ_tot.symm`, then un-reparam `b` back!
  have hs₀0 : 0 < s₀ := by linarith
  obtain ⟨H_4,h4bot3,h4r03,h4Tube,h4beltActive,h4chart3,h4High3,h4Outside3⟩ :=
    exists_step2_neckSlideHalf5D H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj
      hT_lf hT_inact Ψ_tot.symm hΦ_tubes
  -- Assemble `cT'`!
  let cT' : κ → ℝ := fun k =>
    if k = a then 1 / 2
    else if k = b then 2 * cT b * cT_b2'
    else ρ_2 k * cT k
  have hcT' : ∀ k ∈ S_blk, 0 < cT' k ∧ 2 * cT' k ≤ 1 := fun k hk => by
    dsimp only [cT']; split_ifs with h1 h2
    · norm_num
    · subst k
      constructor
      · exact mul_pos (mul_pos (by norm_num) (hcT_pos b hb_S)) hcT'_pos
      · have hle : 2 * cT b * cT_b2' ≤ 1 * (1/4 : ℝ) :=
          mul_le_mul (hcT_le b hb_S) (by linarith [hcT'4]) hcT'_pos.le (by norm_num)
        linarith
    · refine ⟨mul_pos (hρ2_pos k) (hcT_pos k hk),?_⟩
      have hle : ρ_2 k * cT k ≤ (1/2 : ℝ) * (1/2 : ℝ) :=
        mul_le_mul (hρ2_le k) (by linarith [hcT_le k hk]) (hcT_pos k hk).le (by norm_num)
      linarith
  -- Outside locality is compositional; each step is proved on one abstract
  -- half, so the nested concrete homeomorphisms are not unfolded.
  have hT1_U : ∀ k ∈ S_blk, range (H_1.hiTube k) ⊆ U_blk := fun k hk =>
    (hH1range k).trans (hU_contains k hk)
  have hT2_U : ∀ k ∈ S_blk, range (H_2.hiTube k) ⊆ U_blk := fun k hk =>
    (hH2range k).trans (hT1_U k hk)
  have hT3_U : ∀ k ∈ S_blk, range (H_3.hiTube k) ⊆ U_blk := fun k hk =>
    (hH3range k).trans (hT2_U k hk)
  have hS2_sub : S_shr2 ⊆ (S_blk : Set κ) := by
    intro k hk
    rcases hk with rfl | hk
    · exact hb_S
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
  have hSa_sub : ({a} : Set κ) ⊆ (S_blk : Set κ) := by
    intro k hk
    rw [Set.mem_singleton_iff.mp hk]
    exact ha_S
  have hOut1 : Step2UpperOutsideLocality (S_blk : Set κ) U_blk H H_1 :=
    step2Outside_of_eqFields H H_1 _ _ hH1bot hH1H3 hH1collar
  have hOut2 : Step2UpperOutsideLocality (S_blk : Set κ) U_blk H_1 H_2 :=
    step2Outside_shrink_of_fields H_1 H_2 S_shr2 _ hS2_sub U_blk hT1_U
      hH2bot hH2belt (fun m s h => hH2collar m s (Or.inl h))
  have hOut3 : Step2UpperOutsideLocality (S_blk : Set κ) U_blk H_2 H_3 :=
    step2Outside_shrink_of_fields H_2 H_3 {a} _ hSa_sub U_blk hT2_U
      hH3bot hH3belt (fun m s h => hH3collar m s (Or.inl h))
  have hFix12 : ∀ (t : unitInterval) (x : UpperHalfPeeledSlice H_3 {a}),
      x.1 ∉ H_3.hi.botEmb '' U_blk → Ψ_12_sl.homeo t x = x :=
    step2_liftIsotopy_fix_outside_block H_3 {a} Ψ_12.toGlobal K_12 U_blk hK12_U hK12_cpt hΨ12_fix hK12_disj_C3
  have hBelt_frame_sub : Set.range att_b2.framing ⊆ U_blk := by
    rw [hb2_range]
    exact hU_contains b hb_S
  have hFix3 : ∀ (t : unitInterval) (x : UpperHalfPeeledSlice H_3 {a}),
      x.1 ∉ H_3.hi.botEmb '' U_blk → x.1 ∉ H_3.hi.H3 b → Ψ_3.homeo t x = x := by
    intro t x hx hxH3
    exact step2_neckLift_fix_outside H_3 a b φ_belt hφ_belt_emb
      (step2_beltPoint att_b2 cT_b2') hφ_belt_ann
      (fun z hz => hBelt_frame_sub (step2_beltPoint_mem_range att_b2 hcT'_pos hcT'4 z hz))
      hφ_belt_low Φ_3 x (fun m hm he => hx ⟨m,hm,he⟩) hxH3 t
  have hOut4 : Step2UpperOutsideLocality (S_blk : Set κ) U_blk H_3 H_4 :=
    step2Outside_slide_of_fields H_3 H_4 _ U_blk a b ha_S hb_S (hT3_U a ha_S)
      Ψ_12_sl Ψ_3 hFix12 hFix3 h4bot3 (h4beltActive a (Set.mem_singleton a))
      (fun k hk => (h4chart3 k hk).1) h4Outside3
  have hOut : Step2UpperOutsideLocality (S_blk : Set κ) U_blk H H_4 :=
    ((hOut1.trans hOut2).trans hOut3).trans hOut4
  have hH4_outside : ∀ (m₁ : M₁),
      (∀ k ∈ S_blk, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
      (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
      (∀ s : unitInterval, (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S_blk, (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_4.hi.H3 k) := hOut.outside
  have hH4_bot : H_4.hi.botEmb = H.hi.botEmb := hOut.bot
  have hH4_r0 : H_4.hi_r₀ = H.hi_r₀ :=
    h4r03.trans (hH3r0.trans (hH2r0.trans hH1r0))
  have hH4_tube_eq : H_4.hiTube = T_new := h4Tube
  have hH4_hi : ∀ m (s : unitInterval), s₀ ≤ s.1 →
      (H_4.hi.collarHiHomeo.symm (m,s)).1 = (H.hi.collarHiHomeo.symm (m,s)).1 := by
    intro m s hs
    have hs12 : (1/2 : ℝ) ≤ s.1 := le_trans hs₀_lo hs
    exact (h4High3 m s hs).trans ((hH3collar m s (Or.inr hs12)).trans
      ((hH2collar m s (Or.inr hs12)).trans (hH1collar m s)))
  have hH4_inact : ∀ k, k ∉ S_blk → H_4.hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, ((H_4.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
    intro k hk
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => hk (hS2_sub h)
    have hφ1 : φ_fn k = Homeomorph.refl _ := if_neg hkb
    have h1 := hH1H3 k
    have h2 := hH2chart k hk_not2
    have h3 := hH3chart k hka
    have h4 := h4chart3 k hka
    exact ⟨h4.1.trans (h3.1.trans (h2.1.trans h1)),fun q =>
      (h4.2 q).trans ((h3.2 q).trans ((h2.2 q).trans (hH1chart k hφ1 q)))⟩
  -- Finish the exact intersection formula and pass the already certified
  -- abstract upper half into the final reparametrization assembly.
  have hMapFinal (y : SphereS2) :
      annularLocalCoreMap4D att_a' y = annularLocalCoreMap4D att_a'_raw y :=
    att_a'_raw.shiftFrame_zero_localCoreMapStep2 _ _ _ y
  have halg_final : ∀ i : Fin m,
      ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
        (∀ x y : SphereS2, (T i).core x = att_a'.core y →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
            (annularLocalCoreMap4D att_a' y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
        annularSphereAlgInter orient (T i) att_a' hfin' =
          annularSphereAlgInter orient (T i) att_a (hT_fin_a i) +
            (if pos then (1 : ℤ) else -1) * annularSphereAlgInter orient (T i) att_b (hT_fin_b i) := by
    intro i
    obtain ⟨hfin_raw, htr_raw, halg_raw_i⟩ := halg_raw i
    have hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite := by rwa [hatt_a'_core]
    refine ⟨hfin', fun x y hxy => ?_, ?_⟩
    · rw [att_a'_raw.shiftFrame_zero_localCoreMapStep2 _ _ _ y]
      exact htr_raw x y (by rwa [hatt_a'_core] at hxy)
    · have hsame : annularSphereAlgInter orient (T i) att_a' hfin' = annularSphereAlgInter orient (T i) att_a'_raw hfin_raw :=
        step2AnnularAlgInter_congr_core orient (T i) att_a'_raw (T i) att_a'
          rfl hatt_a'_core (fun _ => rfl)
          hMapFinal hfin_raw hfin'
      rw [hsame, halg_raw_i, (hT_b2_props i).choose_spec.2.2]
  refine exists_step2_neckSlideFinalAssembly5D H H_3 H_4 a b hab K_other ha_other hb_other
    hU_contains hU_disj att cT hcT_pos hcT_le hatt_tube φ_b.toHomeo att_b2 att_a'
    cT_b2' hcT'_pos hcT'4 ρ_2 hρ2_pos hρ2_le ?_ hH3_tube_b hH3_tube_other hH3_tube_inact
    T_new ?_ hT_inact (hT_range_a_sub.trans hatt_a'_U)
    hH4_bot hH4_r0 hH4_tube_eq hH4_inact hH4_hi hH4_outside
    cT' hcT' ?_ ?_ ?_ hatt_a'_inj hatt_a'_reg orient T pos hT_fin_a hT_fin_b halg_final
  · intro θ v
    change att_b.framing (φ_b.toHomeo θ, ⟨0+(2*cT b) • v.1,_⟩) =
      att_b.framing (φ_b.toHomeo θ, ⟨(2*cT b) • v.1,_⟩)
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_b.framing p)
    exact Prod.ext rfl (Subtype.ext (by
      change (0:Euc 2)+(2*cT b) • v.1 = (2*cT b) • v.1
      rw [zero_add]))
  · intro θ w
    dsimp only [T_new]
    rw [if_pos rfl]
  · dsimp only [cT']
    rw [if_pos rfl]
  · dsimp only [cT']
    rw [if_neg hab.symm,if_pos rfl]
  · intro k hk
    have hka : k ≠ a := fun h => ha_other (h ▸ hk)
    have hkb : k ≠ b := fun h => hb_other (h ▸ hk)
    dsimp only [cT']
    rw [if_neg hka,if_neg hkb]


#print axioms exists_single_annular_handle_slide_upperHalf_v2_5d
end Poincare4DModern.Outer
