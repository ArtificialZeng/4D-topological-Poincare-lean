import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_02A1_DualSpherePrep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_BridgeLocalBatch_Core4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Parallel Normal-Shifted Stage-2 Dual Spheres (Part 2A2)
(`OAI_SwarmP1BDirect_Step3_UniDrv_02A2_DualSphereNormalPair4D`)

Builds the parallel normal-shifted pair `(b₁, M₁, Δ₁, x_end₁)` and `(b₂, M₂, Δ₂, x_end₂)` inside
ONE balanced Stage-2 immersed dual 2-sphere `S : P1BStep3Stage2DualSphere T6 dec i₁`, relative to
a pre-cleaned generic cap `C : SmoothCap4D b_C`:
1. **`uniDrvOrderedDPSum4D` & `uniDrvDiscDiscSum4D`**: clean ordered-DP and disc-disc intersection
   sign sums, with equivalence transfer (`uniDrv_sum_eq_of_equiv`) and exact `2 * discSelfInterSignSum`
   identity (`uniDrv_orderedDPSum_eq_two_mul_signSum`).
2. **`p1bStep3_uniDrv_stage2Dual_normalShift_pair`**: constructs two parallel normal-shifted copies
   `(M₁, Δ₁)` and `(M₂, Δ₂)` inside `S.closedCarrier` using `SmoothCap4D.shiftNormal`,
   `SmoothCap4D.radZoom`, and `swarmV5FinalM2ReparamDisc` (zero `CInfFramedSphere`, zero `π₂(M)`!),
   proving all disjointness, unique `F_patch`-hit, same-sign, exact sign-preserving bijections
   (`C · M₁ = C · M₂`, `C · Δ₁ = C · Δ₂`, `Δ₁ · Δ₂ = 2 * discSelfInterSignSum S.Δ0 = 0`), and all
   10 triple-free invariants among `(C, M₁, Δ₁, M₂, Δ₂)`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Ordered-DP & Cross-Intersection Sign-Sum Algebra -/

section SignSumAlgebra

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Ordered self-double-point sign sum of a framed disc `D` (equals `2 * discSelfInterSignSum orient D`). -/
def uniDrvOrderedDPSum4D (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) : ℤ :=
  open Classical in
  if h : (orderedDPSet4D (discCoreMap4D D)).Finite then
    ∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1 p.2
  else 0

/-- Signed intersection number `D₁ · D₂` of two framed discs on `ClosedD2 × ClosedD2`. -/
def uniDrvDiscDiscSum4D (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂) : ℤ :=
  open Classical in
  if h : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2}.Finite then
    ∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₂) p.1.1 p.2.1
  else 0

lemma uniDrv_orderedDPSum_eq_two_mul_signSum (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    uniDrvOrderedDPSum4D orient D = 2 * discSelfInterSignSum orient D := by
  classical
  unfold uniDrvOrderedDPSum4D discSelfInterSignSum selfInterSignSum4D
  have hcm : (fun x : Euc2 => D.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D := rfl
  simp only [hcm]
  split_ifs with h
  · obtain ⟨m, hm⟩ := bridge_orderedDPSet4D_sum_even orient (discCoreMap4D D) h
    rw [hm]; omega
  · simp

lemma uniDrv_discSelfInterSignSum_eq_of_orderedSum_eq (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (h : uniDrvOrderedDPSum4D orient D₁ = uniDrvOrderedDPSum4D orient D₂) :
    discSelfInterSignSum orient D₁ = discSelfInterSignSum orient D₂ := by
  have h1 := uniDrv_orderedDPSum_eq_two_mul_signSum orient D₁
  have h2 := uniDrv_orderedDPSum_eq_two_mul_signSum orient D₂
  omega

lemma uniDrv_sum_eq_of_equiv {α β : Type*} {S : Set α} {T : Set β} {f : α → ℤ} {g : β → ℤ}
    (e : S ≃ T) (hfg : ∀ p : S, g (e p).1 = f p.1) :
    (open Classical in if h : T.Finite then ∑ q ∈ h.toFinset, g q else 0) =
    (open Classical in if h : S.Finite then ∑ p ∈ h.toFinset, f p else 0) := by
  classical
  by_cases hS : S.Finite
  · have hT : T.Finite := by
      have : Finite S := hS.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ e)
    simp only [hT, hS, ↓reduceDIte]
    rw [← Finset.sum_attach hT.toFinset, ← Finset.sum_attach hS.toFinset]
    let e' : {x // x ∈ hS.toFinset} ≃ {y // y ∈ hT.toFinset} :=
      { toFun := fun p => ⟨(e ⟨p.1, hS.mem_toFinset.mp p.2⟩).1,
          hT.mem_toFinset.mpr (e ⟨p.1, hS.mem_toFinset.mp p.2⟩).2⟩
        invFun := fun q => ⟨(e.symm ⟨q.1, hT.mem_toFinset.mp q.2⟩).1,
          hS.mem_toFinset.mpr (e.symm ⟨q.1, hT.mem_toFinset.mp q.2⟩).2⟩
        left_inv := fun p => by
          ext; change (e.symm (e ⟨p.1, hS.mem_toFinset.mp p.2⟩)).1 = p.1; rw [e.symm_apply_apply]
        right_inv := fun q => by
          ext; change (e (e.symm ⟨q.1, hT.mem_toFinset.mp q.2⟩)).1 = q.1; rw [e.apply_symm_apply] }
    exact (Fintype.sum_equiv e' _ _ fun p => (hfg ⟨p.1, hS.mem_toFinset.mp p.2⟩).symm).symm
  · have hT : ¬ T.Finite := fun hT => hS (by
      have : Finite T := hT.to_subtype
      exact Set.finite_coe_iff.mp (Finite.of_equiv _ e.symm))
    simp only [hT, hS, ↓reduceDIte]

def uniDrv_orderedDPSet_equiv_closedD2 {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    orderedDPSet4D (discCoreMap4D D) ≃ {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} where
  toFun p := ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩),
    fun h => p.2.2.2.1 (congrArg Subtype.val h),
    (discCoreMap4D_eq_core D ⟨p.1.1, p.2.1⟩).symm.trans (p.2.2.2.2.trans (discCoreMap4D_eq_core D ⟨p.1.2, p.2.2.1⟩))⟩
  invFun q := ⟨(q.1.1.1, q.1.2.1), q.1.1.2, q.1.2.2,
    fun h => q.2.1 (Subtype.ext h),
    (discCoreMap4D_eq_core D q.1.1).trans (q.2.2.trans (discCoreMap4D_eq_core D q.1.2).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma uniDrv_orderedDPSum_eq_closedD2 (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b) :
    uniDrvOrderedDPSum4D orient D =
      (open Classical in
        if h : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}.Finite then
          ∑ p ∈ h.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1 p.2.1
        else 0) :=
  (uniDrv_sum_eq_of_equiv (uniDrv_orderedDPSet_equiv_closedD2 D) fun _ => rfl).symm

end SignSumAlgebra

/-! ## Section 2 — Parallel Normal-Shifted Stage-2 Dual-Sphere Pair -/

section Stage2DualNormalPair

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Helper: `SmoothCap4D` wrapper for `swarmV5FinalM2ReparamDisc`. -/
private def reparamSmoothCap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) {a : Euc2} (ha : ‖a‖ < swarmV5FinalM2ShiftMax) : SmoothCap4D b where
  disc := swarmV5FinalM2ReparamDisc C.disc ha
  bij_fderiv := swarmV5FinalM2ReparamDisc_bij C.disc C.bij_fderiv ha
  open_disj_bdy := by
    refine C.open_disj_bdy.mono_left ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(swarmV5FinalM2ShiftD2Equiv ha p.1, p.2), ?_, rfl⟩
    change swarmV5FinalM2Shift2D a p.1.1 ∈ Metric.ball (0 : Euc2) 1
    rw [mem_ball_zero_iff, swarmV5FinalM2Shift2D_norm_lt_iff ha (by norm_num : (3 / 16 : ℝ) ≤ 1)]
    exact mem_ball_zero_iff.mp hp

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: compact 3-point separation lemma for `w₁, w₂` near `0`. -/
private lemma compact_no_triple_const_shift {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F₁ : X → Euc2 → M} {F₂ : Y → Euc2 → M} {F₃ : Z → Euc2 → M}
    (hF₁ : Continuous (fun p : X × Euc2 => F₁ p.1 p.2))
    (hF₂ : Continuous (fun p : Y × Euc2 => F₂ p.1 p.2))
    (hF₃ : Continuous (fun p : Z × Euc2 => F₃ p.1 p.2))
    {K_tri : Set (X × Y × Z)} (hK : IsCompact K_tri)
    (hnt : ∀ p ∈ K_tri, ¬ (F₁ p.1 0 = F₂ p.2.1 0 ∧ F₁ p.1 0 = F₃ p.2.2 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ K_tri, ∀ w₁ w₂ w₃ : Euc2,
      ‖w₁‖ < ε → ‖w₂‖ < ε → ‖w₃‖ < ε →
      ¬ (F₁ p.1 w₁ = F₂ p.2.1 w₂ ∧ F₁ p.1 w₁ = F₃ p.2.2 w₃) := by
  have hopen : IsOpen {q : (X × Y × Z) × (Euc2 × Euc2 × Euc2) |
      F₁ q.1.1 q.2.1 ≠ F₂ q.1.2.1 q.2.2.1 ∨ F₁ q.1.1 q.2.1 ≠ F₃ q.1.2.2 q.2.2.2} :=
    (isOpen_ne_fun
      (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
      (hF₂.comp (((continuous_fst.comp continuous_snd).comp continuous_fst).prodMk
        ((continuous_fst.comp continuous_snd).comp continuous_snd)))).union
    (isOpen_ne_fun
      (hF₁.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
      (hF₃.comp (((continuous_snd.comp continuous_snd).comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_snd).comp continuous_snd))))
  have hsub : K_tri ×ˢ ({((0 : Euc2), (0 : Euc2), (0 : Euc2))} : Set (Euc2 × Euc2 × Euc2)) ⊆
      {q : (X × Y × Z) × (Euc2 × Euc2 × Euc2) |
        F₁ q.1.1 q.2.1 ≠ F₂ q.1.2.1 q.2.2.1 ∨ F₁ q.1.1 q.2.1 ≠ F₃ q.1.2.2 q.2.2.2} := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    dsimp only at hp hw ⊢
    rw [mem_singleton_iff] at hw; subst hw
    by_contra hnot
    exact hnt p hp ⟨by_contra fun h => hnot (Or.inl h), by_contra fun h => hnot (Or.inr h)⟩
  obtain ⟨U, V, _, hVo, hKU, h0V, hUV⟩ := generalized_tube_lemma hK isCompact_singleton hopen hsub
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hVo ((0 : Euc2), (0 : Euc2), (0 : Euc2)) (h0V rfl)
  refine ⟨ε, hε_pos, fun p hp w₁ w₂ w₃ hw₁ hw₂ hw₃ ⟨h12, h13⟩ => ?_⟩
  have hwV : (w₁, w₂, w₃) ∈ V := hε_sub (by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right]
    exact max_lt hw₁ (max_lt hw₂ hw₃))
  rcases hUV (Set.mk_mem_prod (hKU hp) hwV) with hne1 | hne2
  · exact hne1 h12
  · exact hne2 h13

omit [SecondCountableTopology M] in
/-- Helper: uniform 4D local injectivity of `C.disc.extMap` around `ClosedD2 × {0}`. -/
private lemma cap_uniform_local_4d_inj {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b) :
    ∃ δ_inj : ℝ, 0 < δ_inj ∧
      ∀ (x y : ClosedD2) (w₁ w₂ : Euc2),
        ‖x.1 - y.1‖ < δ_inj → ‖w₁‖ < δ_inj → ‖w₂‖ < δ_inj →
        C.disc.extMap (euc2ProdToEuc4 (x.1, w₁)) = C.disc.extMap (euc2ProdToEuc4 (y.1, w₂)) →
        x = y ∧ w₁ = w₂ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hLoc : ∀ u₀ : ClosedD2, ∃ δ : ℝ, 0 < δ ∧
      Set.InjOn C.disc.extMap (Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) δ) := fun u₀ => by
    let z₀ : Euc4 := euc2ProdToEuc4 (u₀.1, 0)
    let e := chartAt Euc4 (C.disc.extMap z₀)
    let F : Euc4 → Euc4 := e ∘ C.disc.extMap
    have hF_cd : ContDiffAt ℝ ∞ F z₀ := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ C.disc.contMDiff_extMap.contMDiffAt
    let L : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ F z₀).toLinearMap
        (C.bij_fderiv (u₀, ⟨0, mem_closedBall_self zero_le_one⟩))).toContinuousLinearEquiv
    have hL_eq : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ F z₀ := ContinuousLinearMap.ext fun _ => rfl
    have hF_hfd : HasFDerivAt F (L : Euc4 →L[ℝ] Euc4) z₀ := by
      rw [hL_eq]; exact (hF_cd.differentiableAt (by simp)).hasFDerivAt
    let ph := hF_cd.toOpenPartialHomeomorph F hF_hfd (by simp)
    have hz₀_src : z₀ ∈ ph.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_hfd (by simp)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp ph.open_source z₀ hz₀_src
    refine ⟨δ, hδ_pos, fun z₁ hz₁ z₂ hz₂ hEq => ?_⟩
    have hph : ph z₁ = ph z₂ := congrArg e hEq
    exact (ph.left_inv (hδ_sub hz₁)).symm.trans ((congrArg ph.symm hph).trans (ph.left_inv (hδ_sub hz₂)))
  choose δL hδL_pos hδL_inj using hLoc
  obtain ⟨tU, htU_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set ClosedD2)).elim_finite_subcover
    (fun u₀ : ClosedD2 => Metric.ball u₀ (δL u₀ / 4)) (fun _ => isOpen_ball)
    (fun u _ => mem_iUnion.mpr ⟨u, mem_ball_self (by linarith [hδL_pos u])⟩)
  have htU_ne : tU.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := htU_cov (mem_univ (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2))
    simp [hemp] at this
  let δ_inj : ℝ := tU.inf' htU_ne (fun u₀ => δL u₀ / 4)
  have hδinj_pos : 0 < δ_inj := (Finset.lt_inf'_iff htU_ne).mpr fun u₀ _ => by linarith [hδL_pos u₀]
  refine ⟨δ_inj, hδinj_pos, fun x y w₁ w₂ hxy hw₁ hw₂ hEq => ?_⟩
  obtain ⟨u₀, hu₀_t, hxu₀⟩ := mem_iUnion₂.mp (htU_cov (mem_univ x))
  have hδ_le : δ_inj ≤ δL u₀ / 4 := Finset.inf'_le _ hu₀_t
  have hnorm4 (a b : Euc2) : ‖euc2ProdToEuc4 (a, b)‖ ≤ ‖a‖ + ‖b‖ := by
    have hsq : ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [euc2ProdToEuc4]; ring
    nlinarith [norm_nonneg (euc2ProdToEuc4 (a, b)), norm_nonneg a, norm_nonneg b]
  have hx_d : ‖x.1 - u₀.1‖ < δL u₀ / 4 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hxu₀
  have hx_mem : euc2ProdToEuc4 (x.1, w₁) ∈ Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) (δL u₀) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : euc2ProdToEuc4 (x.1, w₁) - euc2ProdToEuc4 (u₀.1, 0) = euc2ProdToEuc4 (x.1 - u₀.1, w₁) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]; linarith [hnorm4 (x.1 - u₀.1) w₁]
  have hy_mem : euc2ProdToEuc4 (y.1, w₂) ∈ Metric.ball (euc2ProdToEuc4 (u₀.1, 0)) (δL u₀) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : euc2ProdToEuc4 (y.1, w₂) - euc2ProdToEuc4 (u₀.1, 0) = euc2ProdToEuc4 (y.1 - u₀.1, w₂) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hy_d : ‖y.1 - u₀.1‖ ≤ ‖x.1 - y.1‖ + ‖x.1 - u₀.1‖ := by
      rw [norm_sub_rev x.1 y.1]; simpa [sub_add_sub_cancel] using norm_add_le (y.1 - x.1) (x.1 - u₀.1)
    linarith [hnorm4 (y.1 - u₀.1) w₂]
  have h4 := hδL_inj u₀ hx_mem hy_mem hEq
  have hp := congrArg euc4ToEuc2Prod h4
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at hp
  exact ⟨Subtype.ext (Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩

set_option maxHeartbeats 4000000 in
/-- **Parallel Normal-Shifted Pair of Stage-2 Immersed Dual Spheres (`p1bStep3_uniDrv_stage2Dual_normalShift_pair`)**:
Given `S : P1BStep3Stage2DualSphere T6 dec i₁` and a pre-cleaned generic cap `C : SmoothCap4D b_C`
(transverse to `S.M0, S.Δ0`, disjoint from outer collars `{r_col ≤ ‖u‖} × closedBall 0 δ₀` of `M0, Δ0`,
zero triple points with `(M0, Δ0)`, and avoiding `closedBall S.x_end r_guard` on `S.F_patch`),
builds TWO parallel balanced immersed dual spheres `(b₁, M₁, Δ₁, x_end₁)` and `(b₂, M₂, Δ₂, x_end₂)`
inside `S.closedCarrier` with:
- `M₁, M₂` framing-disjoint from each other and from `Δ₂, Δ₁`, hitting `S.F_patch` uniquely at
  distinct `x_end₁ ≠ x_end₂ ∈ ball S.x_end r_guard` with the **SAME** transverse sign as `S.M0`,
- `C` disjoint from `b_a` and `M_a '' {2/3 ≤ ‖p.1‖}`,
- `C · M₁ = C · M₂`, `C · Δ₁ = C · Δ₂`, `discSelfInterSignSum Δ_a = 0`, `Δ₁ · Δ₂ = 0`,
- ALL transversality, finiteness, and 10 triple-free conditions among `(C, M₁, Δ₁, M₂, Δ₂)`! -/
theorem p1bStep3_uniDrv_stage2Dual_normalShift_pair
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hC_gen : P1BStep2GenericCap P.orient C)
    (hC_bdy_disj_S : Disjoint (range b_C.map) S.closedCarrier)
    {δ₀ r_col r_guard : ℝ}
    (hδ₀_pos : 0 < δ₀) (hrcol_lo : 2 / 3 ≤ r_col) (hrcol_hi : r_col < 1)
    (hrg_pos : 0 < r_guard) (hrg_le : r_guard ≤ S.r_hit)
    (hC_disj_col : ∀ (u v : ClosedD2) (w : Euc2), ‖w‖ ≤ δ₀ → r_col ≤ ‖v.1‖ →
      C.disc.core u ≠ S.M0.disc.extMap (euc2ProdToEuc4 (v.1, w)) ∧
      C.disc.core u ≠ S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w)))
    (hC_M_tr : ∀ u v : ClosedD2, C.disc.core u = S.M0.disc.core v →
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D S.M0.disc) u.1 v.1 ≠ 0)
    (hC_Δ_tr : ∀ u v : ClosedD2, C.disc.core u = S.Δ0.disc.core v →
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D S.Δ0.disc) u.1 v.1 ≠ 0)
    (hnt_CCM : ∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → C.disc.core u₁ = C.disc.core u₂ →
      C.disc.core u₁ ≠ S.M0.disc.core v)
    (hnt_CCΔ : ∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → C.disc.core u₁ = C.disc.core u₂ →
      C.disc.core u₁ ≠ S.Δ0.disc.core v)
    (hnt_CΔΔ : ∀ u v₁ v₂ : ClosedD2, v₁ ≠ v₂ → S.Δ0.disc.core v₁ = S.Δ0.disc.core v₂ →
      C.disc.core u ≠ S.Δ0.disc.core v₁) :
    ∃ (b₁ b₂ : FramedDiskBoundary M OG.obstacleWExt)
      (M₁ Δ₁ : SmoothCap4D b₁) (M₂ Δ₂ : SmoothCap4D b₂)
      (x_end₁ x_end₂ : ClosedD2),
      x_end₁ ≠ x_end₂ ∧
      x_end₁.1 ∈ Metric.ball S.x_end r_guard ∧ x_end₂.1 ∈ Metric.ball S.x_end r_guard ∧
      x_end₁.1 ∈ OpenD2 ∧ x_end₂.1 ∈ OpenD2 ∧
      range b₁.map ⊆ range S.b_m.map ∧ range b₂.map ⊆ range S.b_m.map ∧
      range M₁.disc.framing ⊆ range S.M0.disc.framing ∧
      range M₂.disc.framing ⊆ range S.M0.disc.framing ∧
      range Δ₁.disc.framing ⊆ range S.Δ0.disc.framing ∧
      range Δ₂.disc.framing ⊆ range S.Δ0.disc.framing ∧
      Injective M₁.disc.framing ∧ Injective M₂.disc.framing ∧
      Disjoint (Δ₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (M₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      Disjoint (Δ₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (M₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      -- `Δ₁, Δ₂` balanced, self-transverse, finite, triple-free:
      (∀ u v : ClosedD2, u ≠ v → Δ₁.disc.core u = Δ₁.disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D Δ₁.disc) (discCoreMap4D Δ₁.disc) u.1 v.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ₁.disc.core p.1 = Δ₁.disc.core p.2}.Finite ∧
      (∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w → Δ₁.disc.core u = Δ₁.disc.core v → Δ₁.disc.core u ≠ Δ₁.disc.core w) ∧
      discSelfInterSignSum P.orient Δ₁.disc = 0 ∧
      (∀ u v : ClosedD2, u ≠ v → Δ₂.disc.core u = Δ₂.disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D Δ₂.disc) (discCoreMap4D Δ₂.disc) u.1 v.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ₂.disc.core p.1 = Δ₂.disc.core p.2}.Finite ∧
      (∀ u v w : ClosedD2, u ≠ v → u ≠ w → v ≠ w → Δ₂.disc.core u = Δ₂.disc.core v → Δ₂.disc.core u ≠ Δ₂.disc.core w) ∧
      discSelfInterSignSum P.orient Δ₂.disc = 0 ∧
      -- `M₁, M₂` unique `F_patch` hits at `(0, x_end_a)` with SAME sign as `S.M0`:
      discCoreMap4D M₁.disc 0 = discCoreMap4D S.F_patch x_end₁.1 ∧
      discCoreMap4D M₂.disc 0 = discCoreMap4D S.F_patch x_end₂.1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D M₁.disc) x_end₁.1 0 =
        manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D S.M0.disc) S.x_end 0 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D M₂.disc) x_end₂.1 0 =
        manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D S.M0.disc) S.x_end 0 ∧
      (∀ w u : ClosedD2, M₁.disc.core w = S.F_patch.core u → (w : Euc2) = 0 ∧ u = x_end₁) ∧
      (∀ w u : ClosedD2, M₂.disc.core w = S.F_patch.core u → (w : Euc2) = 0 ∧ u = x_end₂) ∧
      (∀ w : ClosedD2, M₁.disc.core w ∈ T6.baseCarrier → (w : Euc2) = 0) ∧
      (∀ w : ClosedD2, M₂.disc.core w ∈ T6.baseCarrier → (w : Euc2) = 0) ∧
      Disjoint (range Δ₁.disc.framing) T6.baseCarrier ∧
      Disjoint (range Δ₂.disc.framing) T6.baseCarrier ∧
      -- Collar & boundary disjointness from `C`, `T6.baseCarrier`, and the partner sphere:
      Disjoint (M₁.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (range C.disc.core ∪ T6.baseCarrier) ∧
      Disjoint (M₂.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (range C.disc.core ∪ T6.baseCarrier) ∧
      Disjoint (range b₁.map) (range C.disc.core ∪ T6.baseCarrier) ∧
      Disjoint (range b₂.map) (range C.disc.core ∪ T6.baseCarrier) ∧
      Disjoint (range M₁.disc.framing) (range M₂.disc.framing ∪ range Δ₂.disc.framing) ∧
      Disjoint (range M₂.disc.framing) (range M₁.disc.framing ∪ range Δ₁.disc.framing) ∧
      Disjoint (range b₁.map) (range M₂.disc.framing ∪ range Δ₂.disc.framing) ∧
      Disjoint (range b₂.map) (range M₁.disc.framing ∪ range Δ₁.disc.framing) ∧
      -- Exact intersection numbers: `C · M₁ = C · M₂`, `C · Δ₁ = C · Δ₂`, `Δ₁ · Δ₂ = 0`!
      uniDrvDiscDiscSum4D P.orient C.disc M₁.disc = uniDrvDiscDiscSum4D P.orient C.disc M₂.disc ∧
      uniDrvDiscDiscSum4D P.orient C.disc Δ₁.disc = uniDrvDiscDiscSum4D P.orient C.disc Δ₂.disc ∧
      uniDrvDiscDiscSum4D P.orient Δ₁.disc Δ₂.disc = 0 ∧
      -- Transversality, finiteness, and triple-freeness among `(C, M₁, Δ₁, M₂, Δ₂)`:
      (∀ u v : ClosedD2, C.disc.core u = M₁.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 2 / 3 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M₁.disc) u.1 v.1 ≠ 0) ∧
      (∀ u v : ClosedD2, C.disc.core u = M₂.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 2 / 3 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M₂.disc) u.1 v.1 ≠ 0) ∧
      (∀ u v : ClosedD2, C.disc.core u = Δ₁.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D Δ₁.disc) u.1 v.1 ≠ 0) ∧
      (∀ u v : ClosedD2, C.disc.core u = Δ₂.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D Δ₂.disc) u.1 v.1 ≠ 0) ∧
      (∀ u v : ClosedD2, Δ₁.disc.core u = Δ₂.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D Δ₁.disc) (discCoreMap4D Δ₂.disc) u.1 v.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = M₁.disc.core p.2}.Finite ∧
      {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = M₂.disc.core p.2}.Finite ∧
      {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = Δ₁.disc.core p.2}.Finite ∧
      {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = Δ₂.disc.core p.2}.Finite ∧
      {p : ClosedD2 × ClosedD2 | Δ₁.disc.core p.1 = Δ₂.disc.core p.2}.Finite ∧
      -- Triple-free among `(C, M₁, Δ₁, M₂, Δ₂)`:
      (∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → C.disc.core u₁ = C.disc.core u₂ →
        C.disc.core u₁ ≠ M₁.disc.core v ∧ C.disc.core u₁ ≠ M₂.disc.core v ∧
        C.disc.core u₁ ≠ Δ₁.disc.core v ∧ C.disc.core u₁ ≠ Δ₂.disc.core v) ∧
      (∀ u v₁ v₂ : ClosedD2, v₁ ≠ v₂ → Δ₁.disc.core v₁ = Δ₁.disc.core v₂ →
        C.disc.core u ≠ Δ₁.disc.core v₁) ∧
      (∀ u v₁ v₂ : ClosedD2, v₁ ≠ v₂ → Δ₂.disc.core v₁ = Δ₂.disc.core v₂ →
        C.disc.core u ≠ Δ₂.disc.core v₁) ∧
      (∀ u v₁ v₂ : ClosedD2, Δ₁.disc.core v₁ = Δ₂.disc.core v₂ → C.disc.core u ≠ Δ₁.disc.core v₁) ∧
      (∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → Δ₁.disc.core u₁ = Δ₁.disc.core u₂ →
        Δ₁.disc.core u₁ ≠ Δ₂.disc.core v) ∧
      (∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → Δ₂.disc.core u₁ = Δ₂.disc.core u₂ →
        Δ₂.disc.core u₁ ≠ Δ₁.disc.core v) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  -- Step 1: Choose `radZoom` factor `a ≥ 1` sending `{1/2 ≤ ‖u‖}` into `{r_col < ‖radZoom2D a u‖}`!
  let a : ℝ := max 1 (4 / (1 - r_col ^ 2))
  have ha1 : 1 ≤ a := le_max_left _ _
  have ha_ge : 4 / (1 - r_col ^ 2) ≤ a := le_max_right _ _
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  -- Bound `r_m > 0` so `‖u_M‖ < r_m` implies `‖radZoomInv2D a u_M‖ < swarmV5FinalM2ShiftMax`!
  let r_m : ℝ := min (min (r_guard / 2) (1 / 4)) (swarmV5FinalM2ShiftMax / (2 * Real.sqrt a + 1))
  have hrm_pos : 0 < r_m :=
    lt_min (lt_min (half_pos hrg_pos) (by norm_num)) (div_pos swarmV5FinalM2ShiftMax_pos (by positivity))
  -- Step 2: Gather all compact stability thresholds `ε₁..ε₈`!
  -- (2a) `F_patch ∩ S.M0` stability (`r_bound = r_m`):
  have hFM_int : ∀ x y : ClosedD2, S.F_patch.core x = S.M0.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro x y hEq
    obtain ⟨hy0, hx_end⟩ := S.M_hit_uniq y x hEq.symm
    exact ⟨mem_ball_zero_iff.mp (hx_end.symm ▸ S.x_end_open.1), by rw [hy0, norm_zero]; exact zero_lt_one⟩
  have hFM_tr : ∀ x y : ClosedD2, S.F_patch.core x = S.M0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    obtain ⟨hy0, hx_end⟩ := S.M_hit_uniq y x hEq.symm
    rw [hx_end, hy0]; exact S.M_hit_transv
  obtain ⟨_, ε_FM, hεFM_pos, hstab_FM⟩ :=
    p1bStep3_uniDrv_constShift_stability_disc P.orient S.F_patch S.M0.disc hFM_int hFM_tr hrm_pos
  -- (2b) `C ∩ S.M0` stability:
  have hCM_int : ∀ x y : ClosedD2, C.disc.core x = S.M0.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hEq => by
    constructor
    · by_contra hge
      have hx1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
      let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      exact disjoint_left.mp hC_bdy_disj_S ⟨px, (C.disc.agrees_boundary px).symm⟩
        (Or.inl (Or.inl (Or.inr (S.M0.disc.range_core_subset (hEq ▸ mem_range_self y)))))
    · by_contra hge
      have hy_ge : r_col ≤ ‖y.1‖ := le_trans hrcol_hi.le (not_lt.mp hge)
      exact (hC_disj_col x y 0 (by simpa using hδ₀_pos.le) hy_ge).1
        (hEq.trans (discCoreMap4D_eq_core S.M0.disc y).symm)
  obtain ⟨_, ε_CM, hεCM_pos, hstab_CM⟩ :=
    p1bStep3_uniDrv_constShift_stability_disc P.orient C.disc S.M0.disc hCM_int hC_M_tr zero_lt_one
  -- (2c) `C ∩ S.Δ0` stability:
  have hCΔ_int : ∀ x y : ClosedD2, C.disc.core x = S.Δ0.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := fun x y hEq => by
    constructor
    · by_contra hge
      have hx1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
      let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
      exact disjoint_left.mp hC_bdy_disj_S ⟨px, (C.disc.agrees_boundary px).symm⟩
        (Or.inl (Or.inl (Or.inl (S.Δ0.disc.range_core_subset (hEq ▸ mem_range_self y)))))
    · by_contra hge
      have hy_ge : r_col ≤ ‖y.1‖ := le_trans hrcol_hi.le (not_lt.mp hge)
      exact (hC_disj_col x y 0 (by simpa using hδ₀_pos.le) hy_ge).2
        (hEq.trans (discCoreMap4D_eq_core S.Δ0.disc y).symm)
  obtain ⟨_, ε_CΔ, hεCΔ_pos, hstab_CΔ⟩ :=
    p1bStep3_uniDrv_constShift_stability_disc P.orient C.disc S.Δ0.disc hCΔ_int hC_Δ_tr zero_lt_one
  -- (2d) `S.Δ0` self & cross stability:
  have hΔ_int : ∀ x y : ClosedD2, x ≠ y → S.Δ0.disc.core x = S.Δ0.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    have h1 : ∀ a c : ClosedD2, a ≠ c → S.Δ0.disc.core a = S.Δ0.disc.core c → ‖a.1‖ < 1 := fun a c hne hEq => by
      by_contra hge
      have ha1 : ‖a.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (not_lt.mp hge)
      let pa : attachingRegion := ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr ha1⟩
      have ha_b : S.Δ0.disc.core a = S.b_m.map pa := S.Δ0.disc.agrees_boundary pa
      have hc1 : ‖c.1‖ = 1 := by
        by_contra hlt
        exact disjoint_left.mp S.Δ0.open_disj_bdy
          ⟨(c, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp c.2) hlt), rfl⟩
          ⟨pa, (hEq.symm.trans ha_b).symm⟩
      let pc : attachingRegion := ⟨(c, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hc1⟩
      have hpa_pc := S.b_m.isEmbedding.injective (ha_b.symm.trans (hEq.trans (S.Δ0.disc.agrees_boundary pc)))
      exact hne (congrArg (fun q : attachingRegion => q.1.1) hpa_pc)
    exact fun x y hne hEq => ⟨h1 x y hne hEq, h1 y x hne.symm hEq.symm⟩
  obtain ⟨hΔ_fin, ε_Δ, hεΔ_pos, hstab_Δself, hstab_Δcross⟩ :=
    p1bStep3_uniDrv_constShift_stability_self_and_cross P.orient S.Δ0 hΔ_int S.Δ_sign zero_lt_one
  -- (2e) Uniform 4D local injectivity of `S.Δ0` + triple-free thresholds!
  obtain ⟨δ_inj, hδinj_pos, hUnif_Δ⟩ := cap_uniform_local_4d_inj S.Δ0
  -- `(C, C, M)` and `(C, C, Δ)`: finite `DP_img(C)` avoids `S.M0.core ∪ S.Δ0.core`!
  let DPC_img : Set M := (fun p : ClosedD2 × ClosedD2 => C.disc.core p.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}
  have hDPC_cpt : IsCompact DPC_img := (hC_gen.dp_fin.image _).isCompact
  have hZero_avoid_DPC (X_cap : SmoothCap4D S.b_m)
      (hnt : ∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → C.disc.core u₁ = C.disc.core u₂ → C.disc.core u₁ ≠ X_cap.disc.core v) :
      ∃ ε_x : ℝ, 0 < ε_x ∧ ∀ w : Euc2, ‖w‖ < ε_x → ∀ (u₁ u₂ v : ClosedD2), u₁ ≠ u₂ →
        C.disc.core u₁ = C.disc.core u₂ → C.disc.core u₁ ≠ X_cap.disc.extMap (euc2ProdToEuc4 (v.1, w)) := by
    have hO : IsOpen (DPC_imgᶜ) := hDPC_cpt.isClosed.isOpen_compl
    have hPre : (Set.univ : Set ClosedD2) ×ˢ ({(0 : Euc2)} : Set Euc2) ⊆
        (fun p : ClosedD2 × Euc2 => X_cap.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2))) ⁻¹' DPC_imgᶜ := by
      rintro ⟨v, w⟩ ⟨_, hw⟩ ⟨⟨u₁, u₂⟩, ⟨hne, hEq⟩, huEq⟩
      rw [mem_singleton_iff] at hw; subst hw
      exact hnt u₁ u₂ v hne hEq (huEq.trans (discCoreMap4D_eq_core X_cap.disc v))
    obtain ⟨_, V, _, hVo, hU, h0V, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
      (hO.preimage (X_cap.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))) hPre
    obtain ⟨ε_x, hεx_pos, hεx_sub⟩ := Metric.isOpen_iff.mp hVo (0 : Euc2) (h0V rfl)
    exact ⟨ε_x, hεx_pos, fun w hw u₁ u₂ v hne hEq hHit =>
      hUV (Set.mk_mem_prod (hU (mem_univ v)) (hεx_sub (by simpa [Metric.mem_ball] using hw)))
        ⟨(u₁, u₂), ⟨hne, hEq⟩, hHit⟩⟩
  obtain ⟨ε_CCM, hεCCM_pos, hCCM_spec⟩ := hZero_avoid_DPC S.M0 hnt_CCM
  obtain ⟨ε_CCΔ, hεCCΔ_pos, hCCΔ_spec⟩ := hZero_avoid_DPC S.Δ0 hnt_CCΔ
  -- `(C, Δ_a, Δ_b)` for `δ_inj ≤ ‖v₁ - v₂‖`:
  let K_CΔΔ : Set (ClosedD2 × ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.2.1 : Euc2) - (p.2.2 : Euc2)‖}
  have hKCΔΔ_cpt : IsCompact K_CΔΔ :=
    (isClosed_le continuous_const (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm)).isCompact
  obtain ⟨ε_CΔΔ, hεCΔΔ_pos, hCΔΔ_spec⟩ := compact_no_triple_const_shift
    (F₁ := fun (u : ClosedD2) (_ : Euc2) => C.disc.core u)
    (F₂ := fun (v : ClosedD2) (w : Euc2) => S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w)))
    (F₃ := fun (v : ClosedD2) (w : Euc2) => S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w)))
    (C.disc.core.continuous.comp continuous_fst)
    (S.Δ0.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (S.Δ0.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hKCΔΔ_cpt (fun p hp ⟨h12, h13⟩ => by
      have hne : p.2.1 ≠ p.2.2 := fun h => by
        have hge : δ_inj ≤ ‖(p.2.1 : Euc2) - (p.2.2 : Euc2)‖ := hp
        rw [h, sub_self, norm_zero] at hge; linarith
      change C.disc.core p.1 = discCoreMap4D S.Δ0.disc p.2.1.1 at h12
      change C.disc.core p.1 = discCoreMap4D S.Δ0.disc p.2.2.1 at h13
      rw [discCoreMap4D_eq_core S.Δ0.disc] at h12 h13
      exact hnt_CΔΔ p.1 p.2.1 p.2.2 hne (h12.symm.trans h13) h12)
  -- `(Δ_a, Δ_a, Δ_b)` for pairwise `δ_inj`-separated triples:
  let K_ΔΔΔ : Set (ClosedD2 × ClosedD2 × ClosedD2) :=
    {p | δ_inj ≤ ‖(p.1 : Euc2) - (p.2.1 : Euc2)‖ ∧ δ_inj ≤ ‖(p.1 : Euc2) - (p.2.2 : Euc2)‖ ∧
         δ_inj ≤ ‖(p.2.1 : Euc2) - (p.2.2 : Euc2)‖}
  have hKΔΔΔ_cpt : IsCompact K_ΔΔΔ :=
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).norm)).inter
    ((isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm)).inter
     (isClosed_le continuous_const (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm)))).isCompact
  obtain ⟨ε_ΔΔΔ, hεΔΔΔ_pos, hΔΔΔ_spec⟩ := compact_no_triple_const_shift
    (F₁ := fun (u : ClosedD2) (w : Euc2) => S.Δ0.disc.extMap (euc2ProdToEuc4 (u.1, w)))
    (F₂ := fun (v : ClosedD2) (w : Euc2) => S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w)))
    (F₃ := fun (v : ClosedD2) (w : Euc2) => S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w)))
    (S.Δ0.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (S.Δ0.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    (S.Δ0.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
    hKΔΔΔ_cpt (fun p hp ⟨h12, h13⟩ => by
      have hne12 : p.1 ≠ p.2.1 := fun h => by
        have hge : δ_inj ≤ ‖(p.1 : Euc2) - (p.2.1 : Euc2)‖ := hp.1
        rw [h, sub_self, norm_zero] at hge; linarith
      have hne13 : p.1 ≠ p.2.2 := fun h => by
        have hge : δ_inj ≤ ‖(p.1 : Euc2) - (p.2.2 : Euc2)‖ := hp.2.1
        rw [h, sub_self, norm_zero] at hge; linarith
      have hne23 : p.2.1 ≠ p.2.2 := fun h => by
        have hge : δ_inj ≤ ‖(p.2.1 : Euc2) - (p.2.2 : Euc2)‖ := hp.2.2
        rw [h, sub_self, norm_zero] at hge; linarith
      change discCoreMap4D S.Δ0.disc p.1.1 = discCoreMap4D S.Δ0.disc p.2.1.1 at h12
      change discCoreMap4D S.Δ0.disc p.1.1 = discCoreMap4D S.Δ0.disc p.2.2.1 at h13
      rw [discCoreMap4D_eq_core S.Δ0.disc, discCoreMap4D_eq_core S.Δ0.disc] at h12 h13
      exact S.Δ_nt p.1 p.2.1 p.2.2 hne12 hne13 hne23 h12 h13)
  -- Step 3: Pick `t > 0`, `w₁ = (t, 0)`, `w₂ = (-t, 0)`, `ρ = t / 4` below ALL thresholds!
  let ε_all : ℝ := min (min (min ε_FM ε_CM) (min ε_CΔ ε_Δ))
    (min (min (min δ_inj δ₀) (min ε_CCM ε_CCΔ)) (min (min ε_CΔΔ ε_ΔΔΔ) (1 / 2)))
  have hεall_pos : 0 < ε_all :=
    lt_min (lt_min (lt_min hεFM_pos hεCM_pos) (lt_min hεCΔ_pos hεΔ_pos))
      (lt_min (lt_min (lt_min hδinj_pos hδ₀_pos) (lt_min hεCCM_pos hεCCΔ_pos))
        (lt_min (lt_min hεCΔΔ_pos hεΔΔΔ_pos) (by norm_num)))
  let t : ℝ := ε_all / 4
  have ht_pos : 0 < t := by positivity
  let ρ : ℝ := t / 4
  have hρ_pos : 0 < ρ := by positivity
  let w₁ : Euc2 := WithLp.toLp 2 ![t, 0]
  let w₂ : Euc2 := WithLp.toLp 2 ![-t, 0]
  have hw₁_norm : ‖w₁‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [w₁, Real.norm_eq_abs, sq_abs, Real.sqrt_sq ht_pos.le]
  have hw₂_norm : ‖w₂‖ = t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [w₂, Real.norm_eq_abs, sq_abs, Real.sqrt_sq ht_pos.le]
  have hw₁₂_ne : w₁ ≠ w₂ := fun h => by
    have := congrArg (fun v : Euc2 => v 0) h; simp [w₁, w₂] at this; linarith
  have hw_lt : ∀ w ∈ ({w₁, w₂} : Set Euc2), ‖w‖ < ε_all := by
    rintro w (rfl | rfl) <;> [rw [hw₁_norm]; rw [hw₂_norm]] <;> dsimp only [t] <;> linarith
  have hw_plus_ρ : ∀ w ∈ ({w₁, w₂} : Set Euc2), ‖w‖ + ρ ≤ min 1 δ₀ := by
    rintro w (rfl | rfl)
    · rw [hw₁_norm]; refine le_min ?_ ?_
      · have : ε_all ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        dsimp only [t, ρ]; linarith
      · have : ε_all ≤ δ₀ := (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        dsimp only [t, ρ]; linarith
    · rw [hw₂_norm]; refine le_min ?_ ?_
      · have : ε_all ≤ 1 / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        dsimp only [t, ρ]; linarith
      · have : ε_all ≤ δ₀ := (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
        dsimp only [t, ρ]; linarith
  have hw₁_le1 : ‖w₁‖ + ρ ≤ 1 := (hw_plus_ρ w₁ (Or.inl rfl)).trans (min_le_left _ _)
  have hw₂_le1 : ‖w₂‖ + ρ ≤ 1 := (hw_plus_ρ w₂ (Or.inr rfl)).trans (min_le_left _ _)
  have hw₁_leδ₀ : ‖w₁‖ + ρ ≤ δ₀ := (hw_plus_ρ w₁ (Or.inl rfl)).trans (min_le_right _ _)
  have hw₂_leδ₀ : ‖w₂‖ + ρ ≤ δ₀ := (hw_plus_ρ w₂ (Or.inr rfl)).trans (min_le_right _ _)
  have hshift_disj : ∀ (v₁ v₂ : ClosedD2), w₁ + ρ • v₁.1 ≠ w₂ + ρ • v₂.1 := fun v₁ v₂ hEq => by
    have h0 := congrArg (fun v : Euc2 => v 0) hEq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₁, w₂, Matrix.cons_val_zero] at h0
    have hv1 : |v₁.1 0| ≤ 1 := by
      calc |v₁.1 0| = ‖v₁.1 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v₁.1‖ := PiLp.norm_apply_le v₁.1 0
        _ ≤ 1 := mem_closedBall_zero_iff.mp v₁.2
    have hv2 : |v₂.1 0| ≤ 1 := by
      calc |v₂.1 0| = ‖v₂.1 0‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖v₂.1‖ := PiLp.norm_apply_le v₂.1 0
        _ ≤ 1 := mem_closedBall_zero_iff.mp v₂.2
    have hab1 := abs_le.mp hv1; have hab2 := abs_le.mp hv2
    dsimp only [ρ] at h0; nlinarith
  -- Step 4: Build `b₁, b₂`, `Δ₁, Δ₂`, and raw shifted `M₁_s, M₂_s`!
  let b₁ := S.b_m.shiftNormal w₁ ρ hρ_pos hw₁_le1
  let b₂ := S.b_m.shiftNormal w₂ ρ hρ_pos hw₂_le1
  let Δ₁ : SmoothCap4D b₁ := S.Δ0.shiftNormal w₁ ρ hρ_pos hw₁_le1
  let Δ₂ : SmoothCap4D b₂ := S.Δ0.shiftNormal w₂ ρ hρ_pos hw₂_le1
  let M₁_s : SmoothCap4D b₁ := S.M0.shiftNormal w₁ ρ hρ_pos hw₁_le1
  let M₂_s : SmoothCap4D b₂ := S.M0.shiftNormal w₂ ρ hρ_pos hw₂_le1
  -- Extract unique `F_patch ∩ M_a_s` hits `(x_end_a, u_M_a)` via `hstab_FM`, then build `M_a := reparam (radZoom M_a_s)`!
  have hFM_lt (w : Euc2) (hw : w ∈ ({w₁, w₂} : Set Euc2)) : ‖w‖ < ε_FM :=
    lt_of_lt_of_le (hw_lt w hw) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hBuildM : ∀ (w : Euc2) (hw_mem : w ∈ ({w₁, w₂} : Set Euc2)) (hw1 : ‖w‖ + ρ ≤ 1),
      let M_s : SmoothCap4D (S.b_m.shiftNormal w ρ hρ_pos hw1) := S.M0.shiftNormal w ρ hρ_pos hw1
      ∃ (M_a : SmoothCap4D (S.b_m.shiftNormal w ρ hρ_pos hw1)) (x_end_a : ClosedD2)
        (e_u : ClosedD2 ≃ ClosedD2),
        x_end_a.1 ∈ Metric.ball S.x_end r_guard ∧ x_end_a.1 ∈ OpenD2 ∧
        range M_a.disc.framing = range M_s.disc.framing ∧
        M_a.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
          M_s.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
        Injective M_a.disc.framing ∧
        (∀ u : ClosedD2, M_a.disc.core u = M_s.disc.core (e_u u)) ∧
        (∀ (p : StandardHandle), 2 / 3 ≤ ‖(p.1 : Euc2)‖ →
          ∃ v : ClosedD2, r_col < ‖v.1‖ ∧ M_a.disc.framing p = S.M0.disc.framing (shiftNormalHandle w ρ hρ_pos hw1 (v, p.2))) ∧
        discCoreMap4D M_a.disc 0 = discCoreMap4D S.F_patch x_end_a.1 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D M_a.disc) x_end_a.1 0 =
          manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D S.M0.disc) S.x_end 0 ∧
        (∀ u v : ClosedD2, M_a.disc.core u = S.F_patch.core v → (u : Euc2) = 0 ∧ v = x_end_a) ∧
        (∀ (u v : ClosedD2), C.disc.core u = M_a.disc.core v →
          manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M_a.disc) u.1 v.1 =
            manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M_s.disc) u.1 (e_u v).1) := by
    intro w hw_mem hw1 M_s
    obtain ⟨e_FM, he_FM⟩ := hstab_FM 0 w (by simpa using hεFM_pos) (hFM_lt w hw_mem)
    let p0 : {p : ClosedD2 × ClosedD2 | S.F_patch.core p.1 = S.M0.disc.core p.2} :=
      ⟨(⟨S.x_end, ball_subset_closedBall S.x_end_open.1⟩, ⟨0, mem_closedBall_self zero_le_one⟩), by
        change S.F_patch.core _ = S.M0.disc.core _
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact S.M_hit_eq.symm⟩
    let q_FM := e_FM p0
    let x_end_a : ClosedD2 := q_FM.1.1
    let u_M : ClosedD2 := q_FM.1.2
    have hq_dist : dist q_FM.1 p0.1 < r_m := (he_FM p0).1
    have hq_and : dist x_end_a.1 S.x_end < r_m ∧ dist u_M.1 (0 : Euc2) < r_m := by
      simpa [Prod.dist_eq, Subtype.dist_eq, x_end_a, u_M, p0] using hq_dist
    have hx_dist : dist x_end_a.1 S.x_end < r_m := hq_and.1
    have hu_norm : ‖u_M.1‖ < r_m := by simpa [dist_zero_right] using hq_and.2
    have hx_ball : x_end_a.1 ∈ Metric.ball S.x_end r_guard := by
      rw [Metric.mem_ball]; exact lt_of_lt_of_le hx_dist ((min_le_left _ _).trans (min_le_left _ _) |>.trans (by linarith))
    have hx_open : x_end_a.1 ∈ OpenD2 :=
      S.x_end_open.2 (Metric.ball_subset_closedBall (Metric.ball_subset_ball hrg_le hx_ball))
    -- Apply `radZoom ha1` first, then `reparamSmoothCap` moving `radZoomInv2D a u_M` to `0`!
    let M_z : SmoothCap4D (S.b_m.shiftNormal w ρ hρ_pos hw1) := M_s.radZoom ha1
    let u_z : Euc2 := radZoomInv2D a u_M.1
    have hu_dom : (a - 1) * ‖u_M.1‖ ^ 2 < a := by
      have hsq : ‖u_M.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp u_M.2, norm_nonneg u_M.1]
      nlinarith
    have huz_eq : radZoom2D a u_z = u_M.1 := radZoom2D_rightInv ha1 hu_dom
    have huz_lt : ‖u_z‖ < swarmV5FinalM2ShiftMax := by
      have hsq : ‖u_M.1‖ ^ 2 = a * ‖u_z‖ ^ 2 / (1 + (a - 1) * ‖u_z‖ ^ 2) := by
        rw [← huz_eq, radZoom2D_norm_sq ha1 u_z]
      have h1 : ‖u_z‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha1 u_z).mp (huz_eq.symm ▸ mem_closedBall_zero_iff.mp u_M.2)
      have hsq1 : ‖u_z‖ ^ 2 ≤ 1 := by nlinarith [h1, norm_nonneg u_z]
      have hden_le : 1 + (a - 1) * ‖u_z‖ ^ 2 ≤ a := by nlinarith [hsq1, ha1]
      have hden_pos : 0 < 1 + (a - 1) * ‖u_z‖ ^ 2 := radZoom2D_denom_pos ha1 u_z
      have huz_sq_le : ‖u_z‖ ^ 2 ≤ ‖u_M.1‖ ^ 2 := by
        have hmul : a * ‖u_z‖ ^ 2 = ‖u_M.1‖ ^ 2 * (1 + (a - 1) * ‖u_z‖ ^ 2) := by
          rw [hsq, div_mul_cancel₀ _ hden_pos.ne']
        nlinarith [sq_nonneg ‖u_M.1‖, sq_nonneg ‖u_z‖]
      have huz_le_uM : ‖u_z‖ ≤ ‖u_M.1‖ := by nlinarith [norm_nonneg u_z, norm_nonneg u_M.1]
      have hrm_le : r_m ≤ swarmV5FinalM2ShiftMax / (2 * Real.sqrt a + 1) := min_le_right _ _
      have hdiv_le : swarmV5FinalM2ShiftMax / (2 * Real.sqrt a + 1) ≤ swarmV5FinalM2ShiftMax := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ 2 * Real.sqrt a + 1 := by linarith [Real.sqrt_nonneg a]
        nlinarith [swarmV5FinalM2ShiftMax_pos]
      linarith
    let M_a : SmoothCap4D (S.b_m.shiftNormal w ρ hρ_pos hw1) := reparamSmoothCap M_z huz_lt
    -- Domain bijection `e_u : ClosedD2 ≃ ClosedD2` (`u ↦ radZoom2D a (τ_{u_z} u)`):
    let rzEquiv : ClosedD2 ≃ ClosedD2 :=
      { toFun := fun u => ⟨radZoom2D a u.1, mem_closedBall_zero_iff.mpr
          ((radZoom2D_norm_le_one_iff ha1 u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
        invFun := fun v => ⟨radZoomInv2D a v.1, mem_closedBall_zero_iff.mpr
          ((radZoom2D_norm_le_one_iff ha1 _).mp (by
            have hsqv : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
            have hdom : (a - 1) * ‖v.1‖ ^ 2 < a := by nlinarith [hsqv, ha1]
            rw [radZoom2D_rightInv ha1 hdom]; exact mem_closedBall_zero_iff.mp v.2))⟩
        left_inv := fun u => Subtype.ext (radZoom2D_leftInv ha1 u.1)
        right_inv := fun v => Subtype.ext (radZoom2D_rightInv ha1 (by
          have hsqv : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
          nlinarith [hsqv, ha1])) }
    let e_u : ClosedD2 ≃ ClosedD2 := (swarmV5FinalM2ShiftD2Equiv huz_lt).trans rzEquiv
    have hMa_core (u : ClosedD2) : M_a.disc.core u = M_s.disc.core (e_u u) := rfl
    have hMa_cm (u : Euc2) : discCoreMap4D M_a.disc u = discCoreMap4D M_s.disc (radZoom2D a (swarmV5FinalM2Shift2D u_z u)) := by
      change discCoreMap4D (swarmV5FinalM2ReparamDisc M_z.disc huz_lt) u = _
      rw [swarmV5FinalM2ReparamDisc_discCoreMap4D]
      exact (M_s.radZoom_core_props P.orient ha1).1 (swarmV5FinalM2Shift2D u_z u)
    have hMa_rng : range M_a.disc.framing = range M_s.disc.framing :=
      (swarmV5FinalM2ReparamDisc_framing_range M_z.disc huz_lt).trans (M_s.radZoom_range_eq ha1)
    have hMa_open : M_a.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} =
        M_s.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      rw [← M_s.radZoom_open_eq ha1]
      ext y; constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨(swarmV5FinalM2ShiftD2Equiv huz_lt p.1, p.2), ?_, rfl⟩
        change swarmV5FinalM2Shift2D u_z p.1.1 ∈ Metric.ball (0 : Euc2) 1
        rw [mem_ball_zero_iff, swarmV5FinalM2Shift2D_norm_lt_iff huz_lt (by norm_num : (3 / 16 : ℝ) ≤ 1)]
        exact mem_ball_zero_iff.mp hp
      · rintro ⟨p, hp, rfl⟩
        let u' := (swarmV5FinalM2ShiftD2Equiv huz_lt).symm p.1
        refine ⟨(u', p.2), ?_, ?_⟩
        · change u'.1 ∈ Metric.ball (0 : Euc2) 1
          rw [mem_ball_zero_iff, ← swarmV5FinalM2Shift2D_norm_lt_iff huz_lt (by norm_num : (3 / 16 : ℝ) ≤ 1)]
          have h1 : swarmV5FinalM2Shift2D u_z u'.1 = p.1.1 :=
            congrArg Subtype.val ((swarmV5FinalM2ShiftD2Equiv huz_lt).apply_symm_apply p.1)
          rw [h1]; exact mem_ball_zero_iff.mp hp
        · change M_z.disc.framing (swarmV5FinalM2ShiftD2Equiv huz_lt u', p.2) = M_z.disc.framing p
          rw [(swarmV5FinalM2ShiftD2Equiv huz_lt).apply_symm_apply]
    have hMs_inj : Injective M_s.disc.framing := fun p q hEq => by
      rw [S.M0.shiftNormal_framing, S.M0.shiftNormal_framing] at hEq
      exact shiftNormalHandle_inj w ρ hρ_pos hw1 (S.M0_inj hEq)
    have hMa_inj : Injective M_a.disc.framing := fun p q hEq => by
      have h1 : M_s.disc.framing (e_u p.1, p.2) = M_s.disc.framing (e_u q.1, q.2) := hEq
      have h2 := hMs_inj h1
      exact Prod.ext (e_u.injective (Prod.mk.inj h2).1) (Prod.mk.inj h2).2
    have hMa_col : ∀ p : StandardHandle, 2 / 3 ≤ ‖(p.1 : Euc2)‖ →
        ∃ v : ClosedD2, r_col < ‖v.1‖ ∧
          M_a.disc.framing p = S.M0.disc.framing (shiftNormalHandle w ρ hρ_pos hw1 (v, p.2)) := fun p hp => by
      have h18 : (1 / 8 : ℝ) ≤ ‖(p.1 : Euc2)‖ := by linarith
      have h1 : M_a.disc.framing p = M_z.disc.framing p := swarmV5FinalM2ReparamDisc_outer_eq M_z.disc huz_lt p h18
      refine ⟨rzEquiv p.1, radZoom2D_norm_gt_of_ge_half (by linarith) hrcol_hi ha1 ha_ge (by linarith), ?_⟩
      rw [h1]; exact S.M0.shiftNormal_framing w ρ hρ_pos hw1 (rzEquiv p.1, p.2)
    have hMa_hit0 : discCoreMap4D M_a.disc 0 = discCoreMap4D S.F_patch x_end_a.1 := by
      rw [hMa_cm 0, swarmV5FinalM2Shift2D_zero, huz_eq, S.M0.shiftNormal_discCoreMap4D]
      have hqEq : S.F_patch.extMap (euc2ProdToEuc4 (x_end_a.1, 0)) = S.M0.disc.extMap (euc2ProdToEuc4 (u_M.1, w)) := q_FM.2
      exact hqEq.symm
    have hSign_right : ∀ (α : Euc2 → M) (x : Euc2) (v : ClosedD2),
        α x = discCoreMap4D M_a.disc v.1 →
        manifoldTransverseSign4D P.orient α (discCoreMap4D M_a.disc) x v.1 =
          manifoldTransverseSign4D P.orient α (discCoreMap4D M_s.disc) x (e_u v).1 := fun α x v hEq => by
      have h1 := swarmV5FinalM2ReparamDisc_sign_right P.orient M_z.disc huz_lt α x v.1 (by
        simpa [swarmV5FinalM2ReparamDisc_discCoreMap4D, M_a, reparamSmoothCap] using hEq)
      change manifoldTransverseSign4D P.orient α (discCoreMap4D (swarmV5FinalM2ReparamDisc M_z.disc huz_lt)) x v.1 = _
      rw [h1]
      have hcm_z : discCoreMap4D M_z.disc = discCoreMap4D M_s.disc ∘ radZoom2D a :=
        funext (M_s.radZoom_core_props P.orient ha1).1
      rw [hcm_z]
      have hMs_core_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D M_s.disc) :=
        M_s.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hMs_diff : DifferentiableAt ℝ (chartAt Euc4 (α x) ∘ discCoreMap4D M_s.disc)
          (radZoom2D a (swarmV5FinalM2Shift2D u_z v.1)) := by
        let e_x := chartAt Euc4 (α x)
        have hsrc : discCoreMap4D M_s.disc (radZoom2D a (swarmV5FinalM2Shift2D u_z v.1)) ∈ e_x.source := by
          rw [← hMa_cm v.1, ← hEq]; exact mem_chart_source Euc4 _
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e_x.open_source.mem_nhds hsrc)).comp _ hMs_core_sm.contMDiffAt)).differentiableAt (by simp)
      have hdet_pos := det_fderiv_radZoom2D_pos ha1 (swarmV5FinalM2Shift2D u_z v.1)
      rw [manifoldTransverseSign4D_comp_diffeo_right P.orient hMs_diff
        ((contDiff_radZoom2D ha1).differentiable (by simp) _) hdet_pos.ne',
        ite_eq_left hdet_pos, one_mul]
      rfl
    have hMa_sgn : manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D M_a.disc) x_end_a.1 0 =
        manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D S.M0.disc) S.x_end 0 := by
      have h0 := hSign_right (discCoreMap4D S.F_patch) x_end_a.1 ⟨0, mem_closedBall_self zero_le_one⟩ hMa_hit0.symm
      rw [h0]
      have heu0 : (e_u ⟨0, mem_closedBall_self zero_le_one⟩).1 = u_M.1 := by
        change radZoom2D a (swarmV5FinalM2Shift2D u_z 0) = u_M.1
        rw [swarmV5FinalM2Shift2D_zero, huz_eq]
      rw [heu0]
      have hcm_s : discCoreMap4D M_s.disc = fun v => S.M0.disc.extMap (euc2ProdToEuc4 (v, w)) :=
        funext (S.M0.shiftNormal_discCoreMap4D w ρ hρ_pos hw1)
      rw [hcm_s]
      exact (he_FM p0).2
    have hMa_uniq : ∀ u v : ClosedD2, M_a.disc.core u = S.F_patch.core v → (u : Euc2) = 0 ∧ v = x_end_a := by
      intro u v hEq
      have hq' : S.F_patch.extMap (euc2ProdToEuc4 (v.1, 0)) = S.M0.disc.extMap (euc2ProdToEuc4 ((e_u u).1, w)) := by
        change discCoreMap4D S.F_patch v.1 = _
        rw [discCoreMap4D_eq_core S.F_patch v, ← hEq, hMa_core u, S.M0.shiftNormal_core]
      let q' : {p : ClosedD2 × ClosedD2 |
          S.F_patch.extMap (euc2ProdToEuc4 (p.1.1, 0)) = S.M0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))} :=
        ⟨(v, e_u u), hq'⟩
      have hpre : e_FM.symm q' = p0 := by
        obtain ⟨h2, h1⟩ := S.M_hit_uniq (e_FM.symm q').1.2 (e_FM.symm q').1.1 (e_FM.symm q').2.symm
        exact Subtype.ext (Prod.ext (Subtype.ext h1) (Subtype.ext h2))
      have hqq : q' = q_FM := by dsimp only [q_FM]; rw [← hpre, e_FM.apply_symm_apply]
      have hv_eq : v = x_end_a := congrArg (fun z => z.1.1) hqq
      have hu_eq : e_u u = u_M := congrArg (fun z => z.1.2) hqq
      have h0_eq : e_u ⟨0, mem_closedBall_self zero_le_one⟩ = u_M := Subtype.ext (by
        change radZoom2D a (swarmV5FinalM2Shift2D u_z 0) = u_M.1; rw [swarmV5FinalM2Shift2D_zero, huz_eq])
      exact ⟨congrArg Subtype.val (e_u.injective (hu_eq.trans h0_eq.symm)), hv_eq⟩
    exact ⟨M_a, x_end_a, e_u, hx_ball, hx_open, hMa_rng, hMa_open, hMa_inj, hMa_core, hMa_col,
      hMa_hit0, hMa_sgn, hMa_uniq, fun u v hEq => hSign_right (discCoreMap4D C.disc) u.1 v (by
        rw [discCoreMap4D_eq_core C.disc u, discCoreMap4D_eq_core M_a.disc v]; exact hEq)⟩
  obtain ⟨M₁, x_end₁, e_u₁, hx₁_ball, hx₁_open, hM₁_rng, hM₁_open, hM₁_inj, hM₁_core, hM₁_col,
      hM₁_hit0, hM₁_sgn, hM₁_uniq, hM₁_sign_tr⟩ := hBuildM w₁ (Or.inl rfl) hw₁_le1
  obtain ⟨M₂, x_end₂, e_u₂, hx₂_ball, hx₂_open, hM₂_rng, hM₂_open, hM₂_inj, hM₂_core, hM₂_col,
      hM₂_hit0, hM₂_sgn, hM₂_uniq, hM₂_sign_tr⟩ := hBuildM w₂ (Or.inr rfl) hw₂_le1
  -- Cross-disjointness of `(M₁, b₁)` and `(M₂, b₂)` from `(M₂, Δ₂)` and `(M₁, Δ₁)`!
  have hM₁_sub : range M₁.disc.framing ⊆ range S.M0.disc.framing :=
    hM₁_rng.subset.trans (S.M0.shiftNormal_range_sub w₁ ρ hρ_pos hw₁_le1)
  have hM₂_sub : range M₂.disc.framing ⊆ range S.M0.disc.framing :=
    hM₂_rng.subset.trans (S.M0.shiftNormal_range_sub w₂ ρ hρ_pos hw₂_le1)
  have hΔ₁_sub : range Δ₁.disc.framing ⊆ range S.Δ0.disc.framing :=
    S.Δ0.shiftNormal_range_sub w₁ ρ hρ_pos hw₁_le1
  have hΔ₂_sub : range Δ₂.disc.framing ⊆ range S.Δ0.disc.framing :=
    S.Δ0.shiftNormal_range_sub w₂ ρ hρ_pos hw₂_le1
  have hb₁_sub : range b₁.map ⊆ range S.b_m.map := by rintro _ ⟨p, rfl⟩; exact mem_range_self _
  have hb₂_sub : range b₂.map ⊆ range S.b_m.map := by rintro _ ⟨p, rfl⟩; exact mem_range_self _
  have hM₁_disj_M₂ : Disjoint (range M₁.disc.framing) (range M₂.disc.framing) := by
    rw [hM₁_rng, hM₂_rng, disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    rw [S.M0.shiftNormal_framing, S.M0.shiftNormal_framing] at hq
    have hpq := S.M0_inj hq.symm
    exact hshift_disj p.2 q.2 (congrArg Subtype.val (Prod.mk.inj hpq).2)
  have hShift_M_disj_Δ : ∀ (wa wb : Euc2) (hwa : ‖wa‖ + ρ ≤ 1) (hwb : ‖wb‖ + ρ ≤ 1),
      (∀ v₁ v₂ : ClosedD2, wa + ρ • v₁.1 ≠ wb + ρ • v₂.1) →
      Disjoint (range (S.M0.shiftNormal wa ρ hρ_pos hwa).disc.framing)
        (range (S.Δ0.shiftNormal wb ρ hρ_pos hwb).disc.framing) := fun wa wb hwa hwb hsep => by
    rw [disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    rw [S.M0.shiftNormal_framing, S.Δ0.shiftNormal_framing] at hq
    by_cases hp1 : (p.1 : Euc2) ∈ OpenD2
    · by_cases hq1 : (q.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp S.Δ_open_disj_M
          ⟨shiftNormalHandle wb ρ hρ_pos hwb q, hq1, rfl⟩
          ⟨shiftNormalHandle wa ρ hρ_pos hwa p, hp1, hq.symm⟩
      · have hqS : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp (by simpa [OpenD2] using hq1))
        let qb : attachingRegion := ⟨shiftNormalHandle wb ρ hρ_pos hwb q, mem_sphere_zero_iff_norm.mpr hqS⟩
        exact disjoint_left.mp S.M0.open_disj_bdy ⟨shiftNormalHandle wa ρ hρ_pos hwa p, hp1, rfl⟩
          ⟨qb, (hq.symm.trans (S.Δ0.disc.agrees_boundary qb)).symm⟩
    · have hpS : ‖(p.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (not_lt.mp (by simpa [OpenD2] using hp1))
      let pb : attachingRegion := ⟨shiftNormalHandle wa ρ hρ_pos hwa p, mem_sphere_zero_iff_norm.mpr hpS⟩
      by_cases hq1 : (q.1 : Euc2) ∈ OpenD2
      · exact disjoint_left.mp S.Δ0.open_disj_bdy ⟨shiftNormalHandle wb ρ hρ_pos hwb q, hq1, rfl⟩
          ⟨pb, (hq.trans (S.M0.disc.agrees_boundary pb)).symm⟩
      · have hqS : ‖(q.1 : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp (by simpa [OpenD2] using hq1))
        let qb : attachingRegion := ⟨shiftNormalHandle wb ρ hρ_pos hwb q, mem_sphere_zero_iff_norm.mpr hqS⟩
        have hbm := S.b_m.isEmbedding.injective ((S.M0.disc.agrees_boundary pb).symm.trans
          (hq.symm.trans (S.Δ0.disc.agrees_boundary qb)))
        exact hsep p.2 q.2 (congrArg Subtype.val (Prod.mk.inj (congrArg Subtype.val hbm)).2)
  have hM₁_disj_Δ₂ : Disjoint (range M₁.disc.framing) (range Δ₂.disc.framing) := by
    rw [hM₁_rng]; exact hShift_M_disj_Δ w₁ w₂ hw₁_le1 hw₂_le1 hshift_disj
  have hM₂_disj_Δ₁ : Disjoint (range M₂.disc.framing) (range Δ₁.disc.framing) := by
    rw [hM₂_rng]; exact hShift_M_disj_Δ w₂ w₁ hw₂_le1 hw₁_le1 (fun v₁ v₂ h => hshift_disj v₂ v₁ h.symm)
  have hb₁_in_M₁ : range b₁.map ⊆ range M₁.disc.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨p.1, M₁.disc.agrees_boundary p⟩
  have hb₂_in_M₂ : range b₂.map ⊆ range M₂.disc.framing := by
    rintro _ ⟨p, rfl⟩; exact ⟨p.1, M₂.disc.agrees_boundary p⟩
  have hx₁₂_ne : x_end₁ ≠ x_end₂ := fun hEq => by
    have hHit : M₁.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = M₂.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hM₁_hit0, hM₂_hit0, hEq]
    exact disjoint_left.mp hM₁_disj_M₂ (M₁.disc.range_core_subset (mem_range_self _))
      (M₂.disc.range_core_subset ⟨⟨0, mem_closedBall_self zero_le_one⟩, hHit.symm⟩)
  -- `M_a.core w ∈ T6.baseCarrier → w = 0` via `S.M_base_loc` + `hM_a_uniq`!
  have hM₁_base : ∀ w : ClosedD2, M₁.disc.core w ∈ T6.baseCarrier → (w : Euc2) = 0 := fun w hw => by
    have hmem : M₁.disc.core w ∈ range S.M0.disc.framing := hM₁_sub (M₁.disc.range_core_subset (mem_range_self w))
    obtain ⟨p, hp⟩ := hmem
    obtain ⟨u, _, huEq⟩ := S.M_base_loc p (hp.symm ▸ hw)
    exact (hM₁_uniq w u (hp.symm.trans huEq.symm)).1
  have hM₂_base : ∀ w : ClosedD2, M₂.disc.core w ∈ T6.baseCarrier → (w : Euc2) = 0 := fun w hw => by
    have hmem : M₂.disc.core w ∈ range S.M0.disc.framing := hM₂_sub (M₂.disc.range_core_subset (mem_range_self w))
    obtain ⟨p, hp⟩ := hmem
    obtain ⟨u, _, huEq⟩ := S.M_base_loc p (hp.symm ▸ hw)
    exact (hM₂_uniq w u (hp.symm.trans huEq.symm)).1
  -- Collar & boundary disjointness from `range C.disc.core ∪ T6.baseCarrier`!
  have hCol_disj (M_a : SmoothCap4D (S.b_m.shiftNormal w₁ ρ hρ_pos hw₁_le1))
      (hMa_c : ∀ p : StandardHandle, 2 / 3 ≤ ‖(p.1 : Euc2)‖ →
        ∃ v : ClosedD2, r_col < ‖v.1‖ ∧ M_a.disc.framing p = S.M0.disc.framing (shiftNormalHandle w₁ ρ hρ_pos hw₁_le1 (v, p.2))) :
      Disjoint (M_a.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (range C.disc.core ∪ T6.baseCarrier) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (⟨u, huEq⟩ | hbase)
    · obtain ⟨v, hv_gt, hpEq⟩ := hMa_c p hp
      have hwn : ‖w₁ + ρ • p.2.1‖ ≤ δ₀ := by
        calc ‖w₁ + ρ • p.2.1‖ ≤ ‖w₁‖ + ρ * ‖p.2.1‖ := by
              simpa [norm_smul, Real.norm_of_nonneg hρ_pos.le] using norm_add_le w₁ (ρ • p.2.1)
          _ ≤ ‖w₁‖ + ρ := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
          _ ≤ δ₀ := hw₁_leδ₀
      exact (hC_disj_col u v (w₁ + ρ • p.2.1) hwn hv_gt.le).1
        (huEq.trans (hpEq.trans (S.M0.disc.extMap_eq _).symm))
    · obtain ⟨v, hv_gt, hpEq⟩ := hMa_c p hp
      exact disjoint_left.mp S.M_col_disj_base
        ⟨shiftNormalHandle w₁ ρ hρ_pos hw₁_le1 (v, p.2), hrcol_lo.trans hv_gt.le, hpEq.symm⟩ hbase
  have hCol_disj₂ : Disjoint (M₂.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (range C.disc.core ∪ T6.baseCarrier) := by
    rw [disjoint_left]; rintro _ ⟨p, hp, rfl⟩ (⟨u, huEq⟩ | hbase)
    · obtain ⟨v, hv_gt, hpEq⟩ := hM₂_col p hp
      have hwn : ‖w₂ + ρ • p.2.1‖ ≤ δ₀ := by
        calc ‖w₂ + ρ • p.2.1‖ ≤ ‖w₂‖ + ρ * ‖p.2.1‖ := by
              simpa [norm_smul, Real.norm_of_nonneg hρ_pos.le] using norm_add_le w₂ (ρ • p.2.1)
          _ ≤ ‖w₂‖ + ρ := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
          _ ≤ δ₀ := hw₂_leδ₀
      exact (hC_disj_col u v (w₂ + ρ • p.2.1) hwn hv_gt.le).1
        (huEq.trans (hpEq.trans (S.M0.disc.extMap_eq _).symm))
    · obtain ⟨v, hv_gt, hpEq⟩ := hM₂_col p hp
      exact disjoint_left.mp S.M_col_disj_base
        ⟨shiftNormalHandle w₂ ρ hρ_pos hw₂_le1 (v, p.2), hrcol_lo.trans hv_gt.le, hpEq.symm⟩ hbase
  have hb₁_disj_CT : Disjoint (range b₁.map) (range C.disc.core ∪ T6.baseCarrier) :=
    (hCol_disj M₁ hM₁_col).mono_left (by
      rintro _ ⟨p, rfl⟩
      exact ⟨p.1, by change 2 / 3 ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num, M₁.disc.agrees_boundary p⟩)
  have hb₂_disj_CT : Disjoint (range b₂.map) (range C.disc.core ∪ T6.baseCarrier) :=
    hCol_disj₂.mono_left (by
      rintro _ ⟨p, rfl⟩
      exact ⟨p.1, by change 2 / 3 ≤ ‖(p.1.1 : Euc2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num, M₂.disc.agrees_boundary p⟩)
  -- Step 5: Invoke all stability bijections for `Δ₁, Δ₂`, `C ∩ M₁/M₂`, `C ∩ Δ₁/Δ₂`, `Δ₁ ∩ Δ₂`!
  have hw₁_Δ : ‖w₁‖ < ε_Δ := lt_of_lt_of_le (hw_lt w₁ (Or.inl rfl)) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hw₂_Δ : ‖w₂‖ < ε_Δ := lt_of_lt_of_le (hw_lt w₂ (Or.inr rfl)) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨e_Δ1, he_Δ1⟩ := hstab_Δself w₁ hw₁_Δ
  obtain ⟨e_Δ2, he_Δ2⟩ := hstab_Δself w₂ hw₂_Δ
  obtain ⟨e_Δ12, he_Δ12⟩ := hstab_Δcross w₁ w₂ hw₁_Δ hw₂_Δ hw₁₂_ne
  have hΔ_props : ∀ (w : Euc2) (hw1 : ‖w‖ + ρ ≤ 1) (hw_lt_all : ‖w‖ < ε_all)
      (e_d : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ S.Δ0.disc.core p.1 = S.Δ0.disc.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          S.Δ0.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))}),
      (∀ p, manifoldTransverseSign4D P.orient
          (fun u => S.Δ0.disc.extMap (euc2ProdToEuc4 (u, w)))
          (fun v => S.Δ0.disc.extMap (euc2ProdToEuc4 (v, w))) (e_d p).1.1.1 (e_d p).1.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D S.Δ0.disc) (discCoreMap4D S.Δ0.disc) p.1.1.1 p.1.2.1) →
      let Δ_a := S.Δ0.shiftNormal w ρ hρ_pos hw1
      (∀ u v : ClosedD2, u ≠ v → Δ_a.disc.core u = Δ_a.disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D Δ_a.disc) (discCoreMap4D Δ_a.disc) u.1 v.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ_a.disc.core p.1 = Δ_a.disc.core p.2}.Finite ∧
      (∀ u v z : ClosedD2, u ≠ v → u ≠ z → v ≠ z → Δ_a.disc.core u = Δ_a.disc.core v → Δ_a.disc.core u ≠ Δ_a.disc.core z) ∧
      discSelfInterSignSum P.orient Δ_a.disc = 0 := by
    intro w hw1 hw_lt_all e_d he_d Δ_a
    have hcm_eq : discCoreMap4D Δ_a.disc = fun u => S.Δ0.disc.extMap (euc2ProdToEuc4 (u, w)) :=
      funext (S.Δ0.shiftNormal_discCoreMap4D w ρ hρ_pos hw1)
    have hset_eq : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ_a.disc.core p.1 = Δ_a.disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          S.Δ0.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))} := by
      ext p; simp only [mem_ofPred_eq, Δ_a, S.Δ0.shiftNormal_core]
    have hfin_a : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Δ_a.disc.core p.1 = Δ_a.disc.core p.2}.Finite := by
      rw [hset_eq]; have : Finite _ := hΔ_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_d)
    have htr_a : ∀ u v : ClosedD2, u ≠ v → Δ_a.disc.core u = Δ_a.disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D Δ_a.disc) (discCoreMap4D Δ_a.disc) u.1 v.1 ≠ 0 := by
      intro u v hne hEq
      have hEq' : S.Δ0.disc.extMap (euc2ProdToEuc4 (u.1, w)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w)) := by
        simpa [Δ_a, S.Δ0.shiftNormal_core] using hEq
      let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          S.Δ0.disc.extMap (euc2ProdToEuc4 (p.1.1, w)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))} := ⟨(u, v), hne, hEq'⟩
      have h1 := he_d (e_d.symm q); rw [e_d.apply_symm_apply] at h1
      rw [hcm_eq, h1]; exact S.Δ_sign _ _ (e_d.symm q).2.1 (e_d.symm q).2.2
    have hnt_a : ∀ u v z : ClosedD2, u ≠ v → u ≠ z → v ≠ z →
        Δ_a.disc.core u = Δ_a.disc.core v → Δ_a.disc.core u ≠ Δ_a.disc.core z := by
      intro u v z huv huz hvz h12 h13
      rw [S.Δ0.shiftNormal_core, S.Δ0.shiftNormal_core] at h12 h13
      have hw_inj : ‖w‖ < δ_inj := lt_of_lt_of_le hw_lt_all ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      have hsep (a b : ClosedD2) (hab : a ≠ b) (hE : S.Δ0.disc.extMap (euc2ProdToEuc4 (a.1, w)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (b.1, w))) :
          δ_inj ≤ ‖a.1 - b.1‖ := by
        by_contra hlt; exact hab (hUnif_Δ a b w w (not_le.mp hlt) hw_inj hw_inj hE).1
      have hw_tri : ‖w‖ < ε_ΔΔΔ := lt_of_lt_of_le hw_lt_all ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
      exact hΔΔΔ_spec (u, v, z) ⟨hsep u v huv h12, hsep u z huz h13, hsep v z hvz (h12.symm.trans h13)⟩ w w w hw_tri hw_tri hw_tri ⟨h12, h13⟩
    have hbal_a : discSelfInterSignSum P.orient Δ_a.disc = 0 := by
      rw [← S.Δ_bal]
      apply uniDrv_discSelfInterSignSum_eq_of_orderedSum_eq P.orient Δ_a.disc S.Δ0.disc
      rw [uniDrv_orderedDPSum_eq_closedD2 P.orient Δ_a.disc, uniDrv_orderedDPSum_eq_closedD2 P.orient S.Δ0.disc]
      have hsum := uniDrv_sum_eq_of_equiv
        (f := fun p : ClosedD2 × ClosedD2 =>
          manifoldTransverseSign4D P.orient (discCoreMap4D S.Δ0.disc) (discCoreMap4D S.Δ0.disc) p.1.1 p.2.1)
        (g := fun q : ClosedD2 × ClosedD2 =>
          manifoldTransverseSign4D P.orient (fun u => S.Δ0.disc.extMap (euc2ProdToEuc4 (u, w)))
            (fun v => S.Δ0.disc.extMap (euc2ProdToEuc4 (v, w))) q.1.1 q.2.1)
        e_d he_d
      simpa only [hset_eq, hcm_eq] using hsum
    exact ⟨htr_a, hfin_a, hnt_a, hbal_a⟩
  obtain ⟨hΔ₁_tr, hΔ₁_fin, hΔ₁_nt, hΔ₁_bal⟩ := hΔ_props w₁ hw₁_le1 (hw_lt w₁ (Or.inl rfl)) e_Δ1 (fun p => (he_Δ1 p).2)
  obtain ⟨hΔ₂_tr, hΔ₂_fin, hΔ₂_nt, hΔ₂_bal⟩ := hΔ_props w₂ hw₂_le1 (hw_lt w₂ (Or.inr rfl)) e_Δ2 (fun p => (he_Δ2 p).2)
  -- `Δ₁ ∩ Δ₂` transversality, finiteness, and `Δ₁ · Δ₂ = 0`!
  have hΔ₁_cm : discCoreMap4D Δ₁.disc = fun u => S.Δ0.disc.extMap (euc2ProdToEuc4 (u, w₁)) :=
    funext (S.Δ0.shiftNormal_discCoreMap4D w₁ ρ hρ_pos hw₁_le1)
  have hΔ₂_cm : discCoreMap4D Δ₂.disc = fun v => S.Δ0.disc.extMap (euc2ProdToEuc4 (v, w₂)) :=
    funext (S.Δ0.shiftNormal_discCoreMap4D w₂ ρ hρ_pos hw₂_le1)
  have hΔ₁₂_set : {p : ClosedD2 × ClosedD2 | Δ₁.disc.core p.1 = Δ₂.disc.core p.2} =
      {p : ClosedD2 × ClosedD2 | S.Δ0.disc.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w₂))} := by
    ext p; simp only [mem_ofPred_eq, Δ₁, Δ₂, S.Δ0.shiftNormal_core]
  have hΔ₁₂_fin : {p : ClosedD2 × ClosedD2 | Δ₁.disc.core p.1 = Δ₂.disc.core p.2}.Finite := by
    rw [hΔ₁₂_set]; have : Finite _ := hΔ_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_Δ12)
  have hΔ₁₂_tr : ∀ u v : ClosedD2, Δ₁.disc.core u = Δ₂.disc.core v →
      ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D Δ₁.disc) (discCoreMap4D Δ₂.disc) u.1 v.1 ≠ 0 := by
    intro u v hEq
    have hEq' : S.Δ0.disc.extMap (euc2ProdToEuc4 (u.1, w₁)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (v.1, w₂)) := by
      simpa [Δ₁, Δ₂, S.Δ0.shiftNormal_core] using hEq
    have hu1 : ‖u.1‖ < 1 := by
      by_contra hge
      have h1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
      let pu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact disjoint_left.mp hM₁_disj_Δ₂ (hb₁_in_M₁ ⟨pu, (Δ₁.disc.agrees_boundary pu).symm⟩)
        (Δ₂.disc.range_core_subset (hEq ▸ mem_range_self v))
    have hv1 : ‖v.1‖ < 1 := by
      by_contra hge
      have h1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
      let pv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact disjoint_left.mp hM₂_disj_Δ₁ (hb₂_in_M₂ ⟨pv, (Δ₂.disc.agrees_boundary pv).symm⟩)
        (Δ₁.disc.range_core_subset (hEq.symm ▸ mem_range_self u))
    let q : {p : ClosedD2 × ClosedD2 |
        S.Δ0.disc.extMap (euc2ProdToEuc4 (p.1.1, w₁)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w₂))} := ⟨(u, v), hEq'⟩
    have h1 := (he_Δ12 (e_Δ12.symm q)).2; rw [e_Δ12.apply_symm_apply] at h1
    refine ⟨hu1, hv1, ?_⟩
    rw [hΔ₁_cm, hΔ₂_cm, h1]; exact S.Δ_sign _ _ (e_Δ12.symm q).2.1 (e_Δ12.symm q).2.2
  have hΔ₁₂_sum : uniDrvDiscDiscSum4D P.orient Δ₁.disc Δ₂.disc = 0 := by
    unfold uniDrvDiscDiscSum4D
    have hsum := uniDrv_sum_eq_of_equiv
      (f := fun p : ClosedD2 × ClosedD2 =>
        manifoldTransverseSign4D P.orient (discCoreMap4D S.Δ0.disc) (discCoreMap4D S.Δ0.disc) p.1.1 p.2.1)
      (g := fun q : ClosedD2 × ClosedD2 =>
        manifoldTransverseSign4D P.orient (fun u => S.Δ0.disc.extMap (euc2ProdToEuc4 (u, w₁)))
          (fun v => S.Δ0.disc.extMap (euc2ProdToEuc4 (v, w₂))) q.1.1 q.2.1)
      e_Δ12 (fun p => (he_Δ12 p).2)
    have h0 : uniDrvOrderedDPSum4D P.orient S.Δ0.disc = 0 := by
      rw [uniDrv_orderedDPSum_eq_two_mul_signSum, S.Δ_bal, mul_zero]
    rw [uniDrv_orderedDPSum_eq_closedD2] at h0
    simpa only [hΔ₁₂_set, hΔ₁_cm, hΔ₂_cm] using hsum.trans h0
  -- `C ∩ M₁` & `C ∩ M₂` stability + equality of sums!
  have hCM_lt (w : Euc2) (hw : w ∈ ({w₁, w₂} : Set Euc2)) : ‖w‖ < ε_CM :=
    lt_of_lt_of_le (hw_lt w hw) ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨e_CM1, he_CM1⟩ := hstab_CM 0 w₁ (by simpa using hεCM_pos) (hCM_lt w₁ (Or.inl rfl))
  obtain ⟨e_CM2, he_CM2⟩ := hstab_CM 0 w₂ (by simpa using hεCM_pos) (hCM_lt w₂ (Or.inr rfl))
  have hCM_props : ∀ (w : Euc2) (hw1 : ‖w‖ + ρ ≤ 1)
      (M_a : SmoothCap4D (S.b_m.shiftNormal w ρ hρ_pos hw1)) (e_u : ClosedD2 ≃ ClosedD2)
      (hMa_core : ∀ u, M_a.disc.core u = (S.M0.shiftNormal w ρ hρ_pos hw1).disc.core (e_u u))
      (hMa_sgn : ∀ u v, C.disc.core u = M_a.disc.core v →
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M_a.disc) u.1 v.1 =
          manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D (S.M0.shiftNormal w ρ hρ_pos hw1).disc) u.1 (e_u v).1)
      (hMa_col : Disjoint (M_a.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) (range C.disc.core ∪ T6.baseCarrier))
      (hMa_sub : range M_a.disc.framing ⊆ range S.M0.disc.framing)
      (e_cm : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = S.M0.disc.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | C.disc.extMap (euc2ProdToEuc4 (p.1.1, 0)) = S.M0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))}),
      (∀ p, manifoldTransverseSign4D P.orient (fun u => C.disc.extMap (euc2ProdToEuc4 (u, 0)))
          (fun v => S.M0.disc.extMap (euc2ProdToEuc4 (v, w))) (e_cm p).1.1.1 (e_cm p).1.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D S.M0.disc) p.1.1.1 p.1.2.1) →
      {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = M_a.disc.core p.2}.Finite ∧
      (∀ u v : ClosedD2, C.disc.core u = M_a.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 2 / 3 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M_a.disc) u.1 v.1 ≠ 0) ∧
      uniDrvDiscDiscSum4D P.orient C.disc M_a.disc = uniDrvDiscDiscSum4D P.orient C.disc S.M0.disc := by
    intro w hw1 M_a e_u hMa_core hMa_sgn hMa_col hMa_sub e_cm he_cm
    let e_reparam : {p : ClosedD2 × ClosedD2 | C.disc.extMap (euc2ProdToEuc4 (p.1.1, 0)) = S.M0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))} ≃
        {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = M_a.disc.core p.2} :=
      { toFun := fun q => ⟨(q.1.1, e_u.symm q.1.2), by
          change C.disc.core q.1.1 = M_a.disc.core (e_u.symm q.1.2)
          rw [hMa_core, e_u.apply_symm_apply, S.M0.shiftNormal_core, ← discCoreMap4D_eq_core C.disc q.1.1]; exact q.2⟩
        invFun := fun q => ⟨(q.1.1, e_u q.1.2), by
          change discCoreMap4D C.disc q.1.1.1 = _; rw [discCoreMap4D_eq_core C.disc q.1.1, q.2, hMa_core, S.M0.shiftNormal_core]⟩
        left_inv := fun q => Subtype.ext (Prod.ext rfl (e_u.apply_symm_apply q.1.2))
        right_inv := fun q => Subtype.ext (Prod.ext rfl (e_u.symm_apply_apply q.1.2)) }
    let e_tot := e_cm.trans e_reparam
    have hCM0_fin : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = S.M0.disc.core p.2}.Finite :=
      (p1bStep3_uniDrv_constShift_stability_disc P.orient C.disc S.M0.disc hCM_int hC_M_tr zero_lt_one).1
    have hfin_a : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = M_a.disc.core p.2}.Finite := by
      have : Finite _ := hCM0_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_tot)
    have hSign_tot : ∀ p, manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M_a.disc)
        (e_tot p).1.1.1 (e_tot p).1.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D S.M0.disc) p.1.1.1 p.1.2.1 := fun p => by
      rw [hMa_sgn (e_tot p).1.1 (e_tot p).1.2 (e_tot p).2]
      have h1 : e_u (e_tot p).1.2 = (e_cm p).1.2 := e_u.apply_symm_apply _
      rw [h1]
      have hcm_s : discCoreMap4D (S.M0.shiftNormal w ρ hρ_pos hw1).disc =
          fun v => S.M0.disc.extMap (euc2ProdToEuc4 (v, w)) := funext (S.M0.shiftNormal_discCoreMap4D w ρ hρ_pos hw1)
      rw [hcm_s]; exact he_cm p
    have htr_a : ∀ u v : ClosedD2, C.disc.core u = M_a.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 2 / 3 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D M_a.disc) u.1 v.1 ≠ 0 := by
      intro u v hEq
      have hu1 : ‖u.1‖ < 1 := by
        by_contra hge
        have h1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
        let pu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
        exact disjoint_left.mp hC_bdy_disj_S ⟨pu, (C.disc.agrees_boundary pu).symm⟩
          (Or.inl (Or.inl (Or.inr (hMa_sub (M_a.disc.range_core_subset (hEq ▸ mem_range_self v))))))
      have hv23 : ‖v.1‖ < 2 / 3 := by
        by_contra hge
        exact disjoint_left.mp hMa_col ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), not_lt.mp hge, rfl⟩
          (Or.inl ⟨u, hEq⟩)
      let q : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = M_a.disc.core p.2} := ⟨(u, v), hEq⟩
      have h1 := hSign_tot (e_tot.symm q); rw [e_tot.apply_symm_apply] at h1
      exact ⟨hu1, hv23, h1.symm ▸ hC_M_tr _ _ (e_tot.symm q).2⟩
    exact ⟨hfin_a, htr_a, uniDrv_sum_eq_of_equiv e_tot hSign_tot⟩
  obtain ⟨hCM₁_fin, hCM₁_tr, hCM₁_sum⟩ := hCM_props w₁ hw₁_le1 M₁ e_u₁ hM₁_core hM₁_sign_tr (hCol_disj M₁ hM₁_col) hM₁_sub e_CM1 (fun p => (he_CM1 p).2)
  obtain ⟨hCM₂_fin, hCM₂_tr, hCM₂_sum⟩ := hCM_props w₂ hw₂_le1 M₂ e_u₂ hM₂_core hM₂_sign_tr hCol_disj₂ hM₂_sub e_CM2 (fun p => (he_CM2 p).2)
  -- `C ∩ Δ₁` & `C ∩ Δ₂` stability + equality of sums!
  have hCΔ_lt (w : Euc2) (hw : w ∈ ({w₁, w₂} : Set Euc2)) : ‖w‖ < ε_CΔ :=
    lt_of_lt_of_le (hw_lt w hw) ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨e_CΔ1, he_CΔ1⟩ := hstab_CΔ 0 w₁ (by simpa using hεCΔ_pos) (hCΔ_lt w₁ (Or.inl rfl))
  obtain ⟨e_CΔ2, he_CΔ2⟩ := hstab_CΔ 0 w₂ (by simpa using hεCΔ_pos) (hCΔ_lt w₂ (Or.inr rfl))
  have hCΔ_props : ∀ (w : Euc2) (hw1 : ‖w‖ + ρ ≤ 1) (hw_δ₀ : ‖w‖ + ρ ≤ δ₀)
      (e_cd : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = S.Δ0.disc.core p.2} ≃
        {p : ClosedD2 × ClosedD2 | C.disc.extMap (euc2ProdToEuc4 (p.1.1, 0)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))}),
      (∀ p, manifoldTransverseSign4D P.orient (fun u => C.disc.extMap (euc2ProdToEuc4 (u, 0)))
          (fun v => S.Δ0.disc.extMap (euc2ProdToEuc4 (v, w))) (e_cd p).1.1.1 (e_cd p).1.2.1 =
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D S.Δ0.disc) p.1.1.1 p.1.2.1) →
      let Δ_a := S.Δ0.shiftNormal w ρ hρ_pos hw1
      {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = Δ_a.disc.core p.2}.Finite ∧
      (∀ u v : ClosedD2, C.disc.core u = Δ_a.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D Δ_a.disc) u.1 v.1 ≠ 0) ∧
      uniDrvDiscDiscSum4D P.orient C.disc Δ_a.disc = uniDrvDiscDiscSum4D P.orient C.disc S.Δ0.disc := by
    intro w hw1 hw_δ₀ e_cd he_cd Δ_a
    have hset : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = Δ_a.disc.core p.2} =
        {p : ClosedD2 × ClosedD2 | C.disc.extMap (euc2ProdToEuc4 (p.1.1, 0)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))} := by
      ext p; simp only [mem_ofPred_eq, Δ_a, S.Δ0.shiftNormal_core]
      change C.disc.core p.1 = _ ↔ discCoreMap4D C.disc p.1.1 = _
      rw [discCoreMap4D_eq_core]
    have hcm : discCoreMap4D Δ_a.disc = fun v => S.Δ0.disc.extMap (euc2ProdToEuc4 (v, w)) :=
      funext (S.Δ0.shiftNormal_discCoreMap4D w ρ hρ_pos hw1)
    have hCΔ0_fin : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = S.Δ0.disc.core p.2}.Finite :=
      (p1bStep3_uniDrv_constShift_stability_disc P.orient C.disc S.Δ0.disc hCΔ_int hC_Δ_tr zero_lt_one).1
    have hfin_a : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = Δ_a.disc.core p.2}.Finite := by
      rw [hset]; have : Finite _ := hCΔ0_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_cd)
    have htr_a : ∀ u v : ClosedD2, C.disc.core u = Δ_a.disc.core v →
        ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D Δ_a.disc) u.1 v.1 ≠ 0 := by
      intro u v hEq
      have hu1 : ‖u.1‖ < 1 := by
        by_contra hge
        have h1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hge)
        let pu : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
        exact disjoint_left.mp hC_bdy_disj_S ⟨pu, (C.disc.agrees_boundary pu).symm⟩
          (Or.inl (Or.inl (Or.inl (S.Δ0.shiftNormal_range_sub w ρ hρ_pos hw1 (Δ_a.disc.range_core_subset (hEq ▸ mem_range_self v))))))
      have hv1 : ‖v.1‖ < 1 := by
        by_contra hge
        have hv_ge : r_col ≤ ‖v.1‖ := le_trans hrcol_hi.le (not_lt.mp hge)
        exact (hC_disj_col u v w (by linarith) hv_ge).2 (hEq.trans (S.Δ0.shiftNormal_core w ρ hρ_pos hw1 v))
      let q : {p : ClosedD2 × ClosedD2 |
          C.disc.extMap (euc2ProdToEuc4 (p.1.1, 0)) = S.Δ0.disc.extMap (euc2ProdToEuc4 (p.2.1, w))} :=
        ⟨(u, v), by change discCoreMap4D C.disc u.1 = _; rw [discCoreMap4D_eq_core C.disc u, hEq, S.Δ0.shiftNormal_core]⟩
      have h1 := he_cd (e_cd.symm q); rw [e_cd.apply_symm_apply] at h1
      refine ⟨hu1, hv1, ?_⟩
      rw [hcm]; exact h1.symm ▸ hC_Δ_tr _ _ (e_cd.symm q).2
    have hsum : uniDrvDiscDiscSum4D P.orient C.disc Δ_a.disc = uniDrvDiscDiscSum4D P.orient C.disc S.Δ0.disc := by
      unfold uniDrvDiscDiscSum4D
      have hs := uniDrv_sum_eq_of_equiv
        (f := fun p : ClosedD2 × ClosedD2 =>
          manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D S.Δ0.disc) p.1.1 p.2.1)
        (g := fun q : ClosedD2 × ClosedD2 =>
          manifoldTransverseSign4D P.orient (fun u => C.disc.extMap (euc2ProdToEuc4 (u, 0)))
            (fun v => S.Δ0.disc.extMap (euc2ProdToEuc4 (v, w))) q.1.1 q.2.1)
        e_cd he_cd
      have hC_cm : discCoreMap4D C.disc = fun u => C.disc.extMap (euc2ProdToEuc4 (u, 0)) := rfl
      simpa only [hset, hcm, hC_cm] using hs
    exact ⟨hfin_a, htr_a, hsum⟩
  obtain ⟨hCΔ₁_fin, hCΔ₁_tr, hCΔ₁_sum⟩ := hCΔ_props w₁ hw₁_le1 hw₁_leδ₀ e_CΔ1 (fun p => (he_CΔ1 p).2)
  obtain ⟨hCΔ₂_fin, hCΔ₂_tr, hCΔ₂_sum⟩ := hCΔ_props w₂ hw₂_le1 hw₂_leδ₀ e_CΔ2 (fun p => (he_CΔ2 p).2)
  -- Step 6: Package all triple-free conditions (all follow in 3 lines from `hCCM_spec`, `hCCΔ_spec`, `hCΔΔ_spec`, `hΔΔΔ_spec`, `hUnif_Δ`)!
  have hw_inj (w : Euc2) (hw : w ∈ ({w₁, w₂} : Set Euc2)) : ‖w‖ < δ_inj :=
    lt_of_lt_of_le (hw_lt w hw) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hw_CΔΔ (w : Euc2) (hw : w ∈ ({w₁, w₂} : Set Euc2)) : ‖w‖ < ε_CΔΔ :=
    lt_of_lt_of_le (hw_lt w hw) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have hw_ΔΔΔ (w : Euc2) (hw : w ∈ ({w₁, w₂} : Set Euc2)) : ‖w‖ < ε_ΔΔΔ :=
    lt_of_lt_of_le (hw_lt w hw) ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  refine ⟨b₁, b₂, M₁, Δ₁, M₂, Δ₂, x_end₁, x_end₂,
    hx₁₂_ne, hx₁_ball, hx₂_ball, hx₁_open, hx₂_open,
    hb₁_sub, hb₂_sub, hM₁_sub, hM₂_sub, hΔ₁_sub, hΔ₂_sub,
    hM₁_inj, hM₂_inj,
    S.Δ_open_disj_M.mono (S.Δ0.shiftNormal_open_sub w₁ ρ hρ_pos hw₁_le1)
      (hM₁_open.subset.trans (S.M0.shiftNormal_open_sub w₁ ρ hρ_pos hw₁_le1)),
    S.Δ_open_disj_M.mono (S.Δ0.shiftNormal_open_sub w₂ ρ hρ_pos hw₂_le1)
      (hM₂_open.subset.trans (S.M0.shiftNormal_open_sub w₂ ρ hρ_pos hw₂_le1)),
    hΔ₁_tr, hΔ₁_fin, hΔ₁_nt, hΔ₁_bal, hΔ₂_tr, hΔ₂_fin, hΔ₂_nt, hΔ₂_bal,
    hM₁_hit0, hM₂_hit0, hM₁_sgn, hM₂_sgn, hM₁_uniq, hM₂_uniq, hM₁_base, hM₂_base,
    S.Δ_clV_disj_base.mono_left (hΔ₁_sub.trans subset_union_left),
    S.Δ_clV_disj_base.mono_left (hΔ₂_sub.trans subset_union_left),
    hCol_disj M₁ hM₁_col, hCol_disj₂, hb₁_disj_CT, hb₂_disj_CT,
    Disjoint.union_right hM₁_disj_M₂ hM₁_disj_Δ₂,
    Disjoint.union_right hM₁_disj_M₂.symm hM₂_disj_Δ₁,
    (Disjoint.union_right hM₁_disj_M₂ hM₁_disj_Δ₂).mono_left hb₁_in_M₁,
    (Disjoint.union_right hM₁_disj_M₂.symm hM₂_disj_Δ₁).mono_left hb₂_in_M₂,
    hCM₁_sum.trans hCM₂_sum.symm, hCΔ₁_sum.trans hCΔ₂_sum.symm, hΔ₁₂_sum,
    hCM₁_tr, hCM₂_tr, hCΔ₁_tr, hCΔ₂_tr, hΔ₁₂_tr,
    hCM₁_fin, hCM₂_fin, hCΔ₁_fin, hCΔ₂_fin, hΔ₁₂_fin,
    fun u₁ u₂ v hne hEq => ⟨
      by rw [hM₁_core v, S.M0.shiftNormal_core]; exact hCCM_spec w₁
          (lt_of_lt_of_le (hw_lt w₁ (Or.inl rfl)) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
          u₁ u₂ (e_u₁ v) hne hEq,
      by rw [hM₂_core v, S.M0.shiftNormal_core]; exact hCCM_spec w₂
          (lt_of_lt_of_le (hw_lt w₂ (Or.inr rfl)) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
          u₁ u₂ (e_u₂ v) hne hEq,
      by rw [S.Δ0.shiftNormal_core]; exact hCCΔ_spec w₁
          (lt_of_lt_of_le (hw_lt w₁ (Or.inl rfl)) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
          u₁ u₂ v hne hEq,
      by rw [S.Δ0.shiftNormal_core]; exact hCCΔ_spec w₂
          (lt_of_lt_of_le (hw_lt w₂ (Or.inr rfl)) ((min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
          u₁ u₂ v hne hEq⟩,
    fun u v₁ v₂ hne h12 hC => by
      rw [S.Δ0.shiftNormal_core, S.Δ0.shiftNormal_core] at h12
      rw [S.Δ0.shiftNormal_core] at hC
      have hsep : δ_inj ≤ ‖v₁.1 - v₂.1‖ := by
        by_contra hlt; exact hne (hUnif_Δ v₁ v₂ w₁ w₁ (not_le.mp hlt) (hw_inj w₁ (Or.inl rfl)) (hw_inj w₁ (Or.inl rfl)) h12).1
      exact hCΔΔ_spec (u, v₁, v₂) hsep 0 w₁ w₁ (by simpa using hεCΔΔ_pos) (hw_CΔΔ w₁ (Or.inl rfl)) (hw_CΔΔ w₁ (Or.inl rfl))
        ⟨hC, hC.trans h12⟩,
    fun u v₁ v₂ hne h12 hC => by
      rw [S.Δ0.shiftNormal_core, S.Δ0.shiftNormal_core] at h12
      rw [S.Δ0.shiftNormal_core] at hC
      have hsep : δ_inj ≤ ‖v₁.1 - v₂.1‖ := by
        by_contra hlt; exact hne (hUnif_Δ v₁ v₂ w₂ w₂ (not_le.mp hlt) (hw_inj w₂ (Or.inr rfl)) (hw_inj w₂ (Or.inr rfl)) h12).1
      exact hCΔΔ_spec (u, v₁, v₂) hsep 0 w₂ w₂ (by simpa using hεCΔΔ_pos) (hw_CΔΔ w₂ (Or.inr rfl)) (hw_CΔΔ w₂ (Or.inr rfl))
        ⟨hC, hC.trans h12⟩,
    fun u v₁ v₂ h12 hC => by
      rw [S.Δ0.shiftNormal_core, S.Δ0.shiftNormal_core] at h12
      rw [S.Δ0.shiftNormal_core] at hC
      have hsep : δ_inj ≤ ‖v₁.1 - v₂.1‖ := by
        by_contra hlt; exact hw₁₂_ne (hUnif_Δ v₁ v₂ w₁ w₂ (not_le.mp hlt) (hw_inj w₁ (Or.inl rfl)) (hw_inj w₂ (Or.inr rfl)) h12).2
      exact hCΔΔ_spec (u, v₁, v₂) hsep 0 w₁ w₂ (by simpa using hεCΔΔ_pos) (hw_CΔΔ w₁ (Or.inl rfl)) (hw_CΔΔ w₂ (Or.inr rfl))
        ⟨hC, hC.trans h12⟩,
    fun u₁ u₂ v hne h12 h13 => by
      rw [S.Δ0.shiftNormal_core, S.Δ0.shiftNormal_core] at h12 h13
      have hsep12 : δ_inj ≤ ‖u₁.1 - u₂.1‖ := by
        by_contra hlt; exact hne (hUnif_Δ u₁ u₂ w₁ w₁ (not_le.mp hlt) (hw_inj w₁ (Or.inl rfl)) (hw_inj w₁ (Or.inl rfl)) h12).1
      have hsep13 : δ_inj ≤ ‖u₁.1 - v.1‖ := by
        by_contra hlt; exact hw₁₂_ne (hUnif_Δ u₁ v w₁ w₂ (not_le.mp hlt) (hw_inj w₁ (Or.inl rfl)) (hw_inj w₂ (Or.inr rfl)) h13).2
      have hsep23 : δ_inj ≤ ‖u₂.1 - v.1‖ := by
        by_contra hlt; exact hw₁₂_ne (hUnif_Δ u₂ v w₁ w₂ (not_le.mp hlt) (hw_inj w₁ (Or.inl rfl)) (hw_inj w₂ (Or.inr rfl)) (h12.symm.trans h13)).2
      exact hΔΔΔ_spec (u₁, u₂, v) ⟨hsep12, hsep13, hsep23⟩ w₁ w₁ w₂
        (hw_ΔΔΔ w₁ (Or.inl rfl)) (hw_ΔΔΔ w₁ (Or.inl rfl)) (hw_ΔΔΔ w₂ (Or.inr rfl)) ⟨h12, h13⟩,
    fun u₁ u₂ v hne h12 h13 => by
      rw [S.Δ0.shiftNormal_core, S.Δ0.shiftNormal_core] at h12 h13
      have hsep12 : δ_inj ≤ ‖u₁.1 - u₂.1‖ := by
        by_contra hlt; exact hne (hUnif_Δ u₁ u₂ w₂ w₂ (not_le.mp hlt) (hw_inj w₂ (Or.inr rfl)) (hw_inj w₂ (Or.inr rfl)) h12).1
      have hsep13 : δ_inj ≤ ‖u₁.1 - v.1‖ := by
        by_contra hlt; exact hw₁₂_ne.symm (hUnif_Δ u₁ v w₂ w₁ (not_le.mp hlt) (hw_inj w₂ (Or.inr rfl)) (hw_inj w₁ (Or.inl rfl)) h13).2
      have hsep23 : δ_inj ≤ ‖u₂.1 - v.1‖ := by
        by_contra hlt; exact hw₁₂_ne.symm (hUnif_Δ u₂ v w₂ w₁ (not_le.mp hlt) (hw_inj w₂ (Or.inr rfl)) (hw_inj w₁ (Or.inl rfl)) (h12.symm.trans h13)).2
      exact hΔΔΔ_spec (u₁, u₂, v) ⟨hsep12, hsep13, hsep23⟩ w₂ w₂ w₁
        (hw_ΔΔΔ w₂ (Or.inr rfl)) (hw_ΔΔΔ w₂ (Or.inr rfl)) (hw_ΔΔΔ w₁ (Or.inl rfl)) ⟨h12, h13⟩⟩

end Stage2DualNormalPair

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.uniDrv_orderedDPSum_eq_two_mul_signSum
#print axioms Poincare4DModern.Core.p1bStep3_uniDrv_stage2Dual_normalShift_pair
