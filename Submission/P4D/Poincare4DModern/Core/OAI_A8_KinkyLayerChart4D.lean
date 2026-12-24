import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D
import Submission.P4D.OAIBridge.A8_MultiKinkStage
import Submission.P4D.OAI.DifferentialTopology.Handles.CommonExterior.Existence

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# OAI A8 Kinky-Disc Layer Chart Lemma (`OAI_A8_KinkyLayerChart4D`)

Proves Deliverable (2) of Task W2-A8 (DET pillar B):

For any smooth immersed framed disc `f : CInfFramedDisc b` in an oriented smooth 4-manifold
`(M, orient : SmoothOrientation4D M)` with regular framing (`h_reg`), embedded boundary
(`h_dp_open`), transverse self-intersections (`h_dp_transv`), and no triple points (`h_no_triple`),
given an open neighborhood `Ω ⊇ Set.range f.core` and a boundary collar chart `(g : FramedCircle, ψ)`
agreeing with `f.extMap` near `attachingCircle`, there exist:
- an OAI `stage : TowerStage .partiallyCapped` in `ℂ × ℂ`,
- an open neighborhood `W ⊆ ℂ × ℂ` of `stage.support`, and
- a smooth open embedding `Φ : W ↪ M`
carrying `W` into `Ω` onto an open neighborhood of `Set.range f.core` (and of the resolved disc with
its `.first` caps `Φ '' stage.support`), agreeing identically with `ψ` on a neighborhood of
`g.support`, matching `g.chart` up to the exact intrinsic even normal framing twist
`-2 * discSelfInterTwist orient f` (forced by `e(ν Σ; b) = 2(k_+ - k_-)`), and having exact
handle-site count equal to the number of unordered self-intersections of `f`.

When the self-intersections are algebraically balanced (`discSelfInterSignSum orient f = 0`, as in
BKKPR Lemma 17.7 for first-layer caps), `kinkyDisc_oai_stage_chart_balanced` delivers exact untwisted
`SameBoundaryGerm stage.surface.attachingBoundary.chart g.chart`.

Finally, `kinkyDisc_oai_stage_chart_nonvacuous` exhibits a concrete non-vacuous balanced 2-kink
instance (`k = 2`, `σ = ![true, false]`) in `M = Euc4` satisfying every hypothesis of both theorems.

Zero `sorry`, zero non-standard axioms.
-/

set_option autoImplicit false

namespace Poincare4DModern.Core

open Set Filter Topology Metric
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

noncomputable section

abbrev OAIComplexTwoSpace := OAI.DifferentialTopology.Handles.complexTwoSpace
abbrev OAITowerStage := OAI.DifferentialTopology.Handles.TowerStage
abbrev OAIFramedCircle := OAI.DifferentialTopology.Handles.FramedCircle

/-! ## Section 1 — Isometric Identifications `ℂ ≃L[ℝ] Euc2` and `ℂ × ℂ ≃L[ℝ] Euc4` -/

/-- Exact isometric `ℝ`-linear equivalence `ℂ ≃L[ℝ] Euc2` (`z ↦ (z.re, z.im)`). -/
def complexToEuc2CLE_A8 : ℂ ≃L[ℝ] Euc2 where
  toFun z := mkEuc2 z.re z.im
  invFun u := OAI.DifferentialTopology.Handles.toComplex (u 0) (u 1)
  left_inv z := by
    apply Complex.ext <;> simp [OAI.DifferentialTopology.Handles.toComplex, mkEuc2]
  right_inv u := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [OAI.DifferentialTopology.Handles.toComplex, mkEuc2]
  map_add' z w := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
  map_smul' r z := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
  continuous_toFun := by
    have h : Continuous (fun z : ℂ => ![z.re, z.im]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Complex.continuous_re
      · exact Complex.continuous_im
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h
  continuous_invFun := by
    have heq : (fun u : Euc2 => OAI.DifferentialTopology.Handles.toComplex (u 0) (u 1)) =
        fun u : Euc2 => (u 0 : ℂ) + (u 1 : ℂ) * Complex.I :=
      funext fun u => by apply Complex.ext <;> simp [OAI.DifferentialTopology.Handles.toComplex]
    rw [heq]
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mul
        continuous_const)

@[simp] lemma complexToEuc2CLE_A8_norm (z : ℂ) : ‖complexToEuc2CLE_A8 z‖ = ‖z‖ := by
  have hsq : ‖complexToEuc2CLE_A8 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Fin.sum_univ_two, complexToEuc2CLE_A8, mkEuc2, sq]
  nlinarith [norm_nonneg (complexToEuc2CLE_A8 z), norm_nonneg z]

@[simp] lemma complexToEuc2CLE_A8_symm_norm (u : Euc2) : ‖complexToEuc2CLE_A8.symm u‖ = ‖u‖ := by
  have h := complexToEuc2CLE_A8_norm (complexToEuc2CLE_A8.symm u)
  simpa using h.symm

lemma complexToEuc2CLE_A8_one : complexToEuc2CLE_A8 1 = euc2BasisFun 0 := by
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [complexToEuc2CLE_A8, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]

lemma complexToEuc2CLE_A8_I : complexToEuc2CLE_A8 Complex.I = euc2BasisFun 1 := by
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [complexToEuc2CLE_A8, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]

lemma complexToEuc2CLE_A8_symm_basis0 : complexToEuc2CLE_A8.symm (euc2BasisFun 0) = 1 := by
  rw [← complexToEuc2CLE_A8_one, complexToEuc2CLE_A8.symm_apply_apply]

lemma complexToEuc2CLE_A8_symm_basis1 : complexToEuc2CLE_A8.symm (euc2BasisFun 1) = Complex.I := by
  rw [← complexToEuc2CLE_A8_I, complexToEuc2CLE_A8.symm_apply_apply]

/-- Exact isometric `ℝ`-linear equivalence `ℂ × ℂ ≃L[ℝ] Euc4`. -/
def complexTwoToEuc4CLE_A8 : OAI.DifferentialTopology.Handles.complexTwoSpace ≃L[ℝ] Euc4 :=
  (complexToEuc2CLE_A8.prodCongr complexToEuc2CLE_A8).trans euc2ProdToEuc4CLE_A8

@[simp] lemma complexTwoToEuc4CLE_A8_apply (p : OAI.DifferentialTopology.Handles.complexTwoSpace) :
    complexTwoToEuc4CLE_A8 p = euc2ProdToEuc4 (complexToEuc2CLE_A8 p.1, complexToEuc2CLE_A8 p.2) := rfl

@[simp] lemma complexTwoToEuc4CLE_A8_symm_apply (x : Euc4) :
    complexTwoToEuc4CLE_A8.symm x =
      (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).1, complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).2) := rfl

@[simp] lemma complexTwoToEuc4CLE_A8_symm_prod (u w : Euc2) :
    complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, w)) =
      (complexToEuc2CLE_A8.symm u, complexToEuc2CLE_A8.symm w) := by
  simp [complexTwoToEuc4CLE_A8_symm_apply]

/-! ## Section 2 — `multiKinkCore` Euclidean Double-Point Signs and Moved Model -/

/-- Exact 4×4 transverse determinant of `multiKinkCore σ` in `Euc4` coordinates at the `i`-th double
point equals `if σ i then 1 else -1`. -/
lemma det_transverseDiffMap_multiKinkCore_euc {k : ℕ} (σ : Fin k → Bool) (i : Fin k) :
    let c_euc : Euc2 → Euc4 := fun u =>
      complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ (complexToEuc2CLE_A8.symm u))
    let u₁ : Euc2 := complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true)
    let u₂ : Euc2 := complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false)
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc u₁ u₂).toLinearMap =
      if σ i then (1 : ℝ) else -1 := by
  intro c_euc u₁ u₂
  have hfd_c : ∀ u : Euc2, fderiv ℝ c_euc u =
      complexTwoToEuc4CLE_A8.toContinuousLinearMap.comp
        ((fderiv ℝ (OAIBridge.multiKinkCore σ) (complexToEuc2CLE_A8.symm u)).comp
          complexToEuc2CLE_A8.symm.toContinuousLinearMap) := by
    intro u
    have hc_diff : DifferentiableAt ℝ (OAIBridge.multiKinkCore σ) (complexToEuc2CLE_A8.symm u) :=
      ((OAIBridge.contDiff_multiKinkCore σ).differentiable (by simp)) _
    have h1 := complexTwoToEuc4CLE_A8.hasFDerivAt.comp u
      (hc_diff.hasFDerivAt.comp u complexToEuc2CLE_A8.symm.hasFDerivAt)
    exact h1.fderiv
  obtain ⟨hd1, hd2, hd3, hd4⟩ := OAIBridge.fderiv_multiKinkCore_DP σ i
  let s : ℝ := if σ i then 1 else -1
  let L := transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc u₁ u₂
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hprojL : ∀ u v : Euc2, projLeft (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (u, v)) = u := fun u v => by
    apply PiLp.ext; intro j; fin_cases j <;> rfl
  have hprojR : ∀ u v : Euc2, projRight (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    apply PiLp.ext; intro j; fin_cases j <;> rfl
  have hb0 : b4 0 = euc2ProdToEuc4 (euc2BasisFun 0, 0) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hb1 : b4 1 = euc2ProdToEuc4 (euc2BasisFun 1, 0) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hb2 : b4 2 = euc2ProdToEuc4 (0, euc2BasisFun 0) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hb3 : b4 3 = euc2ProdToEuc4 (0, euc2BasisFun 1) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hcol0 : L (b4 0) = mkEuc4 1 0 0 (s / 2) := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 0)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 0)) = _
    rw [hb0, hprojL, hprojR, map_zero, add_zero, hfd_c u₁]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis0, u₁, ContinuousLinearEquiv.symm_apply_apply, hd1]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, OAI.DifferentialTopology.Handles.toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2, s]
  have hcol1 : L (b4 1) = mkEuc4 0 1 (-1 / 2) 0 := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 1)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 1)) = _
    rw [hb1, hprojL, hprojR, map_zero, add_zero, hfd_c u₁]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis1, u₁, ContinuousLinearEquiv.symm_apply_apply, hd2]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, OAI.DifferentialTopology.Handles.toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2]
  have hcol2 : L (b4 2) = mkEuc4 1 0 0 (-s / 2) := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 2)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 2)) = _
    rw [hb2, hprojL, hprojR, map_zero, zero_add, hfd_c u₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis0, u₂, ContinuousLinearEquiv.symm_apply_apply, hd3]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, OAI.DifferentialTopology.Handles.toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2, s]
  have hcol3 : L (b4 3) = mkEuc4 0 1 (1 / 2) 0 := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 3)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 3)) = _
    rw [hb3, hprojL, hprojR, map_zero, zero_add, hfd_c u₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis1, u₂, ContinuousLinearEquiv.symm_apply_apply, hd4]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, OAI.DifferentialTopology.Handles.toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2]
  change LinearMap.det L.toLinearMap = s
  rw [← LinearMap.det_toMatrix b4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hM : ∀ i j : Fin 4, LinearMap.toMatrix b4 b4 L.toLinearMap i j = (L (b4 j)) i := fun i j => by
    simp [LinearMap.toMatrix_apply, b4, EuclideanSpace.basisFun_repr]
  have hF : (Fin.succ (0 : Fin 3) = (1 : Fin 4)) ∧ (Fin.succ (1 : Fin 3) = (2 : Fin 4)) ∧
      (Fin.succ (2 : Fin 3) = (3 : Fin 4)) ∧
      (Fin.castSucc (0 : Fin 3) = (0 : Fin 4)) ∧ (Fin.castSucc (1 : Fin 3) = (1 : Fin 4)) ∧
      (Fin.castSucc (2 : Fin 3) = (2 : Fin 4)) := by decide
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl, Nat.zero_lt_one, Nat.one_lt_two,
    show (0 : ℕ) < 2 by decide, show ¬(1 < 0) by decide, show ¬(2 < 0) by decide,
    show ¬(2 < 1) by decide, ↓reduceIte,
    hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
  simp only [hM, hcol0, hcol1, hcol2, hcol3, mkEuc4, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Moving the `2k` double points of `multiKinkFramed σ` to arbitrary prescribed pairwise distinct
points `(a i, b i)` inside `OpenD2` via `exists_2d_disc_moving_diffeo` with pure translations
around each double point and identity near the boundary `∂D²`. -/
theorem exists_moved_multiKink_model_4D
    {k : ℕ} (a b : Fin k → Euc2) (σ : Fin k → Bool)
    (h_in : ∀ i, ‖a i‖ < 1 ∧ ‖b i‖ < 1)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ i j, a i ≠ b j) :
    ∃ (η_m : ℝ) (F_model : Euc4 → Euc4),
      0 < η_m ∧ η_m ≤ 1 / 8 ∧
      ContDiff ℝ ∞ F_model ∧
      (∀ u ∈ ClosedD2, Function.Bijective (fderiv ℝ F_model (euc2ProdToEuc4 (u, 0)))) ∧
      frameOrientSign4D stdSmoothOrientation4D F_model = 1 ∧
      (∀ i, F_model (euc2ProdToEuc4 (a i, 0)) = F_model (euc2ProdToEuc4 (b i, 0))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        (F_model (euc2ProdToEuc4 (u, 0)) = F_model (euc2ProdToEuc4 (v, 0)) ↔
          ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))) ∧
      (∀ i, IsManifoldTransverseAt 4
        (fun x => F_model (euc2ProdToEuc4 (x, 0))) (fun x => F_model (euc2ProdToEuc4 (x, 0))) (a i) (b i)) ∧
      (∀ i, manifoldTransverseSign4D stdSmoothOrientation4D
        (fun x => F_model (euc2ProdToEuc4 (x, 0))) (fun x => F_model (euc2ProdToEuc4 (x, 0))) (a i) (b i) =
        if σ i then 1 else -1) ∧
      (∀ z w : ℂ, 1 - η_m ≤ ‖z‖ →
        F_model (complexTwoToEuc4CLE_A8 (z, w)) =
          complexTwoToEuc4CLE_A8
            (OAI.DifferentialTopology.Handles.rotateNormal
              (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)) (z, w))) ∧
      (∀ z : ℂ, ‖z‖ < 1 → ∃ u : Euc2, ‖u‖ < 1 ∧
        F_model (euc2ProdToEuc4 (u, 0)) = complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ z)) := by
  classical
  obtain ⟨η_v, r_sep, hηv0, hηv1, hr_sep_pos, hsep_in, hsep_a, hsep_b, hsep_ab⟩ :=
    exists_doublePoint_sep_radius_A8 a b h_in ha_inj hb_inj hab_ne
  let η : ℝ := min η_v (1 / 8)
  have hη0 : 0 < η := lt_min hηv0 (by norm_num)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let r_mk : ℝ := OAIBridge.multiKinkRadius k
  have hr_mk : 0 < r_mk := OAIBridge.multiKinkRadius_pos k
  let ρ₀ : ℝ := min (r_mk / 8) r_sep
  have hρ₀ : 0 < ρ₀ := lt_min (by positivity) hr_sep_pos
  -- Pack the `2k` model double points and `2k` target double points into `Fin (k + k)`:
  let u_mk : Fin (k + k) → Euc2 :=
    Fin.addCases (fun i => complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true))
                 (fun i => complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false))
  let v_ab : Fin (k + k) → Euc2 := Fin.addCases a b
  have hu_in : ∀ j : Fin (k + k), ‖u_mk j‖ + ρ₀ < 1 - η := by
    intro j
    have hnorm_half : ‖u_mk j‖ < 1 / 2 := by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [u_mk, Fin.addCases_left, complexToEuc2CLE_A8_norm]
        exact mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
          (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))
      · simp only [u_mk, Fin.addCases_right, complexToEuc2CLE_A8_norm]
        exact mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
          (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))
    have hρ_le : ρ₀ ≤ r_mk / 8 := min_le_left _ _
    have hr_le : r_mk ≤ 1 / 8 := OAIBridge.multiKinkRadius_le_eighth k
    have hη_le : η ≤ 1 / 8 := min_le_right _ _
    linarith
  have hv_in : ∀ j : Fin (k + k), ‖v_ab j‖ + ρ₀ < 1 - η := by
    intro j
    have hρ_le : ρ₀ ≤ r_sep := min_le_right _ _
    have hη_le : η ≤ η_v := min_le_left _ _
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [v_ab, Fin.addCases_left]; linarith [(hsep_in i).1]
    · simp only [v_ab, Fin.addCases_right]; linarith [(hsep_in i).2]
  have hdp_dist : ∀ (i₁ i₂ : Fin k) (b₁ b₂ : Bool), (i₁ ≠ i₂ ∨ b₁ ≠ b₂) →
      r_mk / 2 ≤ ‖OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkDP k i₂ b₂‖ := by
    intro i₁ i₂ b₁ b₂ hne
    by_cases hi : i₁ = i₂
    · subst hi
      have hb : b₁ ≠ b₂ := hne.resolve_left (not_not.mpr rfl)
      have hdiff : OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkDP k i₁ b₂ =
          ((if b₁ then (1 : ℝ) else -1) - (if b₂ then (1 : ℝ) else -1)) • ((r_mk / 4) • Complex.I) := by
        simp only [OAIBridge.multiKinkDP, r_mk]
        rw [add_sub_add_left_eq_sub, ← sub_smul]
      rw [hdiff, norm_smul, norm_smul, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (show (0 : ℝ) ≤ r_mk / 4 by positivity)]
      cases b₁ <;> cases b₂
      · exact (hb rfl).elim
      · norm_num [Real.norm_eq_abs]; linarith
      · norm_num [Real.norm_eq_abs]; linarith
      · exact (hb rfl).elim
    · -- Distinct centers `i₁ ≠ i₂`: `‖c₁ - c₂‖ > 2 * r_mk` since `closedBall c₁ r_mk` and `closedBall c₂ r_mk` are disjoint!
      have hc_dist : 2 * r_mk < ‖OAIBridge.multiKinkCenter k i₁ - OAIBridge.multiKinkCenter k i₂‖ := by
        by_contra hle; push Not at hle
        let mid : ℂ := ((1 / 2 : ℝ) : ℂ) * (OAIBridge.multiKinkCenter k i₁ + OAIBridge.multiKinkCenter k i₂)
        have h1 : mid ∈ closedBall (OAIBridge.multiKinkCenter k i₁) r_mk := by
          rw [mem_closedBall, dist_eq_norm]
          have : mid - OAIBridge.multiKinkCenter k i₁ =
              (-(1 / 2 : ℝ)) • (OAIBridge.multiKinkCenter k i₁ - OAIBridge.multiKinkCenter k i₂) := by
            simp only [mid, Complex.real_smul]; push_cast; ring
          rw [this, norm_smul]; norm_num; linarith
        have h2 : mid ∈ closedBall (OAIBridge.multiKinkCenter k i₂) r_mk := by
          rw [mem_closedBall, dist_eq_norm]
          have : mid - OAIBridge.multiKinkCenter k i₂ =
              ((1 / 2 : ℝ)) • (OAIBridge.multiKinkCenter k i₁ - OAIBridge.multiKinkCenter k i₂) := by
            simp only [mid, Complex.real_smul]; push_cast; ring
          rw [this, norm_smul]; norm_num; linarith
        exact Set.disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hi) h1 h2
      have h_off : ∀ (i : Fin k) (b : Bool), ‖OAIBridge.multiKinkDP k i b - OAIBridge.multiKinkCenter k i‖ = r_mk / 4 := by
        intro i b
        simp only [OAIBridge.multiKinkDP, r_mk, add_sub_cancel_left, norm_smul, Complex.norm_I, mul_one,
          Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ OAIBridge.multiKinkRadius k / 4)]
        cases b <;> norm_num
      have htri : ‖OAIBridge.multiKinkCenter k i₁ - OAIBridge.multiKinkCenter k i₂‖ ≤
          ‖OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkCenter k i₁‖ +
          ‖OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkDP k i₂ b₂‖ +
          ‖OAIBridge.multiKinkDP k i₂ b₂ - OAIBridge.multiKinkCenter k i₂‖ := by
        have heq : OAIBridge.multiKinkCenter k i₁ - OAIBridge.multiKinkCenter k i₂ =
            (-(OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkCenter k i₁)) +
            (OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkDP k i₂ b₂) +
            (OAIBridge.multiKinkDP k i₂ b₂ - OAIBridge.multiKinkCenter k i₂) := by abel
        rw [heq]
        calc ‖_ + _ + _‖ ≤ ‖(-(OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkCenter k i₁)) +
              (OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkDP k i₂ b₂)‖ +
              ‖OAIBridge.multiKinkDP k i₂ b₂ - OAIBridge.multiKinkCenter k i₂‖ := norm_add_le _ _
          _ ≤ ‖-(OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkCenter k i₁)‖ +
              ‖OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkDP k i₂ b₂‖ +
              ‖OAIBridge.multiKinkDP k i₂ b₂ - OAIBridge.multiKinkCenter k i₂‖ := by
                linarith [norm_add_le (-(OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkCenter k i₁))
                  (OAIBridge.multiKinkDP k i₁ b₁ - OAIBridge.multiKinkDP k i₂ b₂)]
          _ = _ := by rw [norm_neg]
      rw [h_off i₁ b₁, h_off i₂ b₂] at htri
      linarith
  have hu_disj : Pairwise fun j₁ j₂ : Fin (k + k) => ρ₀ + ρ₀ < ‖u_mk j₁ - u_mk j₂‖ := by
    intro j₁ j₂ hne
    have hρ_le : ρ₀ ≤ r_mk / 8 := min_le_left _ _
    refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) j₁ hne <;>
      refine Fin.addCases (fun i₂ => ?_) (fun i₂ => ?_) j₂
    · intro hne'
      have hi : i₁ ≠ i₂ := fun h => hne' (by rw [h])
      simp only [u_mk, Fin.addCases_left, ← map_sub, complexToEuc2CLE_A8_norm]
      linarith [hdp_dist i₁ i₂ true true (Or.inl hi)]
    · intro _
      simp only [u_mk, Fin.addCases_left, Fin.addCases_right, ← map_sub, complexToEuc2CLE_A8_norm]
      linarith [hdp_dist i₁ i₂ true false (Or.inr (by decide))]
    · intro _
      simp only [u_mk, Fin.addCases_left, Fin.addCases_right, ← map_sub, complexToEuc2CLE_A8_norm]
      linarith [hdp_dist i₁ i₂ false true (Or.inr (by decide))]
    · intro hne'
      have hi : i₁ ≠ i₂ := fun h => hne' (by rw [h])
      simp only [u_mk, Fin.addCases_right, ← map_sub, complexToEuc2CLE_A8_norm]
      linarith [hdp_dist i₁ i₂ false false (Or.inl hi)]
  have hv_disj : Pairwise fun j₁ j₂ : Fin (k + k) => ρ₀ + ρ₀ < ‖v_ab j₁ - v_ab j₂‖ := by
    intro j₁ j₂ hne
    have hρ_le : ρ₀ ≤ r_sep := min_le_right _ _
    refine Fin.addCases (fun i₁ => ?_) (fun i₁ => ?_) j₁ hne <;>
      refine Fin.addCases (fun i₂ => ?_) (fun i₂ => ?_) j₂
    · intro hne'
      have hi : i₁ ≠ i₂ := fun h => hne' (by rw [h])
      simp only [v_ab, Fin.addCases_left]; linarith [hsep_a hi]
    · intro _
      simp only [v_ab, Fin.addCases_left, Fin.addCases_right]; linarith [hsep_ab i₁ i₂]
    · intro _
      simp only [v_ab, Fin.addCases_left, Fin.addCases_right, norm_sub_rev (b i₁) (a i₂)]
      linarith [hsep_ab i₂ i₁]
    · intro hne'
      have hi : i₁ ≠ i₂ := fun h => hne' (by rw [h])
      simp only [v_ab, Fin.addCases_right]; linarith [hsep_b hi]
  -- Apply `exists_2d_disc_moving_diffeo` with identical radii `ρ₀` on both sides (pure translations!):
  obtain ⟨ψ, hψ_fix, hψ_mv⟩ := exists_2d_disc_moving_diffeo hη0 hη1 u_mk v_ab
    (fun _ => ρ₀) (fun _ => ρ₀) (fun _ => hρ₀) (fun _ => hρ₀) hu_in hv_in hu_disj hv_disj
  -- `ψ` preserves `‖z‖ < 1` and `‖z‖ ≤ 1` bijectively!
  have hψ_lt_one : ∀ z : Euc2, ‖ψ.toEquiv z‖ < 1 ↔ ‖z‖ < 1 := by
    intro z
    constructor
    · intro hlt
      by_contra hge; push Not at hge
      have hfix := hψ_fix z (by linarith)
      rw [hfix] at hlt; linarith
    · intro hlt
      by_contra hge; push Not at hge
      have hfix := hψ_fix (ψ.toEquiv z) (by linarith)
      have heq := ψ.toEquiv.injective hfix
      rw [heq] at hge; linarith
  have hψ_le_one : ∀ z : Euc2, ‖ψ.toEquiv z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
    intro z
    constructor
    · intro hle
      by_contra hgt; push Not at hgt
      have hfix := hψ_fix z (by linarith)
      rw [hfix] at hle; linarith
    · intro hle
      by_contra hgt; push Not at hgt
      have hfix := hψ_fix (ψ.toEquiv z) (by linarith)
      have heq := ψ.toEquiv.injective hfix
      rw [heq] at hgt; linarith
  -- Pure translation of `ψ` on `ball (a i) ρ₀` and `ball (b i) ρ₀`:
  have hψ_tr_a : ∀ i : Fin k, ∀ z ∈ ball (a i) ρ₀,
      ψ.toEquiv z = z - a i + complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true) := by
    intro i z hz
    let w : Euc2 := ρ₀⁻¹ • (z - a i)
    have hw : ‖w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀.le), ← div_eq_inv_mul, div_le_one hρ₀]
      exact (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - a i‖ < ρ₀).le
    have hmv := hψ_mv (Fin.castAdd k i) w hw
    simp only [v_ab, u_mk, Fin.addCases_left, w, smul_inv_smul₀ hρ₀.ne', add_sub_cancel] at hmv
    rw [hmv, add_comm]
  have hψ_tr_b : ∀ i : Fin k, ∀ z ∈ ball (b i) ρ₀,
      ψ.toEquiv z = z - b i + complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false) := by
    intro i z hz
    let w : Euc2 := ρ₀⁻¹ • (z - b i)
    have hw : ‖w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀.le), ← div_eq_inv_mul, div_le_one hρ₀]
      exact (by simpa [mem_ball, dist_eq_norm] using hz : ‖z - b i‖ < ρ₀).le
    have hmv := hψ_mv (Fin.natAdd k i) w hw
    simp only [v_ab, u_mk, Fin.addCases_right, w, smul_inv_smul₀ hρ₀.ne', add_sub_cancel] at hmv
    rw [hmv, add_comm]
  have hψ_a : ∀ i : Fin k, ψ.toEquiv (a i) = complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true) := fun i => by
    have := hψ_tr_a i (a i) (mem_ball_self hρ₀); simpa using this
  have hψ_b : ∀ i : Fin k, ψ.toEquiv (b i) = complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false) := fun i => by
    have := hψ_tr_b i (b i) (mem_ball_self hρ₀); simpa using this
  -- Define `F_model : Euc4 → Euc4`:
  let ψ4 : Euc4 → Euc4 := fun x =>
    euc2ProdToEuc4 (ψ.toEquiv (euc4ToEuc2Prod x).1, (euc4ToEuc2Prod x).2)
  let F_model : Euc4 → Euc4 := fun x =>
    complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkFramed σ (complexTwoToEuc4CLE_A8.symm (ψ4 x)))
  have hψ4_cd : ContDiff ℝ ∞ ψ4 :=
    euc2ProdToEuc4CLE_A8.contDiff.comp
      ((ψ.contDiff_toFun.comp (contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff)).prodMk
        (contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff))
  have hFm_cd : ContDiff ℝ ∞ F_model :=
    complexTwoToEuc4CLE_A8.contDiff.comp
      ((OAIBridge.contDiff_multiKinkFramed σ).comp (complexTwoToEuc4CLE_A8.symm.contDiff.comp hψ4_cd))
  have hψ4_bij : ∀ x : Euc4, Function.Bijective (fderiv ℝ ψ4 x) := by
    intro x
    let ψ4_inv : Euc4 → Euc4 := fun y =>
      euc2ProdToEuc4 (ψ.toEquiv.symm (euc4ToEuc2Prod y).1, (euc4ToEuc2Prod y).2)
    have hinv_cd : ContDiff ℝ ∞ ψ4_inv :=
      euc2ProdToEuc4CLE_A8.contDiff.comp
        ((ψ.contDiff_invFun.comp (contDiff_fst.comp euc2ProdToEuc4CLE_A8.symm.contDiff)).prodMk
          (contDiff_snd.comp euc2ProdToEuc4CLE_A8.symm.contDiff))
    have hcomp_id : (ψ4_inv ∘ ψ4) = id := funext fun y => by
      simp [ψ4_inv, ψ4]
    have hfd := ((hinv_cd.differentiable (by simp) (ψ4 x)).hasFDerivAt.comp x
      (hψ4_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hcomp_id, fderiv_id] at hfd
    have hdet := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hfd.symm
    rw [show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id] at hdet
    change LinearMap.det ((fderiv ℝ ψ4_inv (ψ4 x)).toLinearMap.comp (fderiv ℝ ψ4 x).toLinearMap) = 1 at hdet
    rw [LinearMap.det_comp] at hdet
    exact (bijective_iff_det_ne_zero_A8 _).mpr (right_ne_zero_of_mul_eq_one hdet)
  have hFm_bij : ∀ u ∈ ClosedD2, Function.Bijective (fderiv ℝ F_model (euc2ProdToEuc4 (u, 0))) := by
    intro u _
    have h1 := complexTwoToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
      (((OAIBridge.contDiff_multiKinkFramed σ).differentiable (by simp)
        (complexTwoToEuc4CLE_A8.symm (ψ4 (euc2ProdToEuc4 (u, 0))))).hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
          (complexTwoToEuc4CLE_A8.symm.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
            (hψ4_cd.differentiable (by simp) (euc2ProdToEuc4 (u, 0))).hasFDerivAt))
    change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8 ∘ OAIBridge.multiKinkFramed σ ∘
      ⇑complexTwoToEuc4CLE_A8.symm ∘ ψ4) (euc2ProdToEuc4 (u, 0)))
    rw [h1.fderiv]
    have hpt : complexTwoToEuc4CLE_A8.symm (ψ4 (euc2ProdToEuc4 (u, 0))) =
        (complexToEuc2CLE_A8.symm (ψ.toEquiv u), (0 : ℂ)) := by
      simp [ψ4, complexTwoToEuc4CLE_A8_symm_apply]
    rw [hpt]
    exact complexTwoToEuc4CLE_A8.bijective.comp
      ((OAIBridge.multiKinkFramed_fderiv_bijective σ _).comp
        (complexTwoToEuc4CLE_A8.symm.bijective.comp (hψ4_bij _)))
  -- Outer formula for `F_model` on `1 - η / 4 ≤ ‖z‖`:
  let η_m : ℝ := η / 4
  have hη_m0 : 0 < η_m := by positivity
  have hη_m_le : η_m ≤ 1 / 8 := by dsimp only [η_m]; linarith [min_le_right η_v (1 / 8)]
  have hFm_outer : ∀ z w : ℂ, 1 - η_m ≤ ‖z‖ →
      F_model (complexTwoToEuc4CLE_A8 (z, w)) =
        complexTwoToEuc4CLE_A8
          (OAI.DifferentialTopology.Handles.rotateNormal
            (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)) (z, w)) := by
    intro z w hz
    have hge_ψ : 1 - η / 4 ≤ ‖complexToEuc2CLE_A8 z‖ := by rw [complexToEuc2CLE_A8_norm]; exact hz
    have hge_78 : (7 / 8 : ℝ) ≤ ‖z‖ := by linarith
    have hψ_z : ψ.toEquiv (complexToEuc2CLE_A8 z) = complexToEuc2CLE_A8 z := hψ_fix _ hge_ψ
    dsimp only [F_model, ψ4]
    congr 1
    rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, hψ_z,
      complexTwoToEuc4CLE_A8_symm_prod, complexToEuc2CLE_A8.symm_apply_apply,
      complexToEuc2CLE_A8.symm_apply_apply, OAIBridge.multiKinkFramed_outer σ hge_78]
  -- Frame orientation sign of `F_model` = `+1` (evaluated at `mkEuc2 1 0` where `fderiv = id`!!):
  have hFm_orient : frameOrientSign4D stdSmoothOrientation4D F_model = 1 := by
    have h1D : euc2BasisFun 0 ∈ ClosedD2 := by
      rw [mem_closedBall_zero_iff, ← complexToEuc2CLE_A8_one, complexToEuc2CLE_A8_norm, norm_one]
    have hconst := frameOrientSignAt4D_const stdSmoothOrientation4D hFm_cd.contMDiff
      (fun u hu => by simpa using hFm_bij u hu) h1D
    dsimp only [frameOrientSign4D]
    rw [← hconst]
    dsimp only [frameOrientSignAt4D]
    rw [stdSmoothOrientation4D_chartAt, one_mul]
    have hfd_id : fderiv ℝ F_model (euc2ProdToEuc4 (euc2BasisFun 0, 0)) = ContinuousLinearMap.id ℝ Euc4 := by
      let U1 : Set Euc4 := {x : Euc4 | 1 - η_m < ‖(euc4ToEuc2Prod x).1‖}
      have hU1_open : IsOpen U1 := isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm
      have hmem1 : euc2ProdToEuc4 (euc2BasisFun 0, 0) ∈ U1 := by
        dsimp only [U1]
        rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4, ← complexToEuc2CLE_A8_one,
          complexToEuc2CLE_A8_norm, norm_one]
        linarith
      let R : OAI.DifferentialTopology.Handles.complexTwoSpace → OAI.DifferentialTopology.Handles.complexTwoSpace :=
        OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ))
      have hev : F_model =ᶠ[𝓝 (euc2ProdToEuc4 (euc2BasisFun 0, 0))]
          (fun x => complexTwoToEuc4CLE_A8 (R (complexTwoToEuc4CLE_A8.symm x))) :=
        Filter.eventually_of_mem (hU1_open.mem_nhds hmem1) fun x hx => by
          have hx' : x = complexTwoToEuc4CLE_A8 (complexTwoToEuc4CLE_A8.symm x) :=
            (complexTwoToEuc4CLE_A8.apply_symm_apply x).symm
          conv_lhs => rw [hx']
          have hx1 : 1 - η_m < ‖(euc4ToEuc2Prod x).1‖ := hx
          exact hFm_outer _ _ (by simpa [complexTwoToEuc4CLE_A8_symm_apply] using hx1.le)
      rw [hev.fderiv_eq]
      have hpt1 : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (euc2BasisFun 0, 0)) = ((1 : ℂ), (0 : ℂ)) := by
        simp [complexToEuc2CLE_A8_symm_basis0]
      have hR_fd : fderiv ℝ R ((1 : ℂ), (0 : ℂ)) = ContinuousLinearMap.id ℝ OAI.DifferentialTopology.Handles.complexTwoSpace := by
        have hd := OAIBridge.differential_rotateNormal
          (OAIBridge.smoothAt_circlePow (2 * OAIBridge.boolSignSum σ)) (1 : OAI.DifferentialTopology.unitCircle)
        rw [OAI.DifferentialTopology.differential_eq_fderiv] at hd
        have h1pow : OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ) (1 : OAI.DifferentialTopology.unitCircle) = 1 := by
          simp [OAIBridge.circlePow]
        rw [h1pow, OAIBridge.normalRotation_one] at hd
        exact hd
      have hR_ld : OAI.DifferentialTopology.LocalDiffeoAt R ((1 : ℂ), (0 : ℂ)) :=
        OAI.DifferentialTopology.Handles.localDiffeoAt_rotateNormal
          (OAIBridge.smoothAt_circlePow (2 * OAIBridge.boolSignSum σ)) (one_ne_zero : (1 : ℂ) ≠ 0)
      have hR_diff : DifferentiableAt ℝ R ((1 : ℂ), (0 : ℂ)) :=
        hR_ld.smoothAt.contDiffAt.differentiableAt (by simp)
      have hcomp := (complexTwoToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (euc2BasisFun 0, 0))
        ((hpt1 ▸ hR_diff.hasFDerivAt).comp (euc2ProdToEuc4 (euc2BasisFun 0, 0))
          complexTwoToEuc4CLE_A8.symm.hasFDerivAt)).fderiv
      change fderiv ℝ (⇑complexTwoToEuc4CLE_A8 ∘ R ∘ ⇑complexTwoToEuc4CLE_A8.symm)
        (euc2ProdToEuc4 (euc2BasisFun 0, 0)) = _
      rw [hcomp, hpt1, hR_fd, ContinuousLinearMap.id_comp]
      ext v; simp
    change (if 0 < LinearMap.det (fderiv ℝ F_model (euc2ProdToEuc4 (euc2BasisFun 0, 0))).toLinearMap then (1 : ℤ) else -1) = 1
    rw [hfd_id, show (ContinuousLinearMap.id ℝ Euc4).toLinearMap = LinearMap.id from rfl, LinearMap.det_id]
    norm_num
  -- Core formula of `F_model`:
  have hFm_core : ∀ u : Euc2, F_model (euc2ProdToEuc4 (u, 0)) =
      complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ (complexToEuc2CLE_A8.symm (ψ.toEquiv u))) := fun u => by
    dsimp only [F_model, ψ4]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, complexTwoToEuc4CLE_A8_symm_prod, map_zero, OAIBridge.multiKinkFramed_zero]
  -- Exact double points of `F_model`:
  have hFm_dp_eq : ∀ i : Fin k, F_model (euc2ProdToEuc4 (a i, 0)) = F_model (euc2ProdToEuc4 (b i, 0)) := fun i => by
    rw [hFm_core, hFm_core, hψ_a i, hψ_b i,
      complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply]
    exact congrArg complexTwoToEuc4CLE_A8
      ((OAIBridge.multiKinkCore_eq_iff σ (OAIBridge.multiKinkDP_ne i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩)
  have hFm_dp_iff : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (F_model (euc2ProdToEuc4 (u, 0)) = F_model (euc2ProdToEuc4 (v, 0)) ↔
        ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)) := by
    intro u _ v _ huv
    rw [hFm_core, hFm_core, complexTwoToEuc4CLE_A8.injective.eq_iff]
    have hne_C : complexToEuc2CLE_A8.symm (ψ.toEquiv u) ≠ complexToEuc2CLE_A8.symm (ψ.toEquiv v) := fun h =>
      huv (ψ.toEquiv.injective (complexToEuc2CLE_A8.symm.injective h))
    rw [OAIBridge.multiKinkCore_eq_iff σ hne_C]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨i, Or.inl ⟨?_, ?_⟩⟩
        · exact ψ.toEquiv.injective ((congrArg complexToEuc2CLE_A8 h1).trans (hψ_a i).symm |> fun h => by simpa using h)
        · exact ψ.toEquiv.injective ((congrArg complexToEuc2CLE_A8 h2).trans (hψ_b i).symm |> fun h => by simpa using h)
      · refine ⟨i, Or.inr ⟨?_, ?_⟩⟩
        · exact ψ.toEquiv.injective ((congrArg complexToEuc2CLE_A8 h1).trans (hψ_b i).symm |> fun h => by simpa using h)
        · exact ψ.toEquiv.injective ((congrArg complexToEuc2CLE_A8 h2).trans (hψ_a i).symm |> fun h => by simpa using h)
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨i, Or.inl ⟨by rw [hψ_a i, complexToEuc2CLE_A8.symm_apply_apply],
          by rw [hψ_b i, complexToEuc2CLE_A8.symm_apply_apply]⟩⟩
      · exact ⟨i, Or.inr ⟨by rw [hψ_b i, complexToEuc2CLE_A8.symm_apply_apply],
          by rw [hψ_a i, complexToEuc2CLE_A8.symm_apply_apply]⟩⟩
  -- Exact transverse determinant of `F_model` at `(a i, b i)` equals `if σ i then 1 else -1`!
  have hFm_det_dp : ∀ i : Fin k,
      LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (fun x => F_model (euc2ProdToEuc4 (x, 0))) (fun x => F_model (euc2ProdToEuc4 (x, 0)))
        (a i) (b i)).toLinearMap = if σ i then (1 : ℝ) else -1 := by
    intro i
    let c_euc : Euc2 → Euc4 := fun u =>
      complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ (complexToEuc2CLE_A8.symm u))
    have hfd_a : fderiv ℝ (fun x => F_model (euc2ProdToEuc4 (x, 0))) (a i) =
        fderiv ℝ c_euc (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true)) := by
      have hev : (fun x => F_model (euc2ProdToEuc4 (x, 0))) =ᶠ[𝓝 (a i)]
          (fun x => c_euc (x + (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true) - a i))) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun z hz => by
          dsimp only [c_euc]; rw [hFm_core, hψ_tr_a i z hz]; congr 3
          rw [sub_add_eq_add_sub, add_sub_assoc]
      rw [hev.fderiv_eq, fderiv_comp_add_right]
      congr 1; exact add_sub_cancel _ _
    have hfd_b : fderiv ℝ (fun x => F_model (euc2ProdToEuc4 (x, 0))) (b i) =
        fderiv ℝ c_euc (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false)) := by
      have hev : (fun x => F_model (euc2ProdToEuc4 (x, 0))) =ᶠ[𝓝 (b i)]
          (fun x => c_euc (x + (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false) - b i))) :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hρ₀)) fun z hz => by
          dsimp only [c_euc]; rw [hFm_core, hψ_tr_b i z hz]; congr 3
          rw [sub_add_eq_add_sub, add_sub_assoc]
      rw [hev.fderiv_eq, fderiv_comp_add_right]
      congr 1; exact add_sub_cancel _ _
    have htr_eq : transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (fun x => F_model (euc2ProdToEuc4 (x, 0))) (fun x => F_model (euc2ProdToEuc4 (x, 0))) (a i) (b i) =
        transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc
          (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i true))
          (complexToEuc2CLE_A8 (OAIBridge.multiKinkDP k i false)) := by
      simp only [transverseDiffMap, hfd_a, hfd_b]
    rw [htr_eq]
    exact det_transverseDiffMap_multiKinkCore_euc σ i
  refine ⟨η_m, F_model, hη_m0, hη_m_le, hFm_cd, hFm_bij, hFm_orient, hFm_dp_eq, hFm_dp_iff, ?_, ?_, hFm_outer, ?_⟩
  · intro i _
    have hdet_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
        (fun x => F_model (euc2ProdToEuc4 (x, 0))) (fun x => F_model (euc2ProdToEuc4 (x, 0)))
        (a i) (b i)).toLinearMap ≠ 0 := by
      rw [hFm_det_dp i]; cases σ i <;> norm_num
    rw [det_ne_zero_iff_range_eq_top] at hdet_ne
    dsimp only [transverseDiffMap] at hdet_ne
    rw [range_add_comp_proj] at hdet_ne
    simpa [IsTransverseAt] using hdet_ne
  · intro i
    rw [manifoldTransverseSign4D_stdSmoothOrientation4D]
    dsimp only [transverseSign]
    rw [hFm_det_dp i]
    cases σ i <;> norm_num
  · intro z hz
    let u := ψ.toEquiv.symm (complexToEuc2CLE_A8 z)
    have hu : ‖u‖ < 1 := by
      rw [← hψ_lt_one u]
      simpa [u] using hz
    refine ⟨u, hu, ?_⟩
    rw [hFm_core u]
    simp [u]

/-! ## Section 3 — Main Chart Lemma (`kinkyDisc_oai_stage_chart_general`) -/

/-- Helper: `rotateNormal (circlePow (-m)) ∘ rotateNormal (circlePow m) = id` on `{p | p.1 ≠ 0}`. -/
lemma rotateNormal_circlePow_cancel (m : ℤ) {p : OAI.DifferentialTopology.Handles.complexTwoSpace} (_hp : p.1 ≠ 0) :
    OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow (-m))
      (OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow m) p) = p := by
  apply Prod.ext
  · rfl
  · change (OAIBridge.circlePow (-m) (OAI.DifferentialTopology.radialDirection p.1)).val *
      ((OAIBridge.circlePow m (OAI.DifferentialTopology.radialDirection p.1)).val * p.2) = p.2
    rw [← mul_assoc, OAIBridge.circlePow_val, OAIBridge.circlePow_val,
      ← zpow_add₀ (OAI.DifferentialTopology.unitSphere.ne _), neg_add_cancel, zpow_zero, one_mul]

/-- Helper: `rotateNormal (circlePow 0)` equals `id` on `{p | p.1 ≠ 0}`. -/
lemma rotateNormal_circlePow_zero {p : OAI.DifferentialTopology.Handles.complexTwoSpace} :
    OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow 0) p = p := by
  apply Prod.ext
  · rfl
  · change (OAIBridge.circlePow 0 (OAI.DifferentialTopology.radialDirection p.1)).val * p.2 = p.2
    rw [OAIBridge.circlePow_zero]; simp

/-- **General One-Layer Kinky-Disc OAI Chart Lemma (`kinkyDisc_oai_stage_chart_general`)**:
For a smooth immersed framed disc `f : CInfFramedDisc b` in an oriented smooth 4-manifold
`(M, orient)` with regular framing, embedded boundary, transverse self-intersections, and no triple
points, inside an open neighborhood `Ω ⊇ Set.range f.core`, compatible on a boundary collar with
`(g : FramedCircle, ψ)`, constructs:
- an OAI `stage : TowerStage .partiallyCapped` in `ℂ × ℂ` (carrying the resolved embedded surface
  and `.first` thimble caps for each transverse double point),
- an open neighborhood `W ⊆ ℂ × ℂ` of `stage.support`, and
- a smooth open embedding `Φ : W ↪ M`
carrying `W` into `Ω` onto an open neighborhood of `Set.range f.core` and `Φ '' stage.support`,
agreeing **exactly** with `ψ` on a neighborhood of `g.support`, matching `g.chart` up to the
exact even normal framing twist `-2 * discSelfInterTwist orient f`, and having exact site count
`2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D f)).ncard`. -/
theorem kinkyDisc_oai_stage_chart_general
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (f : CInfFramedDisc b)
    (h_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (f.extMap (euc2ProdToEuc4 (u, 0))) ∘ f.extMap) (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v →
      IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D f u = discCoreMap4D f v →
      discCoreMap4D f u = discCoreMap4D f w → u = v ∨ u = w ∨ v = w)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hΩ_core : Set.range f.core ⊆ Ω)
    (g : OAI.DifferentialTopology.Handles.FramedCircle)
    (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → M)
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ complexTwoToEuc4CLE_A8)) :
    ∃ (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace) (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M),
      IsOpen W ∧
      stage.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧
      Set.range f.core ⊆ Φ '' W ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart
        (g.chart ∘ OAI.DifferentialTopology.Handles.rotateNormal
          (OAIBridge.circlePow (-2 * discSelfInterTwist orient f))) ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D f)).ncard := by
  classical
  -- Step 1: Enumerate unordered double points `(k, a, b_pt)` and compute canonical plumbing signs `σ`.
  obtain ⟨k, a, b_pt, h2k_card, h_in, ha_inj, hb_inj, hab_ne, hab_eq, hdp_iff⟩ :=
    exists_unordered_doublePoints_4D orient f.contMDiff_extMap h_reg h_dp_open h_dp_transv h_no_triple
  have ha_D : ∀ i, a i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).1.le
  have hb_D : ∀ i, b_pt i ∈ ClosedD2 := fun i => by rw [mem_closedBall_zero_iff]; exact (h_in i).2.le
  let σ : Fin k → Bool := fun i =>
    decide (frameOrientSign4D orient f.extMap *
      manifoldTransverseSign4D orient (discCoreMap4D f) (discCoreMap4D f) (a i) (b_pt i) = 1)
  have hdp_tr_i : ∀ i : Fin k, IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) (a i) (b_pt i) :=
    fun i => h_dp_transv (a i) (ha_D i) (b_pt i) (hb_D i) (hab_ne i i) (hab_eq i)
  obtain ⟨hσ_M, hσ_sum⟩ :=
    selfInterTwist4D_eq_sum_bool orient ha_D hb_D ha_inj hb_inj hab_ne hab_eq hdp_tr_i hdp_iff
  have hbool_eq : OAIBridge.boolSignSum σ = discSelfInterTwist orient f := hσ_sum
  -- Step 2: Normalize `f.extMap` in `(M, orient)` into `S_M : SelfPlumbedMap4D`.
  obtain ⟨S_M⟩ := exists_normalized_selfPlumbed_map_4D orient f.contMDiff_extMap h_reg
    h_in ha_inj hb_inj hab_ne hab_eq hdp_tr_i hσ_M
  -- Step 3: Build moved `multiKinkFramed σ` model `F_model : Euc4 → Euc4` and normalize into `S_E`.
  obtain ⟨η_m, F_model, hη_m0, hη_m_le, hFm_cd, hFm_bij, hFm_orient, hFm_dp_eq, hFm_dp_iff,
      hFm_tr, hFm_sign, hFm_outer, hFm_core_surj⟩ :=
    exists_moved_multiKink_model_4D a b_pt σ h_in ha_inj hb_inj hab_ne
  obtain ⟨S_E⟩ := exists_normalized_selfPlumbed_map_4D stdSmoothOrientation4D hFm_cd.contMDiff
    (fun u hu => by simpa using hFm_bij u hu) h_in ha_inj hb_inj hab_ne hFm_dp_eq hFm_tr
    (fun i => by rw [hFm_orient, one_mul, hFm_sign i])
  -- Step 4: Glue `S_E` and `S_M` into a smooth open embedding `Φ_euc : W_euc ↪ M` inside `Ω`!
  have hΩ_core' : ∀ u ∈ ClosedD2, f.extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω := by
    intro u hu
    apply hΩ_core
    refine ⟨⟨u, hu⟩, ?_⟩
    change f.framing (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = f.extMap (euc2ProdToEuc4 (u, 0))
    exact (f.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  obtain ⟨δ, ε, W_euc, Φ_euc, hδ, hδ_lt, hε, hε_lt, hW_euc_eq, hW_euc_open, hΦ_factor,
      hΦ_euc_cd, hΦ_euc_inj, hΦ_euc_bij, hΦ_euc_open, hS1_open_map, hΦ_euc_Ω, hΦ_euc_core⟩ :=
    exists_glued_selfPlumbed_embedding_4D S_E S_M
      (fun u hu v hv huv heq => (hFm_dp_iff u hu v hv huv).mp heq)
      (fun u hu v hv huv heq => (hdp_iff u hu v hv huv).mp heq)
      hΩ_open hΩ_core'
  -- Step 5: Pull `W_euc` and `Φ_euc` back to `complexTwoSpace` via `complexTwoToEuc4CLE_A8`.
  let D : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) (1 + δ) ×ˢ ball (0 : Euc2) ε)
  let W₀ : Set OAI.DifferentialTopology.Handles.complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  let Φ₀ : OAI.DifferentialTopology.Handles.complexTwoSpace → M := Φ_euc ∘ complexTwoToEuc4CLE_A8
  have hW₀_open : IsOpen W₀ := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  -- Open interior neighborhood `U_in ⊆ W₀` containing `multiKinkCore σ '' ball 0 1`:
  let D_in : Set Euc4 := euc2ProdToEuc4 '' (ball (0 : Euc2) 1 ×ˢ ball (0 : Euc2) ε)
  have hD_in_open : IsOpen D_in := by
    have heq : D_in = euc2ProdToEuc4CLE_A8.symm ⁻¹' (ball (0 : Euc2) 1 ×ˢ ball (0 : Euc2) ε) := by
      ext x; constructor
      · rintro ⟨p, hp, rfl⟩; simpa using hp
      · intro hx; exact ⟨euc4ToEuc2Prod x, hx, euc2ProdToEuc4_euc4ToEuc2Prod x⟩
    rw [heq]; exact (isOpen_ball.prod isOpen_ball).preimage euc2ProdToEuc4CLE_A8.symm.continuous
  have hD_in_sub : D_in ⊆ D := by
    rintro x ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    exact ⟨(u, w), ⟨ball_subset_ball (by linarith) hu, hw⟩, rfl⟩
  let U_in : Set OAI.DifferentialTopology.Handles.complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' (S_E.F_tilde '' D_in)
  have hU_in_open : IsOpen U_in := (hS1_open_map D_in hD_in_sub hD_in_open).preimage complexTwoToEuc4CLE_A8.continuous
  have hU_in_sub_W₀ : U_in ⊆ W₀ := by
    intro y hy
    change complexTwoToEuc4CLE_A8 y ∈ W_euc
    rw [hW_euc_eq]
    exact image_mono hD_in_sub hy
  have hU_in_maps : MapsTo (OAIBridge.multiKinkCore σ) (ball (0 : ℂ) 1) U_in := by
    intro z hz
    obtain ⟨u, hu, hFu⟩ := hFm_core_surj z (mem_ball_zero_iff.mp hz)
    change complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore σ z) ∈ S_E.F_tilde '' D_in
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, mem_ball_self hε⟩, rfl⟩, ?_⟩
    rw [S_E.core_eq u (by rw [mem_ball_zero_iff]; linarith [S_E.hδ₀]), hFu]
  -- Step 6: Build OAI `stage₀ : TowerStage .partiallyCapped` inside `U_in` with boundary germ `id` and `k` sites!
  obtain ⟨stage₀, hst0_germ, hst0_int, hst0_ncard⟩ :=
    OAIBridge.exists_multiKink_towerStage σ hU_in_open hU_in_maps
  -- Verify `attachingCircle ⊆ W₀`, hence `stage₀.support ⊆ W₀`, AND collar equation for `Φ₀` near `attachingCircle`!
  let η_col : ℝ := min (min S_E.η S_M.η) η_m
  have hη_col_pos : 0 < η_col := lt_min (lt_min S_E.hη0 S_M.hη0) hη_m0
  let U_att : Set OAI.DifferentialTopology.Handles.complexTwoSpace :=
    {p : OAI.DifferentialTopology.Handles.complexTwoSpace | 1 - η_col < ‖p.1‖ ∧ ‖p.1‖ < 1 + δ ∧ ‖p.2‖ < ε}
  have hU_att_open : IsOpen U_att :=
    (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hatt_sub_U : OAI.DifferentialTopology.Handles.attachingCircle ⊆ U_att := by
    rintro p hp
    rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
    exact ⟨by linarith [hp.1], by linarith [hp.1], by rw [hp.2, norm_zero]; exact hε⟩
  have hU_att_D : ∀ p ∈ U_att, complexTwoToEuc4CLE_A8 p ∈ D := fun p hp =>
    ⟨(complexToEuc2CLE_A8 p.1, complexToEuc2CLE_A8 p.2),
      ⟨by rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]; exact hp.2.1,
       by rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]; exact hp.2.2⟩, rfl⟩
  have hSE_att : ∀ p ∈ U_att,
      S_E.F_tilde (complexTwoToEuc4CLE_A8 p) =
        complexTwoToEuc4CLE_A8
          (OAI.DifferentialTopology.Handles.rotateNormal
            (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)) p) := by
    intro p hp
    have h1 : complexToEuc2CLE_A8 p.1 ∈ ball (0 : Euc2) (1 + S_E.δ₀) := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.1.trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_left _ _)])
    have h2 : 1 - S_E.η ≤ ‖complexToEuc2CLE_A8 p.1‖ := by
      rw [complexToEuc2CLE_A8_norm]
      have : η_col ≤ S_E.η := (min_le_left _ _).trans (min_le_left _ _)
      linarith [hp.1]
    have h3 : complexToEuc2CLE_A8 p.2 ∈ ball (0 : Euc2) S_E.ε_tilde := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.2.trans (lt_of_lt_of_le hε_lt (min_le_left _ _))
    rw [complexTwoToEuc4CLE_A8_apply, S_E.outer_eq _ h1 h2 _ h3, ← complexTwoToEuc4CLE_A8_apply]
    exact hFm_outer p.1 p.2 (by have : η_col ≤ η_m := min_le_right _ _; linarith [hp.1])
  have hSM_att : ∀ p ∈ U_att, S_M.F_tilde (complexTwoToEuc4CLE_A8 p) = f.extMap (complexTwoToEuc4CLE_A8 p) := by
    intro p hp
    have h1 : complexToEuc2CLE_A8 p.1 ∈ ball (0 : Euc2) (1 + S_M.δ₀) := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.1.trans (by linarith [lt_of_lt_of_le hδ_lt (min_le_right _ _)])
    have h2 : 1 - S_M.η ≤ ‖complexToEuc2CLE_A8 p.1‖ := by
      rw [complexToEuc2CLE_A8_norm]
      have : η_col ≤ S_M.η := (min_le_left _ _).trans (min_le_right _ _)
      linarith [hp.1]
    have h3 : complexToEuc2CLE_A8 p.2 ∈ ball (0 : Euc2) S_M.ε_tilde := by
      rw [mem_ball_zero_iff, complexToEuc2CLE_A8_norm]
      exact hp.2.2.trans (lt_of_lt_of_le hε_lt (min_le_right _ _))
    rw [complexTwoToEuc4CLE_A8_apply, S_M.outer_eq _ h1 h2 _ h3]
  have hΦ₀_att : ∀ p ∈ U_att,
      Φ₀ (OAI.DifferentialTopology.Handles.rotateNormal
        (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)) p) = f.extMap (complexTwoToEuc4CLE_A8 p) := by
    intro p hp
    dsimp only [Φ₀, Function.comp_apply]
    rw [← hSE_att p hp, hΦ_factor _ (hU_att_D p hp), hSM_att p hp]
  have hatt_sub_W₀ : OAI.DifferentialTopology.Handles.attachingCircle ⊆ W₀ := by
    intro p hp
    have hpU : p ∈ U_att := hatt_sub_U hp
    have hrot_fix : OAI.DifferentialTopology.Handles.rotateNormal
        (OAIBridge.circlePow (2 * OAIBridge.boolSignSum σ)) p = p := by
      rcases hp with ⟨u, rfl⟩
      exact OAI.DifferentialTopology.Handles.rotateNormal_base _ _
    change complexTwoToEuc4CLE_A8 p ∈ W_euc
    rw [hW_euc_eq, ← hrot_fix, ← hSE_att p hpU]
    exact mem_image_of_mem _ (hU_att_D p hpU)
  have hst0_supp_W₀ : stage₀.support ⊆ W₀ := by
    rw [stage₀.support_eq_union]
    refine union_subset (hst0_int.trans hU_in_sub_W₀) ?_
    have hbdy_eq : stage₀.surface.attachingBoundary.support =
        OAI.DifferentialTopology.Handles.attachingCircle := by
      change stage₀.surface.attachingBoundary.chart '' OAI.DifferentialTopology.Handles.attachingCircle = _
      have heq : Set.EqOn stage₀.surface.attachingBoundary.chart id
          OAI.DifferentialTopology.Handles.attachingCircle :=
        fun x hx => hst0_germ.self_of_nhdsSet hx
      simpa using heq.image_eq
    rw [hbdy_eq]
    exact hatt_sub_W₀
  -- Step 7: Straighten `g.twistEven (-boolSignSum σ)` via `CommonExterior.straighten_collar` and transport!
  let m : ℤ := OAIBridge.boolSignSum σ
  let g_tw : OAI.DifferentialTopology.Handles.FramedCircle := OAIBridge.FramedCircle.twistEven g (-m)
  obtain ⟨e, he_diffeo, he_germ⟩ := OAI.DifferentialTopology.Handles.CommonExterior.straighten_collar g_tw
  -- Transport `stage₀`, `W₀`, `Φ₀` by `e.symm`:
  let stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped := stage₀.map he_diffeo.symm
  let W : Set OAI.DifferentialTopology.Handles.complexTwoSpace := e.symm '' W₀
  let Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M := Φ₀ ∘ e
  have hW_open : IsOpen W := e.symm.isOpenMap _ hW₀_open
  have hW_eq_pre : W = e ⁻¹' W₀ := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
  have hstage_supp_W : stage.support ⊆ W := by
    rw [stage₀.map_W he_diffeo.symm]
    exact image_mono hst0_supp_W₀
  have he_cd : ContDiff ℝ ∞ (⇑e) := contDiff_iff_contDiffAt.mpr fun x =>
    (he_diffeo.localDiffeoAt x).smoothAt.contDiffAt
  have he_symm_cd : ContDiff ℝ ∞ (⇑e.symm) := contDiff_iff_contDiffAt.mpr fun x =>
    (he_diffeo.symm.localDiffeoAt x).smoothAt.contDiffAt
  have he_bij : ∀ x : OAI.DifferentialTopology.Handles.complexTwoSpace, Function.Bijective (fderiv ℝ (⇑e) x) := fun x => by
    have hL : (fderiv ℝ (⇑e.symm) (e x)).comp (fderiv ℝ (⇑e) x) =
        ContinuousLinearMap.id ℝ OAI.DifferentialTopology.Handles.complexTwoSpace := by
      have hcomp := ((he_symm_cd.differentiable (by simp) (e x)).hasFDerivAt.comp x
        (he_cd.differentiable (by simp) x).hasFDerivAt).fderiv
      have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
      rw [hid, fderiv_id] at hcomp; exact hcomp.symm
    have hR : (fderiv ℝ (⇑e) x).comp (fderiv ℝ (⇑e.symm) (e x)) =
        ContinuousLinearMap.id ℝ OAI.DifferentialTopology.Handles.complexTwoSpace := by
      have hcomp := ((show DifferentiableAt ℝ (⇑e) (e.symm (e x)) by
          rw [e.symm_apply_apply]; exact he_cd.differentiable (by simp) x).hasFDerivAt.comp (e x)
        (he_symm_cd.differentiable (by simp) (e x)).hasFDerivAt).fderiv
      have hid : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
      rw [hid, fderiv_id, e.symm_apply_apply] at hcomp; exact hcomp.symm
    exact ⟨Function.LeftInverse.injective (fun v => by
        simpa using congrArg (fun L : OAI.DifferentialTopology.Handles.complexTwoSpace →L[ℝ] _ => L v) hL),
      Function.RightInverse.surjective (fun v => by
        simpa using congrArg (fun L : OAI.DifferentialTopology.Handles.complexTwoSpace →L[ℝ] _ => L v) hR)⟩
  have hΦ_cd : ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W := by
    have h1 : ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₀ W₀ :=
      hΦ_euc_cd.comp complexTwoToEuc4CLE_A8.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
    exact h1.comp he_cd.contMDiff.contMDiffOn (fun _ hx => by rwa [hW_eq_pre] at hx)
  have hΦ_inj : InjOn Φ W := by
    intro x hx y hy hxy
    have hx' : complexTwoToEuc4CLE_A8 (e x) ∈ W_euc := by rwa [hW_eq_pre] at hx
    have hy' : complexTwoToEuc4CLE_A8 (e y) ∈ W_euc := by rwa [hW_eq_pre] at hy
    exact e.injective (complexTwoToEuc4CLE_A8.injective (hΦ_euc_inj hx' hy' hxy))
  have hΦ_bij : ∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y) := by
    intro y hy
    have hy' : complexTwoToEuc4CLE_A8 (e y) ∈ W_euc := by rwa [hW_eq_pre] at hy
    have hcomp_eq : (chartAt Euc4 (Φ y) ∘ Φ) =
        (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 (e y))) ∘ Φ_euc) ∘
          (fun x => complexTwoToEuc4CLE_A8 (e x)) := rfl
    have hΦe_diff : DifferentiableAt ℝ (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 (e y))) ∘ Φ_euc)
        (complexTwoToEuc4CLE_A8 (e y)) := by
      have hcd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (Φ_euc (complexTwoToEuc4CLE_A8 (e y))) ∘ Φ_euc) (complexTwoToEuc4CLE_A8 (e y)) :=
        ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_euc (complexTwoToEuc4CLE_A8 (e y)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hΦ_euc_cd.contMDiffAt (hW_euc_open.mem_nhds hy'))
      exact (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hce_fd : HasFDerivAt (fun x => complexTwoToEuc4CLE_A8 (e x))
        (complexTwoToEuc4CLE_A8.toContinuousLinearMap.comp (fderiv ℝ (⇑e) y)) y :=
      complexTwoToEuc4CLE_A8.hasFDerivAt.comp y ((he_cd.differentiable (by simp) y).hasFDerivAt)
    have htot := hΦe_diff.hasFDerivAt.comp y hce_fd
    rw [hcomp_eq, htot.fderiv]
    exact (hΦ_euc_bij _ hy').comp (complexTwoToEuc4CLE_A8.bijective.comp (he_bij y))
  have hΦ_open : ∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U) := by
    intro U hUW hU_open
    have heU_open : IsOpen (complexTwoToEuc4CLE_A8 '' (e '' U)) :=
      complexTwoToEuc4CLE_A8.toHomeomorph.isOpenMap _ (e.isOpenMap _ hU_open)
    have heU_sub : complexTwoToEuc4CLE_A8 '' (e '' U) ⊆ W_euc := by
      rintro _ ⟨_, ⟨x, hxU, rfl⟩, rfl⟩
      have hxW : x ∈ W := hUW hxU
      rwa [hW_eq_pre] at hxW
    have himg : Φ '' U = Φ_euc '' (complexTwoToEuc4CLE_A8 '' (e '' U)) := by
      ext z; constructor
      · rintro ⟨x, hxU, rfl⟩; exact ⟨_, ⟨_, ⟨x, hxU, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨_, ⟨x, hxU, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hxU, rfl⟩
    rw [himg]
    exact hΦ_euc_open _ heU_sub heU_open
  have hΦ_img_eq : Φ '' W = Φ_euc '' W_euc := by
    ext z; constructor
    · rintro ⟨x, hxW, rfl⟩
      exact ⟨complexTwoToEuc4CLE_A8 (e x), by rwa [hW_eq_pre] at hxW, rfl⟩
    · rintro ⟨y, hyW, rfl⟩
      refine ⟨e.symm (complexTwoToEuc4CLE_A8.symm y), ⟨complexTwoToEuc4CLE_A8.symm y, ?_, rfl⟩, ?_⟩
      · change complexTwoToEuc4CLE_A8 (complexTwoToEuc4CLE_A8.symm y) ∈ W_euc; simpa using hyW
      · simp [Φ, Φ₀]
  have hΦ_Ω : Φ '' W ⊆ Ω := hΦ_img_eq ▸ hΦ_euc_Ω
  have hΦ_core : Set.range f.core ⊆ Φ '' W := by
    rw [hΦ_img_eq]
    rintro _ ⟨x, rfl⟩
    have heq : f.core x = f.extMap (euc2ProdToEuc4 (x.1, 0)) :=
      (f.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    rw [heq]
    exact hΦ_euc_core x.1 x.2
  -- Exact collar agreement `Φ =ᶠ[𝓝ˢ g.support] ψ`:
  have hΦ_collar : Φ =ᶠ[𝓝ˢ g.support] ψ := by
    -- From `he_germ : (e ∘ g.chart ∘ rotateNormal (circlePow (2 * (-m)))) =ᶠ[𝓝ˢ attachingCircle] id`,
    -- pull back along `rotateNormal (circlePow (2 * m))`:
    let rotPos : OAI.DifferentialTopology.Handles.complexTwoSpace → OAI.DifferentialTopology.Handles.complexTwoSpace :=
      OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow (2 * m))
    have hrotPos_tendsto : Tendsto rotPos (𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle)
        (𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle) := by
      intro V hV
      rw [mem_map, mem_nhdsSet_iff_forall]
      intro x hx
      have hne : x.1 ≠ 0 := by
        rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hx
        intro h0; simp [h0] at hx
      have hfix : rotPos x = x := by
        rcases hx with ⟨u, rfl⟩; exact OAI.DifferentialTopology.Handles.rotateNormal_base _ _
      have hld : OAI.DifferentialTopology.LocalDiffeoAt rotPos x :=
        OAI.DifferentialTopology.Handles.localDiffeoAt_rotateNormal
          (OAIBridge.smoothAt_circlePow (2 * m)) hne
      exact hld.smoothAt.continuousAt.preimage_mem_nhds
        (hfix.symm ▸ mem_nhdsSet_iff_forall.mp hV x hx)
    have he_g_eq : (e ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle] rotPos := by
      have hpulled : ((e ∘ g_tw.chart) ∘ rotPos) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
          (id ∘ rotPos) := he_germ.comp_tendsto hrotPos_tendsto
      have hnz : {p : OAI.DifferentialTopology.Handles.complexTwoSpace | p.1 ≠ 0} ∈
          𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle :=
        (isOpen_ne.preimage continuous_fst).mem_nhdsSet.mpr fun p hp => by
          rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
          intro h0; simp [h0] at hp
      filter_upwards [hpulled, hnz] with p hp hne
      have hcancel : OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow (2 * (-m))) (rotPos p) = p := by
        have hneg : (2 : ℤ) * (-m) = -(2 * m) := by ring
        rw [hneg]
        exact rotateNormal_circlePow_cancel (2 * m) hne
      have hp' : e (g.chart (OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow (2 * (-m))) (rotPos p))) =
          rotPos p := hp
      rw [hcancel] at hp'
      exact hp'
    have hU_all : {p : OAI.DifferentialTopology.Handles.complexTwoSpace |
        e (g.chart p) = rotPos p ∧ p ∈ U_att ∧ ψ (g.chart p) = f.extMap (complexTwoToEuc4CLE_A8 p)} ∈
        𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle :=
      Filter.inter_mem he_g_eq (Filter.inter_mem (hU_att_open.mem_nhdsSet.mpr hatt_sub_U) h_collar)
    obtain ⟨U_open, hU_isOpen, hatt_U, hU_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hU_all
    have hVg : g.chart '' U_open ∈ 𝓝ˢ g.support := by
      rw [mem_nhdsSet_iff_forall]
      rintro q ⟨x, hx, rfl⟩
      exact (g.diffeoOn.localDiffeoAt x hx).image_mem_nhds (hU_isOpen.mem_nhds (hatt_U hx))
    refine Filter.eventually_of_mem hVg ?_
    rintro q ⟨p, hpU, rfl⟩
    obtain ⟨heg, hp_att, hψp⟩ := hU_sub hpU
    change Φ₀ (e (g.chart p)) = ψ (g.chart p)
    rw [heg, hΦ₀_att p hp_att, hψp]
  -- Exact attaching boundary germ of `stage`!
  have hstage_germ : OAI.DifferentialTopology.Handles.SameBoundaryGerm
      stage.surface.attachingBoundary.chart
      (g.chart ∘ OAI.DifferentialTopology.Handles.rotateNormal
        (OAIBridge.circlePow (-2 * discSelfInterTwist orient f))) := by
    have h1 : OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart ⇑e.symm := by
      change (⇑e.symm ∘ stage₀.surface.attachingBoundary.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle] ⇑e.symm
      exact hst0_germ.fun_comp ⇑e.symm
    have h2 : OAI.DifferentialTopology.Handles.SameBoundaryGerm g_tw.chart ⇑e.symm :=
      he_germ.mono fun p hp => by
        have := congrArg e.symm hp
        simpa [Function.comp_apply] using this
    have h3 : g_tw.chart = g.chart ∘ OAI.DifferentialTopology.Handles.rotateNormal
        (OAIBridge.circlePow (-2 * discSelfInterTwist orient f)) := by
      dsimp only [g_tw, OAIBridge.FramedCircle.twistEven, m]
      rw [hbool_eq, show (2 : ℤ) * (-discSelfInterTwist orient f) = -2 * discSelfInterTwist orient f by ring]
    rw [← h3]
    exact h1.trans h2.symm
  -- Exact attaching boundary support equality `stage.surface.attachingBoundary.support = g.support`:
  have hstage_bdy_supp : stage.surface.attachingBoundary.support = g.support := by
    change stage.surface.attachingBoundary.chart '' OAI.DifferentialTopology.Handles.attachingCircle =
      g.chart '' OAI.DifferentialTopology.Handles.attachingCircle
    have heq : Set.EqOn stage.surface.attachingBoundary.chart
        (g.chart ∘ OAI.DifferentialTopology.Handles.rotateNormal
          (OAIBridge.circlePow (-2 * discSelfInterTwist orient f)))
        OAI.DifferentialTopology.Handles.attachingCircle :=
      fun x hx => hstage_germ.self_of_nhdsSet hx
    rw [heq.image_eq, image_comp]
    congr 1
    ext p; constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      change OAI.DifferentialTopology.Handles.rotateNormal _ (u.1, (0 : ℂ)) ∈
        OAI.DifferentialTopology.Handles.attachingCircle
      rw [OAI.DifferentialTopology.Handles.rotateNormal_base]
      exact OAI.DifferentialTopology.Handles.circleInPlane_attachingCircle u
    · rintro ⟨u, rfl⟩
      exact ⟨OAI.DifferentialTopology.Handles.circleInPlane u,
        OAI.DifferentialTopology.Handles.circleInPlane_attachingCircle u,
        OAI.DifferentialTopology.Handles.rotateNormal_base _ (u.1 : ℂ)⟩
  refine ⟨stage, W, Φ, hW_open, hstage_supp_W, hΦ_cd, hΦ_inj, hΦ_bij, hΦ_open,
    hΦ_Ω, hΦ_core, hΦ_collar, hstage_germ, hstage_bdy_supp, ?_⟩
  change 2 * stage₀.surface.sites.sites.ncard = _
  rw [hst0_ncard, h2k_card]
  rfl

/-! ## Section 4 — Balanced Corollary (`discSelfInterSignSum orient f = 0`) -/

/-- **Balanced Kinky-Disc OAI Chart Lemma (`kinkyDisc_oai_stage_chart_balanced`)**:
When the transverse self-intersections of `f` are algebraically balanced
(`discSelfInterSignSum orient f = 0`, i.e., `k_+ = k_-`, as promised for first-layer caps by
BKKPR Lemma 17.7), the boundary framing twist vanishes identically and `stage.surface.attachingBoundary`
satisfies exact untwisted `SameBoundaryGerm stage.surface.attachingBoundary.chart g.chart`. -/
theorem kinkyDisc_oai_stage_chart_balanced
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K} (f : CInfFramedDisc b)
    (h_reg : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (f.extMap (euc2ProdToEuc4 (u, 0))) ∘ f.extMap) (euc2ProdToEuc4 (u, 0))))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v →
      IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D f u = discCoreMap4D f v →
      discCoreMap4D f u = discCoreMap4D f w → u = v ∨ u = w ∨ v = w)
    (h_bal : discSelfInterSignSum orient f = 0)
    {Ω : Set M} (hΩ_open : IsOpen Ω) (hΩ_core : Set.range f.core ⊆ Ω)
    (g : OAI.DifferentialTopology.Handles.FramedCircle)
    (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → M)
    (h_collar : (ψ ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ complexTwoToEuc4CLE_A8)) :
    ∃ (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace) (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → M),
      IsOpen W ∧
      stage.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Φ '' W ⊆ Ω ∧
      Set.range f.core ⊆ Φ '' W ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart g.chart ∧
      stage.surface.attachingBoundary.support = g.support ∧
      2 * stage.surface.sites.sites.ncard = (orderedDPSet4D (discCoreMap4D f)).ncard := by
  obtain ⟨stage, W, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hgerm, h10, h11⟩ :=
    kinkyDisc_oai_stage_chart_general orient f h_reg h_dp_open h_dp_transv h_no_triple
      hΩ_open hΩ_core g ψ h_collar
  have htw : discSelfInterTwist orient f = 0 := discSelfInterTwist_eq_zero_of_signSum_zero orient f h_bal
  rw [htw, mul_zero] at hgerm
  have hrot_id : (g.chart ∘ OAI.DifferentialTopology.Handles.rotateNormal (OAIBridge.circlePow 0)) = g.chart :=
    funext fun p => by simp [rotateNormal_circlePow_zero]
  rw [hrot_id] at hgerm
  exact ⟨stage, W, Φ, h1, h2, h3, h4, h5, h6, h7, h8, h9, hgerm, h10, h11⟩

/-! ## Section 5 — Concrete Non-Vacuity Witness (Lead Decisions 8 & 9) -/

private def balanced2KinkSign_A8 : Fin 2 → Bool := ![true, false]

private lemma balanced2KinkSign_sum_A8 : OAIBridge.boolSignSum balanced2KinkSign_A8 = 0 := by
  simp [OAIBridge.boolSignSum, balanced2KinkSign_A8, Fin.sum_univ_two]

private def balanced2KinkBase_A8 : Euc4 → Euc4 := fun x =>
  complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkFramed balanced2KinkSign_A8 (complexTwoToEuc4CLE_A8.symm x))

private lemma contDiff_balanced2KinkBase_A8 : ContDiff ℝ ∞ balanced2KinkBase_A8 :=
  complexTwoToEuc4CLE_A8.contDiff.comp
    ((OAIBridge.contDiff_multiKinkFramed balanced2KinkSign_A8).comp complexTwoToEuc4CLE_A8.symm.contDiff)

private lemma exists_balanced2Kink_tube_radius_A8 :
    ∃ ε_nv : ℝ, 0 < ε_nv ∧ ∀ u ∈ ClosedD2, ∀ w ∈ closedBall (0 : Euc2) ε_nv,
      Function.Bijective (fderiv ℝ balanced2KinkBase_A8 (euc2ProdToEuc4 (u, w))) := by
  have hF₀_cd : ContDiff ℝ ∞ balanced2KinkBase_A8 := contDiff_balanced2KinkBase_A8
  have hF₀_bij0 : ∀ u ∈ ClosedD2, Function.Bijective (fderiv ℝ balanced2KinkBase_A8 (euc2ProdToEuc4 (u, 0))) := by
    intro u _
    have hcomp := complexTwoToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
      (((OAIBridge.contDiff_multiKinkFramed balanced2KinkSign_A8).differentiable (by simp) _).hasFDerivAt.comp
        (euc2ProdToEuc4 (u, 0)) complexTwoToEuc4CLE_A8.symm.hasFDerivAt)
    change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8 ∘ OAIBridge.multiKinkFramed balanced2KinkSign_A8 ∘
      ⇑complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    rw [hcomp.fderiv, complexTwoToEuc4CLE_A8_symm_prod, map_zero]
    exact complexTwoToEuc4CLE_A8.bijective.comp
      ((OAIBridge.multiKinkFramed_fderiv_bijective balanced2KinkSign_A8 _).comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hdet_cont : Continuous (fun x : Euc4 => LinearMap.det (fderiv ℝ balanced2KinkBase_A8 x).toLinearMap) :=
    continuous_det_euc4_clm_A8.comp (hF₀_cd.continuous_fderiv (by simp))
  let U_nz : Set Euc4 := {x : Euc4 | LinearMap.det (fderiv ℝ balanced2KinkBase_A8 x).toLinearMap ≠ 0}
  have hU_open : IsOpen U_nz := isOpen_ne.preimage hdet_cont
  let K0 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hK0_comp : IsCompact K0 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image continuous_euc2ProdToEuc4
  have hK0_sub : K0 ⊆ U_nz := by
    rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
    exact (bijective_iff_det_ne_zero_A8 _).mp (hF₀_bij0 u hu)
  obtain ⟨ρ, hρ, hthick⟩ := hK0_comp.exists_thickening_subset_open hU_open hK0_sub
  refine ⟨ρ / 2, half_pos hρ, fun u hu w hw => ?_⟩
  apply (bijective_iff_det_ne_zero_A8 _).mpr
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
    apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
  rw [hsub]
  have hsq : ‖euc2ProdToEuc4 ((0 : Euc2), w)‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
  have hnw : ‖euc2ProdToEuc4 ((0 : Euc2), w)‖ = ‖w‖ := by
    nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc2), w)), norm_nonneg w]
  rw [hnw]
  linarith [mem_closedBall_zero_iff.mp hw]

private def balanced2KinkScale_A8 (ε_nv : ℝ) (hε : 0 < ε_nv) : Euc4 ≃L[ℝ] Euc4 :=
  euc2ProdToEuc4CLE_A8.symm.trans
    (((ContinuousLinearEquiv.refl ℝ Euc2).prodCongr
      ((LinearEquiv.smulOfNeZero ℝ Euc2 ε_nv hε.ne').toContinuousLinearEquiv)).trans
      euc2ProdToEuc4CLE_A8)

private lemma balanced2KinkScale_A8_apply (ε_nv : ℝ) (hε : 0 < ε_nv) (u w : Euc2) :
    balanced2KinkScale_A8 ε_nv hε (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, ε_nv • w) := rfl

private def balanced2KinkMap_A8 (ε_nv : ℝ) (hε : 0 < ε_nv) : Euc4 → Euc4 :=
  balanced2KinkBase_A8 ∘ balanced2KinkScale_A8 ε_nv hε

private lemma contDiff_balanced2KinkMap_A8 (ε_nv : ℝ) (hε : 0 < ε_nv) :
    ContDiff ℝ ∞ (balanced2KinkMap_A8 ε_nv hε) :=
  contDiff_balanced2KinkBase_A8.comp (balanced2KinkScale_A8 ε_nv hε).contDiff

private lemma balanced2KinkMap_A8_outer (ε_nv : ℝ) (hε : 0 < ε_nv) (u w : Euc2) (hu : (7 / 8 : ℝ) ≤ ‖u‖) :
    balanced2KinkMap_A8 ε_nv hε (euc2ProdToEuc4 (u, w)) =
      balanced2KinkScale_A8 ε_nv hε (euc2ProdToEuc4 (u, w)) := by
  dsimp only [balanced2KinkMap_A8, Function.comp_apply, balanced2KinkBase_A8]
  rw [balanced2KinkScale_A8_apply, complexTwoToEuc4CLE_A8_symm_prod]
  have hge : (7 / 8 : ℝ) ≤ ‖complexToEuc2CLE_A8.symm u‖ := by simpa using hu
  rw [OAIBridge.multiKinkFramed_outer balanced2KinkSign_A8 hge, balanced2KinkSign_sum_A8, mul_zero,
    rotateNormal_circlePow_zero, complexTwoToEuc4CLE_A8_apply,
    complexToEuc2CLE_A8.apply_symm_apply, complexToEuc2CLE_A8.apply_symm_apply]

private lemma balanced2KinkMap_A8_fderiv_bij (ε_nv : ℝ) (hε : 0 < ε_nv)
    (hbij : ∀ u ∈ ClosedD2, ∀ w ∈ closedBall (0 : Euc2) ε_nv,
      Function.Bijective (fderiv ℝ balanced2KinkBase_A8 (euc2ProdToEuc4 (u, w))))
    (u : Euc2) (hu : u ∈ ClosedD2) (w : Euc2) (hw : w ∈ ClosedD2) :
    Function.Bijective (fderiv ℝ (balanced2KinkMap_A8 ε_nv hε) (euc2ProdToEuc4 (u, w))) := by
  have hcomp :=
    ((contDiff_balanced2KinkBase_A8.differentiable (by simp)
      (balanced2KinkScale_A8 ε_nv hε (euc2ProdToEuc4 (u, w)))).hasFDerivAt.comp
      (euc2ProdToEuc4 (u, w)) (balanced2KinkScale_A8 ε_nv hε).hasFDerivAt).fderiv
  change Function.Bijective (fderiv ℝ (balanced2KinkBase_A8 ∘ ⇑(balanced2KinkScale_A8 ε_nv hε))
    (euc2ProdToEuc4 (u, w)))
  rw [hcomp, balanced2KinkScale_A8_apply]
  have hw' : ε_nv • w ∈ closedBall (0 : Euc2) ε_nv := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hε.le]
    nlinarith [mem_closedBall_zero_iff.mp hw]
  exact (hbij u hu _ hw').comp (balanced2KinkScale_A8 ε_nv hε).bijective

private def balanced2KinkBoundary_A8 (ε_nv : ℝ) (hε : 0 < ε_nv) : FramedDiskBoundary Euc4 ∅ :=
  { map := fun p => balanced2KinkScale_A8 ε_nv hε (handleToEuc4 p.1)
    isEmbedding := by
      have h1 : Topology.IsEmbedding (fun p : StandardHandle => handleToEuc4 p) := by
        have heq : (fun p : StandardHandle => handleToEuc4 p) =
            euc2ProdToEuc4 ∘ Prod.map Subtype.val Subtype.val := rfl
        rw [heq]
        exact euc2ProdToEuc4CLE_A8.toHomeomorph.isEmbedding.comp
          (Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal)
      exact (balanced2KinkScale_A8 ε_nv hε).toHomeomorph.isEmbedding.comp
        (h1.comp Topology.IsEmbedding.subtypeVal)
    disjoint_obstacle := disjoint_empty _ }

private def balanced2KinkDisc_A8 (ε_nv : ℝ) (hε : 0 < ε_nv)
    (hbij : ∀ u ∈ ClosedD2, ∀ w ∈ closedBall (0 : Euc2) ε_nv,
      Function.Bijective (fderiv ℝ balanced2KinkBase_A8 (euc2ProdToEuc4 (u, w)))) :
    CInfFramedDisc (balanced2KinkBoundary_A8 ε_nv hε) :=
  { framing := ⟨fun p => balanced2KinkMap_A8 ε_nv hε (handleToEuc4 p),
      (contDiff_balanced2KinkMap_A8 ε_nv hε).continuous.comp (continuous_euc2ProdToEuc4.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)))⟩
    agrees_boundary := fun p => by
      change balanced2KinkMap_A8 ε_nv hε (euc2ProdToEuc4 (p.1.1.1, p.1.2.1)) =
        balanced2KinkScale_A8 ε_nv hε (euc2ProdToEuc4 (p.1.1.1, p.1.2.1))
      have hnorm1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      exact balanced2KinkMap_A8_outer ε_nv hε _ _ (by linarith)
    disjoint_K := disjoint_empty _
    locally_injective := fun p => by
      obtain ⟨r, hr, hinj⟩ := locally_injective_of_bijective_fderiv_4D
        (M := Euc4) (contDiff_balanced2KinkMap_A8 ε_nv hε).contMDiff.contMDiffAt
        (by simpa using balanced2KinkMap_A8_fderiv_bij ε_nv hε hbij p.1.1 p.1.2 p.2.1 p.2.2)
      have hcont : Continuous (fun q : StandardHandle => handleToEuc4 q) :=
        continuous_euc2ProdToEuc4.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      refine ⟨(fun q : StandardHandle => handleToEuc4 q) ⁻¹' ball (handleToEuc4 p) r,
        (isOpen_ball.preimage hcont).mem_nhds (mem_ball_self hr), ?_⟩
      intro q₁ hq₁ q₂ hq₂ hfeq
      have h4 := hinj hq₁ hq₂ hfeq
      have hp_eq := congrArg euc4ToEuc2Prod h4
      simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, Prod.mk.injEq] at hp_eq
      exact Prod.ext (Subtype.ext hp_eq.1) (Subtype.ext hp_eq.2)
    extMap := balanced2KinkMap_A8 ε_nv hε
    contMDiff_extMap := (contDiff_balanced2KinkMap_A8 ε_nv hε).contMDiff
    extMap_eq := fun _ => rfl }

private def stdIdFramedCircle_A8 : OAI.DifferentialTopology.Handles.FramedCircle :=
  { chart := id
    diffeoOn := ⟨fun x _ => OAI.DifferentialTopology.LocalDiffeoAt.id x, injOn_id _⟩
    nullFrameLoop :=
      (show OAI.DifferentialTopology.Handles.FramedDisk (id : OAI.DifferentialTopology.Handles.ambientSelfMap) univ from
        ⟨fun z _ => OAI.DifferentialTopology.LocalDiffeoAt.id z, fun _ _ => trivial⟩).nullFrameLoop }

/-- Explicit balanced 2-kink (`k_+ = 1, k_- = 1`) `CInfFramedDisc` in `M = Euc4` satisfying every
hypothesis of `kinkyDisc_oai_stage_chart_balanced`, with `4` ordered double points (`2` unordered). -/
lemma exists_balanced_2kink_disc_A8 :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (f : CInfFramedDisc b)
      (g : OAI.DifferentialTopology.Handles.FramedCircle)
      (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → Euc4),
      (∀ u ∈ ClosedD2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (f.extMap (euc2ProdToEuc4 (u, 0))) ∘ f.extMap) (euc2ProdToEuc4 (u, 0)))) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D f u = discCoreMap4D f v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D f u = discCoreMap4D f v →
        IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D f u = discCoreMap4D f v →
        discCoreMap4D f u = discCoreMap4D f w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum stdSmoothOrientation4D f = 0 ∧
      (orderedDPSet4D (discCoreMap4D f)).ncard = 4 ∧
      (ψ ∘ g.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
        (f.extMap ∘ complexTwoToEuc4CLE_A8) ∧
      g.chart = id := by
  classical
  obtain ⟨ε_nv, hε_nv, hF₀_bij_tube⟩ := exists_balanced2Kink_tube_radius_A8
  let b := balanced2KinkBoundary_A8 ε_nv hε_nv
  let f := balanced2KinkDisc_A8 ε_nv hε_nv hF₀_bij_tube
  -- Verify `f`'s core = `c_euc`, double points = `{multiKinkDP 2 i true, false}`, balanced (`signSum = 0`):
  have hcore_nv : discCoreMap4D f = fun u : Euc2 =>
      complexTwoToEuc4CLE_A8 (OAIBridge.multiKinkCore balanced2KinkSign_A8 (complexToEuc2CLE_A8.symm u)) :=
    funext fun u => by
      dsimp only [discCoreMap4D, f, balanced2KinkDisc_A8, balanced2KinkMap_A8,
        Function.comp_apply, balanced2KinkBase_A8]
      rw [balanced2KinkScale_A8_apply, smul_zero, complexTwoToEuc4CLE_A8_symm_prod, map_zero,
        OAIBridge.multiKinkFramed_zero]
  let a_nv : Fin 2 → Euc2 := fun i => complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i true)
  let b_nv : Fin 2 → Euc2 := fun i => complexToEuc2CLE_A8 (OAIBridge.multiKinkDP 2 i false)
  have ha_in : ∀ i, ‖a_nv i‖ < 1 := fun i => by
    simp only [a_nv, complexToEuc2CLE_A8_norm]
    exact lt_trans (mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true)))) (by norm_num)
  have hb_in : ∀ i, ‖b_nv i‖ < 1 := fun i => by
    simp only [b_nv, complexToEuc2CLE_A8_norm]
    exact lt_trans (mem_ball_zero_iff.mp (OAIBridge.multiKink_disk_subset_half i
      (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i false)))) (by norm_num)
  have ha_D : ∀ i, a_nv i ∈ ClosedD2 := fun i => mem_closedBall_zero_iff.mpr (ha_in i).le
  have hb_D : ∀ i, b_nv i ∈ ClosedD2 := fun i => mem_closedBall_zero_iff.mpr (hb_in i).le
  have hdp_iff_nv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (discCoreMap4D f u = discCoreMap4D f v ↔
        ∃ i : Fin 2, (u = a_nv i ∧ v = b_nv i) ∨ (u = b_nv i ∧ v = a_nv i)) := by
    intro u _ v _ huv
    rw [hcore_nv, complexTwoToEuc4CLE_A8.injective.eq_iff,
      OAIBridge.multiKinkCore_eq_iff balanced2KinkSign_A8 (fun h => huv (complexToEuc2CLE_A8.symm.injective h))]
    constructor
    · rintro ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨i, Or.inl ⟨by simpa [a_nv] using congrArg complexToEuc2CLE_A8 h1,
          by simpa [b_nv] using congrArg complexToEuc2CLE_A8 h2⟩⟩
      · exact ⟨i, Or.inr ⟨by simpa [b_nv] using congrArg complexToEuc2CLE_A8 h1,
          by simpa [a_nv] using congrArg complexToEuc2CLE_A8 h2⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨i, Or.inl ⟨by simp [a_nv], by simp [b_nv]⟩⟩
      · exact ⟨i, Or.inr ⟨by simp [b_nv], by simp [a_nv]⟩⟩
  have h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv huv heq
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff_nv u hu v hv huv).mp heq
    · exact ⟨ha_in i, hb_in i⟩
    · exact ⟨hb_in i, ha_in i⟩
  have h_dp_transv : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D f u = discCoreMap4D f v →
      IsManifoldTransverseAt 4 (discCoreMap4D f) (discCoreMap4D f) u v := by
    intro u hu v hv huv heq _
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff_nv u hu v hv huv).mp heq
    · have hdet := det_transverseDiffMap_multiKinkCore_euc balanced2KinkSign_A8 i
      have hne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (discCoreMap4D f) (discCoreMap4D f) (a_nv i) (b_nv i)).toLinearMap ≠ 0 := by
        rw [hcore_nv, hdet]; cases balanced2KinkSign_A8 i <;> norm_num
      rw [det_ne_zero_iff_range_eq_top] at hne
      dsimp only [transverseDiffMap] at hne
      rw [range_add_comp_proj] at hne
      simpa [IsTransverseAt] using hne
    · have hdet := det_transverseDiffMap_multiKinkCore_euc balanced2KinkSign_A8 i
      have hne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (discCoreMap4D f) (discCoreMap4D f) (b_nv i) (a_nv i)).toLinearMap ≠ 0 := by
        rw [det_transverseDiffMap_swap, hcore_nv, hdet]; cases balanced2KinkSign_A8 i <;> norm_num
      rw [det_ne_zero_iff_range_eq_top] at hne
      dsimp only [transverseDiffMap] at hne
      rw [range_add_comp_proj] at hne
      simpa [IsTransverseAt] using hne
  have ha_inj : Function.Injective a_nv := fun i j hij => by
    by_contra hne
    have h1 := OAIBridge.multiKinkDP_mem_ball i true
    have h2 := OAIBridge.multiKinkDP_mem_ball j true
    have heq : OAIBridge.multiKinkDP 2 i true = OAIBridge.multiKinkDP 2 j true :=
      complexToEuc2CLE_A8.injective hij
    exact Set.disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
      (ball_subset_closedBall h1) (heq ▸ ball_subset_closedBall h2)
  have hb_inj : Function.Injective b_nv := fun i j hij => by
    by_contra hne
    have h1 := OAIBridge.multiKinkDP_mem_ball i false
    have h2 := OAIBridge.multiKinkDP_mem_ball j false
    have heq : OAIBridge.multiKinkDP 2 i false = OAIBridge.multiKinkDP 2 j false :=
      complexToEuc2CLE_A8.injective hij
    exact Set.disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single hne)
      (ball_subset_closedBall h1) (heq ▸ ball_subset_closedBall h2)
  have hab_ne : ∀ i j : Fin 2, a_nv i ≠ b_nv j := fun i j hij => by
    have heq : OAIBridge.multiKinkDP 2 i true = OAIBridge.multiKinkDP 2 j false :=
      complexToEuc2CLE_A8.injective hij
    by_cases h : i = j
    · subst h; exact OAIBridge.multiKinkDP_ne i heq
    · exact Set.disjoint_left.mp (OAIBridge.multiKink_disks_disjoint_single h)
        (ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball i true))
        (heq ▸ ball_subset_closedBall (OAIBridge.multiKinkDP_mem_ball j false))
  have hab_eq : ∀ i : Fin 2, discCoreMap4D f (a_nv i) = discCoreMap4D f (b_nv i) := fun i =>
    (hdp_iff_nv (a_nv i) (ha_D i) (b_nv i) (hb_D i) (hab_ne i i)).mpr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D f u = discCoreMap4D f v → discCoreMap4D f u = discCoreMap4D f w →
      u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw huv huw
    by_cases h1 : u = v
    · exact Or.inl h1
    by_cases h2 : u = w
    · exact Or.inr (Or.inl h2)
    right; right
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff_nv u hu v hv h1).mp huv <;>
      obtain ⟨j, ⟨huj, hwj⟩ | ⟨huj, hwj⟩⟩ := (hdp_iff_nv _ hu w hw h2).mp huw
    · rw [ha_inj huj, hwj]
    · exact (hab_ne i j huj).elim
    · exact (hab_ne j i huj.symm).elim
    · rw [hb_inj huj, hwj]
  have hbal_nv : discSelfInterSignSum stdSmoothOrientation4D f = 0 := by
    dsimp only [discSelfInterSignSum]
    rw [selfInterSignSum4D_eq_sum stdSmoothOrientation4D ha_D hb_D ha_inj hb_inj hab_ne hab_eq hdp_iff_nv]
    have hterm : ∀ i : Fin 2, manifoldTransverseSign4D stdSmoothOrientation4D
        (discCoreMap4D f) (discCoreMap4D f) (a_nv i) (b_nv i) = if balanced2KinkSign_A8 i then 1 else -1 := by
      intro i
      rw [manifoldTransverseSign4D_stdSmoothOrientation4D]
      dsimp only [transverseSign]
      rw [hcore_nv, det_transverseDiffMap_multiKinkCore_euc balanced2KinkSign_A8 i]
      cases balanced2KinkSign_A8 i <;> norm_num
    change ∑ i : Fin 2, manifoldTransverseSign4D stdSmoothOrientation4D
        (discCoreMap4D f) (discCoreMap4D f) (a_nv i) (b_nv i) = 0
    simp [Fin.sum_univ_two, hterm, balanced2KinkSign_A8]
  have hncard_nv : (orderedDPSet4D (discCoreMap4D f)).ncard = 4 := by
    let S₁ : Finset (Euc2 × Euc2) := Finset.univ.image (fun i : Fin 2 => (a_nv i, b_nv i))
    let S₂ : Finset (Euc2 × Euc2) := Finset.univ.image (fun i : Fin 2 => (b_nv i, a_nv i))
    have hS_eq : orderedDPSet4D (discCoreMap4D f) = (S₁ ∪ S₂ : Set (Euc2 × Euc2)) := by
      ext ⟨u, v⟩
      simp only [Set.mem_union, Finset.mem_coe, S₁, S₂, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq, orderedDPSet4D, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hu, hv, huv, heq⟩
        obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (hdp_iff_nv u hu v hv huv).mp heq
        · exact Or.inl ⟨i, rfl, rfl⟩
        · exact Or.inr ⟨i, rfl, rfl⟩
      · rintro (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
        · exact ⟨ha_D i, hb_D i, hab_ne i i, hab_eq i⟩
        · exact ⟨hb_D i, ha_D i, (hab_ne i i).symm, (hab_eq i).symm⟩
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j, _, heq⟩
      exact hab_ne i j (congrArg Prod.fst heq).symm
    rw [hS_eq, ← Finset.coe_union, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun i j h => ha_inj (congrArg Prod.fst h)),
      Finset.card_image_of_injective _ (fun i j h => hb_inj (congrArg Prod.fst h))]
    norm_num
  let ψ_nv : OAI.DifferentialTopology.Handles.complexTwoSpace → Euc4 :=
    fun p => balanced2KinkScale_A8 ε_nv hε_nv (complexTwoToEuc4CLE_A8 p)
  have hcol_nv : (ψ_nv ∘ stdIdFramedCircle_A8.chart) =ᶠ[𝓝ˢ OAI.DifferentialTopology.Handles.attachingCircle]
      (f.extMap ∘ complexTwoToEuc4CLE_A8) := by
    have hop : IsOpen {p : OAI.DifferentialTopology.Handles.complexTwoSpace | (7 / 8 : ℝ) < ‖p.1‖} :=
      isOpen_lt continuous_const (continuous_norm.comp continuous_fst)
    have hsub : OAI.DifferentialTopology.Handles.attachingCircle ⊆
        {p : OAI.DifferentialTopology.Handles.complexTwoSpace | (7 / 8 : ℝ) < ‖p.1‖} := by
      rintro p hp; rw [OAI.DifferentialTopology.Handles.attachingCircle_iff] at hp
      show (7 / 8 : ℝ) < ‖p.1‖; linarith [hp.1]
    refine Filter.eventually_of_mem (hop.mem_nhdsSet.mpr hsub) fun p hp => ?_
    change balanced2KinkScale_A8 ε_nv hε_nv (complexTwoToEuc4CLE_A8 p) =
      balanced2KinkMap_A8 ε_nv hε_nv (complexTwoToEuc4CLE_A8 p)
    rw [complexTwoToEuc4CLE_A8_apply,
      balanced2KinkMap_A8_outer ε_nv hε_nv _ _ (by rw [complexToEuc2CLE_A8_norm]; exact hp.le)]
  exact ⟨b, f, stdIdFramedCircle_A8, ψ_nv,
    fun u hu => by simpa [f, balanced2KinkDisc_A8] using
      balanced2KinkMap_A8_fderiv_bij ε_nv hε_nv hF₀_bij_tube u hu 0 (mem_closedBall_self zero_le_one),
    h_dp_open, h_dp_transv, h_no_triple, hbal_nv, hncard_nv, hcol_nv, rfl⟩

/-- **Concrete Non-Vacuity Witness (Lead Decisions 8 & 9)**:
In `M = Euc4` with `stdSmoothOrientation4D`, there exists an explicit balanced 2-kink (`k_+ = 1, k_- = 1`)
`CInfFramedDisc` with `4` ordered double points (`2` unordered) realizing every conclusion of
`kinkyDisc_oai_stage_chart_balanced` with `stage.surface.sites.sites.ncard = 2` and `g.chart = id`. -/
theorem kinkyDisc_oai_stage_chart_nonvacuous :
    ∃ (b : FramedDiskBoundary Euc4 ∅) (f : CInfFramedDisc b)
      (g : OAI.DifferentialTopology.Handles.FramedCircle)
      (ψ : OAI.DifferentialTopology.Handles.complexTwoSpace → Euc4)
      (stage : OAI.DifferentialTopology.Handles.TowerStage .partiallyCapped)
      (W : Set OAI.DifferentialTopology.Handles.complexTwoSpace)
      (Φ : OAI.DifferentialTopology.Handles.complexTwoSpace → Euc4),
      discSelfInterSignSum stdSmoothOrientation4D f = 0 ∧
      stage.surface.sites.sites.ncard = 2 ∧
      IsOpen W ∧
      stage.support ⊆ W ∧
      ContMDiffOn (𝓘(ℝ, OAI.DifferentialTopology.Handles.complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W ∧
      InjOn Φ W ∧
      (∀ y ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y)) ∧
      (∀ U ⊆ W, IsOpen U → IsOpen (Φ '' U)) ∧
      Set.range f.core ⊆ Φ '' W ∧
      Φ =ᶠ[𝓝ˢ g.support] ψ ∧
      OAI.DifferentialTopology.Handles.SameBoundaryGerm
        stage.surface.attachingBoundary.chart g.chart ∧
      g.chart = id := by
  obtain ⟨b, f, g_id, ψ_nv, h_reg, h_dp_open, h_dp_transv, h_no_triple, hbal_nv, hncard_nv, hcol_nv, hg_id⟩ :=
    exists_balanced_2kink_disc_A8
  obtain ⟨stage, W, Φ, hW, hsupp, hcd, hinj, hbij, hopen, _, hcore, hcol, hgerm, _, h2k⟩ :=
    kinkyDisc_oai_stage_chart_balanced stdSmoothOrientation4D f
      h_reg h_dp_open h_dp_transv h_no_triple hbal_nv isOpen_univ (subset_univ _) g_id ψ_nv hcol_nv
  exact ⟨b, f, g_id, ψ_nv, stage, W, Φ, hbal_nv, by omega, hW, hsupp, hcd, hinj, hbij, hopen,
    hcore, hcol, hgerm, hg_id⟩

end

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.kinkyDisc_oai_stage_chart_general
#print axioms Poincare4DModern.Core.kinkyDisc_oai_stage_chart_balanced
#print axioms Poincare4DModern.Core.kinkyDisc_oai_stage_chart_nonvacuous
