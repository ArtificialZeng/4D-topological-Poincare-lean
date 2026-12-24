import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B0b_TubeIntoCapZoom4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_02A2_DualSphereNormalPair4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Single-Hit Tubing Sign-Sum & Partner Update
(`OAI_SwarmP1BDirect_Step3_FillTwist_03B1_SingleTubeSignSum4D`)

Proves the exact self-intersection sign-sum update formula and external-partner cross-intersection
update formula for guiding-arc tubing of a generic cap `D : SmoothCap4D b_D` into a meridional +
contraction pair `(D_merid, D_contr : SmoothCap4D b_merid)` when `D` is allowed to intersect BOTH
`D_merid` and `D_contr` transversely:

1. **`p1bStep3_singleTube_generic_and_signSum`**: pre-zooms `D_contr` so that ALL hits of
   `K_ext_hit ⊇ range D.disc.core` lie strictly inside `{‖u‖ < 1/2}` of `D_cz`, invokes
   `p1bStep3_disc_tube_along_guiding_arc_into_cap_with_zoom`, and proves:
   - `P1BStep2GenericCap orient D'`,
   - exact self-intersection sign sum:
     `discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc +`
       `(if flip_b then -1 else 1) * (D · D_contr - D · D_merid)`,
   - exact `F`-hit removal (`‖x - y_D‖ < ρ₀ → D'.disc.core x ∉ range F.core`),
   - exact collar preservation, range containment, and Zone-3 formulas for partner tracking.
2. **`p1bStep3_singleTube_partner_update`**: for any external cap `E` disjoint from `D_merid`,
   `U_tube`, `V_s0`, and `D '' closedBall y_D ρ₀`, propagates transversality, finiteness,
   triple-freeness, and the exact cross-intersection update
   `D' · E = D · E + (if flip_b then -1 else 1) * (D_contr · E)`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Topology Manifold ContDiff BigOperators

section SingleTubeHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Helper: `discCoreMap4D D` is differentiable in any chart containing its image. -/
lemma p1bStep3_discCoreMap4D_diffAt {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) {m : M} {u : Euc2}
    (hsrc : discCoreMap4D D u ∈ (chartAt Euc4 m).source) :
    DifferentiableAt ℝ (chartAt Euc4 m ∘ discCoreMap4D D) u := by
  let e := chartAt Euc4 m
  have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D D u) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds hsrc)
  have hcm : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D) u :=
    D.contMDiff_extMap.contMDiffAt.comp u
      (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
  exact (contMDiffAt_iff_contDiffAt.mp (hch.comp u hcm)).differentiableAt (by simp)

/-- Helper: determinant of a positive scalar multiplication `c • id` on `Euc2` is `c ^ 2 > 0`. -/
lemma p1bStep3_det_smul_euc2_pos {c : ℝ} (hc : 0 < c) :
    0 < LinearMap.det (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap := by
  have hdet : LinearMap.det (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap =
      c ^ Module.finrank ℝ Euc2 := by
    change LinearMap.det (c • LinearMap.id) = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [hdet]
  exact pow_pos hc _

/-- Helper: `manifoldTransverseSign4D` is invariant under replacing the right map on a neighborhood. -/
lemma p1bStep3_sign_congr_nhds_right (orient : SmoothOrientation4D M)
    {α β₁ β₂ : Euc2 → M} {x y : Euc2}
    (hβ : β₁ =ᶠ[𝓝 y] β₂) :
    manifoldTransverseSign4D orient α β₁ x y = manifoldTransverseSign4D orient α β₂ x y := by
  unfold manifoldTransverseSign4D transverseSign
  have hfd : fderiv ℝ (chartAt Euc4 (α x) ∘ β₁) y = fderiv ℝ (chartAt Euc4 (α x) ∘ β₂) y :=
    (hβ.fun_comp (chartAt Euc4 (α x))).fderiv_eq
  simp only [transverseDiffMap, hfd]
  rfl

/-- Helper: `manifoldTransverseSign4D` is invariant under replacing the left map on a neighborhood. -/
lemma p1bStep3_sign_congr_nhds_left (orient : SmoothOrientation4D M)
    {α₁ α₂ β : Euc2 → M} {x y : Euc2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  have hval : α₁ x = α₂ x := hα.self_of_nhds
  unfold manifoldTransverseSign4D transverseSign
  have hfd : fderiv ℝ (chartAt Euc4 (α₁ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x := by
    rw [hval]; exact (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  rw [hval] at hfd ⊢
  simp only [transverseDiffMap, hfd]
  rfl

/-- Helper: Zone 3a composition `φ_cz` has Jacobian sign `(if flip_b then -1 else 1)`. -/
lemma p1bStep3_zone3a_sign (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (E : CInfFramedDisc b₁) (D_contr : SmoothCap4D b₂)
    {a_pre a_z ρ₀ : ℝ} (ha_pre : 1 ≤ a_pre) (ha_z : 1 ≤ a_z) (hρ₀ : 0 < ρ₀)
    (flip_b : Bool) (y_D u q : Euc2)
    (hEq : discCoreMap4D E u =
      discCoreMap4D D_contr.disc
        (radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D))))))) :
    let φ_cz : Euc2 → Euc2 := fun x =>
      radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D)))))
    manifoldTransverseSign4D orient (discCoreMap4D E) (discCoreMap4D D_contr.disc ∘ φ_cz) u q =
      (if flip_b then (-1 : ℤ) else 1) *
        manifoldTransverseSign4D orient (discCoreMap4D E) (discCoreMap4D D_contr.disc) u (φ_cz q) := by
  intro φ_cz
  let c : ℝ := ρ₀⁻¹ * (ρ₀ / 2)⁻¹
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr hρ₀) (inv_pos.mpr (half_pos hρ₀))
  let aff : Euc2 → Euc2 := fun x => c • (x - y_D)
  have hφ_eq : φ_cz = radZoom2D a_pre ∘ flipEuc2 flip_b ∘ radZoom2D a_z ∘ aff := by
    funext x; simp [φ_cz, aff, c, smul_smul]
  have haff_hfd : HasFDerivAt aff (c • ContinuousLinearMap.id ℝ Euc2) q :=
    (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const y_D)
  have hrz_z_hfd : HasFDerivAt (radZoom2D a_z) (fderiv ℝ (radZoom2D a_z) (aff q)) (aff q) :=
    ((contDiff_radZoom2D ha_z).differentiable (by simp) _).hasFDerivAt
  have hfl_hfd : HasFDerivAt (flipEuc2 flip_b) (flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2) (radZoom2D a_z (aff q)) :=
    (flipEuc2CLE flip_b).hasFDerivAt
  have hrz_p_hfd : HasFDerivAt (radZoom2D a_pre)
      (fderiv ℝ (radZoom2D a_pre) (flipEuc2 flip_b (radZoom2D a_z (aff q))))
      (flipEuc2 flip_b (radZoom2D a_z (aff q))) :=
    ((contDiff_radZoom2D ha_pre).differentiable (by simp) _).hasFDerivAt
  have hφ_hfd : HasFDerivAt φ_cz
      ((fderiv ℝ (radZoom2D a_pre) (flipEuc2 flip_b (radZoom2D a_z (aff q)))).comp
        (((flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2).comp
          ((fderiv ℝ (radZoom2D a_z) (aff q)).comp (c • ContinuousLinearMap.id ℝ Euc2))))) q := by
    rw [hφ_eq]
    exact hrz_p_hfd.comp q (hfl_hfd.comp q (hrz_z_hfd.comp q haff_hfd))
  have hdet_eq : LinearMap.det (fderiv ℝ φ_cz q).toLinearMap =
      LinearMap.det (fderiv ℝ (radZoom2D a_pre) (flipEuc2 flip_b (radZoom2D a_z (aff q)))).toLinearMap *
      (LinearMap.det (flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2).toLinearMap *
      (LinearMap.det (fderiv ℝ (radZoom2D a_z) (aff q)).toLinearMap *
      LinearMap.det (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap)) := by
    rw [hφ_hfd.fderiv]
    exact (LinearMap.det_comp _ _).trans (congrArg _ ((LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_comp _ _))))
  have hp1 : 0 < LinearMap.det (fderiv ℝ (radZoom2D a_pre) (flipEuc2 flip_b (radZoom2D a_z (aff q)))).toLinearMap :=
    det_fderiv_radZoom2D_pos ha_pre _
  have hp2 : 0 < LinearMap.det (fderiv ℝ (radZoom2D a_z) (aff q)).toLinearMap :=
    det_fderiv_radZoom2D_pos ha_z _
  have hp3 : 0 < LinearMap.det (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    p1bStep3_det_smul_euc2_pos hc_pos
  have hfl_det : LinearMap.det (flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2).toLinearMap =
      if flip_b then -1 else 1 := det_flipEuc2CLE flip_b
  have hdet_ne : LinearMap.det (fderiv ℝ φ_cz q).toLinearMap ≠ 0 := by
    rw [hdet_eq, hfl_det]
    cases flip_b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> nlinarith [mul_pos hp2 hp3]
  rw [manifoldTransverseSign4D_comp_diffeo_right orient
    (p1bStep3_discCoreMap4D_diffAt D_contr.disc (hEq ▸ mem_chart_source Euc4 _))
    hφ_hfd.differentiableAt hdet_ne]
  congr 1
  rw [hdet_eq, hfl_det]
  cases flip_b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_pos hp1 (mul_pos hp2 hp3)]
  · simp only [↓reduceIte, neg_mul, one_mul, mul_neg]
    exact ite_eq_right_iff.mpr fun h => by linarith [mul_pos hp1 (mul_pos hp2 hp3)]

/-- Helper: Zone 3c composition `h_m` has Jacobian sign `-(if flip_b then -1 else 1)`. -/
lemma p1bStep3_zone3c_sign (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (E : CInfFramedDisc b₁) (D_merid : SmoothCap4D b₂)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (flip_b : Bool) (y_D u q : Euc2) (hq_ne : q ≠ y_D)
    (hEq : discCoreMap4D E u =
      discCoreMap4D D_merid.disc (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D))))) :
    let h_m : Euc2 → Euc2 := fun x =>
      flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D)))
    manifoldTransverseSign4D orient (discCoreMap4D E) (discCoreMap4D D_merid.disc ∘ h_m) u q =
      (-(if flip_b then (-1 : ℤ) else 1)) *
        manifoldTransverseSign4D orient (discCoreMap4D E) (discCoreMap4D D_merid.disc) u (h_m q) := by
  intro h_m
  let c : ℝ := (ρ₀ / 2)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (half_pos hρ₀)
  let aff : Euc2 → Euc2 := fun x => c • (x - y_D)
  have haff_ne : aff q ≠ 0 := by
    simp only [aff, ne_eq, smul_eq_zero, sub_eq_zero, hc_pos.ne', false_or]; exact hq_ne
  have hh_eq : h_m = flipEuc2 flip_b ∘ (fun z : Euc2 => ρ₀ • z) ∘ circleInv2D ∘ aff := rfl
  have haff_hfd : HasFDerivAt aff (c • ContinuousLinearMap.id ℝ Euc2) q :=
    (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const y_D)
  have hci_hfd : HasFDerivAt circleInv2D (fderiv ℝ circleInv2D (aff q)) (aff q) :=
    ((contDiffOn_circleInv2D.contDiffAt (isOpen_ne.mem_nhds haff_ne)).differentiableAt (by simp)).hasFDerivAt
  have hsc_hfd : HasFDerivAt (fun z : Euc2 => ρ₀ • z) (ρ₀ • ContinuousLinearMap.id ℝ Euc2) (circleInv2D (aff q)) :=
    (ρ₀ • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
  have hfl_hfd : HasFDerivAt (flipEuc2 flip_b) (flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2) (ρ₀ • circleInv2D (aff q)) :=
    (flipEuc2CLE flip_b).hasFDerivAt
  have hh_hfd : HasFDerivAt h_m
      ((flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2).comp
        ((ρ₀ • ContinuousLinearMap.id ℝ Euc2).comp
          ((fderiv ℝ circleInv2D (aff q)).comp (c • ContinuousLinearMap.id ℝ Euc2)))) q := by
    rw [hh_eq]
    exact hfl_hfd.comp q (hsc_hfd.comp q (hci_hfd.comp q haff_hfd))
  have hdet_eq : LinearMap.det (fderiv ℝ h_m q).toLinearMap =
      LinearMap.det (flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2).toLinearMap *
      (LinearMap.det (ρ₀ • ContinuousLinearMap.id ℝ Euc2).toLinearMap *
      (LinearMap.det (fderiv ℝ circleInv2D (aff q)).toLinearMap *
      LinearMap.det (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap)) := by
    rw [hh_hfd.fderiv]
    exact (LinearMap.det_comp _ _).trans (congrArg _ ((LinearMap.det_comp _ _).trans (congrArg _ (LinearMap.det_comp _ _))))
  have hp1 : 0 < LinearMap.det (ρ₀ • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    p1bStep3_det_smul_euc2_pos hρ₀
  have hci_neg : LinearMap.det (fderiv ℝ circleInv2D (aff q)).toLinearMap < 0 :=
    det_fderiv_circleInv2D_neg haff_ne
  have hp2 : 0 < LinearMap.det (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    p1bStep3_det_smul_euc2_pos hc_pos
  have hfl_det : LinearMap.det (flipEuc2CLE flip_b : Euc2 →L[ℝ] Euc2).toLinearMap =
      if flip_b then -1 else 1 := det_flipEuc2CLE flip_b
  have hneg_prod : LinearMap.det (ρ₀ • ContinuousLinearMap.id ℝ Euc2).toLinearMap *
      (LinearMap.det (fderiv ℝ circleInv2D (aff q)).toLinearMap *
      LinearMap.det (c • ContinuousLinearMap.id ℝ Euc2).toLinearMap) < 0 :=
    mul_neg_of_pos_of_neg hp1 (mul_neg_of_neg_of_pos hci_neg hp2)
  have hdet_ne : LinearMap.det (fderiv ℝ h_m q).toLinearMap ≠ 0 := by
    rw [hdet_eq, hfl_det]
    cases flip_b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  rw [manifoldTransverseSign4D_comp_diffeo_right orient
    (p1bStep3_discCoreMap4D_diffAt D_merid.disc (hEq ▸ mem_chart_source Euc4 _))
    hh_hfd.differentiableAt hdet_ne]
  congr 1
  rw [hdet_eq, hfl_det]
  cases flip_b
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact ite_eq_right_iff.mpr fun h => by linarith [hneg_prod]
  · simp only [↓reduceIte, neg_mul, one_mul, neg_neg]
    exact ite_eq_left_iff.mpr fun h => False.elim (h (neg_pos.mpr hneg_prod))

/-- Helper: `radZoom2D a u` has norm `≥ ‖u‖` for all `a ≥ 1` and `u ∈ ClosedD2`. -/
lemma p1bStep3_norm_le_radZoom2D {a : ℝ} (ha : 1 ≤ a) {u : Euc2} (hu : ‖u‖ ≤ 1) :
    ‖u‖ ≤ ‖radZoom2D a u‖ := by
  have hd := radZoom2D_denom_pos ha u
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hle : 1 + (a - 1) * ‖u‖ ^ 2 ≤ a := by nlinarith
  have hsq : ‖u‖ ^ 2 ≤ ‖radZoom2D a u‖ ^ 2 := by
    rw [radZoom2D_norm_sq ha u, le_div_iff₀ hd]
    nlinarith [sq_nonneg ‖u‖]
  nlinarith [norm_nonneg u, norm_nonneg (radZoom2D a u)]

/-- Helper: sum over a disjoint union of two finite sets `A ∪ B` equals sum over `A` + sum over `B`. -/
lemma p1bStep3_sum_union_disj {α : Type*} {A B : Set α} {f : α → ℤ}
    (hA : A.Finite) (hB : B.Finite) (hD : Disjoint A B) :
    (open Classical in if h : (A ∪ B).Finite then ∑ p ∈ h.toFinset, f p else 0) =
      (open Classical in if h : A.Finite then ∑ p ∈ h.toFinset, f p else 0) +
      (open Classical in if h : B.Finite then ∑ p ∈ h.toFinset, f p else 0) := by
  classical
  have hAB : (A ∪ B).Finite := hA.union hB
  simp only [hAB, hA, hB, ↓reduceDIte]
  have heq : hAB.toFinset = hA.toFinset ∪ hB.toFinset := by
    ext x; simp [Set.Finite.mem_toFinset]
  have hdisj : Disjoint hA.toFinset hB.toFinset := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    exact disjoint_left.mp hD (hA.mem_toFinset.mp hxA) (hB.mem_toFinset.mp hxB)
  rw [heq, Finset.sum_union hdisj]

/-- Helper: scaled sum transfer along an `Equiv` with constant multiplier `c : ℤ`. -/
lemma p1bStep3_sum_eq_mul_of_equiv {α β : Type*} {S : Set α} {T : Set β} {f : α → ℤ} {g : β → ℤ}
    (c : ℤ) (e : S ≃ T) (hfg : ∀ p : S, g (e p).1 = c * f p.1) :
    (open Classical in if h : T.Finite then ∑ q ∈ h.toFinset, g q else 0) =
      c * (open Classical in if h : S.Finite then ∑ p ∈ h.toFinset, f p else 0) := by
  classical
  have h1 := uniDrv_sum_eq_of_equiv (f := fun p => c * f p) (g := g) e hfg
  rw [h1]
  by_cases hS : S.Finite
  · simp only [hS, ↓reduceDIte, Finset.mul_sum]
  · simp only [hS, ↓reduceDIte, mul_zero]

/-- Helper: congruence of classical finite-set sum under set equality (avoids `dite` motive issues). -/
lemma p1bStep3_sum_congr_set {α : Type*} {A B : Set α} (hAB : A = B) (f : α → ℤ) :
    (open Classical in if h : A.Finite then ∑ p ∈ h.toFinset, f p else 0) =
      (open Classical in if h : B.Finite then ∑ p ∈ h.toFinset, f p else 0) := by
  subst hAB; rfl

end SingleTubeHelpers

/-! ## Main Theorem — Single-Hit Tubing with Exact Sign-Sum & Partner Tracking -/

section SingleTubeMain

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 8000000 in
/-- **Single-Hit Guiding-Arc Tubing with Exact Sign-Sum (`p1bStep3_singleTube_generic_and_signSum`)**:
Tubes a generic cap `D : SmoothCap4D b_D` along a guiding arc on `F` from `(y_D, x_start)` into
a meridional + balanced-contraction pair `(D_merid, D_contr : SmoothCap4D b_merid)` hitting `F` at
`(0, x_end)`, even when `D` intersects BOTH `D_merid` and `D_contr` transversely!

Returns `D' : SmoothCap4D b_D` satisfying `P1BStep2GenericCap`, the exact sign-sum identity
`discSelfInterSignSum D' = discSelfInterSignSum D + ε_fl * (D · D_contr - D · D_merid)`,
collar preservation, `F`-hit removal, and all Zone-3 data needed by `p1bStep3_singleTube_partner_update`. -/
theorem p1bStep3_singleTube_generic_and_signSum
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_F b_D b_merid : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p)))
    (D : SmoothCap4D b_D)
    (hD_gen : P1BStep2GenericCap orient D)
    (D_merid : SmoothCap4D b_merid) (hM_inj : Function.Injective D_merid.disc.framing)
    (D_contr : SmoothCap4D b_merid)
    (hC_disj_M : Disjoint (D_contr.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hC_transv : ∀ x y : ClosedD2, x ≠ y → D_contr.disc.core x = D_contr.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D D_contr.disc) x.1 y.1 ≠ 0)
    (hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hC_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr.disc.core x = D_contr.disc.core y → D_contr.disc.core x ≠ D_contr.disc.core z)
    (hC_bal : discSelfInterSignSum orient D_contr.disc = 0)
    -- `D` vs `(D_merid, D_contr)` boundary, collar, transversality, finiteness, and triple-freeness:
    (hDbdy_disj_MC : Disjoint (range b_D.map) (range D_contr.disc.framing ∪ range D_merid.disc.framing))
    (hMbdy_disj_D : Disjoint (range b_merid.map) (range D.disc.core))
    (hMbdy_disj_F : Disjoint (range b_merid.map) (range F.core))
    (hMcol_disj_D : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (range D.disc.core))
    (hMcol_disj_F : Disjoint (D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (range F.core))
    (hDM_tr : ∀ u v : ClosedD2, D.disc.core u = D_merid.disc.core v →
      ‖u.1‖ < 1 ∧ ‖v.1‖ < 2 / 3 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_merid.disc) u.1 v.1 ≠ 0)
    (hDC_tr : ∀ u v : ClosedD2, D.disc.core u = D_contr.disc.core v →
      ‖u.1‖ < 1 ∧ ‖v.1‖ < 1 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_contr.disc) u.1 v.1 ≠ 0)
    (hDM_fin : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = D_merid.disc.core p.2}.Finite)
    (hDC_fin : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = D_contr.disc.core p.2}.Finite)
    (hnt_DDM : ∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → D.disc.core u₁ = D.disc.core u₂ → D.disc.core u₁ ≠ D_merid.disc.core v)
    (hnt_DDC : ∀ u₁ u₂ v : ClosedD2, u₁ ≠ u₂ → D.disc.core u₁ = D.disc.core u₂ → D.disc.core u₁ ≠ D_contr.disc.core v)
    (hnt_DCC : ∀ u v₁ v₂ : ClosedD2, v₁ ≠ v₂ → D_contr.disc.core v₁ = D_contr.disc.core v₂ →
      D.disc.core u ≠ D_contr.disc.core v₁)
    -- Guiding arc hypotheses:
    {x_start x_end : Euc2} (hx_start : x_start ∈ OpenD2) (hx_end : x_end ∈ OpenD2) (hx_ne : x_start ≠ x_end)
    {Z : Set Euc2} (hZ_fin : Z.Finite) (hx_start_Z : x_start ∉ Z) (hx_end_Z : x_end ∉ Z)
    {y_D : Euc2} (hy_D : y_D ∈ OpenD2)
    (hDF_eq : discCoreMap4D D.disc y_D = discCoreMap4D F x_start)
    (hDF_transv : manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D F) y_D x_start ≠ 0)
    (hMF_eq : discCoreMap4D D_merid.disc 0 = discCoreMap4D F x_end)
    (hMF_transv : manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0 ≠ 0)
    (hF_arc_inj : ∀ x₁ x₂ : Euc2, x₁ ∈ OpenD2 \ Z → x₂ ∈ OpenD2 \ Z → discCoreMap4D F x₁ = discCoreMap4D F x₂ → x₁ = x₂)
    (hF_no_self : ∀ x₁ ∈ OpenD2 \ Z, ∀ x₂ : ClosedD2, F.core x₂ = discCoreMap4D F x₁ → x₂.1 = x₁)
    (hD_avoid_arc : ∀ x : ClosedD2, D.disc.core x ∈ discCoreMap4D F '' (OpenD2 \ Z) → x.1 = y_D)
    (hM_only : ∀ w u : ClosedD2, D_merid.disc.core w = F.core u → w.1 = 0 ∧ u.1 = x_end)
    (hC_disj_F : Disjoint (range D_contr.disc.core) (range F.core))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bdy : range b_merid.map ⊆ V_seam) (hVseam_K : Disjoint V_seam K)
    -- Avoidance & pre-zoom sets:
    {C_avoid K_ext_hit : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj : Disjoint (discCoreMap4D F '' (OpenD2 \ Z)) C_avoid)
    (hBdy_avoid_C : Disjoint (range b_merid.map) C_avoid)
    (hbD_in_C : range b_D.map ⊆ C_avoid)
    (hKext_cpt : IsCompact K_ext_hit) (hD_sub_Kext : range D.disc.core ⊆ K_ext_hit)
    (hMbdy_disj_Kext : Disjoint (range b_merid.map) K_ext_hit)
    {r_tube_max ρ_cap : ℝ} (hr_tube_max : 0 < r_tube_max) (hρ_cap : 0 < ρ_cap) :
    ∃ (D' : SmoothCap4D b_D) (flip_b : Bool) (ρ₀ δ_s a_pre a_z : ℝ)
      (ha_pre : 1 ≤ a_pre) (ha_z : 1 ≤ a_z) (U_tube V_s0 : Set M),
      0 < ρ₀ ∧ ρ₀ ≤ min ρ_cap (1 / 4) ∧ Metric.closedBall y_D ρ₀ ⊆ OpenD2 ∧
      0 < δ_s ∧ δ_s ≤ 1 / 8 ∧
      IsOpen V_s0 ∧ V_s0 ⊆ V_seam ∧ Disjoint V_s0 (range D.disc.core) ∧
      Disjoint V_s0 C_avoid ∧ Disjoint U_tube C_avoid ∧ Disjoint U_tube V_s0 ∧
      ((if flip_b then (-1 : ℤ) else 1) =
        manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D.disc) x_start y_D *
          manifoldTransverseSign4D orient (discCoreMap4D F) (discCoreMap4D D_merid.disc) x_end 0) ∧
      P1BStep2GenericCap orient D' ∧
      discSelfInterSignSum orient D'.disc =
        discSelfInterSignSum orient D.disc +
          (if flip_b then (-1 : ℤ) else 1) *
            (uniDrvDiscDiscSum4D orient D.disc D_contr.disc -
             uniDrvDiscDiscSum4D orient D.disc D_merid.disc) ∧
      -- Zone-1, Zone-2, Zone-3 formulas:
      (∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc2) - y_D‖ → D'.disc.core x = D.disc.core x) ∧
      (∀ x : Euc2, x ∈ OpenD2 → ρ₀ < ‖x - y_D‖ → discCoreMap4D D'.disc =ᶠ[𝓝 x] discCoreMap4D D.disc) ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ < ρ₀ → D'.disc.core x ∈ U_tube) ∧
      (∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
        D'.disc.core x = discCoreMap4D D_contr.disc
          (radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D))))))) ∧
      (∀ x : Euc2, ‖x - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
        discCoreMap4D D'.disc =ᶠ[𝓝 x] fun q =>
          discCoreMap4D D_contr.disc
            (radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D))))))) ∧
      (∀ x : ClosedD2, (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 →
        D'.disc.core x ∈ V_s0) ∧
      (∀ x : ClosedD2, 1 / 2 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2 →
        D'.disc.core x ∈ D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∧
      (∀ x : ClosedD2, 5 / 8 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ < 1 / 2 * ρ₀ →
        D'.disc.core x = discCoreMap4D D_merid.disc
          (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D))))) ∧
      (∀ x : Euc2, 5 / 8 * ρ₀ ^ 2 < ‖x - y_D‖ → ‖x - y_D‖ < 1 / 2 * ρ₀ →
        discCoreMap4D D'.disc =ᶠ[𝓝 x] fun q =>
          discCoreMap4D D_merid.disc
            (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (q - y_D))))) ∧
      -- Pre-zoom guarantee on `K_ext_hit`:
      (∀ v : ClosedD2, D_contr.disc.core v ∈ K_ext_hit → ‖radZoomInv2D a_pre v.1‖ < 1 / 2) ∧
      -- `F`-hit removal (`‖x - y_D‖ < ρ₀ → D'.disc.core x ∉ range F.core`):
      (∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ < ρ₀ → D'.disc.core x ∉ range F.core) ∧
      -- Framing range, `U_tube ⊆ range F.framing`, open framing range & outer collar preservation:
      U_tube ⊆ range F.framing ∧
      range D'.disc.framing ⊆ range D.disc.framing ∪ U_tube ∪ range D_contr.disc.framing ∪
        range D_merid.disc.framing ∪ V_s0 ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∪ U_tube ∪
          range D_contr.disc.framing ∪ range D_merid.disc.framing ∪ V_s0 ∧
      (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
        D'.disc.framing p = D.disc.framing p) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hyD_cl : y_D ∈ ClosedD2 := Metric.ball_subset_closedBall hy_D
  let y_Dc : ClosedD2 := ⟨y_D, hyD_cl⟩
  -- Step 1: Pre-zoom `D_contr` by `a_pre ≥ 1` so `D_contr.core v ∈ K_ext_hit → ‖radZoomInv2D a_pre v‖ < 1/2`!
  have hKext_pre_lt : ∀ v : ClosedD2, D_contr.disc.core v ∈ K_ext_hit → ‖v.1‖ < 1 := fun v hv => by
    by_contra hge
    have hv1 : ‖v.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hge)
    let pv : attachingRegion := ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
    exact disjoint_left.mp hMbdy_disj_Kext ⟨pv, (D_contr.disc.agrees_boundary pv).symm⟩ hv
  have hPre_cpt : IsCompact {v : ClosedD2 | D_contr.disc.core v ∈ K_ext_hit} :=
    (hKext_cpt.isClosed.preimage D_contr.disc.core.continuous).isCompact
  obtain ⟨r_hit, hr_hit_0, hr_hit_1, hr_hit_bd⟩ :
      ∃ r_hit : ℝ, 0 ≤ r_hit ∧ r_hit < 1 ∧ ∀ v : ClosedD2, D_contr.disc.core v ∈ K_ext_hit → ‖v.1‖ ≤ r_hit := by
    by_cases hne : {v : ClosedD2 | D_contr.disc.core v ∈ K_ext_hit}.Nonempty
    · obtain ⟨v₀, hv₀, hmax⟩ := hPre_cpt.exists_isMaxOn hne
        (continuous_norm.comp continuous_subtype_val).continuousOn
      exact ⟨‖v₀.1‖, norm_nonneg _, hKext_pre_lt v₀ hv₀, fun v hv => hmax hv⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun v hv => False.elim (hne ⟨v, hv⟩)⟩
  let a_pre : ℝ := max 1 (4 / (1 - r_hit ^ 2))
  have ha_pre : 1 ≤ a_pre := le_max_left _ _
  have ha_pre_ge : 4 / (1 - r_hit ^ 2) ≤ a_pre := le_max_right _ _
  let D_contr_z : SmoothCap4D b_merid := D_contr.radZoom ha_pre
  have hInv_lt_half : ∀ v : ClosedD2, D_contr.disc.core v ∈ K_ext_hit → ‖radZoomInv2D a_pre v.1‖ < 1 / 2 := by
    intro v hv
    have hv_dom : (a_pre - 1) * ‖v.1‖ ^ 2 < a_pre := by
      have h1 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
      nlinarith
    by_contra hge; push Not at hge
    have hgt := radZoom2D_norm_gt_of_ge_half hr_hit_0 hr_hit_1 ha_pre ha_pre_ge hge
    rw [radZoom2D_rightInv ha_pre hv_dom] at hgt
    linarith [hr_hit_bd v hv]
  have hCz_disj_M : Disjoint (D_contr_z.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (D_merid.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) := by
    rw [D_contr.radZoom_open_eq ha_pre]; exact hC_disj_M
  have hCz_tr : ∀ x y : ClosedD2, x ≠ y → D_contr_z.disc.core x = D_contr_z.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D_contr_z.disc) (discCoreMap4D D_contr_z.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    rw [(D_contr.radZoom_core_props orient ha_pre).2 x y hEq]
    have hne' : (⟨radZoom2D a_pre x.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_pre x.1).mpr
          (mem_closedBall_zero_iff.mp x.2))⟩ : ClosedD2) ≠
        ⟨radZoom2D a_pre y.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_pre y.1).mpr
          (mem_closedBall_zero_iff.mp y.2))⟩ := fun h => hne (Subtype.ext (by
      have := congrArg (fun z : ClosedD2 => radZoomInv2D a_pre z.1) h
      simpa [radZoom2D_leftInv ha_pre] using this))
    exact hC_transv _ _ hne' hEq
  have hCz_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr_z.disc.core p.1 = D_contr_z.disc.core p.2}.Finite := by
    let f : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨radZoom2D a_pre p.1.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_pre p.1.1).mpr (mem_closedBall_zero_iff.mp p.1.2))⟩,
       ⟨radZoom2D a_pre p.2.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_pre p.2.1).mpr (mem_closedBall_zero_iff.mp p.2.2))⟩)
    have hf_inj : Injective f := fun p q h => by
      have h1 := congrArg (fun r : ClosedD2 × ClosedD2 => radZoomInv2D a_pre r.1.1) h
      have h2 := congrArg (fun r : ClosedD2 × ClosedD2 => radZoomInv2D a_pre r.2.1) h
      simp only [f, radZoom2D_leftInv ha_pre] at h1 h2
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    refine (hC_fin.preimage hf_inj.injOn).subset fun p ⟨hne, hEq⟩ =>
      ⟨fun h => hne (Subtype.ext (by
        have := congrArg (fun z : ClosedD2 => radZoomInv2D a_pre z.1) h
        simpa [f, radZoom2D_leftInv ha_pre] using this)), hEq⟩
  have hCz_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_contr_z.disc.core x = D_contr_z.disc.core y → D_contr_z.disc.core x ≠ D_contr_z.disc.core z := by
    intro x y z hxy hxz hyz hEq
    let lift : ClosedD2 → ClosedD2 := fun u =>
      ⟨radZoom2D a_pre u.1, mem_closedBall_zero_iff.mpr ((radZoom2D_norm_le_one_iff ha_pre u.1).mpr (mem_closedBall_zero_iff.mp u.2))⟩
    have hl_inj : Injective lift := fun a b h => Subtype.ext (by
      have := congrArg (fun w : ClosedD2 => radZoomInv2D a_pre w.1) h
      simpa [lift, radZoom2D_leftInv ha_pre] using this)
    exact hC_nt (lift x) (lift y) (lift z) (fun h => hxy (hl_inj h)) (fun h => hxz (hl_inj h))
      (fun h => hyz (hl_inj h)) hEq
  have hC_ord_fin : (orderedDPSet4D (discCoreMap4D D_contr.disc)).Finite := by
    have : Finite {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_contr.disc.core p.1 = D_contr.disc.core p.2} := hC_fin.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv _ (uniDrv_orderedDPSet_equiv_closedD2 D_contr.disc).symm)
  have hCz_bal : discSelfInterSignSum orient D_contr_z.disc = 0 := by
    rw [D_contr.radZoom_signSum orient ha_pre hC_ord_fin, hC_bal]
  have hCz_core_rng : range D_contr_z.disc.core = range D_contr.disc.core := by
    ext m; constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨v, rfl⟩
      have hv_dom : (a_pre - 1) * ‖v.1‖ ^ 2 < a_pre := by
        have h1 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
        nlinarith
      let u : ClosedD2 := ⟨radZoomInv2D a_pre v.1, mem_closedBall_zero_iff.mpr
        ((radZoom2D_norm_le_one_iff ha_pre _).mp (by rw [radZoom2D_rightInv ha_pre hv_dom]; exact mem_closedBall_zero_iff.mp v.2))⟩
      refine ⟨u, ?_⟩
      change D_contr.disc.core ⟨radZoom2D a_pre (radZoomInv2D a_pre v.1), _⟩ = D_contr.disc.core v
      congr 1; exact Subtype.ext (radZoom2D_rightInv ha_pre hv_dom)
  have hF_arc_sub_rng : discCoreMap4D F '' (OpenD2 \ Z) ⊆ range F.core := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, Metric.ball_subset_closedBall hx.1⟩, (discCoreMap4D_eq_core F ⟨x, Metric.ball_subset_closedBall hx.1⟩).symm⟩
  have hCz_avoid_arc : Disjoint (range D_contr_z.disc.core) (discCoreMap4D F '' (OpenD2 \ Z)) := by
    rw [hCz_core_rng]; exact hC_disj_F.mono_right hF_arc_sub_rng
  -- Step 2: Choose `ρ_safe > 0` separating `y_D` from all self-DPs of `D`, all `D ∩ (D_merid ∪ D_contr)` hits,
  -- and bounding `ρ_safe` below every `‖w‖` for `(u, w) ∈ D ∩ D_merid`!
  have hyD_not_Ddp : ∀ u : ClosedD2, u ≠ y_Dc → D.disc.core u ≠ D.disc.core y_Dc := by
    intro u hne hEq
    have hmem : D.disc.core u ∈ discCoreMap4D F '' (OpenD2 \ Z) := by
      rw [hEq, ← discCoreMap4D_eq_core D.disc y_Dc]; exact ⟨x_start, ⟨hx_start, hx_start_Z⟩, hDF_eq.symm⟩
    exact hne (Subtype.ext (hD_avoid_arc u hmem))
  have hyD_not_M : ∀ v : ClosedD2, D.disc.core y_Dc ≠ D_merid.disc.core v := by
    intro v hEq
    have hEq' : D_merid.disc.core v = F.core ⟨x_start, Metric.ball_subset_closedBall hx_start⟩ := by
      rw [← hEq, ← discCoreMap4D_eq_core D.disc y_Dc, ← discCoreMap4D_eq_core F ⟨x_start, Metric.ball_subset_closedBall hx_start⟩]
      exact hDF_eq
    exact hx_ne (hM_only v ⟨x_start, Metric.ball_subset_closedBall hx_start⟩ hEq').2
  have hyD_not_C : ∀ v : ClosedD2, D.disc.core y_Dc ≠ D_contr.disc.core v := by
    intro v hEq
    have hmem : D_contr.disc.core v ∈ range F.core :=
      ⟨⟨x_start, Metric.ball_subset_closedBall hx_start⟩, by
        rw [← discCoreMap4D_eq_core F ⟨x_start, Metric.ball_subset_closedBall hx_start⟩, ← hDF_eq,
          discCoreMap4D_eq_core D.disc y_Dc, hEq]⟩
    exact disjoint_left.mp hC_disj_F (mem_range_self v) hmem
  have hDM_w_ne0 : ∀ u v : ClosedD2, D.disc.core u = D_merid.disc.core v → v.1 ≠ 0 := by
    intro u v hEq hv0
    have hmem : D.disc.core u ∈ discCoreMap4D F '' (OpenD2 \ Z) := by
      rw [hEq, ← discCoreMap4D_eq_core D_merid.disc v, hv0, hMF_eq]
      exact ⟨x_end, ⟨hx_end, hx_end_Z⟩, rfl⟩
    have hu_yD : u = y_Dc := Subtype.ext (hD_avoid_arc u hmem)
    exact hyD_not_M v (hu_yD ▸ hEq)
  let S_bad_r : Finset ℝ :=
    (hD_gen.dp_fin.toFinset.image fun p => ‖p.1.1 - y_D‖) ∪
    (hDM_fin.toFinset.image fun p => ‖p.1.1 - y_D‖) ∪
    (hDM_fin.toFinset.image fun p => ‖p.2.1‖) ∪
    (hDC_fin.toFinset.image fun p => ‖p.1.1 - y_D‖)
  have hSbad_pos : ∀ r ∈ S_bad_r, 0 < r := by
    intro r hr
    simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq] at hr
    rcases hr with (((⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hyD_not_Ddp p.2 (fun h2 => hp.1 (Subtype.ext (h.trans (congrArg Subtype.val h2).symm)))
        (hp.2.symm.trans (by congr 1; exact Subtype.ext h)))
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hyD_not_M p.2 (by rw [← hp]; congr 1; exact Subtype.ext h.symm))
    · exact norm_pos_iff.mpr (hDM_w_ne0 p.1 p.2 hp)
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hyD_not_C p.2 (by rw [← hp]; congr 1; exact Subtype.ext h.symm))
  let ρ_safe : ℝ := min ρ_cap (if hne : S_bad_r.Nonempty then S_bad_r.min' hne / 2 else 1)
  have hρsafe_pos : 0 < ρ_safe := by
    refine lt_min hρ_cap ?_
    split_ifs with hne
    · exact half_pos ((Finset.lt_min'_iff S_bad_r hne).mpr hSbad_pos)
    · exact zero_lt_one
  have hρsafe_lt_bad : ∀ r ∈ S_bad_r, ρ_safe < r := by
    intro r hr
    have hne : S_bad_r.Nonempty := ⟨r, hr⟩
    have hle1 : ρ_safe ≤ S_bad_r.min' hne / 2 := (min_le_right _ _).trans (by simp [hne])
    have hle2 : S_bad_r.min' hne ≤ r := Finset.min'_le _ _ hr
    have hpos : 0 < S_bad_r.min' hne := (Finset.lt_min'_iff S_bad_r hne).mpr hSbad_pos
    linarith
  -- Step 3: Shrink `V_seam` to `V_seam' := V_seam ∩ (range D.disc.core ∪ range F.core)ᶜ`.
  let V_seam' : Set M := V_seam ∩ (range D.disc.core ∪ range F.core)ᶜ
  have hVseam'_open : IsOpen V_seam' :=
    hVseam_open.inter (((isCompact_range D.disc.core.continuous).union (isCompact_range F.core.continuous)).isClosed.isOpen_compl)
  have hVseam'_bdy : range b_merid.map ⊆ V_seam' := fun m hm =>
    ⟨hVseam_bdy hm, fun h => h.elim (disjoint_left.mp hMbdy_disj_D hm) (disjoint_left.mp hMbdy_disj_F hm)⟩
  have hVseam'_K : Disjoint V_seam' K := hVseam_K.mono_left inter_subset_left
  -- Step 4: Invoke `p1bStep3_disc_tube_along_guiding_arc_into_cap_with_zoom`!
  have hM_only_arc : ∀ w : ClosedD2, D_merid.disc.core w ∈ discCoreMap4D F '' (OpenD2 \ Z) → w.1 = 0 := by
    rintro w ⟨x, hx, hEq⟩
    exact (hM_only w ⟨x, Metric.ball_subset_closedBall hx.1⟩
      (hEq.symm.trans (discCoreMap4D_eq_core F ⟨x, Metric.ball_subset_closedBall hx.1⟩))).1
  obtain ⟨D'_disc, flip_b, D_cz, _F_cap, ρ₀, δ_s, _r_in, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, hcl_open, hδs0, hδs8, _hrin0, _hrin_lt, hrout_le,
      _hKarc_cpt, hKarc_sub, _hxs_K, _hxe_K, hUtube_sub, hKarc_disj_C,
      hVs0_open, hVs0_sub, _hbdy_Vs0, hVs0_disj_C, hUtube_disj_Vs0,
      hflip_sign, ⟨a_z, ha_z, hDcz_eq⟩, _hCz_rng, _hCz_core_rng,
      hCz_dp, hCz_dp_fin, hCz_dp_nt, hCz_dp_bal, hD'_bij,
      hZ1_core, hZ1_ev, _hZ3_Fcap, hZ3a_core, hZ3a_ev, hZ3b_Vs0, hZ3b'_Mcol,
      hZ3c_core, hZ3c_ev, hZ3_inj_outer, hZ3_disj_in_out,
      hZ2_inj, hZ2_Utube, hZ2_disj_Z1, hZ2_disj_Z3, hZ2_disj_F,
      hD'_rng, hD'_int, hD'_col⟩ :=
    p1bStep3_disc_tube_along_guiding_arc_into_cap_with_zoom orient F hF_bij D D_merid hM_inj
      D_contr_z hCz_disj_M hCz_tr hCz_fin hCz_nt hCz_bal
      hx_start hx_end hx_ne hZ_fin hx_start_Z hx_end_Z hy_D
      hDF_eq hDF_transv hMF_eq hMF_transv hF_arc_inj hF_no_self hD_avoid_arc
      hM_only_arc (hMcol_disj_F.mono_right hF_arc_sub_rng) hCz_avoid_arc
      V_seam' hVseam'_open hVseam'_bdy hVseam'_K (hMbdy_disj_F.mono_right hF_arc_sub_rng)
      hC_cpt hC_disj hBdy_avoid_C hr_tube_max hρsafe_pos
  have hρ₀_le_safe : ρ₀ ≤ ρ_safe := hρ₀_le.trans (min_le_left _ _)
  have hρ₀_le_cap : ρ₀ ≤ min ρ_cap (1 / 4) := le_min (hρ₀_le_safe.trans (min_le_left _ _)) (hρ₀_le.trans (min_le_right _ _))
  have hρ₀_qtr : ρ₀ ≤ 1 / 4 := hρ₀_le.trans (min_le_right _ _)
  have hUtube_disj_C : Disjoint U_tube C_avoid := hKarc_disj_C.mono_left hUtube_sub
  have hVs0_disj_D : Disjoint V_s0 (range D.disc.core) :=
    disjoint_left.mpr fun m hm hD => (hVs0_sub hm).2 (Or.inl hD)
  have hVs0_disj_F : Disjoint V_s0 (range F.core) :=
    disjoint_left.mpr fun m hm hF => (hVs0_sub hm).2 (Or.inr hF)
  have hD'_open_disj_bdy : Disjoint (D'_disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_D.map) := by
    rw [disjoint_left]; rintro m hm hm_b
    rcases hD'_int hm with (((h1 | h2) | h3) | h4) | h5
    · exact disjoint_left.mp D.open_disj_bdy h1 hm_b
    · exact disjoint_left.mp hUtube_disj_C h2 (hbD_in_C hm_b)
    · rw [D_contr.radZoom_range_eq ha_pre] at h3
      exact disjoint_left.mp hDbdy_disj_MC hm_b (Or.inl h3)
    · exact disjoint_left.mp hDbdy_disj_MC hm_b (Or.inr h4)
    · exact disjoint_left.mp hVs0_disj_C h5 (hbD_in_C hm_b)
  let D' : SmoothCap4D b_D := ⟨D'_disc, hD'_bij, hD'_open_disj_bdy⟩
  -- Explicit Zone-3a and Zone-3c maps and their inverses:
  let φ_cz : Euc2 → Euc2 := fun x =>
    radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D)))))
  let h_m : Euc2 → Euc2 := fun x =>
    flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (x - y_D)))
  have hDcz_core_eq : ∀ q : Euc2, discCoreMap4D D_cz.disc (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D))) =
      discCoreMap4D D_contr.disc (φ_cz q) := fun q => by
    subst hDcz_eq
    change discCoreMap4D (((D_contr.radZoom ha_pre).flipU flip_b).radZoom ha_z).disc _ = _
    rw [((D_contr.radZoom ha_pre).flipU flip_b).radZoom_core_props orient ha_z |>.1,
      (D_contr.radZoom ha_pre).flipU_core_eq flip_b,
      (D_contr.radZoom_core_props orient ha_pre).1]
  have hZ3a_core' : ∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
      D'.disc.core x = discCoreMap4D D_contr.disc (φ_cz x.1) := fun x hx =>
    (hZ3a_core x hx).trans (hDcz_core_eq x.1)
  have hZ3a_ev' : ∀ x : Euc2, ‖x - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
      discCoreMap4D D'.disc =ᶠ[𝓝 x] fun q => discCoreMap4D D_contr.disc (φ_cz q) := fun x hx =>
    (hZ3a_ev x hx).trans (Filter.Eventually.of_forall hDcz_core_eq)
  have hφ_in_cl : ∀ x : Euc2, ‖x - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) → φ_cz x ∈ ClosedD2 := fun x hx => by
    have hu_le : ‖ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D))‖ ≤ 1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
        abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
      have h1 : ‖x - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 := by nlinarith
      have hmul : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) = 1 := by field_simp [hρ₀_pos.ne']
      calc ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖x - y_D‖)
          = ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * ‖x - y_D‖ := by ring
        _ ≤ ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := hmul
    rw [mem_closedBall_zero_iff]
    exact (radZoom2D_norm_le_one_iff ha_pre _).mpr
      (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z _).mpr hu_le)
  have hφ_hit_Kext_lt : ∀ x : ClosedD2, ‖x.1 - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
      D'.disc.core x ∈ K_ext_hit → ‖x.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
    intro x hx hmem
    rw [hZ3a_core' x hx] at hmem
    let v : ClosedD2 := ⟨φ_cz x.1, hφ_in_cl x.1 hx⟩
    have hv_mem : D_contr.disc.core v ∈ K_ext_hit := by
      rwa [← discCoreMap4D_eq_core D_contr.disc v]
    have hinv_lt : ‖radZoomInv2D a_pre v.1‖ < 1 / 2 := hInv_lt_half v hv_mem
    have hnorm_rz : ‖radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x.1 - y_D)))‖ < 1 / 2 := by
      simpa [v, φ_cz, radZoom2D_leftInv ha_pre, flipEuc2_norm] using hinv_lt
    have hu_le1 : ‖ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x.1 - y_D))‖ ≤ 1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
        abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
      have h1 : ‖x.1 - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 := by nlinarith
      have hmul : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) = 1 := by field_simp [hρ₀_pos.ne']
      calc ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖x.1 - y_D‖)
          = ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * ‖x.1 - y_D‖ := by ring
        _ ≤ ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := hmul
    have hu_lt : ‖ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x.1 - y_D))‖ < 1 / 2 :=
      lt_of_le_of_lt (p1bStep3_norm_le_radZoom2D ha_z hu_le1) hnorm_rz
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
      abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)] at hu_lt
    have hmul : 1 / 2 * ρ₀ ^ 2 * (ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖x.1 - y_D‖)) = ‖x.1 - y_D‖ := by
      field_simp [hρ₀_pos.ne']
    nlinarith [mul_lt_mul_of_pos_left hu_lt (show 0 < 1 / 2 * ρ₀ ^ 2 by positivity)]
  let ψ_cz : Euc2 → Euc2 := fun v =>
    y_D + (1 / 2 * ρ₀ ^ 2) • radZoomInv2D a_z (flipEuc2 flip_b (radZoomInv2D a_pre v))
  have hψ_cz_props : ∀ v : ClosedD2, D_contr.disc.core v ∈ K_ext_hit →
      ‖ψ_cz v.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ψ_cz v.1 ∈ OpenD2 ∧ φ_cz (ψ_cz v.1) = v.1 := by
    intro v hv
    have hv_dom : (a_pre - 1) * ‖v.1‖ ^ 2 < a_pre := by
      have h1 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
      nlinarith
    set u₁ := radZoomInv2D a_pre v.1
    have hu₁_lt : ‖u₁‖ < 1 / 2 := hInv_lt_half v hv
    set u₂ := flipEuc2 flip_b u₁
    have hu₂_lt : ‖u₂‖ < 1 / 2 := by rw [flipEuc2_norm]; exact hu₁_lt
    have hu₂_dom : (a_z - 1) * ‖u₂‖ ^ 2 < a_z := by
      have h1 : ‖u₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₂]
      nlinarith
    set u₃ := radZoomInv2D a_z u₂
    have hu₃_le1 : ‖u₃‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha_z u₃).mp
      (by rw [radZoom2D_rightInv ha_z hu₂_dom]; linarith)
    have hu₃_lt : ‖u₃‖ < 1 / 2 := lt_of_le_of_lt (p1bStep3_norm_le_radZoom2D ha_z hu₃_le1)
      (by rw [radZoom2D_rightInv ha_z hu₂_dom]; exact hu₂_lt)
    have hdist : ‖ψ_cz v.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
      simp only [ψ_cz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < 1 / 2 * ρ₀ ^ 2 by positivity)]
      nlinarith [sq_pos_of_pos hρ₀_pos]
    have hopen : ψ_cz v.1 ∈ OpenD2 := hcl_open (by
      rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hρ₀_qtr, hρ₀_pos])
    have hright : φ_cz (ψ_cz v.1) = v.1 := by
      have hsc : ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (ψ_cz v.1 - y_D)) = u₃ := by
        simp only [ψ_cz, add_sub_cancel_left, smul_smul]
        have h1 : ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2)) = 1 := by field_simp [hρ₀_pos.ne']
        rw [h1, one_smul]
      dsimp only [φ_cz]
      rw [hsc]
      change radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (radZoomInv2D a_z u₂))) = v.1
      rw [radZoom2D_rightInv ha_z hu₂_dom]
      change radZoom2D a_pre (flipEuc2 flip_b (flipEuc2 flip_b u₁)) = v.1
      rw [flipEuc2_involutive]
      exact radZoom2D_rightInv ha_pre hv_dom
    exact ⟨hdist, hopen, hright⟩
  have hφ_inj : Injective φ_cz := by
    intro x₁ x₂ hEq
    have h1 := congrArg (radZoomInv2D a_pre) hEq
    simp only [φ_cz, radZoom2D_leftInv ha_pre] at h1
    have h2 := congrArg (flipEuc2 flip_b) h1
    simp only [flipEuc2_involutive] at h2
    have h3 := congrArg (radZoomInv2D a_z) h2
    simp only [radZoom2D_leftInv ha_z] at h3
    have h4 := smul_right_injective Euc2 (inv_ne_zero hρ₀_pos.ne') h3
    have h5 := smul_right_injective Euc2 (inv_ne_zero (half_pos hρ₀_pos).ne') h4
    exact sub_left_injective h5
  let ψ_m : Euc2 → Euc2 := fun w => y_D + (ρ₀ / 2) • circleInv2D (ρ₀⁻¹ • flipEuc2 flip_b w)
  have hψ_m_props : ∀ w : Euc2, ρ₀ < ‖w‖ → ‖w‖ < 4 / 5 →
      5 / 8 * ρ₀ ^ 2 < ‖ψ_m w - y_D‖ ∧ ‖ψ_m w - y_D‖ < 1 / 2 * ρ₀ ∧
      ψ_m w ∈ OpenD2 ∧ h_m (ψ_m w) = w := by
    intro w hlo hhi
    have hw_ne : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hfw_ne : ρ₀⁻¹ • flipEuc2 flip_b w ≠ 0 := by
      simp only [ne_eq, smul_eq_zero, inv_eq_zero, hρ₀_pos.ne', false_or]
      exact fun h => hw_ne (by
        have h1 := congrArg (flipEuc2 flip_b) h
        rw [flipEuc2_involutive] at h1
        exact h1.trans (flipEuc2CLE flip_b).map_zero)
    have hdist_eq : ‖ψ_m w - y_D‖ = 1 / 2 * ρ₀ ^ 2 / ‖w‖ := by
      simp only [ψ_m, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hρ₀_pos), circleInv2D_norm hfw_ne, abs_inv, abs_of_pos hρ₀_pos, flipEuc2_norm]
      field_simp [hρ₀_pos.ne', (norm_pos_iff.mpr hw_ne).ne']
    have hgt : 5 / 8 * ρ₀ ^ 2 < ‖ψ_m w - y_D‖ := by
      rw [hdist_eq, lt_div_iff₀ (by linarith : 0 < ‖w‖)]; nlinarith [sq_pos_of_pos hρ₀_pos]
    have hlt : ‖ψ_m w - y_D‖ < 1 / 2 * ρ₀ := by
      rw [hdist_eq, div_lt_iff₀ (by linarith : 0 < ‖w‖)]; nlinarith
    have hopen : ψ_m w ∈ OpenD2 := hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
    have hright : h_m (ψ_m w) = w := by
      simp only [h_m, ψ_m, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (half_pos hρ₀_pos).ne',
        one_smul, circleInv2D_invol hfw_ne, mul_inv_cancel₀ hρ₀_pos.ne', flipEuc2_involutive]
    exact ⟨hgt, hlt, hopen, hright⟩
  have hhm_norm : ∀ x : Euc2, 5 / 8 * ρ₀ ^ 2 ≤ ‖x - y_D‖ → ‖x - y_D‖ < 1 / 2 * ρ₀ →
      ρ₀ < ‖h_m x‖ ∧ ‖h_m x‖ ≤ 4 / 5 ∧ h_m x ∈ ClosedD2 := by
    intro x hlo hhi
    have hpos : 0 < ‖x - y_D‖ := by nlinarith [sq_pos_of_pos hρ₀_pos]
    have hne : (ρ₀ / 2)⁻¹ • (x - y_D) ≠ 0 := by
      simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ₀_pos).ne', false_or]
      exact norm_pos_iff.mp hpos
    have hnorm : ‖h_m x‖ = 1 / 2 * ρ₀ ^ 2 / ‖x - y_D‖ := by
      simp only [h_m, flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos,
        circleInv2D_norm hne, abs_inv, abs_of_pos (half_pos hρ₀_pos)]
      field_simp [hρ₀_pos.ne', hpos.ne']
    have h1 : ρ₀ < ‖h_m x‖ := by rw [hnorm, lt_div_iff₀ hpos]; nlinarith
    have h2 : ‖h_m x‖ ≤ 4 / 5 := by rw [hnorm, div_le_iff₀ hpos]; nlinarith
    exact ⟨h1, h2, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hhm_inj : InjOn h_m {x : Euc2 | x ≠ y_D} := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have h1 := congrArg (flipEuc2 flip_b) hEq
    simp only [h_m, flipEuc2_involutive] at h1
    have h2 := smul_right_injective Euc2 hρ₀_pos.ne' h1
    have hne1 : (ρ₀ / 2)⁻¹ • (x₁ - y_D) ≠ 0 := by
      simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ₀_pos).ne', false_or]; exact sub_ne_zero.mpr hx₁
    have hne2 : (ρ₀ / 2)⁻¹ • (x₂ - y_D) ≠ 0 := by
      simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ₀_pos).ne', false_or]; exact sub_ne_zero.mpr hx₂
    have h3 := congrArg circleInv2D h2
    rw [circleInv2D_invol hne1, circleInv2D_invol hne2] at h3
    exact sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (half_pos hρ₀_pos).ne') h3)
  -- Step 5: `F`-hit removal inside `ball y_D ρ₀`:
  have hF_hits_off_ball : ∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ < ρ₀ → D'.disc.core x ∉ range F.core := by
    intro x hx ⟨uF, hEq⟩
    by_cases h2 : 1 / 2 * ρ₀ ≤ ‖x.1 - y_D‖
    · exact hZ2_disj_F x uF h2 hx hEq.symm
    · push Not at h2
      by_cases h3a : ‖x.1 - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
      · rw [hZ3a_core' x h3a] at hEq
        have hmem : D_contr.disc.core ⟨φ_cz x.1, hφ_in_cl x.1 h3a⟩ ∈ range F.core :=
          ⟨uF, hEq.trans (discCoreMap4D_eq_core D_contr.disc ⟨φ_cz x.1, hφ_in_cl x.1 h3a⟩)⟩
        exact disjoint_left.mp hC_disj_F (mem_range_self _) hmem
      · push Not at h3a
        by_cases h3b : ‖x.1 - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
        · exact disjoint_left.mp hVs0_disj_F (hZ3b_Vs0 x h3a.le h3b) ⟨uF, hEq⟩
        · push Not at h3b
          by_cases h3b' : ‖x.1 - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
          · exact disjoint_left.mp hMcol_disj_F (hZ3b'_Mcol x h3b.le h3b') ⟨uF, hEq⟩
          · push Not at h3b'
            rw [hZ3c_core x h3b'.le h2] at hEq
            have ⟨hlo, _, hcl⟩ := hhm_norm x.1 h3b'.le h2
            have h0 : h_m x.1 = 0 :=
              (hM_only ⟨h_m x.1, hcl⟩ uF ((discCoreMap4D_eq_core D_merid.disc ⟨h_m x.1, hcl⟩).symm.trans hEq.symm)).1
            rw [h0, norm_zero] at hlo; linarith
  -- Step 6: 6-Piece Decomposition of `S_all := {p | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2}`!
  let S_all : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}
  let S_11 : Set (ClosedD2 × ClosedD2) := {p ∈ S_all | ρ₀ < ‖p.1.1 - y_D‖ ∧ ρ₀ < ‖p.2.1 - y_D‖}
  let S_aa : Set (ClosedD2 × ClosedD2) := {p ∈ S_all | ‖p.1.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ‖p.2.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2}
  let S_1a : Set (ClosedD2 × ClosedD2) := {p ∈ S_all | ρ₀ < ‖p.1.1 - y_D‖ ∧ ‖p.2.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2}
  let S_a1 : Set (ClosedD2 × ClosedD2) := {p ∈ S_all | ‖p.1.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ρ₀ < ‖p.2.1 - y_D‖}
  let S_1c : Set (ClosedD2 × ClosedD2) :=
    {p ∈ S_all | ρ₀ < ‖p.1.1 - y_D‖ ∧ 5 / 8 * ρ₀ ^ 2 < ‖p.2.1 - y_D‖ ∧ ‖p.2.1 - y_D‖ < 1 / 2 * ρ₀}
  let S_c1 : Set (ClosedD2 × ClosedD2) :=
    {p ∈ S_all | 5 / 8 * ρ₀ ^ 2 < ‖p.1.1 - y_D‖ ∧ ‖p.1.1 - y_D‖ < 1 / 2 * ρ₀ ∧ ρ₀ < ‖p.2.1 - y_D‖}
  have h14_lt : (1 / 4 : ℝ) * ρ₀ ^ 2 < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
    have : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos; nlinarith [hδs8]
  have h58_lt : (5 / 8 : ℝ) * ρ₀ ^ 2 < 1 / 2 * ρ₀ := by nlinarith [hρ₀_pos, hρ₀_qtr]
  -- Helper: classify `(x, y) ∈ S_all` when `ρ₀ ≤ ‖x - y_D‖` and `‖y - y_D‖ < 1 / 2 * ρ₀`!
  have hClass_13 : ∀ {x y : ClosedD2}, ρ₀ ≤ ‖x.1 - y_D‖ → ‖y.1 - y_D‖ < 1 / 2 * ρ₀ →
      D'.disc.core x = D'.disc.core y →
      (ρ₀ < ‖x.1 - y_D‖ ∧ ‖y.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2) ∨
      (ρ₀ < ‖x.1 - y_D‖ ∧ 5 / 8 * ρ₀ ^ 2 < ‖y.1 - y_D‖ ∧ ‖y.1 - y_D‖ < 1 / 2 * ρ₀) := by
    intro x y hx hy hEq
    have hDx : D'.disc.core x = D.disc.core x := hZ1_core x hx
    have hy_in_D : D'.disc.core y ∈ range D.disc.core := ⟨x, hDx.symm.trans hEq⟩
    by_cases h3a : ‖y.1 - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
    · left
      have hylt := hφ_hit_Kext_lt y h3a (hD_sub_Kext hy_in_D)
      have hEq_C : D.disc.core x = D_contr.disc.core ⟨φ_cz y.1, hφ_in_cl y.1 h3a⟩ :=
        hDx.symm.trans (hEq.trans ((hZ3a_core' y h3a).trans
          (discCoreMap4D_eq_core D_contr.disc ⟨φ_cz y.1, hφ_in_cl y.1 h3a⟩)))
      have hx_gt : ρ₀ < ‖x.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
        simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact Or.inr ⟨(x, ⟨φ_cz y.1, hφ_in_cl y.1 h3a⟩), hEq_C, rfl⟩))
      exact ⟨hx_gt, hylt⟩
    · push Not at h3a
      by_cases h3b : ‖y.1 - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
      · exact False.elim (disjoint_left.mp hVs0_disj_D (hZ3b_Vs0 y h3a.le h3b) hy_in_D)
      · push Not at h3b
        by_cases h3b' : ‖y.1 - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
        · exact False.elim (disjoint_left.mp hMcol_disj_D (hZ3b'_Mcol y h3b.le h3b') hy_in_D)
        · push Not at h3b'
          right
          have ⟨_, _, hcl⟩ := hhm_norm y.1 h3b'.le hy
          have hEq_M : D.disc.core x = D_merid.disc.core ⟨h_m y.1, hcl⟩ :=
            hDx.symm.trans (hEq.trans ((hZ3c_core y h3b'.le hy).trans
              (discCoreMap4D_eq_core D_merid.disc ⟨h_m y.1, hcl⟩)))
          have hx_gt : ρ₀ < ‖x.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
            simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
            exact Or.inl (Or.inl (Or.inr ⟨(x, ⟨h_m y.1, hcl⟩), hEq_M, rfl⟩))))
          exact ⟨hx_gt, h3b', hy⟩
  have hSall_eq : S_all = S_11 ∪ S_aa ∪ S_1a ∪ S_a1 ∪ S_1c ∪ S_c1 := by
    ext ⟨x, y⟩; constructor
    · intro hxy
      rcases hxy with ⟨hne, hEq⟩
      by_cases hx1 : ρ₀ ≤ ‖x.1 - y_D‖
      · by_cases hy1 : ρ₀ ≤ ‖y.1 - y_D‖
        · left; left; left; left; left
          have hDxy : D.disc.core x = D.disc.core y := (hZ1_core x hx1).symm.trans (hEq.trans (hZ1_core y hy1))
          have hx_gt : ρ₀ < ‖x.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
            simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
            exact Or.inl (Or.inl (Or.inl ⟨(x, y), ⟨hne, hDxy⟩, rfl⟩))))
          have hy_gt : ρ₀ < ‖y.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
            simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
            exact Or.inl (Or.inl (Or.inl ⟨(y, x), ⟨hne.symm, hDxy.symm⟩, rfl⟩))))
          exact ⟨⟨hne, hEq⟩, hx_gt, hy_gt⟩
        · push Not at hy1
          by_cases hy2 : 1 / 2 * ρ₀ ≤ ‖y.1 - y_D‖
          · exact False.elim (hZ2_disj_Z1 y x hy2 hy1 hx1 (hEq.symm.trans (hZ1_core x hx1)))
          · push Not at hy2
            rcases hClass_13 hx1 hy2 hEq with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hne, hEq⟩, h1, h2⟩)))
            · exact Or.inl (Or.inr ⟨⟨hne, hEq⟩, h1, h2, h3⟩)
      · push Not at hx1
        by_cases hx2 : 1 / 2 * ρ₀ ≤ ‖x.1 - y_D‖
        · by_cases hy1 : ρ₀ ≤ ‖y.1 - y_D‖
          · exact False.elim (hZ2_disj_Z1 x y hx2 hx1 hy1 (hEq.trans (hZ1_core y hy1)))
          · push Not at hy1
            by_cases hy2 : 1 / 2 * ρ₀ ≤ ‖y.1 - y_D‖
            · exact False.elim (hne (hZ2_inj ⟨hx2, hx1⟩ ⟨hy2, hy1⟩ hEq))
            · exact False.elim (hZ2_disj_Z3 x y hx2 hx1 (not_le.mp hy2) hEq)
        · push Not at hx2
          by_cases hy1 : ρ₀ ≤ ‖y.1 - y_D‖
          · rcases hClass_13 hy1 hx2 hEq.symm with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
            · exact Or.inl (Or.inl (Or.inr ⟨⟨hne, hEq⟩, h2, h1⟩))
            · exact Or.inr ⟨⟨hne, hEq⟩, h2, h3, h1⟩
          · push Not at hy1
            by_cases hy2 : 1 / 2 * ρ₀ ≤ ‖y.1 - y_D‖
            · exact False.elim (hZ2_disj_Z3 y x hy2 hy1 hx2 hEq.symm)
            · push Not at hy2
              by_cases hx3 : ‖x.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2
              · by_cases hy3 : ‖y.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2
                · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hne, hEq⟩, hx3, hy3⟩))))
                · exact False.elim (disjoint_left.mp hZ3_disj_in_out ⟨x, hx3, rfl⟩ ⟨y, ⟨not_lt.mp hy3, hy2⟩, hEq.symm⟩)
              · by_cases hy3 : ‖y.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2
                · exact False.elim (disjoint_left.mp hZ3_disj_in_out ⟨y, hy3, rfl⟩ ⟨x, ⟨not_lt.mp hx3, hx2⟩, hEq⟩)
                · exact False.elim (hne (hZ3_inj_outer ⟨not_lt.mp hx3, hx2⟩ ⟨not_lt.mp hy3, hy2⟩ hEq))
    · rintro (((((h | h) | h) | h) | h) | h) <;> exact h.1
  -- Build the 6 explicit equivalences + sign formulas!
  let D_dps := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  let Cz_dps := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cz.disc.core p.1 = D_cz.disc.core p.2}
  let DC_hits := {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = D_contr.disc.core p.2}
  let DM_hits := {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = D_merid.disc.core p.2}
  let e_11 : D_dps ≃ S_11 :=
    { toFun := fun p =>
        have h1 : ρ₀ < ‖p.1.1.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
          simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact Or.inl (Or.inl (Or.inl ⟨p.1, p.2, rfl⟩))))
        have h2 : ρ₀ < ‖p.1.2.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
          simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact Or.inl (Or.inl (Or.inl ⟨(p.1.2, p.1.1), ⟨p.2.1.symm, p.2.2.symm⟩, rfl⟩))))
        ⟨p.1, ⟨p.2.1, (hZ1_core p.1.1 h1.le).trans (p.2.2.trans (hZ1_core p.1.2 h2.le).symm)⟩, h1, h2⟩
      invFun := fun q => ⟨q.1, q.2.1.1, (hZ1_core q.1.1 q.2.2.1.le).symm.trans (q.2.1.2.trans (hZ1_core q.1.2 q.2.2.2.le))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h11_sign : ∀ p : D_dps,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (e_11 p).1.1.1 (e_11 p).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1.1.1 p.1.2.1 := fun p => by
    have h1 := (e_11 p).2.2.1
    have h2 := (e_11 p).2.2.2
    have ho := hD_gen.dp_open p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2
      (fun h => p.2.1 (Subtype.ext h))
      ((discCoreMap4D_eq_core D.disc p.1.1).trans (p.2.2.trans (discCoreMap4D_eq_core D.disc p.1.2).symm))
    change manifoldTransverseSign4D orient (discCoreMap4D D'_disc) (discCoreMap4D D'_disc) p.1.1.1 p.1.2.1 = _
    rw [p1bStep3_sign_congr_nhds_left orient (hZ1_ev p.1.1.1 (mem_ball_zero_iff.mpr ho.1) h1),
      p1bStep3_sign_congr_nhds_right orient (hZ1_ev p.1.2.1 (mem_ball_zero_iff.mpr ho.2) h2)]
  let e_aa : Cz_dps ≃ S_aa :=
    { toFun := fun p =>
        have hlt := hCz_dp p.1.1 p.1.2 p.2.1 p.2.2
        let x1 : Euc2 := y_D + (1 / 2 * ρ₀ ^ 2) • p.1.1.1
        let x2 : Euc2 := y_D + (1 / 2 * ρ₀ ^ 2) • p.1.2.1
        have hx1_d : ‖x1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          simp only [x1, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (show 0 < 1 / 2 * ρ₀ ^ 2 by positivity)]
          nlinarith [hlt.1, sq_pos_of_pos hρ₀_pos]
        have hx2_d : ‖x2 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
          simp only [x2, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (show 0 < 1 / 2 * ρ₀ ^ 2 by positivity)]
          nlinarith [hlt.2.1, sq_pos_of_pos hρ₀_pos]
        have hx1_cl : x1 ∈ ClosedD2 := Metric.ball_subset_closedBall (hcl_open (by
          rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hρ₀_qtr, hρ₀_pos]))
        have hx2_cl : x2 ∈ ClosedD2 := Metric.ball_subset_closedBall (hcl_open (by
          rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hρ₀_qtr, hρ₀_pos]))
        have hsc : ∀ u : Euc2, ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((y_D + (1 / 2 * ρ₀ ^ 2) • u) - y_D)) = u := fun u => by
          rw [add_sub_cancel_left, smul_smul, smul_smul]
          have h1 : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) = 1 := by field_simp [hρ₀_pos.ne']
          rw [h1, one_smul]
        let x1c : ClosedD2 := ⟨x1, hx1_cl⟩
        let x2c : ClosedD2 := ⟨x2, hx2_cl⟩
        have hEq_1 : D'.disc.core x1c = D_cz.disc.core p.1.1 :=
          (hZ3a_core x1c (hx1_d.le.trans h14_lt.le)).trans
            ((congrArg (discCoreMap4D D_cz.disc) (hsc p.1.1.1)).trans (discCoreMap4D_eq_core D_cz.disc p.1.1))
        have hEq_2 : D'.disc.core x2c = D_cz.disc.core p.1.2 :=
          (hZ3a_core x2c (hx2_d.le.trans h14_lt.le)).trans
            ((congrArg (discCoreMap4D D_cz.disc) (hsc p.1.2.1)).trans (discCoreMap4D_eq_core D_cz.disc p.1.2))
        ⟨(x1c, x2c),
          ⟨fun h => p.2.1 (Subtype.ext (smul_right_injective Euc2 (show (1 / 2 * ρ₀ ^ 2 : ℝ) ≠ 0 by positivity)
            (add_right_injective y_D (congrArg Subtype.val h)))),
           hEq_1.trans (p.2.2.trans hEq_2.symm)⟩,
          hx1_d, hx2_d⟩
      invFun := fun q =>
        let u1 : Euc2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q.1.1.1 - y_D))
        let u2 : Euc2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q.1.2.1 - y_D))
        have hu1_lt : ‖u1‖ < 1 / 2 := by
          simp only [u1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
          have : 1 / 2 * ρ₀ ^ 2 * (ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖q.1.1.1 - y_D‖)) = ‖q.1.1.1 - y_D‖ := by field_simp [hρ₀_pos.ne']
          nlinarith [q.2.2.1, sq_pos_of_pos hρ₀_pos]
        have hu2_lt : ‖u2‖ < 1 / 2 := by
          simp only [u2, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
          have : 1 / 2 * ρ₀ ^ 2 * (ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖q.1.2.1 - y_D‖)) = ‖q.1.2.1 - y_D‖ := by field_simp [hρ₀_pos.ne']
          nlinarith [q.2.2.2, sq_pos_of_pos hρ₀_pos]
        let u1c : ClosedD2 := ⟨u1, mem_closedBall_zero_iff.mpr (by linarith)⟩
        let u2c : ClosedD2 := ⟨u2, mem_closedBall_zero_iff.mpr (by linarith)⟩
        ⟨(u1c, u2c),
          fun h => q.2.1.1 (Subtype.ext (sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (half_pos hρ₀_pos).ne')
            (smul_right_injective Euc2 (inv_ne_zero hρ₀_pos.ne') (congrArg Subtype.val h))))),
          (discCoreMap4D_eq_core D_cz.disc u1c).symm.trans
            ((hZ3a_core q.1.1 (q.2.2.1.le.trans h14_lt.le)).symm.trans
              (q.2.1.2.trans ((hZ3a_core q.1.2 (q.2.2.2.le.trans h14_lt.le)).trans
                (discCoreMap4D_eq_core D_cz.disc u2c))))⟩
      left_inv := fun p => by
        ext1; apply Prod.ext <;> apply Subtype.ext <;>
        · dsimp only; rw [add_sub_cancel_left, smul_smul, smul_smul]
          have h1 : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) = 1 := by field_simp [hρ₀_pos.ne']
          rw [h1, one_smul]
      right_inv := fun q => by
        ext1; apply Prod.ext <;> apply Subtype.ext <;>
        · dsimp only; rw [smul_smul, smul_smul]
          have h1 : 1 / 2 * ρ₀ ^ 2 * ρ₀⁻¹ * (ρ₀ / 2)⁻¹ = 1 := by field_simp [hρ₀_pos.ne']
          rw [h1, one_smul, add_sub_cancel] }
  have haa_sign : ∀ p : Cz_dps,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (e_aa p).1.1.1 (e_aa p).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) p.1.1.1 p.1.2.1 := fun p => by
    have hx1 : ‖(e_aa p).1.1.1 - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := (e_aa p).2.2.1.trans h14_lt
    have hx2 : ‖(e_aa p).1.2.1 - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := (e_aa p).2.2.2.trans h14_lt
    let c : ℝ := ρ₀⁻¹ * (ρ₀ / 2)⁻¹
    have hc_pos : 0 < c := mul_pos (inv_pos.mpr hρ₀_pos) (inv_pos.mpr (half_pos hρ₀_pos))
    let aff : Euc2 → Euc2 := fun q => c • (q - y_D)
    have haff_eq : (fun q => discCoreMap4D D_cz.disc (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)))) =
        discCoreMap4D D_cz.disc ∘ aff := by funext q; simp [aff, c, smul_smul]
    have haff1 : aff (e_aa p).1.1.1 = p.1.1.1 := by
      change c • ((y_D + (1 / 2 * ρ₀ ^ 2) • p.1.1.1) - y_D) = p.1.1.1
      rw [add_sub_cancel_left, smul_smul]
      have h1 : c * (1 / 2 * ρ₀ ^ 2) = 1 := by dsimp [c]; field_simp [hρ₀_pos.ne']
      rw [h1, one_smul]
    have haff2 : aff (e_aa p).1.2.1 = p.1.2.1 := by
      change c • ((y_D + (1 / 2 * ρ₀ ^ 2) • p.1.2.1) - y_D) = p.1.2.1
      rw [add_sub_cancel_left, smul_smul]
      have h1 : c * (1 / 2 * ρ₀ ^ 2) = 1 := by dsimp [c]; field_simp [hρ₀_pos.ne']
      rw [h1, one_smul]
    have haff_hfd : ∀ q, HasFDerivAt aff (c • ContinuousLinearMap.id ℝ Euc2) q := fun q =>
      (c • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const y_D)
    have hdet_pos : ∀ q, 0 < LinearMap.det (fderiv ℝ aff q).toLinearMap := fun q => by
      rw [(haff_hfd q).fderiv]; exact p1bStep3_det_smul_euc2_pos hc_pos
    rw [p1bStep3_sign_congr_nhds_left orient (hZ3a_ev _ hx1),
      p1bStep3_sign_congr_nhds_right orient (hZ3a_ev _ hx2), haff_eq]
    have hEq_cz : discCoreMap4D D_cz.disc p.1.1.1 = discCoreMap4D D_cz.disc p.1.2.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2.2
    rw [manifoldTransverseSign4D_comp_diffeo_left orient
      (p1bStep3_discCoreMap4D_diffAt D_cz.disc (mem_chart_source Euc4 _))
      (haff_hfd _).differentiableAt (hdet_pos _).ne',
      ite_eq_left_iff.mpr fun h => False.elim (h (hdet_pos _)), one_mul, haff1]
    rw [manifoldTransverseSign4D_comp_diffeo_right orient
      (p1bStep3_discCoreMap4D_diffAt D_cz.disc (haff2 ▸ hEq_cz ▸ mem_chart_source Euc4 _))
      (haff_hfd _).differentiableAt (hdet_pos _).ne',
      ite_eq_left_iff.mpr fun h => False.elim (h (hdet_pos _)), one_mul, haff2]
  let e_1a : DC_hits ≃ S_1a :=
    { toFun := fun p =>
        have hx_gt : ρ₀ < ‖p.1.1.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
          simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact Or.inr ⟨p.1, p.2, rfl⟩))
        have hψ := hψ_cz_props p.1.2 (hD_sub_Kext ⟨p.1.1, p.2⟩)
        let q : ClosedD2 := ⟨ψ_cz p.1.2.1, Metric.ball_subset_closedBall hψ.2.1⟩
        have hne : p.1.1 ≠ q := fun h => by
          have := congrArg (fun z : ClosedD2 => ‖z.1 - y_D‖) h
          dsimp only [q] at this; nlinarith [hψ.1, hρ₀_qtr, hρ₀_pos]
        have hEq' : D'.disc.core p.1.1 = D'.disc.core q :=
          (hZ1_core p.1.1 hx_gt.le).trans (p.2.trans
            ((discCoreMap4D_eq_core D_contr.disc p.1.2).symm.trans
              ((congrArg (discCoreMap4D D_contr.disc) hψ.2.2.symm).trans
                (hZ3a_core' q (hψ.1.le.trans h14_lt.le)).symm)))
        ⟨(p.1.1, q), ⟨hne, hEq'⟩, hx_gt, hψ.1⟩
      invFun := fun q =>
        let v : ClosedD2 := ⟨φ_cz q.1.2.1, hφ_in_cl q.1.2.1 (q.2.2.2.le.trans h14_lt.le)⟩
        ⟨(q.1.1, v), (hZ1_core q.1.1 q.2.2.1.le).symm.trans
          (q.2.1.2.trans ((hZ3a_core' q.1.2 (q.2.2.2.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc v)))⟩
      left_inv := fun p =>
        Subtype.ext (Prod.ext rfl (Subtype.ext (hψ_cz_props p.1.2 (hD_sub_Kext ⟨p.1.1, p.2⟩)).2.2))
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        have hEq_v : D_contr.disc.core ⟨φ_cz q.1.2.1, hφ_in_cl q.1.2.1 (q.2.2.2.le.trans h14_lt.le)⟩ = D.disc.core q.1.1 := by
          rw [← discCoreMap4D_eq_core, ← hZ3a_core' q.1.2 (q.2.2.2.le.trans h14_lt.le), ← q.2.1.2, hZ1_core q.1.1 q.2.2.1.le]
        exact hφ_inj (hψ_cz_props ⟨φ_cz q.1.2.1, hφ_in_cl q.1.2.1 (q.2.2.2.le.trans h14_lt.le)⟩
          (hD_sub_Kext ⟨q.1.1, hEq_v.symm⟩)).2.2 }
  have h1a_sign : ∀ p : DC_hits,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (e_1a p).1.1.1 (e_1a p).1.2.1 =
        (if flip_b then (-1 : ℤ) else 1) *
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_contr.disc) p.1.1.1 p.1.2.1 := fun p => by
    have htr := hDC_tr p.1.1 p.1.2 p.2
    have hψ := hψ_cz_props p.1.2 (hD_sub_Kext ⟨p.1.1, p.2⟩)
    change manifoldTransverseSign4D orient (discCoreMap4D D'_disc) (discCoreMap4D D'_disc) p.1.1.1 (ψ_cz p.1.2.1) = _
    rw [p1bStep3_sign_congr_nhds_left orient (hZ1_ev p.1.1.1 (mem_ball_zero_iff.mpr htr.1) (e_1a p).2.2.1),
      p1bStep3_sign_congr_nhds_right orient (hZ3a_ev' _ (hψ.1.trans h14_lt))]
    have hEq_c : discCoreMap4D D.disc p.1.1.1 = discCoreMap4D D_contr.disc (φ_cz (ψ_cz p.1.2.1)) := by
      rw [hψ.2.2, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2
    have hzs := p1bStep3_zone3a_sign orient D.disc D_contr ha_pre ha_z hρ₀_pos flip_b y_D p.1.1.1 (ψ_cz p.1.2.1) hEq_c
    dsimp only at hzs
    exact hzs.trans (congrArg (fun z => (if flip_b then (-1 : ℤ) else 1) *
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_contr.disc) p.1.1.1 z) hψ.2.2)
  let e_a1 : S_1a ≃ S_a1 :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), ⟨p.2.1.1.symm, p.2.1.2.symm⟩, p.2.2.2, p.2.2.1⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), ⟨q.2.1.1.symm, q.2.1.2.symm⟩, q.2.2.2, q.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have ha1_sign : ∀ p : S_1a,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (e_a1 p).1.1.1 (e_a1 p).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1.1.1 p.1.2.1 := fun p =>
    manifoldTransverseSign4D_swap orient (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2.1.2)
  let e_1c : DM_hits ≃ S_1c :=
    { toFun := fun p =>
        have hx_gt : ρ₀ < ‖p.1.1.1 - y_D‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
          simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact Or.inl (Or.inl (Or.inr ⟨p.1, p.2, rfl⟩))))
        have hw_gt : ρ₀ < ‖p.1.2.1‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
          simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact Or.inl (Or.inr ⟨p.1, p.2, rfl⟩)))
        have hw_lt : ‖p.1.2.1‖ < 4 / 5 := lt_trans (hDM_tr p.1.1 p.1.2 p.2).2.1 (by norm_num)
        have hψ := hψ_m_props p.1.2.1 hw_gt hw_lt
        let q : ClosedD2 := ⟨ψ_m p.1.2.1, Metric.ball_subset_closedBall hψ.2.2.1⟩
        have hne : p.1.1 ≠ q := fun h => by
          have := congrArg (fun z : ClosedD2 => ‖z.1 - y_D‖) h
          dsimp only [q] at this; linarith [hψ.2.1]
        have hEq' : D'.disc.core p.1.1 = D'.disc.core q :=
          (hZ1_core p.1.1 hx_gt.le).trans (p.2.trans
            ((discCoreMap4D_eq_core D_merid.disc p.1.2).symm.trans
              ((congrArg (discCoreMap4D D_merid.disc) hψ.2.2.2.symm).trans
                (hZ3c_core q hψ.1.le hψ.2.1).symm)))
        ⟨(p.1.1, q), ⟨hne, hEq'⟩, hx_gt, hψ.1, hψ.2.1⟩
      invFun := fun q =>
        have ⟨_, _, hcl⟩ := hhm_norm q.1.2.1 q.2.2.2.1.le q.2.2.2.2
        let w : ClosedD2 := ⟨h_m q.1.2.1, hcl⟩
        ⟨(q.1.1, w), (hZ1_core q.1.1 q.2.2.1.le).symm.trans
          (q.2.1.2.trans ((hZ3c_core q.1.2 q.2.2.2.1.le q.2.2.2.2).trans (discCoreMap4D_eq_core D_merid.disc w)))⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        have hw_gt : ρ₀ < ‖p.1.2.1‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
          simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact Or.inl (Or.inr ⟨p.1, p.2, rfl⟩)))
        exact (hψ_m_props p.1.2.1 hw_gt (lt_trans (hDM_tr p.1.1 p.1.2 p.2).2.1 (by norm_num))).2.2.2
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
        have ⟨hlo, _, hcl⟩ := hhm_norm q.1.2.1 q.2.2.2.1.le q.2.2.2.2
        have hEq_w : D.disc.core q.1.1 = D_merid.disc.core ⟨h_m q.1.2.1, hcl⟩ :=
          (hZ1_core q.1.1 q.2.2.1.le).symm.trans (q.2.1.2.trans ((hZ3c_core q.1.2 q.2.2.2.1.le q.2.2.2.2).trans
            (discCoreMap4D_eq_core D_merid.disc ⟨h_m q.1.2.1, hcl⟩)))
        have hhi' : ‖h_m q.1.2.1‖ < 4 / 5 := lt_trans (hDM_tr q.1.1 ⟨h_m q.1.2.1, hcl⟩ hEq_w).2.1 (by norm_num)
        have hψ := hψ_m_props (h_m q.1.2.1) hlo hhi'
        have hne1 : ψ_m (h_m q.1.2.1) ≠ y_D := fun h => by
          have := hψ.1; rw [h, sub_self, norm_zero] at this; nlinarith [sq_pos_of_pos hρ₀_pos]
        have hne2 : q.1.2.1 ≠ y_D := fun h => by
          have := q.2.2.2.1; rw [h, sub_self, norm_zero] at this; nlinarith [sq_pos_of_pos hρ₀_pos]
        exact hhm_inj hne1 hne2 hψ.2.2.2 }
  have h1c_sign : ∀ p : DM_hits,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (e_1c p).1.1.1 (e_1c p).1.2.1 =
        (-(if flip_b then (-1 : ℤ) else 1)) *
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_merid.disc) p.1.1.1 p.1.2.1 := fun p => by
    have htr := hDM_tr p.1.1 p.1.2 p.2
    have hw_gt : ρ₀ < ‖p.1.2.1‖ := lt_of_le_of_lt hρ₀_le_safe (hρsafe_lt_bad _ (by
      simp only [S_bad_r, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
      exact Or.inl (Or.inr ⟨p.1, p.2, rfl⟩)))
    have hψ := hψ_m_props p.1.2.1 hw_gt (lt_trans htr.2.1 (by norm_num))
    change manifoldTransverseSign4D orient (discCoreMap4D D'_disc) (discCoreMap4D D'_disc) p.1.1.1 (ψ_m p.1.2.1) = _
    rw [p1bStep3_sign_congr_nhds_left orient (hZ1_ev p.1.1.1 (mem_ball_zero_iff.mpr htr.1) (e_1c p).2.2.1),
      p1bStep3_sign_congr_nhds_right orient (hZ3c_ev _ hψ.1 hψ.2.1)]
    have hq_ne : ψ_m p.1.2.1 ≠ y_D := fun h => by
      have := hψ.1; rw [h, sub_self, norm_zero] at this; nlinarith [sq_pos_of_pos hρ₀_pos]
    have hEq_m : discCoreMap4D D.disc p.1.1.1 = discCoreMap4D D_merid.disc (h_m (ψ_m p.1.2.1)) := by
      rw [hψ.2.2.2, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2
    have hzs := p1bStep3_zone3c_sign orient D.disc D_merid hρ₀_pos flip_b y_D p.1.1.1 (ψ_m p.1.2.1) hq_ne hEq_m
    dsimp only at hzs
    exact hzs.trans (congrArg (fun z => (-(if flip_b then (-1 : ℤ) else 1)) *
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_merid.disc) p.1.1.1 z) hψ.2.2.2)
  let e_c1 : S_1c ≃ S_c1 :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), ⟨p.2.1.1.symm, p.2.1.2.symm⟩, p.2.2.2.1, p.2.2.2.2, p.2.2.1⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), ⟨q.2.1.1.symm, q.2.1.2.symm⟩, q.2.2.2.2, q.2.2.1, q.2.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hc1_sign : ∀ p : S_1c,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (e_c1 p).1.1.1 (e_c1 p).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1.1.1 p.1.2.1 := fun p =>
    manifoldTransverseSign4D_swap orient (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2.1.2)
  -- Finiteness of each piece:
  have hS11_fin : S_11.Finite := by have := hD_gen.dp_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_11)
  have hSaa_fin : S_aa.Finite := by have := hCz_dp_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_aa)
  have hS1a_fin : S_1a.Finite := by have := hDC_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_1a)
  have hSa1_fin : S_a1.Finite := by have := hS1a_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_a1)
  have hS1c_fin : S_1c.Finite := by have := hDM_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_1c)
  have hSc1_fin : S_c1.Finite := by have := hS1c_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_c1)
  have hSall_fin : S_all.Finite := by
    rw [hSall_eq]; exact ((((hS11_fin.union hSaa_fin).union hS1a_fin).union hSa1_fin).union hS1c_fin).union hSc1_fin
  -- Step 7: Prove `P1BStep2GenericCap orient D'`!
  have hD'_gen : P1BStep2GenericCap orient D' := by
    refine ⟨?_, ?_, ?_, hSall_fin⟩
    · -- `dp_open`:
      intro u hu v hv hne_u hEq_u
      let x : ClosedD2 := ⟨u, hu⟩
      let y : ClosedD2 := ⟨v, hv⟩
      have hne : x ≠ y := fun h => hne_u (congrArg Subtype.val h)
      have hEq : D'.disc.core x = D'.disc.core y :=
        (discCoreMap4D_eq_core D'.disc x).symm.trans (hEq_u.trans (discCoreMap4D_eq_core D'.disc y))
      have hmem : (x, y) ∈ S_all := ⟨hne, hEq⟩
      rw [hSall_eq] at hmem
      rcases hmem with (((((h | h) | h) | h) | h) | h)
      · exact hD_gen.dp_open u hu v hv hne_u
          ((discCoreMap4D_eq_core D.disc x).trans
            (((hZ1_core x h.2.1.le).symm.trans (hEq.trans (hZ1_core y h.2.2.le))).trans
              (discCoreMap4D_eq_core D.disc y).symm))
      · exact ⟨mem_ball_zero_iff.mp (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [h.2.1, hρ₀_qtr, hρ₀_pos])),
               mem_ball_zero_iff.mp (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [h.2.2, hρ₀_qtr, hρ₀_pos]))⟩
      · let hp := e_1a.symm ⟨(x, y), h⟩
        exact ⟨(hDC_tr hp.1.1 hp.1.2 hp.2).1,
               mem_ball_zero_iff.mp (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [h.2.2, hρ₀_qtr, hρ₀_pos]))⟩
      · let hp := e_1a.symm (e_a1.symm ⟨(x, y), h⟩)
        exact ⟨mem_ball_zero_iff.mp (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [h.2.1, hρ₀_qtr, hρ₀_pos])),
               (hDC_tr hp.1.1 hp.1.2 hp.2).1⟩
      · let hp := e_1c.symm ⟨(x, y), h⟩
        exact ⟨(hDM_tr hp.1.1 hp.1.2 hp.2).1,
               mem_ball_zero_iff.mp (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [h.2.2.2]))⟩
      · let hp := e_1c.symm (e_c1.symm ⟨(x, y), h⟩)
        exact ⟨mem_ball_zero_iff.mp (hcl_open (by rw [Metric.mem_closedBall, dist_eq_norm]; linarith [h.2.2.1])),
               (hDM_tr hp.1.1 hp.1.2 hp.2).1⟩
    · -- `transverse`:
      intro u hu v hv hne hEq
      let uc : ClosedD2 := ⟨u, hu⟩
      let vc : ClosedD2 := ⟨v, hv⟩
      have hEq_c : D'.disc.core uc = D'.disc.core vc :=
        (discCoreMap4D_eq_core D'.disc uc).symm.trans (hEq.trans (discCoreMap4D_eq_core D'.disc vc))
      have hne_c : uc ≠ vc := fun h => hne (congrArg Subtype.val h)
      have hmem : (uc, vc) ∈ S_all := ⟨hne_c, hEq_c⟩
      have hsign_ne : manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) u v ≠ 0 := by
        rw [hSall_eq] at hmem
        rcases hmem with (((((h | h) | h) | h) | h) | h)
        · let hp := e_11.symm ⟨(uc, vc), h⟩
          have h1 := h11_sign hp
          have hhe : (e_11 hp).1 = (uc, vc) := congrArg Subtype.val (e_11.apply_symm_apply ⟨(uc, vc), h⟩)
          have hu1 : (e_11 hp).1.1.1 = u := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe
          have hv1 : (e_11 hp).1.2.1 = v := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe
          rw [hu1, hv1] at h1; rw [h1]
          exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient
            (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2.2)).mpr
            (hD_gen.transverse hp.1.1.1 hp.1.1.2 hp.1.2.1 hp.1.2.2 (fun he => hp.2.1 (Subtype.ext he))
              (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp.2.2))
        · let hp := e_aa.symm ⟨(uc, vc), h⟩
          have h1 := haa_sign hp
          have hhe : (e_aa hp).1 = (uc, vc) := congrArg Subtype.val (e_aa.apply_symm_apply ⟨(uc, vc), h⟩)
          have hu1 : (e_aa hp).1.1.1 = u := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe
          have hv1 : (e_aa hp).1.2.1 = v := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe
          rw [hu1, hv1] at h1; rw [h1]
          exact (hCz_dp hp.1.1 hp.1.2 hp.2.1 hp.2.2).2.2
        · let hp := e_1a.symm ⟨(uc, vc), h⟩
          have h1 := h1a_sign hp
          have hhe : (e_1a hp).1 = (uc, vc) := congrArg Subtype.val (e_1a.apply_symm_apply ⟨(uc, vc), h⟩)
          have hu1 : (e_1a hp).1.1.1 = u := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe
          have hv1 : (e_1a hp).1.2.1 = v := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe
          rw [hu1, hv1] at h1; rw [h1]
          have hnz := (hDC_tr hp.1.1 hp.1.2 hp.2).2.2
          cases flip_b <;> simp [hnz]
        · let hq := e_a1.symm ⟨(uc, vc), h⟩
          let hp := e_1a.symm hq
          have hsw := ha1_sign hq
          have h1 := h1a_sign hp
          have hhe1 : (e_a1 hq).1 = (uc, vc) := congrArg Subtype.val (e_a1.apply_symm_apply ⟨(uc, vc), h⟩)
          have hhe2 : (e_1a hp).1 = hq.1 := congrArg Subtype.val (e_1a.apply_symm_apply hq)
          have hu1 : (e_a1 hq).1.1.1 = u := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe1
          have hv1 : (e_a1 hq).1.2.1 = v := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe1
          rw [hu1, hv1] at hsw; rw [hsw]
          have hu2 : (e_1a hp).1.1.1 = hq.1.1.1 := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe2
          have hv2 : (e_1a hp).1.2.1 = hq.1.2.1 := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe2
          rw [hu2, hv2] at h1; rw [h1]
          have hnz := (hDC_tr hp.1.1 hp.1.2 hp.2).2.2
          cases flip_b <;> simp [hnz]
        · let hp := e_1c.symm ⟨(uc, vc), h⟩
          have h1 := h1c_sign hp
          have hhe : (e_1c hp).1 = (uc, vc) := congrArg Subtype.val (e_1c.apply_symm_apply ⟨(uc, vc), h⟩)
          have hu1 : (e_1c hp).1.1.1 = u := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe
          have hv1 : (e_1c hp).1.2.1 = v := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe
          rw [hu1, hv1] at h1; rw [h1]
          have hnz := (hDM_tr hp.1.1 hp.1.2 hp.2).2.2
          cases flip_b <;> simp [hnz]
        · let hq := e_c1.symm ⟨(uc, vc), h⟩
          let hp := e_1c.symm hq
          have hsw := hc1_sign hq
          have h1 := h1c_sign hp
          have hhe1 : (e_c1 hq).1 = (uc, vc) := congrArg Subtype.val (e_c1.apply_symm_apply ⟨(uc, vc), h⟩)
          have hhe2 : (e_1c hp).1 = hq.1 := congrArg Subtype.val (e_1c.apply_symm_apply hq)
          have hu1 : (e_c1 hq).1.1.1 = u := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe1
          have hv1 : (e_c1 hq).1.2.1 = v := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe1
          rw [hu1, hv1] at hsw; rw [hsw]
          have hu2 : (e_1c hp).1.1.1 = hq.1.1.1 := congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hhe2
          have hv2 : (e_1c hp).1.2.1 = hq.1.2.1 := congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hhe2
          rw [hu2, hv2] at h1; rw [h1]
          have hnz := (hDM_tr hp.1.1 hp.1.2 hp.2).2.2
          cases flip_b <;> simp [hnz]
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsign_ne
    · -- `no_triple`:
      intro ux hux uy huy uz huz h12_u h13_u
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hxy_u, hxz_u, hyz_u⟩
      let x : ClosedD2 := ⟨ux, hux⟩
      let y : ClosedD2 := ⟨uy, huy⟩
      let z : ClosedD2 := ⟨uz, huz⟩
      have hxy : x ≠ y := fun h => hxy_u (congrArg Subtype.val h)
      have hxz : x ≠ z := fun h => hxz_u (congrArg Subtype.val h)
      have hyz : y ≠ z := fun h => hyz_u (congrArg Subtype.val h)
      have h12 : D'.disc.core x = D'.disc.core y :=
        (discCoreMap4D_eq_core D'.disc x).symm.trans (h12_u.trans (discCoreMap4D_eq_core D'.disc y))
      have h13 : D'.disc.core x = D'.disc.core z :=
        (discCoreMap4D_eq_core D'.disc x).symm.trans (h13_u.trans (discCoreMap4D_eq_core D'.disc z))
      have h23 : D'.disc.core y = D'.disc.core z := h12.symm.trans h13
      have hmem12 : (x, y) ∈ S_all := ⟨hxy, h12⟩
      have hmem13 : (x, z) ∈ S_all := ⟨hxz, h13⟩
      have hmem23 : (y, z) ∈ S_all := ⟨hyz, h23⟩
      -- Helper: for any `w` participating in a DP of `D'`, `w` lies in `Z1`, `Z3a`, or `Z3c`!
      have hZ_of : ∀ {a b : ClosedD2}, (a, b) ∈ S_all →
          ρ₀ < ‖a.1 - y_D‖ ∨ ‖a.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∨
          (5 / 8 * ρ₀ ^ 2 < ‖a.1 - y_D‖ ∧ ‖a.1 - y_D‖ < 1 / 2 * ρ₀) := by
        intro a b hab; rw [hSall_eq] at hab
        rcases hab with (((((h | h) | h) | h) | h) | h)
        · exact Or.inl h.2.1
        · exact Or.inr (Or.inl h.2.1)
        · exact Or.inl h.2.1
        · exact Or.inr (Or.inl h.2.1)
        · exact Or.inl h.2.1
        · exact Or.inr (Or.inr ⟨h.2.1, h.2.2.1⟩)
      -- Helper: two distinct points cannot BOTH be in `Z3c`, nor one in `Z3a` and one in `Z3c`!
      have hno_cc : ∀ {a b : ClosedD2}, (a, b) ∈ S_all →
          5 / 8 * ρ₀ ^ 2 < ‖a.1 - y_D‖ → ‖a.1 - y_D‖ < 1 / 2 * ρ₀ →
          5 / 8 * ρ₀ ^ 2 < ‖b.1 - y_D‖ → ‖b.1 - y_D‖ < 1 / 2 * ρ₀ → False := by
        intro a b hab ha1 ha2 hb1 hb2; rw [hSall_eq] at hab
        rcases hab with (((((⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩) | ⟨_, h1, h2, h3⟩) | ⟨_, h1, h2, h3⟩) <;>
          nlinarith [sq_pos_of_pos hρ₀_pos]
      have hno_ac : ∀ {a b : ClosedD2}, (a, b) ∈ S_all →
          ‖a.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 →
          5 / 8 * ρ₀ ^ 2 < ‖b.1 - y_D‖ → ‖b.1 - y_D‖ < 1 / 2 * ρ₀ → False := by
        intro a b hab ha hb1 hb2; rw [hSall_eq] at hab
        rcases hab with (((((⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩) | ⟨_, h1, h2⟩) | ⟨_, h1, h2, h3⟩) | ⟨_, h1, h2, h3⟩) <;>
          nlinarith [sq_pos_of_pos hρ₀_pos]
      -- Helper: 2 in `Z1` + 1 in `Z3a/Z3c`, or 1 in `Z1` + 2 in `Z3a`, or 3 in `Z1`/`Z3a`:
      have hno_11a : ∀ {a b c : ClosedD2}, a ≠ b → ρ₀ < ‖a.1 - y_D‖ → ρ₀ < ‖b.1 - y_D‖ →
          ‖c.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 → D'.disc.core a = D'.disc.core b → D'.disc.core a = D'.disc.core c → False := by
        intro a b c hab ha hb hc h1 h2
        have hDab : D.disc.core a = D.disc.core b := (hZ1_core a ha.le).symm.trans (h1.trans (hZ1_core b hb.le))
        let vc : ClosedD2 := ⟨φ_cz c.1, hφ_in_cl c.1 (hc.le.trans h14_lt.le)⟩
        have hDac : D.disc.core a = D_contr.disc.core vc :=
          (hZ1_core a ha.le).symm.trans (h2.trans ((hZ3a_core' c (hc.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc vc)))
        exact hnt_DDC a b vc hab hDab hDac
      have hno_11c : ∀ {a b c : ClosedD2}, a ≠ b → ρ₀ < ‖a.1 - y_D‖ → ρ₀ < ‖b.1 - y_D‖ →
          5 / 8 * ρ₀ ^ 2 < ‖c.1 - y_D‖ → ‖c.1 - y_D‖ < 1 / 2 * ρ₀ →
          D'.disc.core a = D'.disc.core b → D'.disc.core a = D'.disc.core c → False := by
        intro a b c hab ha hb hc1 hc2 h1 h2
        have ⟨_, _, hcl⟩ := hhm_norm c.1 hc1.le hc2
        have hDab : D.disc.core a = D.disc.core b := (hZ1_core a ha.le).symm.trans (h1.trans (hZ1_core b hb.le))
        let wm : ClosedD2 := ⟨h_m c.1, hcl⟩
        have hDac : D.disc.core a = D_merid.disc.core wm :=
          (hZ1_core a ha.le).symm.trans (h2.trans ((hZ3c_core c hc1.le hc2).trans (discCoreMap4D_eq_core D_merid.disc wm)))
        exact hnt_DDM a b wm hab hDab hDac
      have hno_1aa : ∀ {a b c : ClosedD2}, b ≠ c → ρ₀ < ‖a.1 - y_D‖ →
          ‖b.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 → ‖c.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 →
          D'.disc.core a = D'.disc.core b → D'.disc.core b = D'.disc.core c → False := by
        intro a b c hbc ha hb hc h1 h2
        let vb : ClosedD2 := ⟨φ_cz b.1, hφ_in_cl b.1 (hb.le.trans h14_lt.le)⟩
        let vc : ClosedD2 := ⟨φ_cz c.1, hφ_in_cl c.1 (hc.le.trans h14_lt.le)⟩
        have hne_v : vb ≠ vc := fun h => hbc (Subtype.ext (hφ_inj (congrArg Subtype.val h)))
        have hCb : D'.disc.core b = D_contr.disc.core vb := (hZ3a_core' b (hb.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc vb)
        have hCc : D'.disc.core c = D_contr.disc.core vc := (hZ3a_core' c (hc.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc vc)
        exact hnt_DCC a vb vc hne_v (hCb.symm.trans (h2.trans hCc)) ((hZ1_core a ha.le).symm.trans (h1.trans hCb))
      rcases hZ_of hmem12 with hx1 | hxa | ⟨hxc1, hxc2⟩
      · rcases hZ_of hmem23 with hy1 | hya | ⟨hyc1, hyc2⟩
        · rcases hZ_of (show (z, x) ∈ S_all from ⟨hxz.symm, h13.symm⟩) with hz1 | hza | ⟨hzc1, hzc2⟩
          · rcases hD_gen.no_triple ux hux uy huy uz huz
                ((discCoreMap4D_eq_core D.disc x).trans
                  (((hZ1_core x hx1.le).symm.trans (h12.trans (hZ1_core y hy1.le))).trans
                    (discCoreMap4D_eq_core D.disc y).symm))
                ((discCoreMap4D_eq_core D.disc x).trans
                  (((hZ1_core x hx1.le).symm.trans (h13.trans (hZ1_core z hz1.le))).trans
                    (discCoreMap4D_eq_core D.disc z).symm)) with he | he | he
            · exact hxy_u he
            · exact hxz_u he
            · exact hyz_u he
          · exact hno_11a hxy hx1 hy1 hza h12 h13
          · exact hno_11c hxy hx1 hy1 hzc1 hzc2 h12 h13
        · rcases hZ_of (show (z, x) ∈ S_all from ⟨hxz.symm, h13.symm⟩) with hz1 | hza | ⟨hzc1, hzc2⟩
          · exact hno_11a hxz hx1 hz1 hya h13 h12
          · exact hno_1aa hyz hx1 hya hza h12 h23
          · exact hno_ac hmem23 hya hzc1 hzc2
        · rcases hZ_of (show (z, x) ∈ S_all from ⟨hxz.symm, h13.symm⟩) with hz1 | hza | ⟨hzc1, hzc2⟩
          · exact hno_11c hxz hx1 hz1 hyc1 hyc2 h13 h12
          · exact hno_ac ⟨hyz.symm, h23.symm⟩ hza hyc1 hyc2
          · exact hno_cc hmem23 hyc1 hyc2 hzc1 hzc2
      · rcases hZ_of hmem23 with hy1 | hya | ⟨hyc1, hyc2⟩
        · rcases hZ_of (show (z, x) ∈ S_all from ⟨hxz.symm, h13.symm⟩) with hz1 | hza | ⟨hzc1, hzc2⟩
          · exact hno_11a hyz hy1 hz1 hxa h23 h12.symm
          · exact hno_1aa hxz hy1 hxa hza h12.symm h13
          · exact hno_ac hmem13 hxa hzc1 hzc2
        · rcases hZ_of (show (z, x) ∈ S_all from ⟨hxz.symm, h13.symm⟩) with hz1 | hza | ⟨hzc1, hzc2⟩
          · exact hno_1aa hxy hz1 hxa hya h13.symm h12
          · let vx : ClosedD2 := ⟨φ_cz x.1, hφ_in_cl x.1 (hxa.le.trans h14_lt.le)⟩
            let vy : ClosedD2 := ⟨φ_cz y.1, hφ_in_cl y.1 (hya.le.trans h14_lt.le)⟩
            let vz : ClosedD2 := ⟨φ_cz z.1, hφ_in_cl z.1 (hza.le.trans h14_lt.le)⟩
            have hCx : D'.disc.core x = D_contr.disc.core vx := (hZ3a_core' x (hxa.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc vx)
            have hCy : D'.disc.core y = D_contr.disc.core vy := (hZ3a_core' y (hya.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc vy)
            have hCz : D'.disc.core z = D_contr.disc.core vz := (hZ3a_core' z (hza.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc vz)
            exact hC_nt vx vy vz
              (fun h => hxy (Subtype.ext (hφ_inj (congrArg Subtype.val h))))
              (fun h => hxz (Subtype.ext (hφ_inj (congrArg Subtype.val h))))
              (fun h => hyz (Subtype.ext (hφ_inj (congrArg Subtype.val h))))
              (hCx.symm.trans (h12.trans hCy)) (hCx.symm.trans (h13.trans hCz))
          · exact hno_ac hmem13 hxa hzc1 hzc2
        · exact hno_ac hmem12 hxa hyc1 hyc2
      · rcases hZ_of hmem23 with hy1 | hya | ⟨hyc1, hyc2⟩
        · rcases hZ_of (show (z, x) ∈ S_all from ⟨hxz.symm, h13.symm⟩) with hz1 | hza | ⟨hzc1, hzc2⟩
          · exact hno_11c hyz hy1 hz1 hxc1 hxc2 h23 h12.symm
          · exact hno_ac ⟨hxz.symm, h13.symm⟩ hza hxc1 hxc2
          · exact hno_cc hmem13 hxc1 hxc2 hzc1 hzc2
        · exact hno_ac ⟨hxy.symm, h12.symm⟩ hya hxc1 hxc2
        · exact hno_cc hmem12 hxc1 hxc2 hyc1 hyc2
  -- Step 8: Compute exact `discSelfInterSignSum orient D'.disc` via the 6-piece sum decomposition!
  have hSignSum : discSelfInterSignSum orient D'.disc =
      discSelfInterSignSum orient D.disc +
        (if flip_b then (-1 : ℤ) else 1) *
          (uniDrvDiscDiscSum4D orient D.disc D_contr.disc -
           uniDrvDiscDiscSum4D orient D.disc D_merid.disc) := by
    let f' : ClosedD2 × ClosedD2 → ℤ := fun p =>
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1.1 p.2.1
    have hOrd' : uniDrvOrderedDPSum4D orient D'.disc =
        (open Classical in if h : S_all.Finite then ∑ p ∈ h.toFinset, f' p else 0) :=
      uniDrv_orderedDPSum_eq_closedD2 orient D'.disc
    -- Pairwise disjointness among the 6 pieces:
    have hd_11_aa : Disjoint S_11 S_aa := disjoint_left.mpr fun p h1 h2 => by nlinarith [h1.2.1, h2.2.1, hρ₀_qtr, hρ₀_pos]
    have hd_11aa_1a : Disjoint (S_11 ∪ S_aa) S_1a := disjoint_left.mpr fun p h1 h2 => by
      rcases h1 with h1 | h1 <;> nlinarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2, hρ₀_qtr, hρ₀_pos]
    have hd_3_a1 : Disjoint (S_11 ∪ S_aa ∪ S_1a) S_a1 := disjoint_left.mpr fun p h1 h2 => by
      rcases h1 with (h1 | h1) | h1 <;> nlinarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2, hρ₀_qtr, hρ₀_pos]
    have hd_4_1c : Disjoint (S_11 ∪ S_aa ∪ S_1a ∪ S_a1) S_1c := disjoint_left.mpr fun p h1 h2 => by
      rcases h1 with ((h1 | h1) | h1) | h1 <;> nlinarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2.1, h2.2.2.2, hρ₀_qtr, hρ₀_pos, sq_pos_of_pos hρ₀_pos]
    have hd_5_c1 : Disjoint (S_11 ∪ S_aa ∪ S_1a ∪ S_a1 ∪ S_1c) S_c1 := disjoint_left.mpr fun p h1 h2 => by
      rcases h1 with (((h1 | h1) | h1) | h1) | h1 <;> nlinarith [h1.2.1, h1.2.2, h2.2.1, h2.2.2.1, h2.2.2.2, hρ₀_qtr, hρ₀_pos, sq_pos_of_pos hρ₀_pos]
    have hsplit : uniDrvOrderedDPSum4D orient D'.disc =
        (open Classical in if h : S_11.Finite then ∑ p ∈ h.toFinset, f' p else 0) +
        (open Classical in if h : S_aa.Finite then ∑ p ∈ h.toFinset, f' p else 0) +
        (open Classical in if h : S_1a.Finite then ∑ p ∈ h.toFinset, f' p else 0) +
        (open Classical in if h : S_a1.Finite then ∑ p ∈ h.toFinset, f' p else 0) +
        (open Classical in if h : S_1c.Finite then ∑ p ∈ h.toFinset, f' p else 0) +
        (open Classical in if h : S_c1.Finite then ∑ p ∈ h.toFinset, f' p else 0) := by
      rw [hOrd', p1bStep3_sum_congr_set hSall_eq f',
        p1bStep3_sum_union_disj ((((hS11_fin.union hSaa_fin).union hS1a_fin).union hSa1_fin).union hS1c_fin) hSc1_fin hd_5_c1,
        p1bStep3_sum_union_disj (((hS11_fin.union hSaa_fin).union hS1a_fin).union hSa1_fin) hS1c_fin hd_4_1c,
        p1bStep3_sum_union_disj ((hS11_fin.union hSaa_fin).union hS1a_fin) hSa1_fin hd_3_a1,
        p1bStep3_sum_union_disj (hS11_fin.union hSaa_fin) hS1a_fin hd_11aa_1a,
        p1bStep3_sum_union_disj hS11_fin hSaa_fin hd_11_aa]
    have hsum_11 : (open Classical in if h : S_11.Finite then ∑ p ∈ h.toFinset, f' p else 0) =
        2 * discSelfInterSignSum orient D.disc := by
      rw [uniDrv_sum_eq_of_equiv
          (f := fun p : ClosedD2 × ClosedD2 => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1.1 p.2.1)
          e_11 h11_sign,
        ← uniDrv_orderedDPSum_eq_closedD2 orient D.disc,
        uniDrv_orderedDPSum_eq_two_mul_signSum]
    have hsum_aa : (open Classical in if h : S_aa.Finite then ∑ p ∈ h.toFinset, f' p else 0) = 0 := by
      rw [uniDrv_sum_eq_of_equiv
          (f := fun p : ClosedD2 × ClosedD2 => manifoldTransverseSign4D orient (discCoreMap4D D_cz.disc) (discCoreMap4D D_cz.disc) p.1.1 p.2.1)
          e_aa haa_sign,
        ← uniDrv_orderedDPSum_eq_closedD2 orient D_cz.disc,
        uniDrv_orderedDPSum_eq_two_mul_signSum, hCz_dp_bal, mul_zero]
    have hsum_1a : (open Classical in if h : S_1a.Finite then ∑ p ∈ h.toFinset, f' p else 0) =
        (if flip_b then (-1 : ℤ) else 1) * uniDrvDiscDiscSum4D orient D.disc D_contr.disc := by
      exact p1bStep3_sum_eq_mul_of_equiv
        (f := fun p : ClosedD2 × ClosedD2 => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_contr.disc) p.1.1 p.2.1)
        (if flip_b then (-1 : ℤ) else 1) e_1a h1a_sign
    have hsum_a1 : (open Classical in if h : S_a1.Finite then ∑ p ∈ h.toFinset, f' p else 0) =
        (if flip_b then (-1 : ℤ) else 1) * uniDrvDiscDiscSum4D orient D.disc D_contr.disc := by
      rw [uniDrv_sum_eq_of_equiv (f := f') e_a1 ha1_sign, hsum_1a]
    have hsum_1c : (open Classical in if h : S_1c.Finite then ∑ p ∈ h.toFinset, f' p else 0) =
        (-(if flip_b then (-1 : ℤ) else 1)) * uniDrvDiscDiscSum4D orient D.disc D_merid.disc := by
      exact p1bStep3_sum_eq_mul_of_equiv
        (f := fun p : ClosedD2 × ClosedD2 => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D_merid.disc) p.1.1 p.2.1)
        (-(if flip_b then (-1 : ℤ) else 1)) e_1c h1c_sign
    have hsum_c1 : (open Classical in if h : S_c1.Finite then ∑ p ∈ h.toFinset, f' p else 0) =
        (-(if flip_b then (-1 : ℤ) else 1)) * uniDrvDiscDiscSum4D orient D.disc D_merid.disc := by
      rw [uniDrv_sum_eq_of_equiv (f := f') e_c1 hc1_sign, hsum_1c]
    have h2eq := uniDrv_orderedDPSum_eq_two_mul_signSum orient D'.disc
    rw [hsplit, hsum_11, hsum_aa, hsum_1a, hsum_a1, hsum_1c, hsum_c1] at h2eq
    linarith
  -- Package ALL conclusions!
  refine ⟨D', flip_b, ρ₀, δ_s, a_pre, a_z, ha_pre, ha_z, U_tube, V_s0,
    hρ₀_pos, hρ₀_le_cap, hcl_open, hδs0, hδs8,
    hVs0_open, hVs0_sub.trans inter_subset_left, hVs0_disj_D, hVs0_disj_C, hUtube_disj_C, hUtube_disj_Vs0,
    hflip_sign, hD'_gen, hSignSum,
    hZ1_core, hZ1_ev, hZ2_Utube, hZ3a_core', hZ3a_ev', hZ3b_Vs0, hZ3b'_Mcol, hZ3c_core, hZ3c_ev,
    hInv_lt_half, hF_hits_off_ball, ?_, ?_, ?_, hD'_col⟩
  · rintro _ hmem
    obtain ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩ := hUtube_sub hmem
    let p : StandardHandle :=
      (⟨u, Metric.ball_subset_closedBall (hKarc_sub hu).1⟩,
       ⟨v, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hv).le.trans (hrout_le.trans (min_le_left _ _)))⟩)
    exact ⟨p, (F.extMap_eq p).symm⟩
  · refine hD'_rng.trans ?_
    rw [D_contr.radZoom_range_eq ha_pre]
  · refine hD'_int.trans ?_
    rw [D_contr.radZoom_range_eq ha_pre]

set_option maxHeartbeats 2400000 in
/-- **External Partner Cross-Intersection Update (`p1bStep3_singleTube_partner_update`)**:
Given the output `(D', flip_b, ρ₀, δ_s, a_pre, a_z, U_tube, V_s0)` of
`p1bStep3_singleTube_generic_and_signSum` and ANY external cap `E : SmoothCap4D b_E` disjoint from
`D_merid`, `U_tube`, `V_s0`, and `D '' closedBall y_D ρ₀`, with `range E.disc.core ⊆ K_ext_hit`,
proves:
1. `D'` is transverse to `E` everywhere on `ClosedD2 × ClosedD2` (all hits strictly in `OpenD2 × OpenD2`),
2. `{p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2}.Finite`,
3. Triple-freeness `(D', D', E)` and `(D', E, E)` (from `(D, D, E)`, `(D, E, E)`, `(D_contr, D_contr, E)`,
   `(D_contr, E, E)`, `(D, D_contr, E)`),
4. Exact cross-intersection sign-sum update:
   `uniDrvDiscDiscSum4D orient D'.disc E.disc = uniDrvDiscDiscSum4D orient D.disc E.disc +`
     `(if flip_b then -1 else 1) * uniDrvDiscDiscSum4D orient D_contr.disc E.disc`! -/
theorem p1bStep3_singleTube_partner_update
    (orient : SmoothOrientation4D M)
    {K : Set M} {b_D b_merid b_E : FramedDiskBoundary M K}
    (D D' : SmoothCap4D b_D) (D_merid D_contr : SmoothCap4D b_merid) (E : SmoothCap4D b_E)
    {flip_b : Bool} {y_D : Euc2} {ρ₀ δ_s a_pre a_z : ℝ}
    (hρ₀_pos : 0 < ρ₀) (hρ₀_qtr : ρ₀ ≤ 1 / 4) (hcl_open : Metric.closedBall y_D ρ₀ ⊆ OpenD2)
    (hδs0 : 0 < δ_s) (hδs8 : δ_s ≤ 1 / 8) (ha_pre : 1 ≤ a_pre) (ha_z : 1 ≤ a_z)
    {U_tube V_s0 : Set M}
    (hZ1_core : ∀ x : ClosedD2, ρ₀ ≤ ‖(x : Euc2) - y_D‖ → D'.disc.core x = D.disc.core x)
    (hZ1_ev : ∀ x : Euc2, x ∈ OpenD2 → ρ₀ < ‖x - y_D‖ → discCoreMap4D D'.disc =ᶠ[𝓝 x] discCoreMap4D D.disc)
    (hZ2_Utube : ∀ x : ClosedD2, 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ < ρ₀ → D'.disc.core x ∈ U_tube)
    (hZ3a_core : ∀ x : ClosedD2, ‖(x : Euc2) - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
      D'.disc.core x = discCoreMap4D D_contr.disc
        (radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D)))))))
    (hZ3a_ev : ∀ x : Euc2, ‖x - y_D‖ < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) →
      discCoreMap4D D'.disc =ᶠ[𝓝 x] fun q =>
        discCoreMap4D D_contr.disc
          (radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (q - y_D)))))))
    (hZ3b_Vs0 : ∀ x : ClosedD2, (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 →
      D'.disc.core x ∈ V_s0)
    (hZ3b'_Mcol : ∀ x : ClosedD2, 1 / 2 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2 →
      D'.disc.core x ∈ D_merid.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
    (hZ3c_core : ∀ x : ClosedD2, 5 / 8 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D‖ → ‖(x : Euc2) - y_D‖ < 1 / 2 * ρ₀ →
      D'.disc.core x = discCoreMap4D D_merid.disc
        (flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D)))))
    (hInv_E : ∀ v : ClosedD2, D_contr.disc.core v ∈ range E.disc.core → ‖radZoomInv2D a_pre v.1‖ < 1 / 2)
    -- `E` disjointness, transversality, finiteness, and triple-freeness against `(D, D_merid, D_contr)`:
    (hE_disj_Utube : Disjoint U_tube (range E.disc.core))
    (hE_disj_Vs0 : Disjoint V_s0 (range E.disc.core))
    (hE_disj_M : Disjoint (range D_merid.disc.framing) (range E.disc.core))
    (hE_disj_Dball : ∀ x w : ClosedD2, D.disc.core x = E.disc.core w → ρ₀ < ‖(x : Euc2) - y_D‖)
    (hDE_tr : ∀ u w : ClosedD2, D.disc.core u = E.disc.core w →
      ‖u.1‖ < 1 ∧ ‖w.1‖ < 1 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) u.1 w.1 ≠ 0)
    (hCE_tr : ∀ v w : ClosedD2, D_contr.disc.core v = E.disc.core w →
      ‖v.1‖ < 1 ∧ ‖w.1‖ < 1 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D E.disc) v.1 w.1 ≠ 0)
    (hDE_fin : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2}.Finite)
    (hCE_fin : {p : ClosedD2 × ClosedD2 | D_contr.disc.core p.1 = E.disc.core p.2}.Finite)
    (hnt_DDE : ∀ u₁ u₂ w : ClosedD2, u₁ ≠ u₂ → D.disc.core u₁ = D.disc.core u₂ → D.disc.core u₁ ≠ E.disc.core w)
    (hnt_DCE : ∀ u v w : ClosedD2, D_contr.disc.core v = E.disc.core w → D.disc.core u ≠ D_contr.disc.core v)
    (hnt_CCE : ∀ v₁ v₂ w : ClosedD2, v₁ ≠ v₂ → D_contr.disc.core v₁ = D_contr.disc.core v₂ →
      D_contr.disc.core v₁ ≠ E.disc.core w)
    (hnt_DEE : ∀ u w₁ w₂ : ClosedD2, w₁ ≠ w₂ → E.disc.core w₁ = E.disc.core w₂ → D.disc.core u ≠ E.disc.core w₁)
    (hnt_CEE : ∀ v w₁ w₂ : ClosedD2, w₁ ≠ w₂ → E.disc.core w₁ = E.disc.core w₂ → D_contr.disc.core v ≠ E.disc.core w₁) :
    (∀ u w : ClosedD2, D'.disc.core u = E.disc.core w →
      ‖u.1‖ < 1 ∧ ‖w.1‖ < 1 ∧
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) u.1 w.1 ≠ 0) ∧
    {p : ClosedD2 × ClosedD2 | D'.disc.core p.1 = E.disc.core p.2}.Finite ∧
    (∀ u₁ u₂ w : ClosedD2, u₁ ≠ u₂ → D'.disc.core u₁ = D'.disc.core u₂ → D'.disc.core u₁ ≠ E.disc.core w) ∧
    (∀ u w₁ w₂ : ClosedD2, w₁ ≠ w₂ → E.disc.core w₁ = E.disc.core w₂ → D'.disc.core u ≠ E.disc.core w₁) ∧
    uniDrvDiscDiscSum4D orient D'.disc E.disc =
      uniDrvDiscDiscSum4D orient D.disc E.disc +
        (if flip_b then (-1 : ℤ) else 1) * uniDrvDiscDiscSum4D orient D_contr.disc E.disc := by
  classical
  let φ_cz : Euc2 → Euc2 := fun x =>
    radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D)))))
  let ψ_cz : Euc2 → Euc2 := fun v =>
    y_D + (1 / 2 * ρ₀ ^ 2) • radZoomInv2D a_z (flipEuc2 flip_b (radZoomInv2D a_pre v))
  have h14_lt : (1 / 4 : ℝ) * ρ₀ ^ 2 < (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) := by
    have : 0 < ρ₀ ^ 2 := sq_pos_of_pos hρ₀_pos; nlinarith
  have hφ_in_cl : ∀ x : Euc2, ‖x - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) → φ_cz x ∈ ClosedD2 := fun x hx => by
    have hu_le : ‖ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (x - y_D))‖ ≤ 1 := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
        abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
      have h1 : ‖x - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 := by nlinarith [sq_pos_of_pos hρ₀_pos]
      have hmul : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) = 1 := by field_simp [hρ₀_pos.ne']
      calc ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖x - y_D‖)
          = ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * ‖x - y_D‖ := by ring
        _ ≤ ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := hmul
    rw [mem_closedBall_zero_iff]
    exact (radZoom2D_norm_le_one_iff ha_pre _).mpr
      (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z _).mpr hu_le)
  have hφ_inj : Injective φ_cz := by
    intro x₁ x₂ hEq
    have h1 := congrArg (radZoomInv2D a_pre) hEq
    simp only [φ_cz, radZoom2D_leftInv ha_pre] at h1
    have h2 := congrArg (flipEuc2 flip_b) h1
    simp only [flipEuc2_involutive] at h2
    have h3 := congrArg (radZoomInv2D a_z) h2
    simp only [radZoom2D_leftInv ha_z] at h3
    exact sub_left_injective (smul_right_injective Euc2 (inv_ne_zero (half_pos hρ₀_pos).ne')
      (smul_right_injective Euc2 (inv_ne_zero hρ₀_pos.ne') h3))
  have hψ_props : ∀ v : ClosedD2, D_contr.disc.core v ∈ range E.disc.core →
      ‖ψ_cz v.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 ∧ ψ_cz v.1 ∈ OpenD2 ∧ φ_cz (ψ_cz v.1) = v.1 := by
    intro v hv
    have hv_dom : (a_pre - 1) * ‖v.1‖ ^ 2 < a_pre := by
      have h1 : ‖v.1‖ ^ 2 ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp v.2, norm_nonneg v.1]
      nlinarith
    set u₁ := radZoomInv2D a_pre v.1
    have hu₁_lt : ‖u₁‖ < 1 / 2 := hInv_E v hv
    set u₂ := flipEuc2 flip_b u₁
    have hu₂_lt : ‖u₂‖ < 1 / 2 := by rw [flipEuc2_norm]; exact hu₁_lt
    have hu₂_dom : (a_z - 1) * ‖u₂‖ ^ 2 < a_z := by
      have h1 : ‖u₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u₂]
      nlinarith
    set u₃ := radZoomInv2D a_z u₂
    have hu₃_le1 : ‖u₃‖ ≤ 1 := (radZoom2D_norm_le_one_iff ha_z u₃).mp
      (by rw [radZoom2D_rightInv ha_z hu₂_dom]; linarith)
    have hu₃_lt : ‖u₃‖ < 1 / 2 := lt_of_le_of_lt (p1bStep3_norm_le_radZoom2D ha_z hu₃_le1)
      (by rw [radZoom2D_rightInv ha_z hu₂_dom]; exact hu₂_lt)
    have hdist : ‖ψ_cz v.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
      simp only [ψ_cz, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (show 0 < 1 / 2 * ρ₀ ^ 2 by positivity)]
      nlinarith [sq_pos_of_pos hρ₀_pos]
    have hopen : ψ_cz v.1 ∈ OpenD2 := hcl_open (by
      rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [hρ₀_qtr, hρ₀_pos])
    have hright : φ_cz (ψ_cz v.1) = v.1 := by
      have hsc : ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (ψ_cz v.1 - y_D)) = u₃ := by
        simp only [ψ_cz, add_sub_cancel_left, smul_smul]
        have h1 : ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2)) = 1 := by field_simp [hρ₀_pos.ne']
        rw [h1, one_smul]
      dsimp only [φ_cz]
      rw [hsc]
      change radZoom2D a_pre (flipEuc2 flip_b (radZoom2D a_z (radZoomInv2D a_z u₂))) = v.1
      rw [radZoom2D_rightInv ha_z hu₂_dom]
      change radZoom2D a_pre (flipEuc2 flip_b (flipEuc2 flip_b u₁)) = v.1
      rw [flipEuc2_involutive]
      exact radZoom2D_rightInv ha_pre hv_dom
    exact ⟨hdist, hopen, hright⟩
  have hE_class : ∀ u w : ClosedD2, D'.disc.core u = E.disc.core w →
      ρ₀ < ‖u.1 - y_D‖ ∨ ‖u.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2 := by
    intro u w hEq
    by_cases h1 : ρ₀ ≤ ‖u.1 - y_D‖
    · exact Or.inl (hE_disj_Dball u w ((hZ1_core u h1).symm.trans hEq))
    · push Not at h1
      by_cases h2 : 1 / 2 * ρ₀ ≤ ‖u.1 - y_D‖
      · exact False.elim (disjoint_left.mp hE_disj_Utube (hZ2_Utube u h2 h1) ⟨w, hEq.symm⟩)
      · push Not at h2
        by_cases h3a : ‖u.1 - y_D‖ ≤ (1 - δ_s) * (1 / 2 * ρ₀ ^ 2)
        · right
          let v : ClosedD2 := ⟨φ_cz u.1, hφ_in_cl u.1 h3a⟩
          have hv_mem : D_contr.disc.core v ∈ range E.disc.core :=
            ⟨w, hEq.symm.trans ((hZ3a_core u h3a).trans (discCoreMap4D_eq_core D_contr.disc v))⟩
          have hinv_lt : ‖radZoomInv2D a_pre v.1‖ < 1 / 2 := hInv_E v hv_mem
          have hnorm_rz : ‖radZoom2D a_z (ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (u.1 - y_D)))‖ < 1 / 2 := by
            simpa [v, φ_cz, radZoom2D_leftInv ha_pre, flipEuc2_norm] using hinv_lt
          have hu_le1 : ‖ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • (u.1 - y_D))‖ ≤ 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
              abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)]
            have hle : ‖u.1 - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2 := by nlinarith [sq_pos_of_pos hρ₀_pos]
            have hmul : ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) = 1 := by field_simp [hρ₀_pos.ne']
            calc ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖u.1 - y_D‖)
                = ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * ‖u.1 - y_D‖ := by ring
              _ ≤ ρ₀⁻¹ * (ρ₀ / 2)⁻¹ * (1 / 2 * ρ₀ ^ 2) := mul_le_mul_of_nonneg_left hle (by positivity)
              _ = 1 := hmul
          have hu_lt := lt_of_le_of_lt (p1bStep3_norm_le_radZoom2D ha_z hu_le1) hnorm_rz
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
            abs_of_pos hρ₀_pos, abs_of_pos (half_pos hρ₀_pos)] at hu_lt
          have hmul : 1 / 2 * ρ₀ ^ 2 * (ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖u.1 - y_D‖)) = ‖u.1 - y_D‖ := by
            field_simp [hρ₀_pos.ne']
          nlinarith [mul_lt_mul_of_pos_left hu_lt (show 0 < 1 / 2 * ρ₀ ^ 2 by positivity)]
        · push Not at h3a
          by_cases h3b : ‖u.1 - y_D‖ ≤ 1 / 2 * ρ₀ ^ 2
          · exact False.elim (disjoint_left.mp hE_disj_Vs0 (hZ3b_Vs0 u h3a.le h3b) ⟨w, hEq.symm⟩)
          · push Not at h3b
            by_cases h3b' : ‖u.1 - y_D‖ ≤ 5 / 8 * ρ₀ ^ 2
            · exact False.elim (disjoint_left.mp hE_disj_M (image_subset_range _ _ (hZ3b'_Mcol u h3b.le h3b')) ⟨w, hEq.symm⟩)
            · push Not at h3b'
              have hne : (ρ₀ / 2)⁻¹ • (u.1 - y_D) ≠ 0 := by
                simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ₀_pos).ne', false_or]
                exact norm_pos_iff.mp (by nlinarith [sq_pos_of_pos hρ₀_pos])
              have hnorm_le : ‖flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (u.1 - y_D)))‖ ≤ 1 := by
                rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, circleInv2D_norm hne,
                  norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ₀_pos)]
                have hpos : 0 < ‖u.1 - y_D‖ := by nlinarith [sq_pos_of_pos hρ₀_pos]
                have heq : ρ₀ * ((ρ₀ / 2)⁻¹ * ‖u.1 - y_D‖)⁻¹ = 1 / 2 * ρ₀ ^ 2 / ‖u.1 - y_D‖ := by
                  field_simp [hρ₀_pos.ne', hpos.ne']
                rw [heq, div_le_one hpos]; nlinarith
              let wm : ClosedD2 := ⟨flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • (u.1 - y_D))),
                mem_closedBall_zero_iff.mpr hnorm_le⟩
              have hm_mem : D'.disc.core u ∈ range D_merid.disc.framing := by
                rw [hZ3c_core u h3b'.le h2, discCoreMap4D_eq_core D_merid.disc wm]
                exact D_merid.disc.range_core_subset (mem_range_self wm)
              exact False.elim (disjoint_left.mp hE_disj_M hm_mem ⟨w, hEq.symm⟩)
  let T_all : Set (ClosedD2 × ClosedD2) := {p | D'.disc.core p.1 = E.disc.core p.2}
  let T_1 : Set (ClosedD2 × ClosedD2) := {p ∈ T_all | ρ₀ < ‖p.1.1 - y_D‖}
  let T_a : Set (ClosedD2 × ClosedD2) := {p ∈ T_all | ‖p.1.1 - y_D‖ < 1 / 4 * ρ₀ ^ 2}
  have hTall_eq : T_all = T_1 ∪ T_a := by
    ext ⟨u, w⟩; constructor
    · intro hEq; rcases hE_class u w hEq with h1 | ha
      · exact Or.inl ⟨hEq, h1⟩
      · exact Or.inr ⟨hEq, ha⟩
    · rintro (h | h) <;> exact h.1
  have hT_disj : Disjoint T_1 T_a := disjoint_left.mpr fun p h1 h2 => by nlinarith [h1.2, h2.2, hρ₀_qtr, hρ₀_pos]
  let e_1 : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2} ≃ T_1 :=
    { toFun := fun p =>
        have hgt := hE_disj_Dball p.1.1 p.1.2 p.2
        ⟨p.1, (hZ1_core p.1.1 hgt.le).trans p.2, hgt⟩
      invFun := fun q => ⟨q.1, (hZ1_core q.1.1 q.2.2.le).symm.trans q.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e_a : {p : ClosedD2 × ClosedD2 | D_contr.disc.core p.1 = E.disc.core p.2} ≃ T_a :=
    { toFun := fun p =>
        have hψ := hψ_props p.1.1 ⟨p.1.2, p.2.symm⟩
        let u : ClosedD2 := ⟨ψ_cz p.1.1.1, Metric.ball_subset_closedBall hψ.2.1⟩
        ⟨(u, p.1.2), (hZ3a_core u (hψ.1.le.trans h14_lt.le)).trans
          ((congrArg (discCoreMap4D D_contr.disc) hψ.2.2).trans
            ((discCoreMap4D_eq_core D_contr.disc p.1.1).trans p.2)), hψ.1⟩
      invFun := fun q =>
        let v : ClosedD2 := ⟨φ_cz q.1.1.1, hφ_in_cl q.1.1.1 (q.2.2.le.trans h14_lt.le)⟩
        ⟨(v, q.1.2), (discCoreMap4D_eq_core D_contr.disc v).symm.trans
          ((hZ3a_core q.1.1 (q.2.2.le.trans h14_lt.le)).symm.trans q.2.1)⟩
      left_inv := fun p =>
        Subtype.ext (Prod.ext (Subtype.ext (hψ_props p.1.1 ⟨p.1.2, p.2.symm⟩).2.2) rfl)
      right_inv := fun q => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
        let v : ClosedD2 := ⟨φ_cz q.1.1.1, hφ_in_cl q.1.1.1 (q.2.2.le.trans h14_lt.le)⟩
        have hv_mem : D_contr.disc.core v ∈ range E.disc.core :=
          ⟨q.1.2, q.2.1.symm.trans ((hZ3a_core q.1.1 (q.2.2.le.trans h14_lt.le)).trans (discCoreMap4D_eq_core D_contr.disc v))⟩
        exact hφ_inj (hψ_props v hv_mem).2.2 }
  have hT1_fin : T_1.Finite := by
    have := hDE_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_1)
  have hTa_fin : T_a.Finite := by
    have := hCE_fin.to_subtype; exact Set.finite_coe_iff.mp (Finite.of_equiv _ e_a)
  have hTall_fin : T_all.Finite := by rw [hTall_eq]; exact hT1_fin.union hTa_fin
  have h1_sign : ∀ p : {p : ClosedD2 × ClosedD2 | D.disc.core p.1 = E.disc.core p.2},
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) (e_1 p).1.1.1 (e_1 p).1.2.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) p.1.1.1 p.1.2.1 := fun p =>
    p1bStep3_sign_congr_nhds_left orient (hZ1_ev p.1.1.1 (mem_ball_zero_iff.mpr (hDE_tr p.1.1 p.1.2 p.2).1) (e_1 p).2.2)
  have ha_sign : ∀ p : {p : ClosedD2 × ClosedD2 | D_contr.disc.core p.1 = E.disc.core p.2},
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) (e_a p).1.1.1 (e_a p).1.2.1 =
        (if flip_b then (-1 : ℤ) else 1) *
          manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D E.disc) p.1.1.1 p.1.2.1 := fun p => by
    have hψ := hψ_props p.1.1 ⟨p.1.2, p.2.symm⟩
    have hEq' : discCoreMap4D D'.disc (ψ_cz p.1.1.1) = discCoreMap4D E.disc p.1.2.1 :=
      (discCoreMap4D_eq_core D'.disc (e_a p).1.1).trans ((e_a p).2.1.trans (discCoreMap4D_eq_core E.disc (e_a p).1.2).symm)
    change manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D E.disc) (ψ_cz p.1.1.1) p.1.2.1 = _
    rw [← manifoldTransverseSign4D_swap orient hEq',
      p1bStep3_sign_congr_nhds_right orient (hZ3a_ev _ (hψ.1.trans h14_lt))]
    have hEq_c : discCoreMap4D E.disc p.1.2.1 = discCoreMap4D D_contr.disc (φ_cz (ψ_cz p.1.1.1)) := by
      rw [hψ.2.2, discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2.symm
    have hzs := p1bStep3_zone3a_sign orient E.disc D_contr ha_pre ha_z hρ₀_pos flip_b y_D p.1.2.1 (ψ_cz p.1.1.1) hEq_c
    dsimp only at hzs
    exact hzs.trans ((congrArg (fun z => (if flip_b then (-1 : ℤ) else 1) *
      manifoldTransverseSign4D orient (discCoreMap4D E.disc) (discCoreMap4D D_contr.disc) p.1.2.1 z) hψ.2.2).trans
        (congrArg (fun s => (if flip_b then (-1 : ℤ) else 1) * s)
          (manifoldTransverseSign4D_swap orient (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact p.2))))
  refine ⟨?_, hTall_fin, ?_, ?_, ?_⟩
  · -- Transversality:
    intro u w hEq
    rcases hE_class u w hEq with h1 | ha
    · have hDE : D.disc.core u = E.disc.core w := (hZ1_core u h1.le).symm.trans hEq
      have htr := hDE_tr u w hDE
      refine ⟨htr.1, htr.2.1, ?_⟩
      rw [p1bStep3_sign_congr_nhds_left orient (hZ1_ev u.1 (mem_ball_zero_iff.mpr htr.1) h1)]
      exact htr.2.2
    · let p := e_a.symm ⟨(u, w), hEq, ha⟩
      have htr := hCE_tr p.1.1 p.1.2 p.2
      have hOpen : ‖u.1‖ < 1 := mem_ball_zero_iff.mp (hcl_open (by
        rw [Metric.mem_closedBall, dist_eq_norm]; nlinarith [ha, hρ₀_qtr, hρ₀_pos]))
      refine ⟨hOpen, htr.2.1, ?_⟩
      have hs := ha_sign p
      have hhe : (e_a p).1 = (u, w) := congrArg Subtype.val (e_a.apply_symm_apply ⟨(u, w), hEq, ha⟩)
      have hu1 : (e_a p).1.1.1 = u.1 := congrArg (fun q : ClosedD2 × ClosedD2 => q.1.1) hhe
      have hw1 : (e_a p).1.2.1 = w.1 := congrArg (fun q : ClosedD2 × ClosedD2 => q.2.1) hhe
      rw [hu1, hw1] at hs; rw [hs]
      cases flip_b <;> simp [htr.2.2]
  · -- Triple-free `(D', D', E)`:
    intro u₁ u₂ w hne h12 h1E
    have h2E : D'.disc.core u₂ = E.disc.core w := h12.symm.trans h1E
    rcases hE_class u₁ w h1E with h1 | ha1 <;> rcases hE_class u₂ w h2E with h2 | ha2
    · exact hnt_DDE u₁ u₂ w hne ((hZ1_core u₁ h1.le).symm.trans (h12.trans (hZ1_core u₂ h2.le)))
        ((hZ1_core u₁ h1.le).symm.trans h1E)
    · let v₂ : ClosedD2 := ⟨φ_cz u₂.1, hφ_in_cl u₂.1 (ha2.le.trans h14_lt.le)⟩
      have hCv : D_contr.disc.core v₂ = E.disc.core w :=
        (discCoreMap4D_eq_core _ _).symm.trans ((hZ3a_core u₂ (ha2.le.trans h14_lt.le)).symm.trans h2E)
      exact hnt_DCE u₁ v₂ w hCv ((hZ1_core u₁ h1.le).symm.trans (h1E.trans hCv.symm))
    · let v₁ : ClosedD2 := ⟨φ_cz u₁.1, hφ_in_cl u₁.1 (ha1.le.trans h14_lt.le)⟩
      have hCv : D_contr.disc.core v₁ = E.disc.core w :=
        (discCoreMap4D_eq_core _ _).symm.trans ((hZ3a_core u₁ (ha1.le.trans h14_lt.le)).symm.trans h1E)
      exact hnt_DCE u₂ v₁ w hCv ((hZ1_core u₂ h2.le).symm.trans (h2E.trans hCv.symm))
    · let v₁ : ClosedD2 := ⟨φ_cz u₁.1, hφ_in_cl u₁.1 (ha1.le.trans h14_lt.le)⟩
      let v₂ : ClosedD2 := ⟨φ_cz u₂.1, hφ_in_cl u₂.1 (ha2.le.trans h14_lt.le)⟩
      have hne_v : v₁ ≠ v₂ := fun h => hne (Subtype.ext (hφ_inj (congrArg Subtype.val h)))
      have hC1 : D_contr.disc.core v₁ = E.disc.core w :=
        (discCoreMap4D_eq_core _ _).symm.trans ((hZ3a_core u₁ (ha1.le.trans h14_lt.le)).symm.trans h1E)
      have hC2 : D_contr.disc.core v₂ = E.disc.core w :=
        (discCoreMap4D_eq_core _ _).symm.trans ((hZ3a_core u₂ (ha2.le.trans h14_lt.le)).symm.trans h2E)
      exact hnt_CCE v₁ v₂ w hne_v (hC1.trans hC2.symm) hC1
  · -- Triple-free `(D', E, E)`:
    intro u w₁ w₂ hne h12 hEq
    rcases hE_class u w₁ hEq with h1 | ha1
    · exact hnt_DEE u w₁ w₂ hne h12 ((hZ1_core u h1.le).symm.trans hEq)
    · let v : ClosedD2 := ⟨φ_cz u.1, hφ_in_cl u.1 (ha1.le.trans h14_lt.le)⟩
      exact hnt_CEE v w₁ w₂ hne h12
        ((discCoreMap4D_eq_core _ _).symm.trans ((hZ3a_core u (ha1.le.trans h14_lt.le)).symm.trans hEq))
  · -- Exact cross-intersection sign-sum update:
    unfold uniDrvDiscDiscSum4D
    change (open Classical in if h : T_all.Finite then _ else 0) = _
    rw [p1bStep3_sum_congr_set hTall_eq _, p1bStep3_sum_union_disj hT1_fin hTa_fin hT_disj,
      uniDrv_sum_eq_of_equiv
        (f := fun p : ClosedD2 × ClosedD2 => manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D E.disc) p.1.1 p.2.1)
        e_1 h1_sign,
      p1bStep3_sum_eq_mul_of_equiv
        (f := fun p : ClosedD2 × ClosedD2 => manifoldTransverseSign4D orient (discCoreMap4D D_contr.disc) (discCoreMap4D E.disc) p.1.1 p.2.1)
        (if flip_b then (-1 : ℤ) else 1) e_a ha_sign]

end SingleTubeMain

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_singleTube_generic_and_signSum
#print axioms Poincare4DModern.Core.p1bStep3_singleTube_partner_update
