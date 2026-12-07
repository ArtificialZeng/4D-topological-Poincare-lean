import Poincare4DModern.Outer.BKKPR20_Step2_AnnularSlidesCore

/-!
# W2-A5 — Concrete Euclidean Framed 2-Spheres, Guiding Arc, and Transverse Test Family

Part 1 of the concrete Euclidean non-vacuity model for `Step2SingleAnnularHandleSlideUpperHalf5D_A5`:
- Four parallel unknotted standard framed 2-spheres `nvAtt_A5 (j : Fin 4)` in `Euc4` centered at
  `(10 * j, 0, 0, 0)` (with `a = 0`, `b = 1`, `K_other = {2}`, and inactive handle `3 ∉ S_blk`),
  each with injective framing and `IsRegular`.
- Two concrete transverse test 2-spheres `nvTestFamily_A5 : Fin 2 → AnnularCInfFramedSphere Euc4 ∅`,
  where `nvTestFamily_A5 0` hits `nvAtt_A5 0` transversely in two opposite-sign points and misses
  `nvAtt_A5 1`, while `nvTestFamily_A5 1` hits `nvAtt_A5 1` transversely in two opposite-sign points
  and misses `nvAtt_A5 0`.
- Open path-connected block `nvUBlk_A5 := {p : Euc4 | p 0 < 25}` containing tubes `0, 1, 2` and
  disjoint from tube `3`, together with an explicit smooth guiding arc `nvGuidingArc_A5` connecting
  `(nvAtt_A5 0).core` to `(nvAtt_A5 1).core` inside `nvUBlk_A5` while avoiding `nvAtt_A5 2`,
  `nvAtt_A5 3`, and both test spheres.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold RealInnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
private local instance instZeroClosedD2_A5_EucSpheres : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

section EuclideanSpheresA5

/-- Standard smooth orientation on `Euc4`. -/
def nvOrient_A5 : SmoothOrientation4D Euc4 where
  chartSign := (SmoothOrientation.euclidean 4).chartSign
  chartSign_eq_pm_one := (SmoothOrientation.euclidean 4).chartSign_eq_pm_one
  chartSign_compat := (SmoothOrientation.euclidean 4).chartSign_compat
  chartSign_locallyConstant := (SmoothOrientation.euclidean 4).chartSign_locallyConstant

/-- Center `x₀`-coordinate of handle `j : Fin 4`. -/
def nvCenter_A5 (j : Fin 4) : ℝ := 10 * (j.1 : ℝ)

/-- Extended annular framing map for the unknotted 2-sphere centered at `(cx, 0, 0, 0)`. -/
def nvExtSphere_A5 (cx : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  WithLp.toLp 2
    ![cx + (1 + (1 / 4 : ℝ) * p.2 0) * p.1 0,
      (1 + (1 / 4 : ℝ) * p.2 0) * p.1 1,
      (1 + (1 / 4 : ℝ) * p.2 0) * p.1 2,
      (1 / 4 : ℝ) * p.2 1]

/-- Local 3D offset vector `(p 0 - cx, p 1, p 2)` around `(cx, 0, 0, 0)`. -/
def nvVec3Of_A5 (cx : ℝ) (p : Euc4) : Euc 3 :=
  WithLp.toLp 2 ![p 0 - cx, p 1, p 2]

/-- Local 3D offset vector around handle `j`. -/
def nvVec3_A5 (j : Fin 4) (p : Euc4) : Euc 3 :=
  nvVec3Of_A5 (nvCenter_A5 j) p

/-- Local tube normal coordinate `y = (8 * (‖nvVec3_A5 j p‖ - 1), 8 * p 3)` for handle `j`. -/
def nvNormCoord_A5 (j : Fin 4) (p : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![8 * (‖nvVec3_A5 j p‖ - 1), 8 * p 3]

lemma continuous_nvVec3Of_A5 (cx : ℝ) : Continuous (nvVec3Of_A5 cx) := by
  have hpi : Continuous (fun p : Euc4 => ![p 0 - cx, p 1, p 2]) :=
    continuous_pi fun i => by
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ 0).sub continuous_const
      · exact PiLp.continuous_apply 2 _ 1
      · exact PiLp.continuous_apply 2 _ 2
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp hpi

lemma continuous_nvVec3_A5 (j : Fin 4) : Continuous (nvVec3_A5 j) :=
  continuous_nvVec3Of_A5 (nvCenter_A5 j)

lemma continuous_nvNormCoord_A5 (j : Fin 4) : Continuous (nvNormCoord_A5 j) := by
  have hpi : Continuous (fun p : Euc4 => ![8 * (‖nvVec3_A5 j p‖ - 1), 8 * p 3]) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_const.mul ((continuous_nvVec3_A5 j).norm.sub continuous_const)
      · exact continuous_const.mul (PiLp.continuous_apply 2 _ 3)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp hpi

lemma contDiff_nvExtSphere_A5 (cx : ℝ) : ContDiff ℝ ∞ (nvExtSphere_A5 cx) := by
  have h1 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have h2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => 1 + (1 / 4 : ℝ) * p.2 0) :=
    contDiff_const.add (contDiff_const.mul (h2 0))
  have hpi : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      ![cx + (1 + (1 / 4 : ℝ) * p.2 0) * p.1 0,
        (1 + (1 / 4 : ℝ) * p.2 0) * p.1 1,
        (1 + (1 / 4 : ℝ) * p.2 0) * p.1 2,
        (1 / 4 : ℝ) * p.2 1]) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.add (hs.mul (h1 0))
      · exact hs.mul (h1 1)
      · exact hs.mul (h1 2)
      · exact contDiff_const.mul (h2 1)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp hpi

lemma nvExtSphere_inj_A5 (cx : ℝ) (a b : SphereS2 × ClosedD2)
    (hEq : nvExtSphere_A5 cx (a.1.1, a.2.1) = nvExtSphere_A5 cx (b.1.1, b.2.1)) : a = b := by
  have h0 := congrArg (fun z : Euc4 => z 0) hEq
  have h1 := congrArg (fun z : Euc4 => z 1) hEq
  have h2 := congrArg (fun z : Euc4 => z 2) hEq
  have h3 := congrArg (fun z : Euc4 => z 3) hEq
  change cx + (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 0 = cx + (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 0 at h0
  change (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 1 = (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 1 at h1
  change (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 2 = (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 2 at h2
  change (1 / 4 : ℝ) * a.2.1 1 = (1 / 4 : ℝ) * b.2.1 1 at h3
  have h0' : (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 0 = (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 0 := by linarith
  have ha_s : 0 < 1 + (1 / 4 : ℝ) * a.2.1 0 := by
    have := (abs_le.mp (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le a.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp a.2.2))).1
    linarith
  have hb_s : 0 < 1 + (1 / 4 : ℝ) * b.2.1 0 := by
    have := (abs_le.mp (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le b.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp b.2.2))).1
    linarith
  have ha_sq : a.1.1 0 ^ 2 + a.1.1 1 ^ 2 + a.1.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp a.1.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hb_sq : b.1.1 0 ^ 2 + b.1.1 1 ^ 2 + b.1.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp b.1.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hs_sq : (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 := by
    have hL : ((1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 0) ^ 2 + ((1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 1) ^ 2 +
        ((1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 2) ^ 2 = (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 := by
      calc _ = (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 * (a.1.1 0 ^ 2 + a.1.1 1 ^ 2 + a.1.1 2 ^ 2) := by ring
        _ = (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 := by rw [ha_sq, mul_one]
    have hR : ((1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 0) ^ 2 + ((1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 1) ^ 2 +
        ((1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 2) ^ 2 = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 := by
      calc _ = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 * (b.1.1 0 ^ 2 + b.1.1 1 ^ 2 + b.1.1 2 ^ 2) := by ring
        _ = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 := by rw [hb_sq, mul_one]
    rw [← hL, ← hR, h0', h1, h2]
  have hs_eq : 1 + (1 / 4 : ℝ) * a.2.1 0 = 1 + (1 / 4 : ℝ) * b.2.1 0 :=
    (sq_eq_sq₀ ha_s.le hb_s.le).mp hs_sq
  have ha20 : a.2.1 0 = b.2.1 0 := by linarith
  have ha21 : a.2.1 1 = b.2.1 1 := by linarith
  rw [hs_eq] at h0' h1 h2
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · exact mul_left_cancel₀ hb_s.ne' h0'
    · exact mul_left_cancel₀ hb_s.ne' h1
    · exact mul_left_cancel₀ hb_s.ne' h2))
    (Subtype.ext (PiLp.ext fun i => by fin_cases i; exact ha20; exact ha21))

/-- Standard unknotted framed 2-sphere centered at `(cx, 0, 0, 0)` in `Euc4`. -/
def nvSphereOf_A5 (cx : ℝ) : AnnularCInfFramedSphere Euc4 ∅ where
  framing := ⟨fun p => nvExtSphere_A5 cx (p.1.1, p.2.1),
    (contDiff_nvExtSphere_A5 cx).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => nvExtSphere_inj_A5 cx a b h⟩
  extMap := nvExtSphere_A5 cx
  contMDiffOn_extMap := (contDiff_nvExtSphere_A5 cx).contMDiff.contMDiffOn
  extMap_eq := fun _ _ => rfl

/-- The four parallel unknotted attaching 2-spheres `nvAtt_A5 (j : Fin 4)` in `Euc4`. -/
def nvAtt_A5 (j : Fin 4) : AnnularCInfFramedSphere Euc4 ∅ :=
  nvSphereOf_A5 (nvCenter_A5 j)

lemma nvSphereOf_inj_A5 (cx : ℝ) : Function.Injective (nvSphereOf_A5 cx).framing :=
  nvExtSphere_inj_A5 cx

lemma nvAtt_inj_A5 (j : Fin 4) : Function.Injective (nvAtt_A5 j).framing :=
  nvSphereOf_inj_A5 (nvCenter_A5 j)

/-- Exact regularity (`IsRegular`) of `nvSphereOf_A5 cx` via explicit smooth local left inverse. -/
lemma nvSphereOf_reg_A5 (cx : ℝ) : (nvSphereOf_A5 cx).IsRegular := by
  intro θ
  have hch : (chartAt Euc4 ((nvSphereOf_A5 cx).core θ) : Euc4 → Euc4) = id := rfl
  change Function.Bijective
    (fderiv ℝ (id ∘ annularLocalFramedMap4D (nvSphereOf_A5 cx) θ)
      (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))))
  rw [Function.id_comp]
  set z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
  set F : Euc4 → Euc4 := annularLocalFramedMap4D (nvSphereOf_A5 cx) θ
  have hF_cd : ContDiff ℝ ∞ F := by
    have hparam : ContDiff ℝ ∞ (sphereLocalParam4D θ) := by
      unfold sphereLocalParam4D
      split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · unfold sphereS2HemisphereMinusOriented
        refine contDiff_sphereS2HemisphereMinus.comp ?_
        have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => ![u 0, -u 1]) :=
          contDiff_pi.mpr fun i => by
            fin_cases i
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
            · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.neg
        exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.comp hpi
    have hp1 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).1) :=
      contDiff_fst.comp euc4ProdCLEStep2.contDiff
    have hp2 : ContDiff ℝ ∞ (fun z : Euc4 => (euc4ToEuc2Prod z).2) :=
      contDiff_snd.comp euc4ProdCLEStep2.contDiff
    exact (contDiff_nvExtSphere_A5 cx).comp ((hparam.comp hp1).prodMk hp2)
  have hFz₀ : F z₀ = WithLp.toLp 2 ![cx + θ.1 0, θ.1 1, θ.1 2, 0] := by
    have hsp : sphereLocalParam4D θ (sphereLocalCoord4D θ) = θ.1 := sphereLocalParam4D_apply_coord θ
    ext i; fin_cases i <;>
      simp [F, z₀, annularLocalFramedMap4D, nvSphereOf_A5, nvExtSphere_A5,
        euc4ToEuc2Prod_euc2ProdToEuc4, hsp]
  let G : Euc4 → Euc4 := fun p =>
    let Y := nvVec3Of_A5 cx p
    let r := ‖Y‖
    if 0 ≤ θ.1 2 then
      WithLp.toLp 2 ![Y 0 / (r + Y 2), Y 1 / (r + Y 2), 4 * (r - 1), 4 * p 3]
    else
      WithLp.toLp 2 ![Y 0 / (r - Y 2), -(Y 1 / (r - Y 2)), 4 * (r - 1), 4 * p 3]
  have hY_z0 : nvVec3Of_A5 cx (F z₀) = θ.1 := by
    rw [hFz₀]; ext i; fin_cases i <;> simp [nvVec3Of_A5]
  have hr_z0 : ‖nvVec3Of_A5 cx (F z₀)‖ = 1 := by
    rw [hY_z0]; exact mem_sphere_zero_iff_norm.mp θ.2
  have hY_ne : nvVec3Of_A5 cx (F z₀) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hr_z0; norm_num at hr_z0
  have hG_diff : DifferentiableAt ℝ G (F z₀) := by
    have hY_cd : ContDiff ℝ ∞ (nvVec3Of_A5 cx) := by
      have hpi : ContDiff ℝ ∞ (fun p : Euc4 => ![p 0 - cx, p 1, p 2]) :=
        contDiff_pi.mpr fun i => by
          fin_cases i
          · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).sub contDiff_const
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
          · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff.comp hpi
    have hYc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun p : Euc4 => nvVec3Of_A5 cx p i) (F z₀) := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hY_cd).contDiffAt
    have hr_cd : ContDiffAt ℝ ∞ (fun p : Euc4 => ‖nvVec3Of_A5 cx p‖) (F z₀) :=
      (contDiffAt_norm ℝ hY_ne).comp (F z₀) hY_cd.contDiffAt
    have hp3_cd : ContDiffAt ℝ ∞ (fun p : Euc4 => 4 * p 3) (F z₀) :=
      contDiffAt_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffAt)
    have hr4_cd : ContDiffAt ℝ ∞ (fun p : Euc4 => 4 * (‖nvVec3Of_A5 cx p‖ - 1)) (F z₀) :=
      contDiffAt_const.mul (hr_cd.sub contDiffAt_const)
    dsimp only [G]
    split_ifs with hθ
    · have hden_ne : ‖nvVec3Of_A5 cx (F z₀)‖ + nvVec3Of_A5 cx (F z₀) 2 ≠ 0 := by
        rw [hr_z0, hY_z0]; linarith
      have hden : ContDiffAt ℝ ∞ (fun p : Euc4 => ‖nvVec3Of_A5 cx p‖ + nvVec3Of_A5 cx p 2) (F z₀) :=
        hr_cd.add (hYc 2)
      have hpi : ContDiffAt ℝ ∞ (fun p : Euc4 =>
          ![nvVec3Of_A5 cx p 0 / (‖nvVec3Of_A5 cx p‖ + nvVec3Of_A5 cx p 2),
            nvVec3Of_A5 cx p 1 / (‖nvVec3Of_A5 cx p‖ + nvVec3Of_A5 cx p 2),
            4 * (‖nvVec3Of_A5 cx p‖ - 1), 4 * p 3]) (F z₀) :=
        contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact (hYc 0).div hden hden_ne
          · exact (hYc 1).div hden hden_ne
          · exact hr4_cd
          · exact hp3_cd
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp (F z₀) hpi).differentiableAt (by simp)
    · push Not at hθ
      have hden_ne : ‖nvVec3Of_A5 cx (F z₀)‖ - nvVec3Of_A5 cx (F z₀) 2 ≠ 0 := by
        rw [hr_z0, hY_z0]; linarith
      have hden : ContDiffAt ℝ ∞ (fun p : Euc4 => ‖nvVec3Of_A5 cx p‖ - nvVec3Of_A5 cx p 2) (F z₀) :=
        hr_cd.sub (hYc 2)
      have hpi : ContDiffAt ℝ ∞ (fun p : Euc4 =>
          ![nvVec3Of_A5 cx p 0 / (‖nvVec3Of_A5 cx p‖ - nvVec3Of_A5 cx p 2),
            -(nvVec3Of_A5 cx p 1 / (‖nvVec3Of_A5 cx p‖ - nvVec3Of_A5 cx p 2)),
            4 * (‖nvVec3Of_A5 cx p‖ - 1), 4 * p 3]) (F z₀) :=
        contDiffAt_pi.mpr fun i => by
          fin_cases i
          · exact (hYc 0).div hden hden_ne
          · exact ((hYc 1).div hden hden_ne).neg
          · exact hr4_cd
          · exact hp3_cd
      exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.contDiffAt.comp (F z₀) hpi).differentiableAt (by simp)
  have hGF : (G ∘ F) =ᶠ[𝓝 z₀] id := by
    have hnh : ∀ᶠ z in 𝓝 z₀, 0 < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0 := by
      have hcont : Continuous (fun z : Euc4 => 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z).2 0) :=
        continuous_const.add (continuous_const.mul
          ((PiLp.continuous_apply 2 _ 0).comp (continuous_snd.comp euc4ProdCLEStep2.continuous)))
      refine (isOpen_lt continuous_const hcont).mem_nhds ?_
      change (0 : ℝ) < 1 + (1 / 4 : ℝ) * (euc4ToEuc2Prod z₀).2 0
      simp [z₀, euc4ToEuc2Prod_euc2ProdToEuc4]
    filter_upwards [hnh] with z hz
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    set s := 1 + (1 / 4 : ℝ) * v 0
    have hs_pos : 0 < s := hz
    set σ := sphereLocalParam4D θ u
    have hσ_norm : ‖σ‖ = 1 := by
      unfold σ sphereLocalParam4D
      split_ifs
      · exact mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere u)
      · exact mem_sphere_zero_iff_norm.mp (sphereS2HemisphereMinus_mem_sphere _)
    have hY_eq : nvVec3Of_A5 cx (F z) = s • σ := by
      ext i; fin_cases i <;>
        simp [nvVec3Of_A5, F, annularLocalFramedMap4D, nvSphereOf_A5, nvExtSphere_A5, s, σ, u, v, PiLp.smul_apply]
    have hr_eq : ‖nvVec3Of_A5 cx (F z)‖ = s := by
      rw [hY_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hσ_norm, mul_one]
    have hFz3 : F z 3 = (1 / 4 : ℝ) * v 1 := rfl
    have hz_back : z = WithLp.toLp 2 ![u 0, u 1, v 0, v 1] := by
      have h := euc2ProdToEuc4_euc4ToEuc2Prod z
      ext i
      have hi := congrArg (fun q : Euc4 => q i) h.symm
      fin_cases i <;> simpa [u, v, euc2ProdToEuc4] using hi
    change G (F z) = z
    dsimp only [G]
    rw [hr_eq, hY_eq, hFz3]
    rw [hz_back]
    split_ifs with hθ
    · have hσp : σ = sphereS2HemispherePlus u := by simp [σ, sphereLocalParam4D, hθ]
      have hst : 0 < stereoDenom u := stereoDenom_pos u
      have hden1 : 1 + sphereS2HemispherePlus u 2 = 2 / stereoDenom u := by
        change 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = 2 / stereoDenom u
        unfold stereoDenom; field_simp [hst.ne']; ring
      ext i; fin_cases i
      · change (s * σ 0) / (s + s * σ 2) = u 0
        rw [hσp, show s + s * sphereS2HemispherePlus u 2 = s * (1 + sphereS2HemispherePlus u 2) by ring, hden1]
        change (s * (2 * u 0 / stereoDenom u)) / (s * (2 / stereoDenom u)) = u 0
        field_simp [hs_pos.ne', hst.ne']
      · change (s * σ 1) / (s + s * σ 2) = u 1
        rw [hσp, show s + s * sphereS2HemispherePlus u 2 = s * (1 + sphereS2HemispherePlus u 2) by ring, hden1]
        change (s * (2 * u 1 / stereoDenom u)) / (s * (2 / stereoDenom u)) = u 1
        field_simp [hs_pos.ne', hst.ne']
      · change 4 * (s - 1) = v 0; dsimp only [s]; ring
      · change 4 * ((1 / 4 : ℝ) * v 1) = v 1; ring
    · have hσm : σ = sphereS2HemisphereMinus (WithLp.toLp 2 ![u 0, -u 1]) := by
        simp [σ, sphereLocalParam4D, sphereS2HemisphereMinusOriented, hθ]
      set u' : Euc 2 := WithLp.toLp 2 ![u 0, -u 1]
      have hst : 0 < stereoDenom u' := stereoDenom_pos u'
      have hden1 : 1 - sphereS2HemisphereMinus u' 2 = 2 / stereoDenom u' := by
        change 1 - (u' 0 ^ 2 + u' 1 ^ 2 - 1) / stereoDenom u' = 2 / stereoDenom u'
        unfold stereoDenom; field_simp [hst.ne']; ring
      ext i; fin_cases i
      · change (s * σ 0) / (s - s * σ 2) = u 0
        rw [hσm, show s - s * sphereS2HemisphereMinus u' 2 = s * (1 - sphereS2HemisphereMinus u' 2) by ring, hden1]
        change (s * (2 * u' 0 / stereoDenom u')) / (s * (2 / stereoDenom u')) = u 0
        have hu0 : u' 0 = u 0 := rfl
        rw [hu0]; field_simp [hs_pos.ne', hst.ne']
      · change -((s * σ 1) / (s - s * σ 2)) = u 1
        rw [hσm, show s - s * sphereS2HemisphereMinus u' 2 = s * (1 - sphereS2HemisphereMinus u' 2) by ring, hden1]
        change -((s * (2 * u' 1 / stereoDenom u')) / (s * (2 / stereoDenom u'))) = u 1
        have hu1 : u' 1 = -u 1 := rfl
        rw [hu1]; field_simp [hs_pos.ne', hst.ne']
      · change 4 * (s - 1) = v 0; dsimp only [s]; ring
      · change 4 * ((1 / 4 : ℝ) * v 1) = v 1; ring
  have hcomp := (hG_diff.hasFDerivAt.comp z₀ (hF_cd.differentiable (by simp) z₀).hasFDerivAt).fderiv
  have hid : fderiv ℝ (G ∘ F) z₀ = ContinuousLinearMap.id ℝ Euc4 := by
    rw [hGF.fderiv_eq, (hasFDerivAt_id z₀).fderiv]
  have hinj : Function.Injective (fderiv ℝ F z₀) := fun a b hEq => by
    have h1 := congrArg (fderiv ℝ G (F z₀)) hEq
    change ((fderiv ℝ G (F z₀)).comp (fderiv ℝ F z₀)) a =
      ((fderiv ℝ G (F z₀)).comp (fderiv ℝ F z₀)) b at h1
    rw [← hcomp, hid] at h1
    exact h1
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

lemma nvAtt_reg_A5 (j : Fin 4) : (nvAtt_A5 j).IsRegular :=
  nvSphereOf_reg_A5 (nvCenter_A5 j)

/-- Radius-2 tube map for handle `j : Fin 4` (scale `cT j = 1/2` of `nvAtt_A5 j`). -/
def nvTube_A5 (j : Fin 4) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) : Euc4 :=
  nvExtSphere_A5 (nvCenter_A5 j) (q.1.1, (1 / 2 : ℝ) • q.2.1)

lemma nvTube_eq_att_A5 (j : Fin 4) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2) :
    nvTube_A5 j (θ, w) = (nvAtt_A5 j).framing (θ, ⟨(1 / 2 : ℝ) • w.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      nlinarith [mem_closedBall_zero_iff.mp w.2])⟩) := rfl

lemma continuous_nvTube_A5 (j : Fin 4) : Continuous (nvTube_A5 j) :=
  (contDiff_nvExtSphere_A5 (nvCenter_A5 j)).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_const : Continuous (fun _ : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => (1 / 2 : ℝ))).smul
        (continuous_subtype_val.comp continuous_snd)))

lemma injective_nvTube_A5 (j : Fin 4) : Function.Injective (nvTube_A5 j) := by
  rintro ⟨θ₁, w₁⟩ ⟨θ₂, w₂⟩ hEq
  have hw1 : (1 / 2 : ℝ) • w₁.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    nlinarith [mem_closedBall_zero_iff.mp w₁.2])
  have hw2 : (1 / 2 : ℝ) • w₂.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    nlinarith [mem_closedBall_zero_iff.mp w₂.2])
  let p₁ : SphereS2 × ClosedD2 := (θ₁, ⟨_, hw1⟩)
  let p₂ : SphereS2 × ClosedD2 := (θ₂, ⟨_, hw2⟩)
  have h1 : p₁ = p₂ := nvAtt_inj_A5 j hEq
  have hθ : θ₁ = θ₂ := congrArg Prod.fst h1
  have hv : (1 / 2 : ℝ) • w₁.1 = (1 / 2 : ℝ) • w₂.1 :=
    congrArg (fun p : SphereS2 × ClosedD2 => p.2.1) h1
  exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) (by norm_num) hv))

/-- Local coordinate inversion on `nvTube_A5 j`. -/
lemma nvNormCoord_nvTube_A5 (j : Fin 4) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2) :
    nvNormCoord_A5 j (nvTube_A5 j (θ, w)) = w.1 := by
  have hw0 : |w.1 0| ≤ 2 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le w.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp w.2)
  have hs : 0 < 1 + (1 / 8 : ℝ) * w.1 0 := by linarith [(abs_le.mp hw0).1]
  have hvec : nvVec3_A5 j (nvTube_A5 j (θ, w)) = (1 + (1 / 8 : ℝ) * w.1 0) • θ.1 := by
    ext i; fin_cases i
    · change (nvCenter_A5 j + (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * w.1 0)) * θ.1 0) - nvCenter_A5 j =
        (1 + (1 / 8 : ℝ) * w.1 0) * θ.1 0; ring
    · change (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * w.1 0)) * θ.1 1 = (1 + (1 / 8 : ℝ) * w.1 0) * θ.1 1; ring
    · change (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * w.1 0)) * θ.1 2 = (1 + (1 / 8 : ℝ) * w.1 0) * θ.1 2; ring
  have hnorm : ‖nvVec3_A5 j (nvTube_A5 j (θ, w))‖ = 1 + (1 / 8 : ℝ) * w.1 0 := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
  ext i; fin_cases i
  · change 8 * (‖nvVec3_A5 j (nvTube_A5 j (θ, w))‖ - 1) = w.1 0
    rw [hnorm]; ring
  · change 8 * ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * w.1 1)) = w.1 1; ring

lemma nvVec3_norm_bounds_of_nvNormCoord_A5 (j : Fin 4) {p : Euc4} {R : ℝ}
    (hR : R ≤ 2) (hp : ‖nvNormCoord_A5 j p‖ ≤ R) :
    |‖nvVec3_A5 j p‖ - 1| ≤ R / 8 ∧ |p 3| ≤ R / 8 ∧ 3 / 4 ≤ ‖nvVec3_A5 j p‖ ∧
      ‖nvVec3_A5 j p‖ ≤ 5 / 4 ∧ |p 0 - nvCenter_A5 j| ≤ 5 / 4 := by
  have h0 : |8 * (‖nvVec3_A5 j p‖ - 1)| ≤ R := by
    simpa [nvNormCoord_A5, Real.norm_eq_abs] using (PiLp.norm_apply_le (nvNormCoord_A5 j p) (0 : Fin 2)).trans hp
  have h1 : |8 * p 3| ≤ R := by
    simpa [nvNormCoord_A5, Real.norm_eq_abs] using (PiLp.norm_apply_le (nvNormCoord_A5 j p) (1 : Fin 2)).trans hp
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h0 h1
  have hr_abs : |‖nvVec3_A5 j p‖ - 1| ≤ R / 8 := by linarith
  have hp3_abs : |p 3| ≤ R / 8 := by linarith
  have hlo : 3 / 4 ≤ ‖nvVec3_A5 j p‖ := by linarith [(abs_le.mp hr_abs).1]
  have hhi : ‖nvVec3_A5 j p‖ ≤ 5 / 4 := by linarith [(abs_le.mp hr_abs).2]
  have hx0 : |p 0 - nvCenter_A5 j| ≤ 5 / 4 := by
    have hle := (PiLp.norm_apply_le (nvVec3_A5 j p) (0 : Fin 3)).trans hhi
    simpa [nvVec3_A5, nvVec3Of_A5, Real.norm_eq_abs] using hle
  exact ⟨hr_abs, hp3_abs, hlo, hhi, hx0⟩

lemma nvTube_x0_bound_A5 (j : Fin 4) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    |nvTube_A5 j q 0 - nvCenter_A5 j| ≤ 5 / 4 := by
  have hnc : ‖nvNormCoord_A5 j (nvTube_A5 j q)‖ ≤ 2 := by
    rw [nvNormCoord_nvTube_A5 j q.1 q.2]; exact mem_closedBall_zero_iff.mp q.2.2
  exact (nvVec3_norm_bounds_of_nvNormCoord_A5 j le_rfl hnc).2.2.2.2

lemma nvCenter_sep_A5 {j k : Fin 4} (hjk : j ≠ k) :
    (10 : ℝ) ≤ |nvCenter_A5 j - nvCenter_A5 k| := by
  have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
  have hnat : (1 : ℝ) ≤ |(j.1 : ℝ) - (k.1 : ℝ)| := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j.1 : ℝ) + 1 ≤ k.1 := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (k.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]; linarith
  have heq : nvCenter_A5 j - nvCenter_A5 k = 10 * ((j.1 : ℝ) - (k.1 : ℝ)) := by
    dsimp only [nvCenter_A5]; ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

lemma nvNormCoord_large_of_ne_A5 {j k : Fin 4} (hjk : j ≠ k) {p : Euc4}
    (hp : |p 0 - nvCenter_A5 j| ≤ 2) :
    2 < ‖nvNormCoord_A5 k p‖ := by
  by_contra hle
  push Not at hle
  have hk := (nvVec3_norm_bounds_of_nvNormCoord_A5 k le_rfl hle).2.2.2.2
  have hsep := nvCenter_sep_A5 hjk
  have htri : |nvCenter_A5 j - nvCenter_A5 k| ≤ |p 0 - nvCenter_A5 j| + |p 0 - nvCenter_A5 k| := by
    have : nvCenter_A5 j - nvCenter_A5 k = (p 0 - nvCenter_A5 k) - (p 0 - nvCenter_A5 j) := by ring
    rw [this]; linarith [abs_sub (p 0 - nvCenter_A5 k) (p 0 - nvCenter_A5 j)]
  linarith

lemma disjoint_nvTube_A5 : Pairwise (Disjoint on fun j : Fin 4 => Set.range (nvTube_A5 j)) := by
  intro j k hjk
  change Disjoint (Set.range (nvTube_A5 j)) (Set.range (nvTube_A5 k))
  rw [Set.disjoint_left]
  rintro p ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
  have h1 : |nvTube_A5 j q₁ 0 - nvCenter_A5 j| ≤ 5 / 4 := nvTube_x0_bound_A5 j q₁
  have h2 : 2 < ‖nvNormCoord_A5 k (nvTube_A5 j q₁)‖ :=
    nvNormCoord_large_of_ne_A5 hjk (by linarith)
  rw [← hEq, nvNormCoord_nvTube_A5 k q₂.1 q₂.2] at h2
  linarith [mem_closedBall_zero_iff.mp q₂.2.2]

/-- Exact membership characterization for `nvTube_A5 j` at any normal radius `R ≤ 2`. -/
lemma mem_nvTube_iff_normCoord_le_A5 (j : Fin 4) {R : ℝ} (_hR0 : 0 ≤ R) (hR2 : R ≤ 2) (p : Euc4) :
    (∃ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2), ‖w.1‖ ≤ R ∧ nvTube_A5 j (θ, w) = p) ↔
      ‖nvNormCoord_A5 j p‖ ≤ R := by
  constructor
  · rintro ⟨θ, w, hwR, rfl⟩
    rwa [nvNormCoord_nvTube_A5 j θ w]
  · intro hp
    have hb := nvVec3_norm_bounds_of_nvNormCoord_A5 j hR2 hp
    have hr_pos : 0 < ‖nvVec3_A5 j p‖ := by linarith [hb.2.2.1]
    let θ : unitSphere 3 := ⟨‖nvVec3_A5 j p‖⁻¹ • nvVec3_A5 j p, by
      rw [unitSphere, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hr_pos, inv_mul_cancel₀ hr_pos.ne']⟩
    let w : Metric.closedBall (0 : Euc 2) 2 :=
      ⟨nvNormCoord_A5 j p, mem_closedBall_zero_iff.mpr (hp.trans hR2)⟩
    refine ⟨θ, w, hp, ?_⟩
    have hs : 1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (nvNormCoord_A5 j p 0)) = ‖nvVec3_A5 j p‖ := by
      change 1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (8 * (‖nvVec3_A5 j p‖ - 1))) = ‖nvVec3_A5 j p‖
      ring
    ext i; fin_cases i
    · change nvCenter_A5 j + (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (nvNormCoord_A5 j p 0))) *
        (‖nvVec3_A5 j p‖⁻¹ * (p 0 - nvCenter_A5 j)) = p 0
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]; ring
    · change (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (nvNormCoord_A5 j p 0))) *
        (‖nvVec3_A5 j p‖⁻¹ * p 1) = p 1
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    · change (1 + (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (nvNormCoord_A5 j p 0))) *
        (‖nvVec3_A5 j p‖⁻¹ * p 2) = p 2
      rw [hs, ← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
    · change (1 / 4 : ℝ) * ((1 / 2 : ℝ) * (8 * p 3)) = p 3; ring

/-! ## Section 2: Concrete Transverse Test Spheres `nvTestFamily_A5` -/

/-- Extended annular framing map for the transverse test 2-sphere at `x₀ = cx`,
centered at `(cx, 0, 1, 0)` in `(x₁, x₂, x₃)`-space. -/
def nvExtTest_A5 (cx : ℝ) (p : Euc 3 × Euc 2) : Euc4 :=
  WithLp.toLp 2
    ![cx + (1 / 4 : ℝ) * p.2 1,
      (1 + (1 / 4 : ℝ) * p.2 0) * p.1 0,
      1 + (1 + (1 / 4 : ℝ) * p.2 0) * p.1 1,
      (1 + (1 / 4 : ℝ) * p.2 0) * p.1 2]

lemma contDiff_nvExtTest_A5 (cx : ℝ) : ContDiff ℝ ∞ (nvExtTest_A5 cx) := by
  have h1 : ∀ i : Fin 3, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.1 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have h2 : ∀ i : Fin 2, ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => p.2 i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 => 1 + (1 / 4 : ℝ) * p.2 0) :=
    contDiff_const.add (contDiff_const.mul (h2 0))
  have hpi : ContDiff ℝ ∞ (fun p : Euc 3 × Euc 2 =>
      ![cx + (1 / 4 : ℝ) * p.2 1,
        (1 + (1 / 4 : ℝ) * p.2 0) * p.1 0,
        1 + (1 + (1 / 4 : ℝ) * p.2 0) * p.1 1,
        (1 + (1 / 4 : ℝ) * p.2 0) * p.1 2]) :=
    contDiff_pi.mpr fun i => by
      fin_cases i
      · exact contDiff_const.add (contDiff_const.mul (h2 1))
      · exact hs.mul (h1 0)
      · exact contDiff_const.add (hs.mul (h1 1))
      · exact hs.mul (h1 2)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.contDiff.comp hpi

lemma nvExtTest_inj_A5 (cx : ℝ) (a b : SphereS2 × ClosedD2)
    (hEq : nvExtTest_A5 cx (a.1.1, a.2.1) = nvExtTest_A5 cx (b.1.1, b.2.1)) : a = b := by
  have h0 := congrArg (fun z : Euc4 => z 0) hEq
  have h1 := congrArg (fun z : Euc4 => z 1) hEq
  have h2 := congrArg (fun z : Euc4 => z 2) hEq
  have h3 := congrArg (fun z : Euc4 => z 3) hEq
  change cx + (1 / 4 : ℝ) * a.2.1 1 = cx + (1 / 4 : ℝ) * b.2.1 1 at h0
  change (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 0 = (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 0 at h1
  change 1 + (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 1 = 1 + (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 1 at h2
  change (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 2 = (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 2 at h3
  have h2' : (1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 1 = (1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 1 := by linarith
  have ha_s : 0 < 1 + (1 / 4 : ℝ) * a.2.1 0 := by
    have := (abs_le.mp (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le a.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp a.2.2))).1
    linarith
  have hb_s : 0 < 1 + (1 / 4 : ℝ) * b.2.1 0 := by
    have := (abs_le.mp (by simpa [Real.norm_eq_abs] using
      (PiLp.norm_apply_le b.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp b.2.2))).1
    linarith
  have ha_sq : a.1.1 0 ^ 2 + a.1.1 1 ^ 2 + a.1.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp a.1.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hb_sq : b.1.1 0 ^ 2 + b.1.1 1 ^ 2 + b.1.1 2 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp b.1.2)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
  have hs_sq : (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 := by
    have hL : ((1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 0) ^ 2 + ((1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 1) ^ 2 +
        ((1 + (1 / 4 : ℝ) * a.2.1 0) * a.1.1 2) ^ 2 = (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 := by
      calc _ = (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 * (a.1.1 0 ^ 2 + a.1.1 1 ^ 2 + a.1.1 2 ^ 2) := by ring
        _ = (1 + (1 / 4 : ℝ) * a.2.1 0) ^ 2 := by rw [ha_sq, mul_one]
    have hR : ((1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 0) ^ 2 + ((1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 1) ^ 2 +
        ((1 + (1 / 4 : ℝ) * b.2.1 0) * b.1.1 2) ^ 2 = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 := by
      calc _ = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 * (b.1.1 0 ^ 2 + b.1.1 1 ^ 2 + b.1.1 2 ^ 2) := by ring
        _ = (1 + (1 / 4 : ℝ) * b.2.1 0) ^ 2 := by rw [hb_sq, mul_one]
    rw [← hL, ← hR, h1, h2', h3]
  have hs_eq : 1 + (1 / 4 : ℝ) * a.2.1 0 = 1 + (1 / 4 : ℝ) * b.2.1 0 :=
    (sq_eq_sq₀ ha_s.le hb_s.le).mp hs_sq
  have ha20 : a.2.1 0 = b.2.1 0 := by linarith
  have ha21 : a.2.1 1 = b.2.1 1 := by linarith
  rw [hs_eq] at h1 h2' h3
  refine Prod.ext (Subtype.ext (PiLp.ext fun i => by
    fin_cases i
    · exact mul_left_cancel₀ hb_s.ne' h1
    · exact mul_left_cancel₀ hb_s.ne' h2'
    · exact mul_left_cancel₀ hb_s.ne' h3))
    (Subtype.ext (PiLp.ext fun i => by fin_cases i; exact ha20; exact ha21))

/-- Transverse test 2-sphere centered at `(cx, 0, 1, 0)`. -/
def nvTestOf_A5 (cx : ℝ) : AnnularCInfFramedSphere Euc4 ∅ where
  framing := ⟨fun p => nvExtTest_A5 cx (p.1.1, p.2.1),
    (contDiff_nvExtTest_A5 cx).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))⟩
  disjoint_K := Set.disjoint_empty _
  locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => nvExtTest_inj_A5 cx a b h⟩
  extMap := nvExtTest_A5 cx
  contMDiffOn_extMap := (contDiff_nvExtTest_A5 cx).contMDiff.contMDiffOn
  extMap_eq := fun _ _ => rfl

/-- Concrete 2-sphere test family `T : Fin 2 → AnnularCInfFramedSphere Euc4 ∅`:
`T 0` hits `nvAtt_A5 0` transversely in 2 opposite-sign points and misses `nvAtt_A5 1`;
`T 1` hits `nvAtt_A5 1` transversely in 2 opposite-sign points and misses `nvAtt_A5 0`. -/
def nvTestFamily_A5 : Fin 2 → AnnularCInfFramedSphere Euc4 ∅
  | ⟨0, _⟩ => nvTestOf_A5 (nvCenter_A5 0)
  | ⟨1, _⟩ => nvTestOf_A5 (nvCenter_A5 1)

private lemma range_fderiv_sphereS2HemispherePlus_A5 (w : SphereS2) (hw_nn : 0 ≤ w.1 2) :
    LinearMap.range (fderiv ℝ sphereS2HemispherePlus (sphereLocalCoord4D w)).toLinearMap =
      (Submodule.span ℝ {w.1})ᗮ := by
  have hfd_sph : ∀ (u : Euc 2) (h : Euc 2),
      ⟪sphereS2HemispherePlus u, fderiv ℝ sphereS2HemispherePlus u h⟫ = 0 := fun u h => by
    have hsq : ∀ v : Euc 2, sphereS2HemispherePlus v 0 * sphereS2HemispherePlus v 0 +
        sphereS2HemispherePlus v 1 * sphereS2HemispherePlus v 1 +
        sphereS2HemispherePlus v 2 * sphereS2HemispherePlus v 2 = 1 := fun v => by
      have h1 : ⟪sphereS2HemispherePlus v, sphereS2HemispherePlus v⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (sphereS2HemispherePlus_mem_sphere v), one_pow]
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
      simp only [RCLike.inner_apply, conj_trivial] at h1
      exact h1
    have hd := (contDiff_sphereS2HemispherePlus.differentiable (by simp) u).hasFDerivAt
    have hci : ∀ i : Fin 3, HasFDerivAt (fun v : Euc 2 => sphereS2HemispherePlus v i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ sphereS2HemispherePlus u)) u := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u hd
    have hsum := (((hci 0).mul (hci 0)).add ((hci 1).mul (hci 1))).add ((hci 2).mul (hci 2))
    have hfun : ((((fun v : Euc 2 => sphereS2HemispherePlus v 0) * fun v => sphereS2HemispherePlus v 0) +
          (fun v => sphereS2HemispherePlus v 1) * fun v => sphereS2HemispherePlus v 1) +
        (fun v => sphereS2HemispherePlus v 2) * fun v => sphereS2HemispherePlus v 2) = fun _ => (1 : ℝ) :=
      funext hsq
    rw [hfun] at hsum
    have h0 : HasFDerivAt (fun _ : Euc 2 => (1 : ℝ)) (0 : Euc 2 →L[ℝ] ℝ) u := hasFDerivAt_const (1 : ℝ) u
    have hv := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L h) (hsum.unique h0)
    have hproj : ∀ (i : Fin 3) (v : Euc 3), (EuclideanSpace.proj (𝕜 := ℝ) i) v = v i := fun _ _ => rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, hproj, zero_apply, smul_eq_mul] at hv
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination hv / 2
  have hle : LinearMap.range (fderiv ℝ sphereS2HemispherePlus (sphereLocalCoord4D w)).toLinearMap ≤
      (Submodule.span ℝ {w.1})ᗮ := by
    rintro _ ⟨h, rfl⟩
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hsp : sphereS2HemispherePlus (sphereLocalCoord4D w) = w.1 := by
      have := sphereLocalParam4D_apply_coord w; simpa [sphereLocalParam4D, hw_nn] using this
    rw [← hsp]
    exact hfd_sph (sphereLocalCoord4D w) h
  let invP : Euc 3 → Euc 2 := fun z => WithLp.toLp 2 ![z 0 / (1 + z 2), z 1 / (1 + z 2)]
  have h1w2 : 1 + w.1 2 ≠ 0 := by linarith
  have hinvP_d : DifferentiableAt ℝ invP w.1 := by
    have hc : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun z : Euc 3 => z j) w.1 := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt
    have hden : ContDiffAt ℝ ∞ (fun z : Euc 3 => 1 + z 2) w.1 := contDiffAt_const.add (hc 2)
    have hpi : ContDiffAt ℝ ∞ (fun z : Euc 3 => ![z 0 / (1 + z 2), z 1 / (1 + z 2)]) w.1 :=
      contDiffAt_pi.mpr fun i => by
        fin_cases i
        · exact (hc 0).div hden h1w2
        · exact (hc 1).div hden h1w2
    exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.contDiff.contDiffAt.comp w.1 hpi).differentiableAt (by simp)
  have hleft : invP ∘ sphereS2HemispherePlus = id := by
    funext u; have hst : 0 < stereoDenom u := stereoDenom_pos u
    have hden : 1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u = 2 / stereoDenom u := by
      unfold stereoDenom; field_simp [hst.ne']; ring
    refine PiLp.ext fun i => ?_; fin_cases i
    · change (2 * u 0 / stereoDenom u) / (1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u) = u 0
      rw [hden]; field_simp [hst.ne']
    · change (2 * u 1 / stereoDenom u) / (1 + (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u) = u 1
      rw [hden]; field_simp [hst.ne']
  have hsp : sphereS2HemispherePlus (sphereLocalCoord4D w) = w.1 := by
    have := sphereLocalParam4D_apply_coord w; simpa [sphereLocalParam4D, hw_nn] using this
  have hinj : Function.Injective (fderiv ℝ sphereS2HemispherePlus (sphereLocalCoord4D w)) := by
    have hc := ((hsp.symm ▸ hinvP_d).hasFDerivAt.comp (sphereLocalCoord4D w)
      (contDiff_sphereS2HemispherePlus.differentiable (by simp) _).hasFDerivAt).fderiv
    rw [hleft, fderiv_id] at hc
    exact Function.LeftInverse.injective (g := fderiv ℝ invP (sphereS2HemispherePlus (sphereLocalCoord4D w)))
      fun v => by simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hc.symm
  have hdim_L : Module.finrank ℝ (LinearMap.range (fderiv ℝ sphereS2HemispherePlus (sphereLocalCoord4D w)).toLinearMap) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  have hdim_R : Module.finrank ℝ ((Submodule.span ℝ {w.1})ᗮ : Submodule ℝ (Euc 3)) = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set (Euc 3)))
    have hw_ne : w.1 ≠ 0 := fun h0 => by
      have := mem_sphere_zero_iff_norm.mp w.2; rw [h0, norm_zero] at this; exact zero_ne_one this
    rw [finrank_span_singleton hw_ne, finrank_euclideanSpace_fin] at hadd; omega
  exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim_L, hdim_R])

/-- Exact two-point transverse intersection of `nvTestOf_A5 cx` with `nvSphereOf_A5 cx`. -/
lemma nvTest_inter_self_A5 (cx : ℝ) :
    {p : SphereS2 × SphereS2 | (nvTestOf_A5 cx).core p.1 = (nvSphereOf_A5 cx).core p.2}.Finite ∧
    {p : SphereS2 × SphereS2 | (nvTestOf_A5 cx).core p.1 = (nvSphereOf_A5 cx).core p.2}.Nonempty ∧
    (∀ x y : SphereS2, (nvTestOf_A5 cx).core x = (nvSphereOf_A5 cx).core y →
      manifoldTransverseSign4D nvOrient_A5
        (annularLocalCoreMap4D (nvTestOf_A5 cx) x)
        (annularLocalCoreMap4D (nvSphereOf_A5 cx) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) := by
  let s3 : ℝ := Real.sqrt 3 / 2
  have hs3_sq : s3 ^ 2 = 3 / 4 := by dsimp only [s3]; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hs3_pos : 0 < s3 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  let wTP : SphereS2 := ⟨WithLp.toLp 2 ![s3, -(1 / 2 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    rw [hs3_sq]; norm_num⟩
  let wAP : SphereS2 := ⟨WithLp.toLp 2 ![0, s3, 1 / 2], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    rw [zero_pow (by norm_num), hs3_sq]; norm_num⟩
  let wTN : SphereS2 := ⟨WithLp.toLp 2 ![-s3, -(1 / 2 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    rw [neg_sq, hs3_sq]; norm_num⟩
  let wAN : SphereS2 := ⟨WithLp.toLp 2 ![0, -s3, 1 / 2], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    rw [zero_pow (by norm_num), neg_sq, hs3_sq]; norm_num⟩
  have hset : {p : SphereS2 × SphereS2 | (nvTestOf_A5 cx).core p.1 = (nvSphereOf_A5 cx).core p.2} =
      {(wTP, wAP), (wTN, wAN)} := by
    ext ⟨b, a⟩
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq]
    constructor
    · intro hEq
      have h0 := congrArg (fun z : Euc4 => z 0) hEq
      have h1 := congrArg (fun z : Euc4 => z 1) hEq
      have h2 := congrArg (fun z : Euc4 => z 2) hEq
      have h3 := congrArg (fun z : Euc4 => z 3) hEq
      change cx + (1 / 4 : ℝ) * 0 = cx + (1 + (1 / 4 : ℝ) * 0) * a.1 0 at h0
      change (1 + (1 / 4 : ℝ) * 0) * b.1 0 = (1 + (1 / 4 : ℝ) * 0) * a.1 1 at h1
      change 1 + (1 + (1 / 4 : ℝ) * 0) * b.1 1 = (1 + (1 / 4 : ℝ) * 0) * a.1 2 at h2
      change (1 + (1 / 4 : ℝ) * 0) * b.1 2 = (1 / 4 : ℝ) * 0 at h3
      have ha0 : a.1 0 = 0 := by linarith
      have hb2 : b.1 2 = 0 := by linarith
      have hab1 : a.1 1 = b.1 0 := by linarith
      have hab2 : a.1 2 = 1 + b.1 1 := by linarith
      have ha_sq : a.1 0 ^ 2 + a.1 1 ^ 2 + a.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp a.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hb_sq : b.1 0 ^ 2 + b.1 1 ^ 2 + b.1 2 ^ 2 = 1 := by
        have h := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp b.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h; simpa [Real.norm_eq_abs, sq_abs] using h
      have hb1 : b.1 1 = -(1 / 2 : ℝ) := by
        rw [ha0, hab1, hab2, zero_pow (by norm_num), zero_add] at ha_sq
        rw [hb2, zero_pow (by norm_num), add_zero] at hb_sq
        have hexp : (1 + b.1 1) ^ 2 = 1 + 2 * b.1 1 + b.1 1 ^ 2 := by ring
        linarith [ha_sq, hb_sq, hexp]
      have ha2 : a.1 2 = 1 / 2 := by linarith
      have ha1_sq : a.1 1 ^ 2 = s3 ^ 2 := by
        rw [ha0, ha2, zero_pow (by norm_num), zero_add] at ha_sq; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha1_sq with hp | hn
      · left; exact ⟨Subtype.ext (PiLp.ext fun i => by fin_cases i; exact hab1.symm.trans hp; exact hb1; exact hb2),
          Subtype.ext (PiLp.ext fun i => by fin_cases i; exact ha0; exact hp; exact ha2)⟩
      · right; exact ⟨Subtype.ext (PiLp.ext fun i => by fin_cases i; exact hab1.symm.trans hn; exact hb1; exact hb2),
          Subtype.ext (PiLp.ext fun i => by fin_cases i; exact ha0; exact hn; exact ha2)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        exact PiLp.ext fun i => by
          fin_cases i <;>
            simp [FramedImmersedSphere.core, nvTestOf_A5, nvSphereOf_A5, nvExtTest_A5, nvExtSphere_A5,
              wTP, wAP, wTN, wAN] <;> ring
  have htr_pt : ∀ (s : ℝ) (wT wA : SphereS2),
      s ≠ 0 →
      wT.1 = WithLp.toLp 2 ![s, -(1 / 2 : ℝ), 0] →
      wA.1 = WithLp.toLp 2 ![0, s, 1 / 2] →
      manifoldTransverseSign4D nvOrient_A5
        (annularLocalCoreMap4D (nvTestOf_A5 cx) wT)
        (annularLocalCoreMap4D (nvSphereOf_A5 cx) wA)
        (sphereLocalCoord4D wT) (sphereLocalCoord4D wA) ≠ 0 := by
    intro s wT wA hs_ne hwT hwA
    have hwT_nn : 0 ≤ wT.1 2 := by rw [hwT]; change (0 : ℝ) ≤ 0; norm_num
    have hwA_nn : 0 ≤ wA.1 2 := by rw [hwA]; change (0 : ℝ) ≤ 1 / 2; norm_num
    have hcs : nvOrient_A5.chartSign
        (chartAt Euc4 (annularLocalCoreMap4D (nvTestOf_A5 cx) wT (sphereLocalCoord4D wT)))
        (annularLocalCoreMap4D (nvTestOf_A5 cx) wT (sphereLocalCoord4D wT)) ≠ 0 := by
      set p := annularLocalCoreMap4D (nvTestOf_A5 cx) wT (sphereLocalCoord4D wT)
      rcases nvOrient_A5.chartSign_eq_pm_one (chartAt Euc4 p) (IsManifold.chart_mem_maximalAtlas _) p
        (mem_chart_source _ _) with h | h <;> (rw [h]; norm_num)
    dsimp only [manifoldTransverseSign4D]
    refine mul_ne_zero hcs ?_
    have hch : (chartAt Euc4 (annularLocalCoreMap4D (nvTestOf_A5 cx) wT (sphereLocalCoord4D wT)) : Euc4 → Euc4) = id := rfl
    rw [hch]
    set fT := annularLocalCoreMap4D (nvTestOf_A5 cx) wT
    set fA := annularLocalCoreMap4D (nvSphereOf_A5 cx) wA
    set uT := sphereLocalCoord4D wT
    set uA := sphereLocalCoord4D wA
    let embT : Euc 3 →L[ℝ] Euc4 :=
      ({ toFun := fun z => WithLp.toLp 2 ![0, z 0, z 1, z 2]
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 3 →ₗ[ℝ] Euc4).toContinuousLinearMap
    let embA : Euc 3 →L[ℝ] Euc4 :=
      ({ toFun := fun z => WithLp.toLp 2 ![z 0, z 1, z 2, 0]
         map_add' := fun a b => by ext i; fin_cases i <;> simp
         map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 3 →ₗ[ℝ] Euc4).toContinuousLinearMap
    have hfT_eq : fT = fun u : Euc 2 => WithLp.toLp 2 ![cx, 0, 1, 0] + embT (sphereS2HemispherePlus u) := by
      funext u; ext i; fin_cases i <;>
        simp [fT, annularLocalCoreMap4D, nvTestOf_A5, nvExtTest_A5, sphereLocalParam4D, hwT_nn, embT]
    have hfA_eq : fA = fun u : Euc 2 => WithLp.toLp 2 ![cx, 0, 0, 0] + embA (sphereS2HemispherePlus u) := by
      funext u; ext i; fin_cases i <;>
        simp [fA, annularLocalCoreMap4D, nvSphereOf_A5, nvExtSphere_A5, sphereLocalParam4D, hwA_nn, embA]
    have hfdT : fderiv ℝ fT uT = embT.comp (fderiv ℝ sphereS2HemispherePlus uT) := by
      rw [hfT_eq]
      exact ((embT.hasFDerivAt.comp uT (contDiff_sphereS2HemispherePlus.differentiable (by simp) uT).hasFDerivAt).const_add _).fderiv
    have hfdA : fderiv ℝ fA uA = embA.comp (fderiv ℝ sphereS2HemispherePlus uA) := by
      rw [hfA_eq]
      exact ((embA.hasFDerivAt.comp uA (contDiff_sphereS2HemispherePlus.differentiable (by simp) uA).hasFDerivAt).const_add _).fderiv
    have hsurj : Function.Surjective (transverseDiffMap (show 2 + 2 = 4 by norm_num) fT fA uT uA) := by
      intro y
      let a : ℝ := (2 * s * y 1 - y 2) / (4 * s)
      let b : ℝ := (2 * s * y 1 + y 2) / (4 * s)
      let vT : Euc 3 := WithLp.toLp 2 ![b, 2 * s * b, y 3]
      let vA : Euc 3 := WithLp.toLp 2 ![y 0, a, -2 * s * a]
      have hvT_orth : vT ∈ (Submodule.span ℝ {wT.1})ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hwT, PiLp.inner_apply, Fin.sum_univ_three]
        simp [vT, RCLike.inner_apply]; ring
      have hvA_orth : vA ∈ (Submodule.span ℝ {wA.1})ᗮ := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, hwA, PiLp.inner_apply, Fin.sum_univ_three]
        simp [vA, RCLike.inner_apply]; ring
      rw [← range_fderiv_sphereS2HemispherePlus_A5 wT hwT_nn] at hvT_orth
      rw [← range_fderiv_sphereS2HemispherePlus_A5 wA hwA_nn] at hvA_orth
      rcases hvT_orth with ⟨hT, hhT⟩
      rcases hvA_orth with ⟨hA, hhA⟩
      refine ⟨euc2ProdToEuc4 (hT, hA), ?_⟩
      have hEval : transverseDiffMap (show 2 + 2 = 4 by norm_num) fT fA uT uA (euc2ProdToEuc4 (hT, hA)) =
          fderiv ℝ fT uT hT + fderiv ℝ fA uA hA := by
        have hL : projLeft (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (hT, hA)) = hT := by
          ext i; fin_cases i <;> rfl
        have hR : projRight (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (hT, hA)) = hA := by
          ext i; fin_cases i <;> rfl
        change fderiv ℝ fT uT (projLeft (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (hT, hA))) +
            fderiv ℝ fA uA (projRight (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (hT, hA))) = _
        rw [hL, hR]
      change (fderiv ℝ sphereS2HemispherePlus uT) hT = vT at hhT
      change (fderiv ℝ sphereS2HemispherePlus uA) hA = vA at hhA
      rw [hEval, hfdT, hfdA, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hhT, hhA]
      ext i; fin_cases i
      · change 0 + y 0 = y 0; ring
      · change b + a = y 1; dsimp only [a, b]; field_simp [hs_ne]; ring
      · change 2 * s * b + (-2 * s * a) = y 2; dsimp only [a, b]; field_simp [hs_ne]; ring
      · change y 3 + 0 = y 3; ring
    have hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) fT fA uT uA).toLinearMap ≠ 0 := by
      have hbij : Function.Bijective (transverseDiffMap (show 2 + 2 = 4 by norm_num) fT fA uT uA).toLinearMap :=
        ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
      let e := LinearEquiv.ofBijective _ hbij
      intro hz
      have he : e.symm.toLinearMap.comp (transverseDiffMap (show 2 + 2 = 4 by norm_num) fT fA uT uA).toLinearMap =
          LinearMap.id := LinearMap.ext fun x => e.symm_apply_apply x
      have hh := congrArg LinearMap.det he
      rw [LinearMap.det_comp, LinearMap.det_id, hz, mul_zero] at hh
      norm_num at hh
    dsimp only [transverseSign]
    split_ifs with h1 h2
    · norm_num
    · norm_num
    · exact False.elim (hdet (le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)))
  refine ⟨by rw [hset]; exact (Set.finite_singleton _).insert _,
    by rw [hset]; exact ⟨(wTP, wAP), Set.mem_insert _ _⟩, fun x y hxy => ?_⟩
  have hmem : (x, y) ∈ ({(wTP, wAP), (wTN, wAN)} : Set (SphereS2 × SphereS2)) := by
    rw [← hset]; exact hxy
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact htr_pt s3 wTP wAP hs3_pos.ne' rfl rfl
  · exact htr_pt (-s3) wTN wAN (neg_ne_zero.mpr hs3_pos.ne') rfl rfl

/-- Disjointness of `nvTestOf_A5 (nvCenter_A5 j)` and `nvAtt_A5 k` for `j ≠ k`. -/
lemma nvTest_disjoint_att_ne_A5 {j k : Fin 4} (hjk : j ≠ k) :
    {p : SphereS2 × SphereS2 | (nvTestOf_A5 (nvCenter_A5 j)).core p.1 = (nvAtt_A5 k).core p.2} = ∅ := by
  ext ⟨b, a⟩
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hEq
  have h0 := congrArg (fun z : Euc4 => z 0) hEq
  change nvCenter_A5 j + (1 / 4 : ℝ) * 0 = nvCenter_A5 k + (1 + (1 / 4 : ℝ) * 0) * a.1 0 at h0
  have ha0 : |a.1 0| ≤ 1 := by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le a.1 (0 : Fin 3)).trans (le_of_eq (mem_sphere_zero_iff_norm.mp a.2))
  have hsep := nvCenter_sep_A5 hjk
  have hdiff : nvCenter_A5 j - nvCenter_A5 k = a.1 0 := by linarith
  rw [hdiff] at hsep
  linarith

lemma nvTestFamily_fin_0_A5 (i : Fin 2) :
    {p : SphereS2 × SphereS2 | (nvTestFamily_A5 i).core p.1 = (nvAtt_A5 0).core p.2}.Finite := by
  fin_cases i
  · exact (nvTest_inter_self_A5 (nvCenter_A5 0)).1
  · change {p : SphereS2 × SphereS2 | (nvTestOf_A5 (nvCenter_A5 1)).core p.1 = (nvAtt_A5 0).core p.2}.Finite
    rw [nvTest_disjoint_att_ne_A5 (by decide)]; exact Set.finite_empty

lemma nvTestFamily_tr_0_A5 (i : Fin 2) (x y : SphereS2)
    (hxy : (nvTestFamily_A5 i).core x = (nvAtt_A5 0).core y) :
    manifoldTransverseSign4D nvOrient_A5
      (annularLocalCoreMap4D (nvTestFamily_A5 i) x)
      (annularLocalCoreMap4D (nvAtt_A5 0) y)
      (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0 := by
  fin_cases i
  · exact (nvTest_inter_self_A5 (nvCenter_A5 0)).2.2 x y hxy
  · exfalso
    have hmem : (x, y) ∈ {p : SphereS2 × SphereS2 | (nvTestOf_A5 (nvCenter_A5 1)).core p.1 = (nvAtt_A5 0).core p.2} := hxy
    rw [nvTest_disjoint_att_ne_A5 (by decide)] at hmem
    exact hmem

lemma nvTestFamily_fin_1_A5 (i : Fin 2) :
    {p : SphereS2 × SphereS2 | (nvTestFamily_A5 i).core p.1 = (nvAtt_A5 1).core p.2}.Finite := by
  fin_cases i
  · change {p : SphereS2 × SphereS2 | (nvTestOf_A5 (nvCenter_A5 0)).core p.1 = (nvAtt_A5 1).core p.2}.Finite
    rw [nvTest_disjoint_att_ne_A5 (by decide)]; exact Set.finite_empty
  · exact (nvTest_inter_self_A5 (nvCenter_A5 1)).1

lemma nvTestFamily_tr_1_A5 (i : Fin 2) (x y : SphereS2)
    (hxy : (nvTestFamily_A5 i).core x = (nvAtt_A5 1).core y) :
    manifoldTransverseSign4D nvOrient_A5
      (annularLocalCoreMap4D (nvTestFamily_A5 i) x)
      (annularLocalCoreMap4D (nvAtt_A5 1) y)
      (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0 := by
  fin_cases i
  · exfalso
    have hmem : (x, y) ∈ {p : SphereS2 × SphereS2 | (nvTestOf_A5 (nvCenter_A5 0)).core p.1 = (nvAtt_A5 1).core p.2} := hxy
    rw [nvTest_disjoint_att_ne_A5 (by decide)] at hmem
    exact hmem
  · exact (nvTest_inter_self_A5 (nvCenter_A5 1)).2.2 x y hxy

/-! ## Section 3: Open Block `nvUBlk_A5` and Explicit Smooth Guiding Arc `nvGuidingArc_A5` -/

/-- Open convex block region `{p : Euc4 | p 0 < 25}` containing handles `0, 1, 2` and avoiding `3`. -/
def nvUBlk_A5 : Set Euc4 := {p : Euc4 | p 0 < 25}

lemma isOpen_nvUBlk_A5 : IsOpen nvUBlk_A5 :=
  isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const

lemma isPathConnected_nvUBlk_A5 : IsPathConnected nvUBlk_A5 := by
  have hconv : Convex ℝ nvUBlk_A5 := by
    intro x hx y hy a b ha hb hab
    have hx' : x 0 < 25 := hx
    have hy' : y 0 < 25 := hy
    change (a • x + b • y) 0 < 25
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul, zero_add]
      have hb1 : b = 1 := by linarith
      rw [hb1, one_mul]; exact hy'
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith [mul_lt_mul_of_pos_left hx' hapos, mul_le_mul_of_nonneg_left hy'.le hb]
  exact hconv.isPathConnected ⟨0, by change (0 : ℝ) < 25; norm_num⟩

lemma nvTube_subset_nvUBlk_A5 {j : Fin 4} (hj : j ∈ ({0, 1, 2} : Finset (Fin 4))) :
    Set.range (nvTube_A5 j) ⊆ nvUBlk_A5 := by
  rintro _ ⟨q, rfl⟩
  have hb := (abs_le.mp (nvTube_x0_bound_A5 j q)).2
  change nvTube_A5 j q 0 < 25
  fin_cases j <;> simp [nvCenter_A5] at hj hb ⊢ <;> linarith

lemma nvUBlk_disjoint_nvTube_3_A5 :
    Disjoint nvUBlk_A5 (Set.range (nvTube_A5 3)) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨q, rfl⟩
  have hb := (abs_le.mp (nvTube_x0_bound_A5 3 q)).1
  change nvTube_A5 3 q 0 < 25 at hp
  simp [nvCenter_A5] at hb
  linarith

/-- Explicit straight-line guiding arc from `(1, 0, 0, 0) ∈ (nvAtt_A5 0).core` to
`(9, 0, 0, 0) ∈ (nvAtt_A5 1).core`, staying inside `nvUBlk_A5` and avoiding `nvAtt_A5 2`,
`nvAtt_A5 3`, and both test spheres `nvTestFamily_A5 0`, `nvTestFamily_A5 1`. -/
def nvGuidingArc_A5 (t : unitInterval) : Euc4 :=
  WithLp.toLp 2 ![1 + 8 * t.1, 0, 0, 0]

lemma continuous_nvGuidingArc_A5 : Continuous nvGuidingArc_A5 := by
  have hpi : Continuous (fun t : unitInterval => ![1 + 8 * t.1, (0 : ℝ), 0, 0]) :=
    continuous_pi fun i => by
      fin_cases i
      · exact continuous_const.add (continuous_const.mul continuous_subtype_val)
      · exact continuous_const
      · exact continuous_const
      · exact continuous_const
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous.comp hpi

lemma nvGuidingArc_props_A5 :
    nvGuidingArc_A5 0 ∈ Set.range (nvAtt_A5 0).core ∧
    nvGuidingArc_A5 1 ∈ Set.range (nvAtt_A5 1).core ∧
    (∀ t : unitInterval, nvGuidingArc_A5 t ∈ nvUBlk_A5) ∧
    (∀ t : unitInterval, nvGuidingArc_A5 t ∉ Set.range (nvAtt_A5 2).core) ∧
    (∀ t : unitInterval, nvGuidingArc_A5 t ∉ Set.range (nvAtt_A5 3).core) ∧
    (∀ (i : Fin 2) (t : unitInterval), nvGuidingArc_A5 t ∉ Set.range (nvTestFamily_A5 i).core) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩, ?_⟩
    ext i; fin_cases i <;>
      simp [FramedImmersedSphere.core, nvAtt_A5, nvSphereOf_A5, nvExtSphere_A5, nvCenter_A5, nvGuidingArc_A5]
  · refine ⟨⟨WithLp.toLp 2 ![-1, 0, 0], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp⟩, ?_⟩
    ext i; fin_cases i <;>
      simp [FramedImmersedSphere.core, nvAtt_A5, nvSphereOf_A5, nvExtSphere_A5, nvCenter_A5, nvGuidingArc_A5] <;> norm_num
  · intro t; change 1 + 8 * t.1 < 25; linarith [t.2.2]
  · rintro t ⟨θ, hEq⟩
    have h0 := congrArg (fun z : Euc4 => z 0) hEq
    change 10 * (2 : ℝ) + (1 + (1 / 4 : ℝ) * 0) * θ.1 0 = 1 + 8 * t.1 at h0
    have hθ : |θ.1 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le θ.1 (0 : Fin 3)).trans (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))
    linarith [(abs_le.mp hθ).1, t.2.2]
  · rintro t ⟨θ, hEq⟩
    have h0 := congrArg (fun z : Euc4 => z 0) hEq
    change 10 * (3 : ℝ) + (1 + (1 / 4 : ℝ) * 0) * θ.1 0 = 1 + 8 * t.1 at h0
    have hθ : |θ.1 0| ≤ 1 := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le θ.1 (0 : Fin 3)).trans (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))
    linarith [(abs_le.mp hθ).1, t.2.2]
  · rintro i t ⟨θ, hEq⟩
    have h0 := congrArg (fun z : Euc4 => z 0) hEq
    fin_cases i
    · dsimp only [Fin.zero_eta, nvTestFamily_A5] at h0
      simp only [FramedImmersedSphere.core, nvTestOf_A5, nvExtTest_A5, nvCenter_A5, nvGuidingArc_A5,
        Fin.val_zero, Nat.cast_zero, mul_zero, zero_add] at h0
      change (1 / 4 : ℝ) * (0 : Euc 2) 1 = 1 + 8 * t.1 at h0
      simp only [PiLp.zero_apply, mul_zero] at h0
      linarith [t.2.1]
    · dsimp only [Fin.mk_one, nvTestFamily_A5] at h0
      simp only [FramedImmersedSphere.core, nvTestOf_A5, nvExtTest_A5, nvCenter_A5, nvGuidingArc_A5,
        Fin.val_one, Nat.cast_one, mul_one] at h0
      change 10 + (1 / 4 : ℝ) * (0 : Euc 2) 1 = 1 + 8 * t.1 at h0
      simp only [PiLp.zero_apply, mul_zero, add_zero] at h0
      linarith [t.2.2]

end EuclideanSpheresA5

#print axioms nvAtt_reg_A5
#print axioms nvTestFamily_tr_0_A5
#print axioms nvTestFamily_tr_1_A5
#print axioms nvGuidingArc_props_A5

end Poincare4DModern.Outer
