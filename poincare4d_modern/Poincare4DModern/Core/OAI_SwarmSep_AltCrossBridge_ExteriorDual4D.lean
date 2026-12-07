import Poincare4DModern.Core.OAI_SwarmSep_AltCrossBridge_Obstructions4D
import Poincare4DModern.Core.OAIV3ParallelDualShift4D
import Poincare4DModern.Core.OAIV3RegularLatitudeProducer4D
import Poincare4DModern.Core.OAIRootBaseGuideDisc4D

/-!
# AltCrossBridge (Part 2) — Exterior Parallel Embedded Dual Sphere Factory
(`OAI_SwarmSep_AltCrossBridge_ExteriorDual4D`)

Upgrades `OAIV3ParallelDualShift4D` (which shifted `Q.dual k` strictly *inside*
`range (Q.dual k).framing`, violating `V3BalancedCoreCaps_v2.cap_dual`) to genuine **exterior**
parallel framed spheres strictly *outside* `range (Q.dual k).framing` whenever `Q.dual k` is
embedded and disjoint from foreign duals:

1. **Part 1 — Boundary-Fiber Exact Transversality & Uniqueness
   (`altCross_dual_unique_and_transverse_at_e0`)**:
   Proves without differentiating `Q.patch k` (via `fderiv` continuity as `s → 1⁻` along
   `s • torusBaseE0 ∈ OpenD2` + `Q.dual_regular k`) that the boundary parallel pushoff
   `s ↦ (Q.dual k).extMap (s.1, torusBaseE0)` meets `(G_W k).stage1.toThickened.coreSurface`
   **uniquely and transversely** at `(Q.hitSphere k, Q.hitBase k + Q.patchRadius k • torusBaseE0)`
   inside `strictRootPuncturedBase`.

2. **Part 2 — Thickened Exterior Injectivity & Regularity
   (`altCross_dual_extMap_thick_regular_inj`)**:
   For any embedded `Q.dual k` (`Injective (Q.dual k).framing`), proves by compactness of
   `SphereS2 × ClosedD2` and `Q.dual_regular k` that `(Q.dual k).extMap` stays globally injective
   and regular (`bijective fderiv`) on `SphereS2 × closedBall 0 (1 + ε)` for small `ε > 0`.

3. **Part 3 — Pairwise-Disjoint Exterior Parallel Dual Sphere Factory
   (`altCross_exists_exteriorDualSphereFamily_4d`)**:
   For any `m : ℕ` and any closed obstacle `Z_avoid` disjoint from `range (Q.dual k).framing`,
   constructs `m` **pairwise-disjoint, embedded, regular framed 2-spheres**
   `g_ext : Fin m → CInfFramedSphere M OG.obstacleWExt` strictly **outside ALL `range (Q.dual l).framing`**
   (including `l = k`!), strictly inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`, disjoint from `Z_avoid`,
   all Stage-2 bodies of `G_W k`, and all foreign bodies `(G_W l).bodyCarrier` (`l ≠ k`), and each
   meeting `(G_W k).stage1.toThickened.coreSurface` uniquely and transversely in
   `strictRootPuncturedBase`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology Manifold ContDiff BigOperators

/-! ## Shared Stereographic & Smoothness Helpers -/

lemma altCross_norm_baseE0 : ‖torusBaseE0‖ = 1 := by
  have hsq : ‖torusBaseE0‖ ^ 2 = 1 := by
    rw [euc2_norm_sq_expand]; simp [torusBaseE0]
  nlinarith [norm_nonneg torusBaseE0]

lemma altCross_baseE0_mem_closedD2 : torusBaseE0 ∈ ClosedD2 :=
  mem_closedBall_zero_iff.mpr altCross_norm_baseE0.le

lemma altCross_tendsto_div_add_nat (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + (k : ℝ))) atTop (𝓝 0) :=
  ((tendsto_const_div_atTop_nhds_zero_nat c).comp (tendsto_add_atTop_nat k)).congr fun n => by
    simp [Nat.cast_add]

lemma altCross_hasFDerivAt_affine (a : Euc2) (c : ℝ) (x : Euc2) :
    HasFDerivAt (fun v : Euc2 => a + c • v) (c • ContinuousLinearMap.id ℝ Euc2) x := by
  have h1 : HasFDerivAt (fun _ : Euc2 => a) (0 : Euc2 →L[ℝ] Euc2) x :=
    hasFDerivAt_const (𝕜 := ℝ) (E := Euc2) (F := Euc2) a x
  have h2 : HasFDerivAt (fun v : Euc2 => c • v) (c • ContinuousLinearMap.id ℝ Euc2) x :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := Euc2) x).const_smul c
  have h := h1.add h2
  rw [zero_add] at h
  exact h

lemma altCross_sphereLocalParam_cd (s : SphereS2) :
    ContDiff ℝ ∞ (sphereLocalParam4D s) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · exact contDiff_sphereS2HemisphereMinusOriented

lemma altCross_sphereLocalParam_mem_S2 (s : SphereS2) (u : Euc2) :
    sphereLocalParam4D s u ∈ SphereS2 := by
  unfold sphereLocalParam4D
  split_ifs
  · exact sphereS2HemispherePlus_mem_sphere u
  · have hnorm1 : ‖sphereS2HemisphereMinusOriented u‖ = 1 := by
      have hsq : ‖sphereS2HemisphereMinusOriented u‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus,
          stereoDenom, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ]
        have hd : 0 < 1 + u 0 ^ 2 + (-u 1) ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
        field_simp [hd.ne']; ring
      nlinarith [norm_nonneg (sphereS2HemisphereMinusOriented u)]
    exact mem_sphere_zero_iff_norm.mpr hnorm1

/-- Smooth stereographic coordinate chart on `Euc3` centered at the hemisphere of `s₀ : SphereS2`. -/
def altCross_sphereLocalCoordMap (s₀ : SphereS2) (y : Euc3) : Euc2 :=
  if 0 ≤ s₀.1 2 then WithLp.toLp 2 ![y 0 / (1 + y 2), y 1 / (1 + y 2)]
  else WithLp.toLp 2 ![y 0 / (1 - y 2), -(y 1 / (1 - y 2))]

lemma altCross_sphereLocalCoordMap_at (s₀ : SphereS2) :
    altCross_sphereLocalCoordMap s₀ s₀.1 = sphereLocalCoord4D s₀ := rfl

lemma altCross_sphereLocalCoordMap_contDiffAt (s₀ : SphereS2) {y : Euc3}
    (hd : dist y s₀.1 < 1 / 2) :
    ContDiffAt ℝ ∞ (altCross_sphereLocalCoordMap s₀) y := by
  have hdiff2 : |y 2 - s₀.1 2| < 1 / 2 := by
    have h := PiLp.norm_apply_le (y - s₀.1) (2 : Fin 3)
    rw [Real.norm_eq_abs] at h
    exact lt_of_le_of_lt h (by simpa [dist_eq_norm] using hd)
  unfold altCross_sphereLocalCoordMap
  split_ifs with hs2
  · have hden : 1 + y 2 ≠ 0 := by linarith [(abs_lt.mp hdiff2).1]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt).div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt).div
        (contDiffAt_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
  · have hden : 1 - y 2 ≠ 0 := by linarith [(abs_lt.mp hdiff2).2]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffAt).div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contDiffAt).div
        (contDiffAt_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contDiffAt) hden).neg

lemma altCross_sphereLocalParam_coord_rightInv (s₀ : SphereS2) {y : Euc3}
    (hy : y ∈ SphereS2) (hd : dist y s₀.1 < 1 / 2) :
    sphereLocalParam4D s₀ (altCross_sphereLocalCoordMap s₀ y) = y := by
  have hy_sq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.mp hy
    have hsq : ‖y‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hdiff2 : |y 2 - s₀.1 2| < 1 / 2 := by
    have h := PiLp.norm_apply_le (y - s₀.1) (2 : Fin 3)
    rw [Real.norm_eq_abs] at h
    exact lt_of_le_of_lt h (by simpa [dist_eq_norm] using hd)
  unfold sphereLocalParam4D altCross_sphereLocalCoordMap
  split_ifs with hs2
  · have hpos : 0 < 1 + y 2 := by linarith [(abs_lt.mp hdiff2).1]
    have hden : 1 + (y 0 / (1 + y 2)) ^ 2 + (y 1 / (1 + y 2)) ^ 2 = 2 / (1 + y 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom]
    · rw [hden]; field_simp [hpos.ne']
    · rw [hden]; field_simp [hpos.ne']
    · rw [hden]; field_simp [hpos.ne']; nlinarith
  · have hpos : 0 < 1 - y 2 := by linarith [(abs_lt.mp hdiff2).2]
    have hden : 1 + (y 0 / (1 - y 2)) ^ 2 + (y 1 / (1 - y 2)) ^ 2 = 2 / (1 - y 2) := by
      field_simp [hpos.ne']; nlinarith
    ext i; fin_cases i <;> simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom]
    · rw [hden]; field_simp [hpos.ne']
    · rw [hden]; field_simp [hpos.ne']
    · rw [hden]; field_simp [hpos.ne']; nlinarith

lemma altCross_sphereLocalCoordMap_param_leftInv (s₀ : SphereS2) (u : Euc2) :
    altCross_sphereLocalCoordMap s₀ (sphereLocalParam4D s₀ u) = u := by
  unfold altCross_sphereLocalCoordMap sphereLocalParam4D
  split_ifs with hs2
  · have hd : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    ext i; fin_cases i <;> simp [sphereS2HemispherePlus, stereoDenom] <;> (field_simp [hd.ne']; ring)
  · have hd : 0 < 1 + u 0 ^ 2 + u 1 ^ 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    ext i; fin_cases i <;>
      simp [sphereS2HemisphereMinusOriented, sphereS2HemisphereMinus, stereoDenom] <;>
      (field_simp [hd.ne']; ring)

lemma altCross_sphereLocalParam_atCoord (x : SphereS2) :
    sphereLocalParam4D x (sphereLocalCoord4D x) = x.1 :=
  altCross_sphereLocalParam_coord_rightInv x x.2 (by simp)

lemma altCross_isCompact_modelPuncturedTorusCore : IsCompact modelPuncturedTorusCore := by
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have hcl : IsClosed torusPunctured2D :=
    isClosed_le continuous_const
      ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
       (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
  have hcont : Continuous (fun q : BoundaryS1 × BoundaryS1 => torusThickMap q.1.1 q.2.1 0) := by
    unfold torusThickMap; simp only [PiLp.zero_apply, mul_zero, add_zero, one_smul]
    exact contDiff_euc2ProdToEuc4.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
  exact hcl.isCompact.image hcont

section ExteriorDualNoSC

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma altCross_continuousAt_det_fderiv4D {f : Euc4 → Euc4} {z₀ : Euc4}
    (hfd : ContinuousAt (fderiv ℝ f) z₀) :
    ContinuousAt (fun z => LinearMap.det (fderiv ℝ f z).toLinearMap) z₀ := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hdet_eq : (fun z => LinearMap.det (fderiv ℝ f z).toLinearMap) =
      fun z => ∑ σ : Equiv.Perm (Fin 4),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin 4, fderiv ℝ f z (EuclideanSpace.single i 1) (σ i) := by
    funext z
    rw [← LinearMap.det_toMatrix b4, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul, LinearMap.toMatrix_apply, b4,
      EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
  rw [hdet_eq]
  change Tendsto _ (𝓝 z₀) (𝓝 _)
  refine tendsto_finsetSum _ fun σ _ =>
    tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ => ?_)
  exact (((EuclideanSpace.proj (𝕜 := ℝ) (σ i)).continuous.continuousAt).comp
    (((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single i 1)).continuous.continuousAt).comp hfd)).tendsto

/-- Build a normal-shifted/scaled framed sphere `q ↦ g.extMap (q.1, w₀ + ρ • q.2)` into `K₂ᶜ`. -/
def altCross_makeShiftedSphere
    {K₁ K₂ : Set M} (g : CInfFramedSphere M K₁) (w₀ : Euc2) (ρ : ℝ)
    (hDisj : ∀ (s : SphereS2) (v : ClosedD2), g.extMap (s.1, w₀ + ρ • v.1) ∉ K₂)
    (hInj : Function.Injective (fun p : SphereS2 × ClosedD2 => g.extMap (p.1.1, w₀ + ρ • p.2.1))) :
    CInfFramedSphere M K₂ :=
  have hAff : ContDiff ℝ ∞ (fun q : Euc3 × Euc2 => (q.1, w₀ + ρ • q.2)) :=
    contDiff_fst.prodMk
      ((contDiff_const : ContDiff ℝ ∞ fun _ : Euc3 × Euc2 => w₀).add
        ((contDiff_const : ContDiff ℝ ∞ fun _ : Euc3 × Euc2 => ρ).smul contDiff_snd))
  let fr : C(SphereS2 × ClosedD2, M) :=
    ⟨fun p => g.extMap (p.1.1, w₀ + ρ • p.2.1),
      (g.contMDiff_extMap.continuous.comp hAff.continuous).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
  { framing := fr
    disjoint_K := Set.disjoint_left.mpr fun x hx hK => by
      rcases hx with ⟨⟨s, v⟩, rfl⟩
      exact hDisj s v hK
    locally_injective := fun _ => ⟨Set.univ, univ_mem, fun _ _ _ _ hEq => hInj hEq⟩
    extMap := fun q => g.extMap (q.1, w₀ + ρ • q.2)
    contMDiff_extMap := g.contMDiff_extMap.comp hAff.contMDiff
    extMap_eq := fun _ _ => rfl }

/-- Affine normal-fiber rescaling `q ↦ g.extMap (q.1, w₀ + ρ • q.2)` preserves framed regularity. -/
lemma altCross_scaledExtSphere_regular
    {K₁ K₂ : Set M} (g : CInfFramedSphere M K₁) (g' : CInfFramedSphere M K₂)
    (w₀ : Euc2) {ρ : ℝ} (hρ : 0 < ρ)
    (hExt : ∀ q : Euc3 × Euc2, g'.extMap q = g.extMap (q.1, w₀ + ρ • q.2))
    (x : SphereS2) (v : ClosedD2)
    (hReg_at : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.extMap (x.1, w₀ + ρ • v.1)) ∘ sphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, w₀ + ρ • v.1)))) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g'.framing (x, v)) ∘ sphereLocalFramedMap4D g' x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))) := by
  let z₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)
  let z₁ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, w₀ + ρ • v.1)
  let aff : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w₀ + ρ • (euc4ToEuc2Prod z).2)
  have haff_z0 : aff z₀ = z₁ := by simp [aff, z₀, z₁, euc4ToEuc2Prod_euc2ProdToEuc4]
  have haff_fd : HasFDerivAt aff
      (euc4ProdCLE.symm.toContinuousLinearMap.comp
        (((ContinuousLinearMap.id ℝ Euc2).prodMap (ρ • ContinuousLinearMap.id ℝ Euc2)).comp
          euc4ProdCLE.toContinuousLinearMap)) z₀ := by
    have h1 : HasFDerivAt (fun p : Euc2 × Euc2 => (p.1, w₀ + ρ • p.2))
        ((ContinuousLinearMap.id ℝ Euc2).prodMap (ρ • ContinuousLinearMap.id ℝ Euc2))
        (euc4ToEuc2Prod z₀) := by
      rw [show euc4ToEuc2Prod z₀ = (sphereLocalCoord4D x, v.1) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
      exact HasFDerivAt.prodMap (sphereLocalCoord4D x, v.1)
        (hasFDerivAt_id (𝕜 := ℝ) (E := Euc2) (sphereLocalCoord4D x))
        (altCross_hasFDerivAt_affine w₀ ρ v.1)
    exact euc4ProdCLE.symm.toContinuousLinearMap.hasFDerivAt.comp z₀
      (h1.comp z₀ euc4ProdCLE.toContinuousLinearMap.hasFDerivAt)
  have haff_bij : Function.Bijective (fderiv ℝ aff z₀) := by
    rw [haff_fd.fderiv]
    exact euc4ProdCLE.symm.bijective.comp
      ((show Function.Bijective ((ContinuousLinearMap.id ℝ Euc2).prodMap (ρ • ContinuousLinearMap.id ℝ Euc2)) from
        ⟨fun a b he => Prod.ext (by simpa using congrArg Prod.fst he)
            (smul_right_injective Euc2 hρ.ne' (by simpa using congrArg Prod.snd he)),
         fun ⟨a, b⟩ => ⟨(a, ρ⁻¹ • b), Prod.ext rfl (by simp [smul_smul, mul_inv_cancel₀ hρ.ne'])⟩⟩).comp
        euc4ProdCLE.bijective)
  have hcomp_eq : sphereLocalFramedMap4D g' x = sphereLocalFramedMap4D g x ∘ aff := by
    funext z
    change g'.extMap (sphereLocalParam4D x (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) =
      g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (aff z)).1, (euc4ToEuc2Prod (aff z)).2)
    rw [hExt]; simp [aff, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hpt : g'.framing (x, v) = g.extMap (x.1, w₀ + ρ • v.1) := by
    rw [← g'.extMap_eq x v, hExt]
  have hfg_diff : DifferentiableAt ℝ
      (chartAt Euc4 (g'.framing (x, v)) ∘ sphereLocalFramedMap4D g x) z₁ := by
    have hsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D g x) :=
      g.contMDiff_extMap.comp (((altCross_sphereLocalParam_cd x).comp euc4FstCLM.contDiff).prodMk
        euc4SndCLM.contDiff).contMDiff
    have hval : sphereLocalFramedMap4D g x z₁ = g'.framing (x, v) := by
      change g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod z₁).1, (euc4ToEuc2Prod z₁).2) = _
      rw [show euc4ToEuc2Prod z₁ = (sphereLocalCoord4D x, w₀ + ρ • v.1) from
        euc4ToEuc2Prod_euc2ProdToEuc4 _, altCross_sphereLocalParam_atCoord x, hpt]
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (g'.framing (x, v))) (sphereLocalFramedMap4D g x z₁) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (g'.framing (x, v))).open_source.mem_nhds
          (by rw [hval]; exact mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp z₁ hsm.contMDiffAt)).differentiableAt (by simp)
  rw [hcomp_eq, ← Function.comp_assoc, fderiv_comp z₀ (haff_z0 ▸ hfg_diff) haff_fd.differentiableAt,
    haff_z0, hpt]
  exact hReg_at.comp haff_bij

end ExteriorDualNoSC

section ExteriorDualHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-! ## Part 1 — Boundary-Fiber Exact Uniqueness & Transversality at `v = torusBaseE0` -/

/-- At `v = torusBaseE0` (`‖v‖ = 1`), the shifted sphere `s ↦ (Q.dual k).extMap (s.1, torusBaseE0)`
hits `(G_W k).stage1.toThickened.coreSurface` **uniquely and transversely** at
`(Q.hitSphere k, Q.hitBase k + Q.patchRadius k • torusBaseE0)` inside `strictRootPuncturedBase`,
without differentiating `Q.patch k`! -/
theorem altCross_dual_unique_and_transverse_at_e0
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    let p_e0 : Euc2 := Q.hitBase k + Q.patchRadius k • torusBaseE0
    p_e0 ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus ∧
    (Q.dual k).extMap ((Q.hitSphere k).1, torusBaseE0) =
      (G_W k).stage1.baseMap (euc2ProdToEuc4 (p_e0, 0)) ∧
    (∀ s : SphereS2, (Q.dual k).extMap (s.1, torusBaseE0) ∈ (G_W k).stage1.toThickened.coreSurface →
      s = Q.hitSphere k) ∧
    manifoldTransverseSign4D P.orient
      (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)))
      (fun u : Euc2 => (Q.dual k).extMap (sphereLocalParam4D (Q.hitSphere k) u, torusBaseE0))
      p_e0 (sphereLocalCoord4D (Q.hitSphere k)) ≠ 0 := by
  let e0D : ClosedD2 := ⟨torusBaseE0, altCross_baseE0_mem_closedD2⟩
  let p_e0 : Euc2 := Q.hitBase k + Q.patchRadius k • torusBaseE0
  let S := (G_W k).stage1
  let g := Q.dual k
  let s₀ := Q.hitSphere k
  let u₀ := sphereLocalCoord4D s₀
  have hp_strict : p_e0 ∈ strictRootPuncturedBase S.toThickened.genus :=
    Q.patchBase_strict k e0D
  have hHit : g.extMap (s₀.1, torusBaseE0) = S.baseMap (euc2ProdToEuc4 (p_e0, 0)) := by
    rw [g.extMap_eq s₀ e0D]
    have h := Q.product_patch k ⟨0, mem_closedBall_self zero_le_one⟩ e0D
    rw [Q.patch_center k] at h; exact h
  have hUniq : ∀ s : SphereS2, g.extMap (s.1, torusBaseE0) ∈ S.toThickened.coreSurface → s = s₀ := by
    intro s hs
    rw [g.extMap_eq s e0D] at hs
    by_cases hp : s ∈ range (Q.patch k)
    · obtain ⟨u, rfl⟩ := hp
      rw [Q.product_patch k u e0D] at hs
      have hu : u = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        Subtype.ext (((G_W k).strictBase_core_and_higher hp_strict u).2.1.mp hs)
      rw [hu]; exact Q.patch_center k
    · exact False.elim (Set.disjoint_left.mp (Q.dual_outside_patch_clear k)
        ⟨(s, e0D), hp, rfl⟩ (Or.inl (Or.inl (S.toThickened.coreSurface_subset hs))))
  have hTr : IsManifoldTransverseAt 4
      (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0)))
      (fun u : Euc2 => g.extMap (sphereLocalParam4D s₀ u, torusBaseE0)) p_e0 u₀ := by
    intro _
    let pt := S.baseMap (euc2ProdToEuc4 (p_e0, 0))
    let ch := chartAt Euc4 pt
    let F : Euc4 → M := sphereLocalFramedMap4D g s₀
    let z₀ : Euc4 := euc2ProdToEuc4 (u₀, torusBaseE0)
    have hFz0 : F z₀ = pt := by
      change g.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, torusBaseE0))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, torusBaseE0))).2) = pt
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, altCross_sphereLocalParam_atCoord s₀]; exact hHit
    have hFbij : Function.Bijective (fderiv ℝ (ch ∘ F) z₀) := by
      have hr := Q.dual_regular k s₀ e0D
      rw [show g.framing (s₀, e0D) = pt from (g.extMap_eq s₀ e0D).symm.trans hHit] at hr
      exact hr
    let φ₁ : Euc2 → Euc4 := fun v => ch (g.extMap (s₀.1, v))
    let φ₂ : Euc2 → Euc4 := fun v => ch (S.baseMap (euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v, 0)))
    have hφ₁_cd : ContDiffAt ℝ ∞ φ₁ torusBaseE0 := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun v : Euc2 => g.extMap (s₀.1, v)) torusBaseE0 :=
        g.contMDiff_extMap.contMDiffAt.comp torusBaseE0 (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (g.extMap (s₀.1, torusBaseE0)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
          (ch.open_source.mem_nhds (by rw [hHit]; exact mem_chart_source Euc4 pt))
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp torusBaseE0 h1)
    have hφ₂_cd : ContDiffAt ℝ ∞ φ₂ torusBaseE0 := by
      let m2 : Euc2 → Euc4 := fun v => euc2ProdToEuc4 (Q.hitBase k + Q.patchRadius k • v, 0)
      have hm2_cd : ContDiff ℝ ∞ m2 := by
        have haff : ContDiff ℝ ∞ (fun v : Euc2 => Q.hitBase k + Q.patchRadius k • v) :=
          (contDiff_const : ContDiff ℝ ∞ fun _ : Euc2 => Q.hitBase k).add
            ((contDiff_const : ContDiff ℝ ∞ fun _ : Euc2 => Q.patchRadius k).smul contDiff_id)
        exact contDiff_euc2ProdToEuc4.comp (haff.prodMk (contDiff_const : ContDiff ℝ ∞ fun _ : Euc2 => (0 : Euc2)))
      have hm2_dom : m2 torusBaseE0 ∈ S.baseOpenDom :=
        S.base_subset_dom ⟨(⟨p_e0, mem_closedBall_zero_iff.mpr hp_strict.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hp_strict.2 j).le, rfl⟩
      have hS_at := S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hm2_dom)
      have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch pt :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 pt))
      exact contMDiffAt_iff_contDiffAt.mp
        (hch_at.comp torusBaseE0 (hS_at.comp torusBaseE0 hm2_cd.contMDiff.contMDiffAt))
    have hfd_eq_open : ∀ v ∈ OpenD2, fderiv ℝ φ₁ v = fderiv ℝ φ₂ v := fun v hv => by
      have hev : φ₁ =ᶠ[𝓝 v] φ₂ := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
        have hwD : w ∈ ClosedD2 := ball_subset_closedBall hw
        dsimp only [φ₁, φ₂]
        rw [g.extMap_eq s₀ ⟨w, hwD⟩]
        have h := Q.product_patch k ⟨0, mem_closedBall_self zero_le_one⟩ ⟨w, hwD⟩
        rw [Q.patch_center k] at h; exact congrArg ch h
      exact hev.fderiv_eq
    have hfd_eq_e0 : fderiv ℝ φ₁ torusBaseE0 = fderiv ℝ φ₂ torusBaseE0 := by
      have hc1 : ContinuousAt (fderiv ℝ φ₁) torusBaseE0 :=
        (hφ₁_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by simp)
      have hc2 : ContinuousAt (fderiv ℝ φ₂) torusBaseE0 :=
        (hφ₂_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by simp)
      let seq : ℕ → Euc2 := fun n => (1 - (1 : ℝ) / ((n : ℝ) + (2 : ℕ))) • torusBaseE0
      have hseq_tend : Tendsto seq atTop (𝓝 torusBaseE0) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + (2 : ℕ))) atTop (𝓝 0) :=
          altCross_tendsto_div_add_nat 1 2
        have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / ((n : ℝ) + (2 : ℕ))) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hinv
        have hsm := hsub.smul_const torusBaseE0
        rw [one_smul] at hsm; exact hsm
      have hseq_mem : ∀ n : ℕ, seq n ∈ OpenD2 := fun n => by
        rw [OpenD2, mem_ball_zero_iff]; dsimp only [seq]
        have hpos : 0 < (n : ℝ) + (2 : ℕ) := by positivity
        have h1 : 0 < 1 - (1 : ℝ) / ((n : ℝ) + (2 : ℕ)) := by
          rw [sub_pos, div_lt_one hpos]; norm_num; linarith
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1, altCross_norm_baseE0, mul_one]
        have hdiv : 0 < (1 : ℝ) / ((n : ℝ) + (2 : ℕ)) := by positivity
        linarith
      exact tendsto_nhds_unique (hc1.tendsto.comp hseq_tend)
        ((hc2.tendsto.comp hseq_tend).congr fun n => (hfd_eq_open (seq n) (hseq_mem n)).symm)
    let A : Euc2 →L[ℝ] Euc4 := euc4ProdCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
    let B : Euc2 →L[ℝ] Euc4 := euc4ProdCLE.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ Euc2 Euc2)
    have hF_diff : DifferentiableAt ℝ (ch ∘ F) z₀ := by
      have hFsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F :=
        g.contMDiff_extMap.comp (((altCross_sphereLocalParam_cd s₀).comp euc4FstCLM.contDiff).prodMk
          euc4SndCLM.contDiff).contMDiff
      have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (F z₀) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
          (ch.open_source.mem_nhds (by rw [hFz0]; exact mem_chart_source Euc4 pt))
      exact (contMDiffAt_iff_contDiffAt.mp (hch_at.comp z₀ hFsm.contMDiffAt)).differentiableAt (by simp)
    have hSlice1 : fderiv ℝ φ₁ torusBaseE0 = (fderiv ℝ (ch ∘ F) z₀).comp A := by
      let inc1 : Euc2 → Euc4 := fun v => euc2ProdToEuc4 (u₀, v)
      have hinc1_fd : HasFDerivAt inc1 A torusBaseE0 := by
        have h := euc4ProdCLE.symm.toContinuousLinearMap.hasFDerivAt.comp torusBaseE0
          ((hasFDerivAt_const u₀ torusBaseE0).prodMk (hasFDerivAt_id torusBaseE0))
        refine h.congr_fderiv ?_; ext w; simp [A, ContinuousLinearMap.inr_apply]
      have hEq1 : φ₁ = (ch ∘ F) ∘ inc1 := by
        funext v
        change ch (g.extMap (s₀.1, v)) = ch (g.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, v))).1,
          (euc4ToEuc2Prod (euc2ProdToEuc4 (u₀, v))).2))
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only [u₀]; rw [altCross_sphereLocalParam_atCoord s₀]
      rw [hEq1]; exact (hF_diff.hasFDerivAt.comp torusBaseE0 hinc1_fd).fderiv
    have hSlice2 : fderiv ℝ (ch ∘ fun u : Euc2 => g.extMap (sphereLocalParam4D s₀ u, torusBaseE0)) u₀ =
        (fderiv ℝ (ch ∘ F) z₀).comp B := by
      let inc2 : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u, torusBaseE0)
      have hinc2_fd : HasFDerivAt inc2 B u₀ := by
        have h := euc4ProdCLE.symm.toContinuousLinearMap.hasFDerivAt.comp u₀
          ((hasFDerivAt_id u₀).prodMk (hasFDerivAt_const torusBaseE0 u₀))
        refine h.congr_fderiv ?_; ext w; simp [B, ContinuousLinearMap.inl_apply]
      have hEq2 : (ch ∘ fun u : Euc2 => g.extMap (sphereLocalParam4D s₀ u, torusBaseE0)) = (ch ∘ F) ∘ inc2 := by
        funext u; simp [F, sphereLocalFramedMap4D, inc2, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hEq2]; exact (hF_diff.hasFDerivAt.comp u₀ hinc2_fd).fderiv
    let baseCore : Euc2 → M := fun u => S.baseMap (euc2ProdToEuc4 (u, 0))
    have hBase_diff : DifferentiableAt ℝ (ch ∘ baseCore) p_e0 := by
      have hm_dom : euc2ProdToEuc4 (p_e0, 0) ∈ S.baseOpenDom :=
        S.base_subset_dom ⟨(⟨p_e0, mem_closedBall_zero_iff.mpr hp_strict.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hp_strict.2 j).le, rfl⟩
      have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ baseCore p_e0 :=
        (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hm_dom)).comp p_e0
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch pt :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
          (ch.open_source.mem_nhds (mem_chart_source Euc4 pt))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp p_e0 h1)).differentiableAt (by simp)
    have hSlice1_base : fderiv ℝ φ₂ torusBaseE0 =
        (fderiv ℝ (ch ∘ baseCore) p_e0).comp (Q.patchRadius k • ContinuousLinearMap.id ℝ Euc2) := by
      have hEq : φ₂ = (ch ∘ baseCore) ∘ (fun v : Euc2 => Q.hitBase k + Q.patchRadius k • v) := rfl
      rw [hEq]
      exact (hBase_diff.hasFDerivAt.comp torusBaseE0
        (altCross_hasFDerivAt_affine (Q.hitBase k) (Q.patchRadius k) torusBaseE0)).fderiv
    change LinearMap.range (fderiv ℝ (ch ∘ baseCore) p_e0).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (ch ∘ fun u : Euc2 => g.extMap (sphereLocalParam4D s₀ u, torusBaseE0)) u₀).toLinearMap = ⊤
    rw [hSlice2, eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hFbij.2 y
    let uv := euc4ToEuc2Prod x
    have hx_split : A uv.2 + B uv.1 = x := by
      change euc2ProdToEuc4CLM (0, uv.2) + euc2ProdToEuc4CLM (uv.1, 0) = x
      rw [← map_add, show ((0, uv.2) : Euc2 × Euc2) + (uv.1, 0) = uv by simp]
      exact euc2ProdToEuc4_euc4ToEuc2Prod x
    have hA_val : (fderiv ℝ (ch ∘ F) z₀) (A uv.2) =
        (fderiv ℝ (ch ∘ baseCore) p_e0) (Q.patchRadius k • uv.2) := by
      simpa [ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (hSlice1.symm.trans (hfd_eq_e0.trans hSlice1_base)) uv.2
    have hy_sum : (fderiv ℝ (ch ∘ F) z₀) x =
        (fderiv ℝ (ch ∘ baseCore) p_e0) (Q.patchRadius k • uv.2) + ((fderiv ℝ (ch ∘ F) z₀).comp B) uv.1 := by
      rw [← hx_split, map_add, hA_val]; rfl
    rw [hy_sum]
    exact Submodule.mem_sup.mpr ⟨_, ⟨Q.patchRadius k • uv.2, rfl⟩, _, ⟨uv.1, rfl⟩, rfl⟩
  have hSign : manifoldTransverseSign4D P.orient
      (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0)))
      (fun u : Euc2 => g.extMap (sphereLocalParam4D s₀ u, torusBaseE0)) p_e0 u₀ ≠ 0 := by
    have hEq_at : S.baseMap (euc2ProdToEuc4 (p_e0, 0)) =
        g.extMap (sphereLocalParam4D s₀ u₀, torusBaseE0) := by
      rw [altCross_sphereLocalParam_atCoord s₀]; exact hHit.symm
    have habs := v3_abs_sign_of_transverse P.orient hEq_at hTr
    intro h0; rw [h0] at habs; norm_num at habs
  exact ⟨hp_strict, hHit, hUniq, hSign⟩

/-! ## Part 2 — Thickened Exterior Regularity & Global Injectivity for Embedded `Q.dual k` -/

end ExteriorDualHelpers

section ExteriorDualThickReg

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma altCross_dual_extMap_local_reg_inj
    {K' : Set M} (g : CInfFramedSphere M K')
    (hReg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ sphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (p : SphereS2 × ClosedD2) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ (x : SphereS2) (v : Euc2), dist x p.1 < δ → dist v p.2.1 < δ →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (g.extMap (x.1, v)) ∘ sphereLocalFramedMap4D g x)
            (euc2ProdToEuc4 (sphereLocalCoord4D x, v)))) ∧
      Set.InjOn g.extMap {q : Euc3 × Euc2 | q.1 ∈ SphereS2 ∧ dist q.1 p.1.1 < δ ∧ dist q.2 p.2.1 < δ} := by
  rcases p with ⟨x₀, v₀⟩
  let F := sphereLocalFramedMap4D g x₀
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x₀, v₀.1)
  let pt := g.framing (x₀, v₀)
  let ch := chartAt Euc4 pt
  have hFz0 : F z₀ = pt := by
    change g.extMap (sphereLocalParam4D x₀ (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x₀, v₀.1))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x₀, v₀.1))).2) = pt
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, altCross_sphereLocalParam_atCoord x₀]; exact g.extMap_eq x₀ v₀
  have hFsm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F :=
    g.contMDiff_extMap.comp (((altCross_sphereLocalParam_cd x₀).comp euc4FstCLM.contDiff).prodMk
      euc4SndCLM.contDiff).contMDiff
  have hchF_cd : ContDiffAt ℝ ∞ (ch ∘ F) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
        (ch.open_source.mem_nhds (by rw [hFz0]; exact mem_chart_source Euc4 pt))).comp z₀ hFsm.contMDiffAt)
  have hbij0 : Function.Bijective (fderiv ℝ (ch ∘ F) z₀) := hReg x₀ v₀
  let eL : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (ch ∘ F) z₀)
    (LinearMap.ker_eq_bot.mpr hbij0.1) (LinearMap.range_eq_top.mpr hbij0.2)
  have hSFD : HasStrictFDerivAt (ch ∘ F) (eL : Euc4 →L[ℝ] Euc4) z₀ :=
    hchF_cd.hasStrictFDerivAt (by simp)
  let φ := hSFD.toOpenPartialHomeomorph (ch ∘ F)
  have hz_src : z₀ ∈ φ.source := hSFD.mem_toOpenPartialHomeomorph_source
  have hdet_cont : ContinuousAt (fun z => LinearMap.det (fderiv ℝ (ch ∘ F) z).toLinearMap) z₀ :=
    altCross_continuousAt_det_fderiv4D
      ((hchF_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv (by simp))
  have hdet0 : LinearMap.det (fderiv ℝ (ch ∘ F) z₀).toLinearMap ≠ 0 :=
    (det_ne_zero_iff_bijective _).mpr hbij0
  have hU_nhds : {z : Euc4 | z ∈ φ.source ∧ F z ∈ ch.source ∧
      LinearMap.det (fderiv ℝ (ch ∘ F) z).toLinearMap ≠ 0} ∈ 𝓝 z₀ :=
    Filter.inter_mem (φ.open_source.mem_nhds hz_src) (Filter.inter_mem
      (hFsm.continuous.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds (by rw [hFz0]; exact mem_chart_source Euc4 pt)))
      (hdet_cont.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0)))
  obtain ⟨r_z, hr_z0, hr_z_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hcoord_cont : ContinuousAt (altCross_sphereLocalCoordMap x₀) x₀.1 :=
    (altCross_sphereLocalCoordMap_contDiffAt x₀ (by simp)).continuousAt
  have hpair_cont : ContinuousAt (fun q : Euc3 × Euc2 =>
      euc2ProdToEuc4 (altCross_sphereLocalCoordMap x₀ q.1, q.2)) (x₀.1, v₀.1) :=
    contDiff_euc2ProdToEuc4.continuous.continuousAt.comp (hcoord_cont.prodMap continuousAt_id)
  have hz0_in_ball : euc2ProdToEuc4 (altCross_sphereLocalCoordMap x₀ x₀.1, v₀.1) ∈ Metric.ball z₀ r_z := by
    rw [altCross_sphereLocalCoordMap_at]; exact Metric.mem_ball_self hr_z0
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp
    (hpair_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hz0_in_ball))
  let δ : ℝ := min δ₀ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by norm_num)
  refine ⟨δ, hδ_pos, ?_, ?_⟩
  · intro x v hdx hdv
    have hdx' : dist x.1 x₀.1 < δ := Subtype.dist_eq x x₀ ▸ hdx
    have hd_half : dist x.1 x₀.1 < 1 / 2 := lt_of_lt_of_le hdx' (min_le_right _ _)
    have hq_mem : (x.1, v) ∈ Metric.ball (x₀.1, v₀.1) δ₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_lt_of_le hdx' (min_le_left _ _), lt_of_lt_of_le hdv (min_le_left _ _)⟩
    let z := euc2ProdToEuc4 (altCross_sphereLocalCoordMap x₀ x.1, v)
    obtain ⟨_, hFz_src, hdet_ne⟩ := hr_z_sub (hδ₀_sub hq_mem)
    have hbij_chF : Function.Bijective (fderiv ℝ (ch ∘ F) z) :=
      (det_ne_zero_iff_bijective _).mp hdet_ne
    have hFz_eq : F z = g.extMap (x.1, v) := by
      change g.extMap (sphereLocalParam4D x₀ (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) = _
      rw [show euc4ToEuc2Prod z = (altCross_sphereLocalCoordMap x₀ x.1, v) from
        euc4ToEuc2Prod_euc2ProdToEuc4 _, altCross_sphereLocalParam_coord_rightInv x₀ x.2 hd_half]
    let ψ : Euc2 → Euc2 := fun u => altCross_sphereLocalCoordMap x₀ (sphereLocalParam4D x u)
    let ψ_inv : Euc2 → Euc2 := fun u => altCross_sphereLocalCoordMap x (sphereLocalParam4D x₀ u)
    let loc : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (ψ (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2)
    let w₀ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D x, v)
    have hloc_w0 : loc w₀ = z := by
      simp [loc, w₀, ψ, z, euc4ToEuc2Prod_euc2ProdToEuc4, altCross_sphereLocalParam_atCoord x]
    have hψ_cd : ContDiffAt ℝ ∞ ψ (sphereLocalCoord4D x) := by
      have h1 : ContDiffAt ℝ ∞ (altCross_sphereLocalCoordMap x₀) (sphereLocalParam4D x (sphereLocalCoord4D x)) := by
        rw [altCross_sphereLocalParam_atCoord x]; exact altCross_sphereLocalCoordMap_contDiffAt x₀ hd_half
      exact h1.comp (sphereLocalCoord4D x) (altCross_sphereLocalParam_cd x).contDiffAt
    have hψinv_cd : ContDiffAt ℝ ∞ ψ_inv (altCross_sphereLocalCoordMap x₀ x.1) := by
      have h1 : ContDiffAt ℝ ∞ (altCross_sphereLocalCoordMap x)
          (sphereLocalParam4D x₀ (altCross_sphereLocalCoordMap x₀ x.1)) := by
        rw [altCross_sphereLocalParam_coord_rightInv x₀ x.2 hd_half]
        exact altCross_sphereLocalCoordMap_contDiffAt x (by simp)
      exact h1.comp _ (altCross_sphereLocalParam_cd x₀).contDiffAt
    have hψ_left : ψ_inv ∘ ψ =ᶠ[𝓝 (sphereLocalCoord4D x)] id := by
      have hc := (altCross_sphereLocalParam_cd x).continuous.continuousAt (x := sphereLocalCoord4D x)
      have hopen : {y : Euc3 | dist y x₀.1 < 1 / 2} ∈ 𝓝 (sphereLocalParam4D x (sphereLocalCoord4D x)) := by
        rw [altCross_sphereLocalParam_atCoord x]; exact Metric.isOpen_ball.mem_nhds hd_half
      filter_upwards [hc.preimage_mem_nhds hopen] with u hu
      change altCross_sphereLocalCoordMap x (sphereLocalParam4D x₀ (altCross_sphereLocalCoordMap x₀ (sphereLocalParam4D x u))) = u
      rw [altCross_sphereLocalParam_coord_rightInv x₀ (altCross_sphereLocalParam_mem_S2 x u) hu,
        altCross_sphereLocalCoordMap_param_leftInv x u]
    have hψ_bij : Function.Bijective (fderiv ℝ ψ (sphereLocalCoord4D x)) := by
      have hψ_val : ψ (sphereLocalCoord4D x) = altCross_sphereLocalCoordMap x₀ x.1 := by
        dsimp only [ψ]; rw [altCross_sphereLocalParam_atCoord x]
      have hcomp := ((hψ_val.symm ▸ hψinv_cd.differentiableAt (by simp)).hasFDerivAt.comp (sphereLocalCoord4D x)
        (hψ_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq hψ_left.symm
      have he := hcomp.unique (hasFDerivAt_id (sphereLocalCoord4D x))
      have hinj : Function.Injective (fderiv ℝ ψ (sphereLocalCoord4D x)) := fun a b hab => by
        have ha := DFunLike.congr_fun he a; have hb := DFunLike.congr_fun he b
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, ← hb, hab]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hloc_fd : HasFDerivAt loc
        (euc4ProdCLE.symm.toContinuousLinearMap.comp
          (((fderiv ℝ ψ (sphereLocalCoord4D x)).prodMap (ContinuousLinearMap.id ℝ Euc2)).comp
            euc4ProdCLE.toContinuousLinearMap)) w₀ := by
      have h1 : HasFDerivAt (fun p : Euc2 × Euc2 => (ψ p.1, p.2))
          ((fderiv ℝ ψ (sphereLocalCoord4D x)).prodMap (ContinuousLinearMap.id ℝ Euc2))
          (euc4ToEuc2Prod w₀) := by
        rw [show euc4ToEuc2Prod w₀ = (sphereLocalCoord4D x, v) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
        exact HasFDerivAt.prodMap (sphereLocalCoord4D x, v)
          (hψ_cd.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_id v)
      exact euc4ProdCLE.symm.toContinuousLinearMap.hasFDerivAt.comp w₀
        (h1.comp w₀ euc4ProdCLE.toContinuousLinearMap.hasFDerivAt)
    have hloc_bij : Function.Bijective (fderiv ℝ loc w₀) := by
      rw [hloc_fd.fderiv]
      exact euc4ProdCLE.symm.bijective.comp
        ((show Function.Bijective ((fderiv ℝ ψ (sphereLocalCoord4D x)).prodMap (ContinuousLinearMap.id ℝ Euc2)) from
          ⟨fun a b he => Prod.ext (hψ_bij.1 (congrArg Prod.fst he)) (by simpa using congrArg Prod.snd he),
           fun ⟨a, b⟩ => let ⟨u, hu⟩ := hψ_bij.2 a; ⟨(u, b), Prod.ext hu rfl⟩⟩).comp euc4ProdCLE.bijective)
    have hF_loc_ev : sphereLocalFramedMap4D g x =ᶠ[𝓝 w₀] F ∘ loc := by
      have hc : ContinuousAt (fun w : Euc4 => sphereLocalParam4D x (euc4ToEuc2Prod w).1) w₀ :=
        (altCross_sphereLocalParam_cd x).continuous.continuousAt.comp euc4ProdCLE.continuous.fst.continuousAt
      have hopen : {y : Euc3 | dist y x₀.1 < 1 / 2} ∈ 𝓝 (sphereLocalParam4D x (euc4ToEuc2Prod w₀).1) := by
        rw [show (euc4ToEuc2Prod w₀).1 = sphereLocalCoord4D x by simp [w₀, euc4ToEuc2Prod_euc2ProdToEuc4],
          altCross_sphereLocalParam_atCoord x]
        exact Metric.isOpen_ball.mem_nhds hd_half
      filter_upwards [hc.preimage_mem_nhds hopen] with w hw
      change g.extMap (sphereLocalParam4D x (euc4ToEuc2Prod w).1, (euc4ToEuc2Prod w).2) =
        g.extMap (sphereLocalParam4D x₀ (euc4ToEuc2Prod (loc w)).1, (euc4ToEuc2Prod (loc w)).2)
      simp only [loc, euc4ToEuc2Prod_euc2ProdToEuc4, ψ]
      rw [altCross_sphereLocalParam_coord_rightInv x₀ (altCross_sphereLocalParam_mem_S2 x _) hw]
    let ch₂ := chartAt Euc4 (g.extMap (x.1, v))
    let tr : Euc4 → Euc4 := ch₂ ∘ ch.symm
    let tr_inv : Euc4 → Euc4 := ch ∘ ch₂.symm
    have htr_cd : ContDiffAt ℝ ∞ tr (ch (F z)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (ch₂.open_source.mem_nhds (by rw [ch.left_inv hFz_src, hFz_eq]; exact mem_chart_source Euc4 _))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
            (ch.open_target.mem_nhds (ch.map_source hFz_src))))
    have htrinv_cd : ContDiffAt ℝ ∞ tr_inv (ch₂ (F z)) :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
          (ch.open_source.mem_nhds (by rw [ch₂.left_inv (by rw [hFz_eq]; exact mem_chart_source Euc4 _)]; exact hFz_src))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (ch₂.open_target.mem_nhds (ch₂.map_source (by rw [hFz_eq]; exact mem_chart_source Euc4 _)))))
    have htr_left : tr_inv ∘ tr =ᶠ[𝓝 (ch (F z))] id := by
      have hO := ch.continuousOn_symm.isOpen_inter_preimage ch.open_target ch₂.open_source
      have hm : ch (F z) ∈ ch.target ∩ ch.symm ⁻¹' ch₂.source :=
        ⟨ch.map_source hFz_src, by change ch.symm (ch (F z)) ∈ ch₂.source; rw [ch.left_inv hFz_src, hFz_eq]; exact mem_chart_source Euc4 _⟩
      filter_upwards [hO.mem_nhds hm] with q hq
      change ch (ch₂.symm (ch₂ (ch.symm q))) = q; rw [ch₂.left_inv hq.2, ch.right_inv hq.1]
    have htr_bij : Function.Bijective (fderiv ℝ tr (ch (F z))) := by
      have hval : tr (ch (F z)) = ch₂ (F z) := by
        change ch₂ (ch.symm (ch (F z))) = ch₂ (F z); rw [ch.left_inv hFz_src]
      have hcomp := ((hval ▸ htrinv_cd.differentiableAt (by simp)).hasFDerivAt.comp (ch (F z))
        (htr_cd.differentiableAt (by simp)).hasFDerivAt).congr_of_eventuallyEq htr_left.symm
      have he := hcomp.unique (hasFDerivAt_id (ch (F z)))
      have hinj : Function.Injective (fderiv ℝ tr (ch (F z))) := fun a b hab => by
        have ha := DFunLike.congr_fun he a; have hb := DFunLike.congr_fun he b
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
        rw [← ha, ← hb, hab]
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    have hchF_diff_z : DifferentiableAt ℝ (ch ∘ F) z :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
          (ch.open_source.mem_nhds hFz_src)).comp z hFsm.contMDiffAt)).differentiableAt (by simp)
    have hcomp_ev : (ch₂ ∘ sphereLocalFramedMap4D g x) =ᶠ[𝓝 w₀] (tr ∘ (ch ∘ F)) ∘ loc := by
      have h1 : ∀ᶠ w in 𝓝 w₀, F (loc w) ∈ ch.source :=
        (hFsm.continuous.continuousAt.comp hloc_fd.continuousAt).preimage_mem_nhds
          (ch.open_source.mem_nhds (by change F (loc w₀) ∈ ch.source; rw [hloc_w0]; exact hFz_src))
      filter_upwards [hF_loc_ev, h1] with w hw1 hw2
      change ch₂ (sphereLocalFramedMap4D g x w) = ch₂ (ch.symm (ch (F (loc w))))
      rw [hw1, ch.left_inv hw2]; rfl
    rw [hcomp_ev.fderiv_eq]
    have htrF_diff := (htr_cd.differentiableAt (by simp)).comp z hchF_diff_z
    rw [fderiv_comp w₀ (hloc_w0 ▸ htrF_diff) hloc_fd.differentiableAt, hloc_w0,
      fderiv_comp z (htr_cd.differentiableAt (by simp)) hchF_diff_z]
    exact (htr_bij.comp hbij_chF).comp hloc_bij
  · rintro ⟨y₁, v₁⟩ ⟨hy₁S, hy₁d, hv₁d⟩ ⟨y₂, v₂⟩ ⟨hy₂S, hy₂d, hv₂d⟩ hEq
    have hz₁ := hδ₀_sub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le hy₁d (min_le_left _ _), lt_of_lt_of_le hv₁d (min_le_left _ _)⟩)
    have hz₂ := hδ₀_sub (by rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]; exact ⟨lt_of_lt_of_le hy₂d (min_le_left _ _), lt_of_lt_of_le hv₂d (min_le_left _ _)⟩)
    have hF₁ : F (euc2ProdToEuc4 (altCross_sphereLocalCoordMap x₀ y₁, v₁)) = g.extMap (y₁, v₁) := by
      change g.extMap (sphereLocalParam4D x₀ (euc4ToEuc2Prod _).1, (euc4ToEuc2Prod _).2) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, altCross_sphereLocalParam_coord_rightInv x₀ hy₁S (lt_of_lt_of_le hy₁d (min_le_right _ _))]
    have hF₂ : F (euc2ProdToEuc4 (altCross_sphereLocalCoordMap x₀ y₂, v₂)) = g.extMap (y₂, v₂) := by
      change g.extMap (sphereLocalParam4D x₀ (euc4ToEuc2Prod _).1, (euc4ToEuc2Prod _).2) = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, altCross_sphereLocalParam_coord_rightInv x₀ hy₂S (lt_of_lt_of_le hy₂d (min_le_right _ _))]
    have hφ_eq : φ (euc2ProdToEuc4 (altCross_sphereLocalCoordMap x₀ y₁, v₁)) =
        φ (euc2ProdToEuc4 (altCross_sphereLocalCoordMap x₀ y₂, v₂)) := by
      change ch (F _) = ch (F _); rw [hF₁, hF₂, hEq]
    have hz_eq := φ.injOn (hr_z_sub hz₁).1 (hr_z_sub hz₂).1 hφ_eq
    have hp_eq := congrArg euc4ToEuc2Prod hz_eq
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp_eq
    have hy_eq : y₁ = y₂ := by
      have hy₁S' : y₁ ∈ SphereS2 := hy₁S
      have hy₂S' : y₂ ∈ SphereS2 := hy₂S
      have hy₁d' : dist y₁ x₀.1 < δ := hy₁d
      have hy₂d' : dist y₂ x₀.1 < δ := hy₂d
      have hy1 : altCross_sphereLocalCoordMap x₀ y₁ = altCross_sphereLocalCoordMap x₀ y₂ :=
        (Prod.mk.inj hp_eq).1
      rw [← altCross_sphereLocalParam_coord_rightInv x₀ hy₁S' (lt_of_lt_of_le hy₁d' (min_le_right _ _)),
        ← altCross_sphereLocalParam_coord_rightInv x₀ hy₂S' (lt_of_lt_of_le hy₂d' (min_le_right _ _)), hy1]
    exact Prod.ext hy_eq (Prod.mk.inj hp_eq).2

/-- Local regularity & global injectivity of `g.extMap` on `SphereS2 × closedBall 0 (1 + ε)`
extended from `SphereS2 × ClosedD2` via compactness + `dual_regular` + `Injective g.framing`. -/
theorem altCross_dual_extMap_thick_regular_inj
    {K' : Set M} (g : CInfFramedSphere M K')
    (hReg : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g.framing (x, v)) ∘ sphereLocalFramedMap4D g x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    (hInj : Function.Injective g.framing) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ (x : SphereS2) (v : Euc2), ‖v‖ ≤ 1 + ε →
        Function.Bijective
          (fderiv ℝ (chartAt Euc4 (g.extMap (x.1, v)) ∘ sphereLocalFramedMap4D g x)
            (euc2ProdToEuc4 (sphereLocalCoord4D x, v)))) ∧
      (∀ (s₁ s₂ : SphereS2) (v₁ v₂ : Euc2), ‖v₁‖ ≤ 1 + ε → ‖v₂‖ ≤ 1 + ε →
        g.extMap (s₁.1, v₁) = g.extMap (s₂.1, v₂) → s₁ = s₂ ∧ v₁ = v₂) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  choose δ hδ_pos hδ_reg hδ_inj using altCross_dual_extMap_local_reg_inj g hReg
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun p : SphereS2 × ClosedD2 => Metric.ball p (δ p / 2))
    (fun _ => Metric.isOpen_ball)
    (fun p _ => mem_iUnion.mpr ⟨p, Metric.mem_ball_self (half_pos (hδ_pos p))⟩)
  have ht_ne : t.Nonempty := by
    let p₀ : SphereS2 × ClosedD2 := (northPoleS2, ⟨0, mem_closedBall_self zero_le_one⟩)
    rcases mem_iUnion₂.mp (ht_cov (mem_univ p₀)) with ⟨p, hpt, _⟩; exact ⟨p, hpt⟩
  let r_loc : ℝ := t.inf' ht_ne (fun p => δ p / 2)
  have hr_loc_pos : 0 < r_loc := (Finset.lt_inf'_iff ht_ne).mpr fun p _ => half_pos (hδ_pos p)
  have hReg_thick : ∀ (x : SphereS2) (v : Euc2), ‖v‖ ≤ 1 + r_loc / 2 →
      Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g.extMap (x.1, v)) ∘ sphereLocalFramedMap4D g x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v))) := by
    intro x v hv
    let v_cl : ClosedD2 := if h1 : ‖v‖ ≤ 1 then ⟨v, mem_closedBall_zero_iff.mpr h1⟩
      else ⟨‖v‖⁻¹ • v, mem_closedBall_zero_iff.mpr (by
        have hpos : 0 < ‖v‖ := by linarith [not_le.mp h1]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])⟩
    have hv_dist : dist v v_cl.1 ≤ r_loc / 2 := by
      dsimp only [v_cl]; split_ifs with h1
      · rw [dist_self]; positivity
      · have hpos : 0 < ‖v‖ := by linarith [not_le.mp h1]
        rw [dist_eq_norm, show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by rw [sub_smul, one_smul],
          norm_smul, Real.norm_eq_abs]
        have hnn : 0 ≤ 1 - ‖v‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (le_of_not_ge h1))
        rw [abs_of_nonneg hnn, sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']; linarith
    rcases mem_iUnion₂.mp (ht_cov (mem_univ (x, v_cl))) with ⟨p, hpt, hmem⟩
    have hle : r_loc ≤ δ p / 2 := Finset.inf'_le _ hpt
    have hball := max_lt_iff.mp (by simpa [Metric.mem_ball, Prod.dist_eq] using hmem)
    have hdx : dist x p.1 < δ p := lt_of_lt_of_le hball.1 (half_le_self (hδ_pos p).le)
    have hdv_cl : dist v_cl.1 p.2.1 < δ p / 2 := by
      have h2 := hball.2; rwa [Subtype.dist_eq] at h2
    exact hδ_reg p x v hdx (by linarith [dist_triangle v v_cl.1 p.2.1])
  have hGlob_inj : ∃ ε : ℝ, 0 < ε ∧ ε ≤ r_loc / 2 ∧
      ∀ (s₁ s₂ : SphereS2) (v₁ v₂ : Euc2), ‖v₁‖ ≤ 1 + ε → ‖v₂‖ ≤ 1 + ε →
        g.extMap (s₁.1, v₁) = g.extMap (s₂.1, v₂) → s₁ = s₂ ∧ v₁ = v₂ := by
    by_contra hno; push Not at hno
    have hseq_ex : ∀ n : ℕ, ∃ q₁ q₂ : Euc3 × Euc2,
        q₁.1 ∈ SphereS2 ∧ ‖q₁.2‖ ≤ 1 + (r_loc / 2) / ((n : ℝ) + (1 : ℕ)) ∧
        q₂.1 ∈ SphereS2 ∧ ‖q₂.2‖ ≤ 1 + (r_loc / 2) / ((n : ℝ) + (1 : ℕ)) ∧
        g.extMap q₁ = g.extMap q₂ ∧ q₁ ≠ q₂ := fun n => by
      have hε_pos : 0 < (r_loc / 2) / ((n : ℝ) + (1 : ℕ)) := by positivity
      have hε_le : (r_loc / 2) / ((n : ℝ) + (1 : ℕ)) ≤ r_loc / 2 :=
        div_le_self (by positivity) (by simp)
      obtain ⟨s₁, s₂, v₁, v₂, hv₁, hv₂, hEq, hne⟩ := hno ((r_loc / 2) / ((n : ℝ) + (1 : ℕ))) hε_pos hε_le
      refine ⟨(s₁.1, v₁), (s₂.1, v₂), s₁.2, hv₁, s₂.2, hv₂, hEq, ?_⟩
      intro hpeq
      exact hne (Subtype.ext (Prod.mk.inj hpeq).1) (Prod.mk.inj hpeq).2
    choose q₁ q₂ hq1S hq1n hq2S hq2n hqEq hqNe using hseq_ex
    let K_big : Set (Euc3 × Euc2) := SphereS2 ×ˢ Metric.closedBall 0 (1 + r_loc / 2)
    have hKbig_cpt : IsCompact (K_big ×ˢ K_big) :=
      ((isCompact_sphere (0 : Euc3) 1).prod (isCompact_closedBall _ _)).prod
        ((isCompact_sphere (0 : Euc3) 1).prod (isCompact_closedBall _ _))
    have hmem_K : ∀ n : ℕ, (q₁ n, q₂ n) ∈ K_big ×ˢ K_big := fun n => by
      have hle : (r_loc / 2) / ((n : ℝ) + (1 : ℕ)) ≤ r_loc / 2 :=
        div_le_self (by positivity) (by simp)
      exact ⟨⟨hq1S n, mem_closedBall_zero_iff.mpr ((hq1n n).trans (by linarith))⟩,
        ⟨hq2S n, mem_closedBall_zero_iff.mpr ((hq2n n).trans (by linarith))⟩⟩
    obtain ⟨⟨a, b⟩, ⟨⟨haS, _⟩, ⟨hbS, _⟩⟩, φ, hφ_mono, hφ_lim⟩ := hKbig_cpt.tendsto_subseq hmem_K
    have hlim_r : Tendsto (fun k => 1 + (r_loc / 2) / ((φ k : ℝ) + (1 : ℕ))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        ((altCross_tendsto_div_add_nat (r_loc / 2) 1).comp hφ_mono.tendsto_atTop)
    have ha_norm : ‖a.2‖ ≤ 1 :=
      le_of_tendsto_of_tendsto
        (continuous_norm.continuousAt.tendsto.comp ((continuous_snd.comp continuous_fst).continuousAt.tendsto.comp hφ_lim))
        hlim_r (Eventually.of_forall fun k => hq1n (φ k))
    have hb_norm : ‖b.2‖ ≤ 1 :=
      le_of_tendsto_of_tendsto
        (continuous_norm.continuousAt.tendsto.comp ((continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_lim))
        hlim_r (Eventually.of_forall fun k => hq2n (φ k))
    have hab_eq : g.extMap a = g.extMap b := tendsto_nhds_unique
      (g.contMDiff_extMap.continuous.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hφ_lim))
      ((g.contMDiff_extMap.continuous.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hφ_lim)).congr
        fun k => (hqEq (φ k)).symm)
    have ha_eq_b : a = b := by
      let pa : SphereS2 × ClosedD2 := (⟨a.1, haS⟩, ⟨a.2, mem_closedBall_zero_iff.mpr ha_norm⟩)
      let pb : SphereS2 × ClosedD2 := (⟨b.1, hbS⟩, ⟨b.2, mem_closedBall_zero_iff.mpr hb_norm⟩)
      have hfr : g.framing pa = g.framing pb := by
        rw [← g.extMap_eq pa.1 pa.2, ← g.extMap_eq pb.1 pb.2]; exact hab_eq
      have hpeq := hInj hfr
      exact Prod.ext (congrArg (fun p : SphereS2 × ClosedD2 => p.1.1) hpeq)
        (congrArg (fun p : SphereS2 × ClosedD2 => p.2.1) hpeq)
    subst ha_eq_b
    let pa : SphereS2 × ClosedD2 := (⟨a.1, haS⟩, ⟨a.2, mem_closedBall_zero_iff.mpr ha_norm⟩)
    have h1_lim : Tendsto (fun k => q₁ (φ k)) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hφ_lim
    have h2_lim : Tendsto (fun k => q₂ (φ k)) atTop (𝓝 a) := continuous_snd.continuousAt.tendsto.comp hφ_lim
    have hev1 : ∀ᶠ k in atTop, dist (q₁ (φ k)).1 a.1 < δ pa ∧ dist (q₁ (φ k)).2 a.2 < δ pa :=
      ((continuous_fst.continuousAt.tendsto.comp h1_lim).eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ_pos pa)))).and
        ((continuous_snd.continuousAt.tendsto.comp h1_lim).eventually
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ_pos pa))))
    have hev2 : ∀ᶠ k in atTop, dist (q₂ (φ k)).1 a.1 < δ pa ∧ dist (q₂ (φ k)).2 a.2 < δ pa :=
      ((continuous_fst.continuousAt.tendsto.comp h2_lim).eventually
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ_pos pa)))).and
        ((continuous_snd.continuousAt.tendsto.comp h2_lim).eventually
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ_pos pa))))
    obtain ⟨k, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := (hev1.and hev2).exists
    exact hqNe (φ k) (hδ_inj pa ⟨hq1S (φ k), h1a, h1b⟩ ⟨hq2S (φ k), h2a, h2b⟩ (hqEq (φ k)))
  obtain ⟨ε, hε_pos, hε_le, hε_inj⟩ := hGlob_inj
  exact ⟨ε, hε_pos, fun x v hv => hReg_thick x v (hv.trans (add_le_add le_rfl hε_le)), hε_inj⟩

end ExteriorDualThickReg

section ExteriorDualFactory

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P δ_out η_fill}
  {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-! ## Part 3 — Pairwise-Disjoint Exterior Parallel Embedded Dual Sphere Factory -/

/-- Helper: small exterior normal pushoffs `s ↦ (Q.dual k).extMap (s.1, (1 + t) • torusBaseE0)`
(`0 < t < ε_hit`) each have a unique transverse intersection `(s_h, p_h)` with
`(G_W k).stage1.toThickened.coreSurface` inside `strictRootPuncturedBase`. -/
private theorem altCross_exterior_hit_stability
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ) :
    ∃ ε_hit : ℝ, 0 < ε_hit ∧
      ∀ (t : ℝ), 0 < t → t < ε_hit →
        ∃ (s_h : SphereS2) (p_h : Euc2),
          p_h ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus ∧
          (Q.dual k).extMap (s_h.1, (1 + t) • torusBaseE0) =
            (G_W k).stage1.baseMap (euc2ProdToEuc4 (p_h, 0)) ∧
          (∀ s : SphereS2, (Q.dual k).extMap (s.1, (1 + t) • torusBaseE0) ∈
            (G_W k).stage1.toThickened.coreSurface → s = s_h) ∧
          manifoldTransverseSign4D P.orient
            (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)))
            (fun u : Euc2 => (Q.dual k).extMap (sphereLocalParam4D s_h u, (1 + t) • torusBaseE0))
            p_h (sphereLocalCoord4D s_h) ≠ 0 := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let g := Q.dual k
  let S := (G_W k).stage1
  let s₀ := Q.hitSphere k
  let p_e0 : Euc2 := Q.hitBase k + Q.patchRadius k • torusBaseE0
  obtain ⟨hp0_strict, hHit0, hUniq0, hSign0⟩ := altCross_dual_unique_and_transverse_at_e0 Q k
  have hBase_open_strict : IsOpen (strictRootPuncturedBase S.toThickened.genus) := by
    have hEq : strictRootPuncturedBase S.toThickened.genus =
        Metric.ball (0 : Euc2) 1 ∩ ⋂ j : Fin S.toThickened.genus,
          {u : Euc2 | punctureRadius S.toThickened.genus < ‖u - punctureCenter S.toThickened.genus j‖} := by
      ext u; simp [strictRootPuncturedBase]
    rw [hEq]
    exact Metric.isOpen_ball.inter (isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨r_st0, hr_st0_pos, hr_st0_sub⟩ := Metric.isOpen_iff.mp hBase_open_strict p_e0 hp0_strict
  let sc : Euc2 → ℝ := fun u => (r_st0 / 2) / Real.sqrt (1 + ‖u‖ ^ 2)
  have hsc_cd : ContDiff ℝ ∞ sc := by
    have hpos : ∀ u : Euc2, (1 : ℝ) + ‖u‖ ^ 2 ≠ 0 := fun u => by positivity
    have hnsq : ContDiff ℝ ∞ (fun u : Euc2 => (1 : ℝ) + ‖u‖ ^ 2) := by
      have heq : (fun u : Euc2 => (1 : ℝ) + ‖u‖ ^ 2) = fun u : Euc2 => 1 + (u 0 ^ 2 + u 1 ^ 2) := by
        funext u; rw [euc2_norm_sq_expand]
      rw [heq]
      exact contDiff_const.add
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
         ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
    have hrt : ContDiff ℝ ∞ (fun u : Euc2 => Real.sqrt (1 + ‖u‖ ^ 2)) := hnsq.sqrt hpos
    exact contDiff_const.div hrt fun u => (Real.sqrt_pos.mpr (by positivity)).ne'
  let clampBase : Euc2 → Euc2 := fun u => p_e0 + sc u • u
  have hclamp_cd : ContDiff ℝ ∞ clampBase := contDiff_const.add (hsc_cd.smul contDiff_id)
  have hclamp_strict : ∀ u : Euc2, clampBase u ∈ strictRootPuncturedBase S.toThickened.genus := fun u => by
    apply hr_st0_sub; rw [Metric.mem_ball, dist_eq_norm]
    change ‖p_e0 + ((r_st0 / 2) / Real.sqrt (1 + ‖u‖ ^ 2)) • u - p_e0‖ < r_st0
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have hden : 0 < Real.sqrt (1 + ‖u‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_of_pos (div_pos (half_pos hr_st0_pos) hden), div_mul_eq_mul_div]
    have hlt : ‖u‖ < Real.sqrt (1 + ‖u‖ ^ 2) := (Real.lt_sqrt (norm_nonneg u)).mpr (by linarith)
    calc (r_st0 / 2) * ‖u‖ / Real.sqrt (1 + ‖u‖ ^ 2)
        < (r_st0 / 2) * Real.sqrt (1 + ‖u‖ ^ 2) / Real.sqrt (1 + ‖u‖ ^ 2) :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (half_pos hr_st0_pos)) hden
      _ = r_st0 / 2 := mul_div_cancel_right₀ _ hden.ne'
      _ < r_st0 := half_lt_self hr_st0_pos
  have hclamp_zero : clampBase 0 = p_e0 := by simp [clampBase]
  have hclamp_fd0 : HasFDerivAt clampBase ((r_st0 / 2) • ContinuousLinearMap.id ℝ Euc2) 0 := by
    have hsm := ((hsc_cd.differentiable (by simp)) 0).hasFDerivAt.smul
      (hasFDerivAt_id (𝕜 := ℝ) (E := Euc2) 0)
    have hadd := (hasFDerivAt_const (𝕜 := ℝ) (E := Euc2) (F := Euc2) p_e0 0).add hsm
    refine hadd.congr_fderiv ?_; ext w; simp [sc]
  let F_b : Euc4 → M := fun z => S.baseMap (euc2ProdToEuc4 (clampBase (euc4ToEuc2Prod z).1, 0))
  have hFb_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_b := fun z => by
    have hst := hclamp_strict (euc4ToEuc2Prod z).1
    have hdom : euc2ProdToEuc4 (clampBase (euc4ToEuc2Prod z).1, 0) ∈ S.baseOpenDom :=
      S.base_subset_dom ⟨(⟨_, mem_closedBall_zero_iff.mpr hst.1.le⟩,
        ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hst.2 j).le, rfl⟩
    exact (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hdom)).comp z
      (contDiff_euc2ProdToEuc4.comp ((hclamp_cd.comp euc4FstCLM.contDiff).prodMk contDiff_const)).contMDiff.contMDiffAt
  let F_g : Euc4 → M := fun z =>
    g.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod z).1, torusBaseE0 + (euc4ToEuc2Prod z).2)
  have hFg_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_g :=
    g.contMDiff_extMap.comp (((altCross_sphereLocalParam_cd s₀).comp euc4FstCLM.contDiff).prodMk
      (contDiff_const.add euc4SndCLM.contDiff)).contMDiff
  have hEq_bg : F_b (euc2ProdToEuc4 (0, 0)) = F_g (euc2ProdToEuc4 (sphereLocalCoord4D s₀, 0)) := by
    change S.baseMap (euc2ProdToEuc4 (clampBase (euc4ToEuc2Prod _).1, 0)) =
      g.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod _).1, torusBaseE0 + (euc4ToEuc2Prod _).2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hclamp_zero,
      altCross_sphereLocalParam_atCoord s₀, add_zero]
    exact hHit0.symm
  have hSign_bg : manifoldTransverseSign4D P.orient
      (fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0)))
      (fun u : Euc2 => F_g (euc2ProdToEuc4 (u, 0))) 0 (sphereLocalCoord4D s₀) ≠ 0 := by
    rw [show (fun u : Euc2 => F_g (euc2ProdToEuc4 (u, 0))) =
          fun u : Euc2 => g.extMap (sphereLocalParam4D s₀ u, torusBaseE0) by
          funext u; simp [F_g, euc4ToEuc2Prod_euc2ProdToEuc4],
        show (fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0))) =
          (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) ∘ clampBase by
          funext u; simp [F_b, euc4ToEuc2Prod_euc2ProdToEuc4]]
    have hBase_diff : DifferentiableAt ℝ (chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p_e0, 0))) ∘
        fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) p_e0 := by
      have hdom : euc2ProdToEuc4 (p_e0, 0) ∈ S.baseOpenDom :=
        S.base_subset_dom ⟨(⟨p_e0, mem_closedBall_zero_iff.mpr hp0_strict.1.le⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), fun j => (hp0_strict.2 j).le, rfl⟩
      have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0))) p_e0 :=
        (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hdom)).comp p_e0
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p_e0, 0)))) (S.baseMap (euc2ProdToEuc4 (p_e0, 0))) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (S.baseMap (euc2ProdToEuc4 (p_e0, 0)))).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp p_e0 h1)).differentiableAt (by simp)
    have hdet_pos : 0 < LinearMap.det (fderiv ℝ clampBase 0).toLinearMap := by
      rw [hclamp_fd0.fderiv]
      change 0 < LinearMap.det ((r_st0 / 2) • LinearMap.id (R := ℝ) (M := Euc2))
      rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      exact pow_pos (half_pos hr_st0_pos) 2
    rw [manifoldTransverseSign4D_comp_diffeo_left P.orient (hclamp_zero.symm ▸ hBase_diff)
      hclamp_fd0.differentiableAt hdet_pos.ne', hclamp_zero]
    exact mul_ne_zero (by split_ifs <;> norm_num) hSign0
  obtain ⟨ρ_st, ε_st, hρ_st0, hε_st0, hstab⟩ :=
    local_manifold_transverse_stability_normal_pert P.orient P.orient.chartSign_locallyConstant
      hFb_sm hFg_sm hEq_bg hSign_bg
  have hcs0_cont : ContinuousAt (altCross_sphereLocalCoordMap s₀) s₀.1 :=
    (altCross_sphereLocalCoordMap_contDiffAt s₀ (by simp)).continuousAt
  obtain ⟨η_s0, hη_s0_pos, hη_s0_sub⟩ := Metric.mem_nhds_iff.mp
    (hcs0_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ_st0)))
  let η_s : ℝ := min η_s0 (1 / 2)
  have hη_s_pos : 0 < η_s := lt_min hη_s0_pos (by norm_num)
  let K_far : Set SphereS2 := (Metric.ball s₀ η_s)ᶜ
  have hKfar_cpt : IsCompact K_far := Metric.isOpen_ball.isClosed_compl.isCompact
  have hfar_open : IsOpen ((fun p : SphereS2 × Euc2 => g.extMap (p.1.1, torusBaseE0 + p.2)) ⁻¹'
      S.toThickened.coreSurfaceᶜ) :=
    S.toThickened.isCompact_coreSurface.isClosed.isOpen_compl.preimage
      (g.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.add continuous_snd)))
  obtain ⟨ε_far, hε_far0, hε_far_sub⟩ :=
    (hKfar_cpt.prod (isCompact_singleton (x := (0 : Euc2)))).exists_thickening_subset_open hfar_open
      (by rintro ⟨s, w⟩ ⟨hs, hw⟩
          change w ∈ ({0} : Set Euc2) at hw; rw [mem_singleton_iff.mp hw]
          change g.extMap (s.1, torusBaseE0 + 0) ∉ S.toThickened.coreSurface; rw [add_zero]
          intro hm; exact hs ((hUniq0 s hm) ▸ Metric.mem_ball_self hη_s_pos))
  let r_cl : ℝ := (r_st0 / 2) * (ρ_st / Real.sqrt (1 + ρ_st ^ 2)) / 2
  have hr_cl_pos : 0 < r_cl := by
    have hsq : 0 < Real.sqrt (1 + ρ_st ^ 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [r_cl]; positivity
  have hclamp_surj : ∀ p : Euc2, ‖p - p_e0‖ < r_cl →
      ∃ u ∈ Metric.ball (0 : Euc2) ρ_st, clampBase u = p := fun p hp => by
    let y : Euc2 := (r_st0 / 2)⁻¹ • (p - p_e0)
    have hy_lt : ‖y‖ < ρ_st / Real.sqrt (1 + ρ_st ^ 2) := by
      dsimp only [y]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hr_st0_pos)]
      have h1 : ‖p - p_e0‖ < (r_st0 / 2) * (ρ_st / Real.sqrt (1 + ρ_st ^ 2)) := by
        have hpos_rcl : 0 < (r_st0 / 2) * (ρ_st / Real.sqrt (1 + ρ_st ^ 2)) / 2 := hr_cl_pos
        dsimp only [r_cl] at hp; linarith
      calc (r_st0 / 2)⁻¹ * ‖p - p_e0‖
          < (r_st0 / 2)⁻¹ * ((r_st0 / 2) * (ρ_st / Real.sqrt (1 + ρ_st ^ 2))) :=
            mul_lt_mul_of_pos_left h1 (inv_pos.mpr (half_pos hr_st0_pos))
        _ = ρ_st / Real.sqrt (1 + ρ_st ^ 2) := inv_mul_cancel_left₀ (half_pos hr_st0_pos).ne' _
    have hy_sq_lt1 : ‖y‖ ^ 2 < 1 := by
      have hden_pos : 0 < Real.sqrt (1 + ρ_st ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have h1 : ρ_st / Real.sqrt (1 + ρ_st ^ 2) < 1 :=
        (div_lt_one hden_pos).mpr ((Real.lt_sqrt hρ_st0.le).mpr (by linarith))
      nlinarith [norm_nonneg y, hy_lt.trans h1]
    have hden_y : 0 < 1 - ‖y‖ ^ 2 := by linarith
    let u : Euc2 := (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ • y
    have hu_sq : 1 + ‖u‖ ^ 2 = (1 - ‖y‖ ^ 2)⁻¹ := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hden_y),
        mul_pow, inv_pow, Real.sq_sqrt hden_y.le]
      field_simp [hden_y.ne']; ring
    have hu_lt : ‖u‖ < ρ_st := by
      have hsq_u : ‖u‖ ^ 2 < ρ_st ^ 2 := by
        have h1 : ‖y‖ ^ 2 < ρ_st ^ 2 / (1 + ρ_st ^ 2) := by
          have := pow_lt_pow_left₀ hy_lt (norm_nonneg y) (by norm_num : 2 ≠ 0)
          rwa [div_pow, Real.sq_sqrt (by positivity)] at this
        have h2 : ‖y‖ ^ 2 * (1 + ρ_st ^ 2) < ρ_st ^ 2 := (lt_div_iff₀ (by positivity)).mp h1
        have h4 : ‖u‖ ^ 2 = ‖y‖ ^ 2 / (1 - ‖y‖ ^ 2) := by
          dsimp only [u]
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (Real.sqrt_pos.mpr hden_y),
            mul_pow, inv_pow, Real.sq_sqrt hden_y.le, div_eq_inv_mul]
        rw [h4, div_lt_iff₀ hden_y]; linarith
      nlinarith [norm_nonneg u, hρ_st0]
    refine ⟨u, mem_ball_zero_iff.mpr hu_lt, ?_⟩
    dsimp only [clampBase, sc]
    rw [hu_sq, Real.sqrt_inv, div_inv_eq_mul]
    have hsm : ((r_st0 / 2) * Real.sqrt (1 - ‖y‖ ^ 2)) • u = p - p_e0 := by
      dsimp only [u, y]; rw [smul_smul, smul_smul]
      have hrt_ne : Real.sqrt (1 - ‖y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hden_y).ne'
      rw [show (r_st0 / 2) * Real.sqrt (1 - ‖y‖ ^ 2) * (Real.sqrt (1 - ‖y‖ ^ 2))⁻¹ * (r_st0 / 2)⁻¹ = 1 by
        field_simp [hrt_ne, (half_pos hr_st0_pos).ne'], one_smul]
    rw [hsm, add_sub_cancel]
  let B_core_far : Set StandardHandle :=
    puncturedDiscBase S.toThickened.genus S.genus_pos ∩
      {q : StandardHandle | (q.2 : Euc2) = 0 ∧ r_cl ≤ ‖(q.1 : Euc2) - p_e0‖}
  have hBfar_cpt : IsCompact B_core_far := by
    have h1 : IsClosed (puncturedDiscBase S.toThickened.genus S.genus_pos) := by
      rw [show puncturedDiscBase S.toThickened.genus S.genus_pos =
          ⋂ j : Fin S.toThickened.genus,
            {q : StandardHandle | punctureRadius S.toThickened.genus ≤
              ‖(q.1 : Euc2) - punctureCenter S.toThickened.genus j‖} by ext q; simp [puncturedDiscBase]]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    have h2 : IsClosed {q : StandardHandle | (q.2 : Euc2) = 0 ∧ r_cl ≤ ‖(q.1 : Euc2) - p_e0‖} :=
      (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).inter
        (isClosed_le continuous_const (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm))
    exact (h1.inter h2).isCompact
  let K_core_far : Set M :=
    (S.baseMap '' (handleToEuc4 '' B_core_far)) ∪
    (⋃ h : Fin S.toThickened.genus, S.torusMap h '' modelPuncturedTorusCore)
  have hKcore_far_cl : IsClosed K_core_far := by
    have hc1 : IsCompact (S.baseMap '' (handleToEuc4 '' B_core_far)) :=
      (hBfar_cpt.image isEmbedding_handleToEuc4.continuous).image_of_continuousOn
        (S.contMDiffOn_baseMap.continuousOn.mono fun _ ⟨q, hq, hr⟩ => S.base_subset_dom ⟨q, hq.1, hr⟩)
    have hc2 : IsCompact (⋃ h : Fin S.toThickened.genus, S.torusMap h '' modelPuncturedTorusCore) :=
      isCompact_iUnion fun h => altCross_isCompact_modelPuncturedTorusCore.image_of_continuousOn
        (S.contMDiffOn_torusMap h |>.continuousOn.mono fun _ ⟨q, hq, hr⟩ =>
          S.torus_subset_dom h ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, hr⟩)
    exact (hc1.union hc2).isClosed
  have hKcore_far_disj0 : ∀ s : SphereS2, g.extMap (s.1, torusBaseE0) ∉ K_core_far := fun s hm => by
    have hInCore : g.extMap (s.1, torusBaseE0) ∈ S.toThickened.coreSurface := by
      rw [S.coreSurface_eq]
      rcases hm with ⟨_, ⟨q, hq, rfl⟩, hEq⟩ | htor
      · exact Or.inl ⟨handleToEuc4 q, ⟨q, ⟨hq.1, hq.2.1⟩, rfl⟩, hEq⟩
      · exact Or.inr htor
    rw [hUniq0 s hInCore, hHit0] at hm
    let sh0 : StandardHandle := (⟨p_e0, mem_closedBall_zero_iff.mpr hp0_strict.1.le⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
    rcases hm with ⟨_, ⟨q, hq, rfl⟩, hEq⟩ | htor
    · have hq1 : (q.1 : Euc2) = p_e0 := congrArg (fun a : StandardHandle => (a.1 : Euc2))
        (isEmbedding_handleToEuc4.injective (S.injOn_base ⟨q, hq.1, rfl⟩ ⟨sh0, fun j => (hp0_strict.2 j).le, rfl⟩ hEq))
      have hge := hq.2.2; rw [hq1, sub_self, norm_zero] at hge; linarith
    · rcases mem_iUnion.mp htor with ⟨h, _, ⟨q, hq, rfl⟩, hEq⟩
      have hmem_inter : S.baseMap (euc2ProdToEuc4 (p_e0, 0)) ∈
          (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
          (S.torusMap h '' modelPuncturedTorus4D) :=
        ⟨⟨handleToEuc4 sh0, ⟨sh0, fun j => (hp0_strict.2 j).le, rfl⟩, rfl⟩,
         ⟨torusThickMap q.1.1 q.2.1 0, ⟨(q, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hq, mem_univ _⟩, rfl⟩, hEq⟩⟩
      rw [S.base_inter_torus h] at hmem_inter
      rcases hmem_inter with ⟨_, ⟨p', hp', rfl⟩, hEq'⟩
      have hp1 : (p'.1 : Euc2) = p_e0 := congrArg (fun a : StandardHandle => (a.1 : Euc2))
        (isEmbedding_handleToEuc4.injective (S.injOn_base ⟨p', punctureSeam_subset_puncturedDiscBase S.genus_pos h hp', rfl⟩
          ⟨sh0, fun j => (hp0_strict.2 j).le, rfl⟩ hEq'))
      linarith [hp0_strict.2 h, show ‖p_e0 - punctureCenter S.toThickened.genus h‖ = punctureRadius S.toThickened.genus by rw [← hp1]; exact hp']
  have hcore_far_open : IsOpen ((fun p : SphereS2 × Euc2 => g.extMap (p.1.1, torusBaseE0 + p.2)) ⁻¹'
      K_core_farᶜ) :=
    hKcore_far_cl.isOpen_compl.preimage
      (g.contMDiff_extMap.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.add continuous_snd)))
  obtain ⟨ε_core, hε_core0, hε_core_sub⟩ :=
    (isCompact_univ.prod (isCompact_singleton (x := (0 : Euc2)))).exists_thickening_subset_open hcore_far_open
      (by rintro ⟨s, w⟩ ⟨_, hw⟩
          change w ∈ ({0} : Set Euc2) at hw; rw [mem_singleton_iff.mp hw]
          change g.extMap (s.1, torusBaseE0 + 0) ∉ K_core_far; rw [add_zero]
          exact hKcore_far_disj0 s)
  refine ⟨min ε_st (min ε_far ε_core), lt_min hε_st0 (lt_min hε_far0 hε_core0), fun t ht0 ht_lt => ?_⟩
  have ht_norm : ‖t • torusBaseE0‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, altCross_norm_baseE0, mul_one]
  have ht_st : ‖t • torusBaseE0‖ < ε_st := ht_norm.symm ▸ (ht_lt.trans_le (min_le_left _ _))
  have ht_far : ‖t • torusBaseE0‖ < ε_far := ht_norm.symm ▸ (ht_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_core : ‖t • torusBaseE0‖ < ε_core := ht_norm.symm ▸ (ht_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hw_split : (1 + t) • torusBaseE0 = torusBaseE0 + t • torusBaseE0 := by rw [add_smul, one_smul]
  obtain ⟨uv, huv1, huv2, huv_Eq, huv_sgn, huv_uniq⟩ :=
    hstab (fun _ => 0) (fun _ => t • torusBaseE0) contDiff_const contDiff_const
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; simp [hε_st0])
      (fun _ _ => by rw [fderiv_const_apply, norm_zero]; exact ⟨ht_st, hε_st0⟩)
  let s_h : SphereS2 := ⟨sphereLocalParam4D s₀ uv.2, altCross_sphereLocalParam_mem_S2 s₀ uv.2⟩
  let p_h : Euc2 := clampBase uv.1
  have hEq_hit : g.extMap (s_h.1, (1 + t) • torusBaseE0) = S.baseMap (euc2ProdToEuc4 (p_h, 0)) := by
    rw [hw_split]
    have h1 : F_b (euc2ProdToEuc4 (uv.1, 0)) = S.baseMap (euc2ProdToEuc4 (p_h, 0)) := by
      simp [F_b, p_h, euc4ToEuc2Prod_euc2ProdToEuc4]
    have h2 : F_g (euc2ProdToEuc4 (uv.2, t • torusBaseE0)) = g.extMap (s_h.1, torusBaseE0 + t • torusBaseE0) := by
      simp [F_g, s_h, euc4ToEuc2Prod_euc2ProdToEuc4]
    exact h2.symm.trans (huv_Eq.symm.trans h1)
  have hUniq_hit : ∀ s : SphereS2, g.extMap (s.1, (1 + t) • torusBaseE0) ∈ S.toThickened.coreSurface → s = s_h := by
    intro s hs; rw [hw_split] at hs
    have hs_near : s ∈ Metric.ball s₀ η_s := by
      by_contra hfar
      refine hε_far_sub (a := (s, t • torusBaseE0)) ?_ hs
      rw [Metric.mem_thickening_iff]
      refine ⟨(s, 0), ⟨hfar, mem_singleton 0⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simp [hε_far0], by simpa [dist_eq_norm] using ht_far⟩
    have hnot_cfar : g.extMap (s.1, torusBaseE0 + t • torusBaseE0) ∉ K_core_far := by
      refine hε_core_sub (a := (s, t • torusBaseE0)) ?_
      rw [Metric.mem_thickening_iff]
      refine ⟨(s, 0), ⟨mem_univ s, mem_singleton 0⟩, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simp [hε_core0], by simpa [dist_eq_norm] using ht_core⟩
    rw [S.coreSurface_eq] at hs
    rcases hs with ⟨_, ⟨q, hq, rfl⟩, hEq_q⟩ | htor
    · have hlt_cl : ‖(q.1 : Euc2) - p_e0‖ < r_cl := by
        by_contra hge
        exact hnot_cfar (Or.inl ⟨handleToEuc4 q, ⟨q, ⟨hq.1, hq.2, le_of_not_gt hge⟩, rfl⟩, hEq_q⟩)
      obtain ⟨u_b, hu_b, hcl_eq⟩ := hclamp_surj q.1.1 hlt_cl
      let u_s : Euc2 := altCross_sphereLocalCoordMap s₀ s.1
      have hds : dist s.1 s₀.1 < η_s := Subtype.dist_eq s s₀ ▸ Metric.mem_ball.mp hs_near
      have hu_s : u_s ∈ Metric.ball (sphereLocalCoord4D s₀) ρ_st :=
        hη_s0_sub (lt_of_lt_of_le hds (min_le_left _ _))
      have hpar_s : sphereLocalParam4D s₀ u_s = s.1 :=
        altCross_sphereLocalParam_coord_rightInv s₀ s.2 (lt_of_lt_of_le hds (min_le_right _ _))
      have hFb_eq_Fg : F_b (euc2ProdToEuc4 (u_b, 0)) = F_g (euc2ProdToEuc4 (u_s, t • torusBaseE0)) := by
        change S.baseMap (euc2ProdToEuc4 (clampBase (euc4ToEuc2Prod _).1, 0)) =
          g.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod _).1, torusBaseE0 + (euc4ToEuc2Prod _).2)
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hcl_eq, hpar_s]
        have hq_euc : handleToEuc4 q = euc2ProdToEuc4 (q.1.1, 0) := by
          change euc2ProdToEuc4 (q.1.1, q.2.1) = _; rw [hq.2]
        rw [← hq_euc]; exact hEq_q
      have heq_pair := huv_uniq (u_b, u_s) (Metric.ball_subset_closedBall hu_b)
        (Metric.ball_subset_closedBall hu_s) hFb_eq_Fg
      have hus_eq : u_s = uv.2 := congrArg Prod.snd heq_pair
      exact Subtype.ext (by rw [← hpar_s, hus_eq])
    · exact False.elim (hnot_cfar (Or.inr htor))
  have hTr_sign : manifoldTransverseSign4D P.orient
      (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0)))
      (fun u : Euc2 => g.extMap (sphereLocalParam4D s_h u, (1 + t) • torusBaseE0))
      p_h (sphereLocalCoord4D s_h) ≠ 0 := by
    let pt := g.extMap (s_h.1, (1 + t) • torusBaseE0)
    let ch := chartAt Euc4 pt
    have hnonzero : manifoldTransverseSign4D P.orient
        (fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0)))
        (fun u : Euc2 => F_g (euc2ProdToEuc4 (u, t • torusBaseE0))) uv.1 uv.2 ≠ 0 := by
      rw [huv_sgn]; exact hSign_bg
    have hTop : LinearMap.range (fderiv ℝ (ch ∘ fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0))) uv.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (ch ∘ fun u : Euc2 => F_g (euc2ProdToEuc4 (u, t • torusBaseE0))) uv.2).toLinearMap = ⊤ := by
      have hEq_f : F_b (euc2ProdToEuc4 (uv.1, 0)) = pt := by
        dsimp only [pt, F_b]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hEq_hit.symm
      unfold manifoldTransverseSign4D transverseSign at hnonzero
      dsimp only at hnonzero
      rw [hEq_f] at hnonzero
      set d := LinearMap.det (transverseDiffMap (by norm_num : 2 + 2 = 4)
        (ch ∘ fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0)))
        (ch ∘ fun u : Euc2 => F_g (euc2ProdToEuc4 (u, t • torusBaseE0))) uv.1 uv.2).toLinearMap
      have hd_ne : d ≠ 0 := fun hd0 => by
        apply hnonzero; rw [hd0]; simp
      exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num)
        (ch ∘ fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0)))
        (ch ∘ fun u : Euc2 => F_g (euc2ProdToEuc4 (u, t • torusBaseE0))) uv.1 uv.2).mp hd_ne
    let baseCore : Euc2 → M := fun u => S.baseMap (euc2ProdToEuc4 (u, 0))
    let sphCore : Euc2 → M := fun u => g.extMap (sphereLocalParam4D s_h u, (1 + t) • torusBaseE0)
    have hL_sub : LinearMap.range (fderiv ℝ (ch ∘ fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0))) uv.1).toLinearMap ≤
        LinearMap.range (fderiv ℝ (ch ∘ baseCore) p_h).toLinearMap := by
      have hBase_diff : DifferentiableAt ℝ (ch ∘ baseCore) p_h := by
        have hst := hclamp_strict uv.1
        have hdom : euc2ProdToEuc4 (p_h, 0) ∈ S.baseOpenDom :=
          S.base_subset_dom ⟨(⟨p_h, mem_closedBall_zero_iff.mpr hst.1.le⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), fun l => (hst.2 l).le, rfl⟩
        have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ baseCore p_h :=
          (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hdom)).comp p_h
            (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (baseCore p_h) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
            (ch.open_source.mem_nhds (by rw [show baseCore p_h = pt from hEq_hit.symm]; exact mem_chart_source Euc4 pt))
        exact (contMDiffAt_iff_contDiffAt.mp (h2.comp p_h h1)).differentiableAt (by simp)
      rw [show (ch ∘ fun u : Euc2 => F_b (euc2ProdToEuc4 (u, 0))) = (ch ∘ baseCore) ∘ clampBase by
            funext u; simp [F_b, baseCore, euc4ToEuc2Prod_euc2ProdToEuc4],
          fderiv_comp uv.1 hBase_diff ((hclamp_cd.differentiable (by simp)) uv.1)]
      exact LinearMap.range_comp_le_range _ _
    let ψ_r : Euc2 → Euc2 := fun u => altCross_sphereLocalCoordMap s_h (sphereLocalParam4D s₀ u)
    have hψr_at : ψ_r uv.2 = sphereLocalCoord4D s_h := rfl
    have hψr_cd : ContDiffAt ℝ ∞ ψ_r uv.2 :=
      (altCross_sphereLocalCoordMap_contDiffAt s_h (by change dist s_h.1 s_h.1 < 1 / 2; simp)).comp uv.2
        (altCross_sphereLocalParam_cd s₀).contDiffAt
    have hR_ev : (fun u : Euc2 => F_g (euc2ProdToEuc4 (u, t • torusBaseE0))) =ᶠ[𝓝 uv.2] sphCore ∘ ψ_r := by
      have hc := (altCross_sphereLocalParam_cd s₀).continuous.continuousAt (x := uv.2)
      filter_upwards [hc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))] with u hu
      change g.extMap (sphereLocalParam4D s₀ (euc4ToEuc2Prod _).1, torusBaseE0 + (euc4ToEuc2Prod _).2) =
        g.extMap (sphereLocalParam4D s_h (ψ_r u), (1 + t) • torusBaseE0)
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, hw_split,
        altCross_sphereLocalParam_coord_rightInv s_h (altCross_sphereLocalParam_mem_S2 s₀ u) hu]
    have hSph_diff : DifferentiableAt ℝ (ch ∘ sphCore) (sphereLocalCoord4D s_h) := by
      have h1 : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ sphCore :=
        g.contMDiff_extMap.comp ((altCross_sphereLocalParam_cd s_h).prodMk contDiff_const).contMDiff
      have hval : sphCore (sphereLocalCoord4D s_h) = pt := by
        dsimp only [sphCore]; rw [altCross_sphereLocalParam_atCoord s_h]
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch (sphCore (sphereLocalCoord4D s_h)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas pt)).contMDiffAt
          (ch.open_source.mem_nhds (by rw [hval]; exact mem_chart_source Euc4 pt))
      exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1.contMDiffAt)).differentiableAt (by simp)
    have hR_sub : LinearMap.range (fderiv ℝ (ch ∘ fun u : Euc2 => F_g (euc2ProdToEuc4 (u, t • torusBaseE0))) uv.2).toLinearMap ≤
        LinearMap.range (fderiv ℝ (ch ∘ sphCore) (sphereLocalCoord4D s_h)).toLinearMap := by
      rw [(hR_ev.fun_comp ch).fderiv_eq]
      change LinearMap.range (fderiv ℝ ((ch ∘ sphCore) ∘ ψ_r) uv.2).toLinearMap ≤ _
      rw [fderiv_comp uv.2 (hψr_at ▸ hSph_diff) (hψr_cd.differentiableAt (by simp)), hψr_at]
      exact LinearMap.range_comp_le_range _ _
    have hTr_goal : IsManifoldTransverseAt 4 baseCore sphCore p_h (sphereLocalCoord4D s_h) := fun _ => by
      change LinearMap.range (fderiv ℝ (chartAt Euc4 (baseCore p_h) ∘ baseCore) p_h).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (chartAt Euc4 (baseCore p_h) ∘ sphCore) (sphereLocalCoord4D s_h)).toLinearMap = ⊤
      rw [show baseCore p_h = pt from hEq_hit.symm]
      exact top_le_iff.mp (hTop.symm.le.trans (sup_le_sup hL_sub hR_sub))
    have hEq_at : baseCore p_h = sphCore (sphereLocalCoord4D s_h) := by
      dsimp only [sphCore]; rw [altCross_sphereLocalParam_atCoord s_h]; exact hEq_hit.symm
    have habs := v3_abs_sign_of_transverse P.orient hEq_at hTr_goal
    intro h0; rw [h0] at habs; norm_num at habs
  exact ⟨s_h, p_h, hclamp_strict uv.1, hEq_hit, hUniq_hit, hTr_sign⟩

/-- **Pairwise-Disjoint Exterior Parallel Dual Sphere Factory
(`altCross_exists_exteriorDualSphereFamily_4d`)**:
Whenever `Q.dual k` is embedded (`Injective (Q.dual k).framing`) and disjoint from foreign duals
`Q.dual l` (`l ≠ k`), constructs for ANY `m : ℕ` and ANY closed obstacle `Z_avoid` disjoint from
`range (Q.dual k).framing` a family of `m` **pairwise-disjoint, embedded, regular framed 2-spheres**
`g_ext : Fin m → CInfFramedSphere M OG.obstacleWExt` strictly **outside ALL `range (Q.dual l).framing`**
(including `l = k`!), strictly inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`, disjoint from `Z_avoid`,
all Stage-2 bodies of `G_W k`, and all foreign bodies `(G_W l).bodyCarrier` (`l ≠ k`), with each
`g_ext j` meeting `(G_W k).stage1.toThickened.coreSurface` uniquely & transversely in
`strictRootPuncturedBase`! -/
theorem altCross_exists_exteriorDualSphereFamily_4d
    (Q : P1BGeometricHandoffV3 OG N₀ G_W)
    (hGW_sub : ∀ l : OG.κ, (G_W l).toEmbeddedCappedGrope4D.carrier ⊆ N₀ l)
    (hlf : LocallyFinite N₀)
    (k : OG.κ)
    (hDual_inj : Function.Injective (Q.dual k).framing)
    (hDual_disj_other : ∀ l : OG.κ, l ≠ k →
      Disjoint (range (Q.dual k).framing) (range (Q.dual l).framing))
    {Z_avoid : Set M} (hZ_cl : IsClosed Z_avoid)
    (hZ_disj : Disjoint (range (Q.dual k).framing) Z_avoid)
    (m : ℕ) :
    ∃ (g_ext : Fin m → CInfFramedSphere M OG.obstacleWExt)
      (s_hit : Fin m → SphereS2) (p_hit : Fin m → Euc2),
      (∀ j, Function.Injective (g_ext j).framing) ∧
      Pairwise (fun i j : Fin m => Disjoint (range (g_ext i).framing) (range (g_ext j).framing)) ∧
      (∀ (j : Fin m) (l : OG.κ), Disjoint (range (g_ext j).framing) (range (Q.dual l).framing)) ∧
      (∀ j, range (g_ext j).framing ⊆ interior (N₀ k)) ∧
      (∀ j, Disjoint (range (g_ext j).framing) OG.obstacleWExt) ∧
      (∀ j, Disjoint (range (g_ext j).framing) Z_avoid) ∧
      (∀ (j : Fin m) (l : OG.κ), l ≠ k →
        Disjoint (range (g_ext j).framing) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ (j : Fin m) (h : Fin (G_W k).stage1.toThickened.genus),
        Disjoint (range (g_ext j).framing) ((G_W k).stage2A h).toThickened.thickening) ∧
      (∀ (j : Fin m) (h : Fin (G_W k).stage1.toThickened.genus),
        Disjoint (range (g_ext j).framing) ((G_W k).stage2B h).toThickened.thickening) ∧
      (∀ (j : Fin m) (x : SphereS2) (v : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((g_ext j).framing (x, v)) ∘ sphereLocalFramedMap4D (g_ext j) x)
          (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))) ∧
      (∀ j, p_hit j ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus) ∧
      (∀ j, (g_ext j).core (s_hit j) = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p_hit j, 0))) ∧
      (∀ (j : Fin m) (s : SphereS2),
        (g_ext j).core s ∈ (G_W k).stage1.toThickened.coreSurface → s = s_hit j) ∧
      (∀ j, manifoldTransverseSign4D P.orient
        (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u, 0)))
        (sphereLocalCoreMap4D (g_ext j) (s_hit j))
        (p_hit j) (sphereLocalCoord4D (s_hit j)) ≠ 0) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let _ : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let g := Q.dual k
  let S := (G_W k).stage1
  obtain ⟨ε_reg, hε_reg0, hThick_reg, hThick_inj⟩ :=
    altCross_dual_extMap_thick_regular_inj g (Q.dual_regular k) hDual_inj
  obtain ⟨ε_hit, hε_hit0, hHit_stab⟩ := altCross_exterior_hit_stability Q k
  let F_dual : Set M := ⋃ l : {l : OG.κ // l ≠ k}, range (Q.dual l.1).framing
  let F_body : Set M := ⋃ l : {l : OG.κ // l ≠ k}, (G_W l.1).toEmbeddedCappedGrope4D.bodyCarrier
  let S2_body : Set M :=
    (⋃ h : Fin S.toThickened.genus, ((G_W k).stage2A h).toThickened.thickening) ∪
    (⋃ h : Fin S.toThickened.genus, ((G_W k).stage2B h).toThickened.thickening)
  have hFdual_cl : IsClosed F_dual :=
    ((hlf.subset fun l => (Q.dual_sub l).trans interior_subset).comp_injective Subtype.val_injective).isClosed_iUnion
      fun l => (isCompact_range (Q.dual l.1).framing.continuous).isClosed
  have hFbody_cl : IsClosed F_body :=
    ((hlf.subset fun l => (G_W l).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier.trans (hGW_sub l)).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (G_W l.1).isCompact_bodyCarrier_v2.isClosed
  have hS2_cl : IsClosed S2_body :=
    (isClosed_iUnion_of_finite fun h => ((G_W k).stage2A h).toThickened.isCompact_thickening.isClosed).union
      (isClosed_iUnion_of_finite fun h => ((G_W k).stage2B h).toThickened.isCompact_thickening.isClosed)
  let U_clear : Set M := (interior (N₀ k) ∩ OG.obstacleWExtᶜ) \ (Z_avoid ∪ F_dual ∪ F_body ∪ S2_body)
  have hUclear_open : IsOpen U_clear :=
    (isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff
      (((hZ_cl.union hFdual_cl).union hFbody_cl).union hS2_cl)
  have hg_in_Uclear : range g.framing ⊆ U_clear := by
    rintro x ⟨⟨s, v⟩, rfl⟩
    have hmem : g.framing (s, v) ∈ range g.framing := ⟨(s, v), rfl⟩
    refine ⟨⟨Q.dual_sub k hmem, Set.disjoint_left.mp g.disjoint_K hmem⟩, ?_⟩
    rintro (((hZ | hFd) | hFb) | hS2)
    · exact Set.disjoint_left.mp hZ_disj hmem hZ
    · rcases mem_iUnion.mp hFd with ⟨⟨l, hlk⟩, hl⟩
      exact Set.disjoint_left.mp (hDual_disj_other l hlk) hmem hl
    · rcases mem_iUnion.mp hFb with ⟨⟨l, hlk⟩, hl⟩
      exact Set.disjoint_left.mp (Q.dual_foreign_body_clear k l hlk.symm) hmem hl
    · rcases hS2 with hA | hB
      · rcases mem_iUnion.mp hA with ⟨h, hh⟩
        exact Set.disjoint_left.mp (Q.dual_higherA_clear k h) hmem hh
      · rcases mem_iUnion.mp hB with ⟨h, hh⟩
        exact Set.disjoint_left.mp (Q.dual_higherB_clear k h) hmem hh
  obtain ⟨ε_clear, hε_clear0, hε_clear_sub⟩ :=
    ((isCompact_sphere (0 : Euc3) 1).prod (isCompact_closedBall (0 : Euc2) 1)).exists_thickening_subset_open
      (hUclear_open.preimage g.contMDiff_extMap.continuous)
      (by rintro ⟨x, v⟩ ⟨hx, hv⟩; change g.extMap (x, v) ∈ U_clear
          rw [g.extMap_eq ⟨x, hx⟩ ⟨v, hv⟩]; exact hg_in_Uclear ⟨(⟨x, hx⟩, ⟨v, hv⟩), rfl⟩)
  let ε_all : ℝ := min (min ε_reg ε_clear) ε_hit
  have hε_all0 : 0 < ε_all := lt_min (lt_min hε_reg0 hε_clear0) hε_hit0
  let δ_step : ℝ := ε_all / ((2 * (m : ℝ)) + 4)
  have hδ_step0 : 0 < δ_step := div_pos hε_all0 (by positivity)
  let ρ_ext : ℝ := δ_step / 4
  have hρ_ext0 : 0 < ρ_ext := div_pos hδ_step0 (by norm_num)
  let t_shift (j : Fin m) : ℝ := ((j.1 : ℝ) + 1) * δ_step
  have ht_pos (j : Fin m) : 0 < t_shift j := mul_pos (by positivity) hδ_step0
  have ht_hi (j : Fin m) : t_shift j + ρ_ext < ε_all / 2 := by
    have hj_lt : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast j.2
    have hden_pos : 0 < 2 * (m : ℝ) + 4 := by positivity
    dsimp only [t_shift, ρ_ext, δ_step]
    have h1 : (((j.1 : ℝ) + 1) + 1 / 4) * (ε_all / (2 * (m : ℝ) + 4)) < ε_all / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [hε_all0]
    linarith
  let w_vec (j : Fin m) : Euc2 := (1 + t_shift j) • torusBaseE0
  have hw_in_thick : ∀ (j : Fin m) (v : ClosedD2), ‖w_vec j + ρ_ext • v.1‖ ≤ 1 + ε_all / 2 := fun j v => by
    have h1 : ‖w_vec j‖ = 1 + t_shift j := by
      dsimp only [w_vec]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht_pos j]), altCross_norm_baseE0, mul_one]
    have h2 : ‖ρ_ext • v.1‖ ≤ ρ_ext := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_ext0]
      exact mul_le_of_le_one_right hρ_ext0.le (norm_le_one_of_closedD2 v)
    linarith [norm_add_le (w_vec j) (ρ_ext • v.1), ht_hi j]
  have hw_gt1 : ∀ (j : Fin m) (v : ClosedD2), 1 < ‖w_vec j + ρ_ext • v.1‖ := fun j v => by
    have h1 : ‖w_vec j‖ = 1 + t_shift j := by
      dsimp only [w_vec]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [ht_pos j]), altCross_norm_baseE0, mul_one]
    have h2 : ‖ρ_ext • v.1‖ ≤ ρ_ext := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_ext0]
      exact mul_le_of_le_one_right hρ_ext0.le (norm_le_one_of_closedD2 v)
    have htri := norm_sub_le (w_vec j + ρ_ext • v.1) (ρ_ext • v.1)
    rw [add_sub_cancel_right] at htri
    have hstep : ρ_ext < t_shift j := by
      dsimp only [t_shift, ρ_ext]
      have : (1 : ℝ) ≤ (j.1 : ℝ) + 1 := by linarith
      nlinarith [hδ_step0]
    linarith
  have hw_in_Uclear : ∀ (j : Fin m) (s : SphereS2) (v : ClosedD2),
      g.extMap (s.1, w_vec j + ρ_ext • v.1) ∈ U_clear := fun j s v => by
    apply hε_clear_sub; rw [Metric.mem_thickening_iff]
    refine ⟨(s.1, torusBaseE0), ⟨s.2, altCross_baseE0_mem_closedD2⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨by simp [hε_clear0], ?_⟩
    rw [dist_eq_norm, show w_vec j + ρ_ext • v.1 - torusBaseE0 = t_shift j • torusBaseE0 + ρ_ext • v.1 by
      dsimp only [w_vec]; rw [add_smul, one_smul]; abel]
    have h1 : ‖t_shift j • torusBaseE0‖ = t_shift j := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos j), altCross_norm_baseE0, mul_one]
    have h2 : ‖ρ_ext • v.1‖ ≤ ρ_ext := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_ext0]
      exact mul_le_of_le_one_right hρ_ext0.le (norm_le_one_of_closedD2 v)
    have hle_clear : ε_all / 2 < ε_clear :=
      lt_of_lt_of_le (half_lt_self hε_all0) ((min_le_left _ _).trans (min_le_right _ _))
    linarith [norm_add_le (t_shift j • torusBaseE0) (ρ_ext • v.1), ht_hi j]
  have hle_reg : ε_all / 2 ≤ ε_reg :=
    (half_le_self hε_all0.le).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hw_in_reg : ∀ (j : Fin m) (v : ClosedD2), ‖w_vec j + ρ_ext • v.1‖ ≤ 1 + ε_reg :=
    fun j v => (hw_in_thick j v).trans (add_le_add le_rfl hle_reg)
  have hg_ext_inj : ∀ j : Fin m, Function.Injective
      (fun p : SphereS2 × ClosedD2 => g.extMap (p.1.1, w_vec j + ρ_ext • p.2.1)) :=
    fun j ⟨s₁, v₁⟩ ⟨s₂, v₂⟩ hEq => by
      obtain ⟨hs, hv⟩ := hThick_inj s₁ s₂ (w_vec j + ρ_ext • v₁.1) (w_vec j + ρ_ext • v₂.1)
        (hw_in_reg j v₁) (hw_in_reg j v₂) hEq
      exact Prod.ext hs (Subtype.ext (smul_right_injective Euc2 hρ_ext0.ne' (add_left_cancel hv)))
  let g_ext (j : Fin m) : CInfFramedSphere M OG.obstacleWExt :=
    altCross_makeShiftedSphere g (w_vec j) ρ_ext
      (fun s v => (hw_in_Uclear j s v).1.2) (hg_ext_inj j)
  have hHit_j : ∀ j : Fin m, ∃ (s_h : SphereS2) (p_h : Euc2),
      p_h ∈ strictRootPuncturedBase S.toThickened.genus ∧
      (g_ext j).core s_h = S.baseMap (euc2ProdToEuc4 (p_h, 0)) ∧
      (∀ s : SphereS2, (g_ext j).core s ∈ S.toThickened.coreSurface → s = s_h) ∧
      manifoldTransverseSign4D P.orient
        (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u, 0)))
        (sphereLocalCoreMap4D (g_ext j) s_h) p_h (sphereLocalCoord4D s_h) ≠ 0 := fun j => by
    have ht_lt_hit : t_shift j < ε_hit :=
      (by linarith [ht_hi j, hρ_ext0] : t_shift j < ε_all / 2).trans_le
        ((half_le_self hε_all0.le).trans (min_le_right _ _))
    obtain ⟨s_h, p_h, hp_st, hEq, hUn, hSg⟩ := hHit_stab (t_shift j) (ht_pos j) ht_lt_hit
    have hcore : ∀ s : SphereS2, (g_ext j).core s = g.extMap (s.1, (1 + t_shift j) • torusBaseE0) := fun s => by
      change g.extMap (s.1, w_vec j + ρ_ext • (0 : Euc2)) = _; rw [smul_zero, add_zero]
    have hloc : sphereLocalCoreMap4D (g_ext j) s_h =
        fun u : Euc2 => g.extMap (sphereLocalParam4D s_h u, (1 + t_shift j) • torusBaseE0) := by
      funext u; change g.extMap (sphereLocalParam4D s_h u, w_vec j + ρ_ext • (0 : Euc2)) = _
      rw [smul_zero, add_zero]
    exact ⟨s_h, p_h, hp_st, (hcore s_h).trans hEq, fun s hs => hUn s ((hcore s) ▸ hs), hloc.symm ▸ hSg⟩
  choose s_hit p_hit hp_strict hHit_eq hHit_uniq hHit_sign using hHit_j
  refine ⟨g_ext, s_hit, p_hit, hg_ext_inj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp_strict, hHit_eq, hHit_uniq, hHit_sign⟩
  · intro i j hij; rw [Set.disjoint_left]
    rintro _ ⟨⟨s₁, v₁⟩, rfl⟩ ⟨⟨s₂, v₂⟩, hEq⟩
    obtain ⟨_, hveq⟩ := hThick_inj s₁ s₂ (w_vec i + ρ_ext • v₁.1) (w_vec j + ρ_ext • v₂.1)
      (hw_in_reg i v₁) (hw_in_reg j v₂) hEq.symm
    have h0 := congrArg (fun u : Euc2 => u 0) hveq
    simp only [w_vec, t_shift, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, torusBaseE0,
      Matrix.cons_val_zero, mul_one] at h0
    have hv1_le : |v₁.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₁.1 0).trans (norm_le_one_of_closedD2 v₁)
    have hv2_le : |v₂.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v₂.1 0).trans (norm_le_one_of_closedD2 v₂)
    have h1 : (1 : ℝ) ≤ |(i.1 : ℝ) - (j.1 : ℝ)| := by
      rcases Nat.lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hdiff_ge : δ_step ≤ |((i.1 : ℝ) - (j.1 : ℝ)) * δ_step| := by
      rw [abs_mul, abs_of_pos hδ_step0]; nlinarith
    rw [show ((i.1 : ℝ) - (j.1 : ℝ)) * δ_step = ρ_ext * (v₂.1 0 - v₁.1 0) by linarith,
      abs_mul, abs_of_pos hρ_ext0] at hdiff_ge
    have hbound : |v₂.1 0 - v₁.1 0| ≤ 2 := by
      calc |v₂.1 0 - v₁.1 0| ≤ |v₂.1 0| + |v₁.1 0| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hv2_le hv1_le
        _ = 2 := by norm_num
    dsimp only [ρ_ext] at hdiff_ge; nlinarith [hδ_step0]
  · intro j l
    by_cases hlk : l = k
    · subst hlk; rw [Set.disjoint_left]
      rintro _ ⟨⟨s₁, v₁⟩, rfl⟩ ⟨⟨s₂, v₂⟩, hEq⟩
      rw [← g.extMap_eq s₂ v₂] at hEq
      obtain ⟨_, hveq⟩ := hThick_inj s₁ s₂ (w_vec j + ρ_ext • v₁.1) v₂.1
        (hw_in_reg j v₁)
        ((norm_le_one_of_closedD2 v₂).trans (le_add_of_nonneg_right hε_reg0.le)) hEq.symm
      have hnorm_eq : ‖w_vec j + ρ_ext • v₁.1‖ = ‖v₂.1‖ := congrArg norm hveq
      linarith [hw_gt1 j v₁, norm_le_one_of_closedD2 v₂]
    · rw [Set.disjoint_left]; rintro _ ⟨⟨s, v⟩, rfl⟩ hmem
      exact (hw_in_Uclear j s v).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hmem⟩))))
  · rintro j _ ⟨⟨s, v⟩, rfl⟩; exact (hw_in_Uclear j s v).1.1
  · intro j; exact (g_ext j).disjoint_K
  · intro j; rw [Set.disjoint_left]; rintro _ ⟨⟨s, v⟩, rfl⟩ hZ
    exact (hw_in_Uclear j s v).2 (Or.inl (Or.inl (Or.inl hZ)))
  · intro j l hlk; rw [Set.disjoint_left]; rintro _ ⟨⟨s, v⟩, rfl⟩ hb
    exact (hw_in_Uclear j s v).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlk⟩, hb⟩)))
  · intro j h; rw [Set.disjoint_left]; rintro _ ⟨⟨s, v⟩, rfl⟩ hb
    exact (hw_in_Uclear j s v).2 (Or.inr (Or.inl (mem_iUnion.mpr ⟨h, hb⟩)))
  · intro j h; rw [Set.disjoint_left]; rintro _ ⟨⟨s, v⟩, rfl⟩ hb
    exact (hw_in_Uclear j s v).2 (Or.inr (Or.inr (mem_iUnion.mpr ⟨h, hb⟩)))
  · intro j x v
    exact altCross_scaledExtSphere_regular g (g_ext j) (w_vec j) hρ_ext0 (fun _ => rfl) x v
      (hThick_reg x (w_vec j + ρ_ext • v.1) (hw_in_reg j v))

end ExteriorDualFactory

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.altCross_dual_unique_and_transverse_at_e0
#print axioms Poincare4DModern.Core.altCross_dual_extMap_thick_regular_inj
#print axioms Poincare4DModern.Core.altCross_exists_exteriorDualSphereFamily_4d
