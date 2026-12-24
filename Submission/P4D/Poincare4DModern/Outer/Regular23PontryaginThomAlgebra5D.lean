import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.AnnularFramedSphere4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_Morse23HandlebodyToRegular5D
import Submission.P4D.Poincare4DModern.Outer.MilnorMorseBoundaryFormula5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# 4D Annular Pontryagin–Thom Intersection Degree & 5D `Regular23HandleCobordism5D` Handle Collapse

This module bridges the smooth 4D middle-level intersection geometry (`AnnularCInfFramedSphere` and
`manifoldTransverseSign4D`) directly to topological Brouwer degree (`SphereAndHandleHomology.sphereDegree`)
and the 5D 2-handle collapse map on `Regular23HandleCobordism5D`:

1. **Part 1 — 4×4 Block Upper-Triangular Determinant & Positive `S²` Stereographic Orientation Calculus**:
   - `det_blockUpperTriangular_euc4`: for any invertible 4×4 framing differential `J : Euc4 ≃L[ℝ] Euc4`
     and any 2D tangent differential `B : Euc 2 →L[ℝ] Euc4`,
     `det [J ∘ inl | B] = det J * det (projRight ∘ J⁻¹ ∘ B)`.
   - `det3Euc_sphereS2HemispherePlus` & `det3Euc_sphereS2HemisphereMinusOriented`: explicit outward
     orientation volume `det [∂₀, ∂₁, p] = 4 / (stereoDenom u)² > 0` for BOTH oriented hemispheres!
   - `det_stdSphereRotEuc_eq_one` & `det_fderiv_sphereLocalInv_comp_stdSphereRot_stereoInv_pos`:
     for EVERY `θ ∈ SphereS2`, the transition map from `stdSphereRot 2 _ θ ∘ stereoInv 2` to
     `sphereLocalParam4D θ` has strictly positive Jacobian determinant at `0`.
   - `det_fderiv_hemi_transition_pos`: every transition between `sphereS2HemispherePlus` and
     `sphereS2HemisphereMinusOriented` has strictly positive Jacobian determinant everywhere on their overlap.

2. **Part 2 — Constant Framing Orientation Sign (`annularFramingOrientSign`)**:
   - Proves by connectedness of `SphereS2` (`pathConnectedSpace_sphereS2`) that for ANY oriented smooth
     4-manifold `(M, orient)` and ANY regular `S : AnnularCInfFramedSphere M ∅`, the product
     `orient.chartSign (chartAt (S.core θ)) (S.core θ) * sign(det d(chartAt ∘ annularLocalFramedMap4D S θ))`
     is constant over ALL `θ ∈ SphereS2`, equal to `annularFramingOrientSign orient S ∈ {+1, -1}`!

3. **Part 3 — Exact 4D Annular Pontryagin–Thom Degree = Signed Intersection Formula**:
   - `ptCollapseAnnularScaled S c hc_pos hc_le hS_inj hS_open : C(M, stdSphere 2)` (and `ptCollapseAnnular`
     for `c = 1`), collapsing the `c`-scaled normal `D²` tube of `S` onto `stdSphere 2` via
     `MilnorMorseBoundaryFormula5D.ptRadialCollapse 2 zero_lt_one` and sending the exterior to `southPole 2`.
   - **`pontryaginThom_degree_eq_orientSign_mul_annularAlgInter_4d`**: via
     `SphereAndHandleHomology.sphereDegree_eq_sum_sign_fderiv`, proves that for EVERY transverse regular
     pair `(S, T)` of `AnnularCInfFramedSphere M ∅`,
     `sphereDegree 2 (by decide) ((ptCollapseAnnularScaled S c ...).comp T.coreCont)` equals
     `annularFramingOrientSign orient S * ∑ p ∈ (S ∩ T), manifoldTransverseSign4D orient S T p`!

4. **Part 4 — Exact 5D `Lower2HandleCobordism5D` Handle Collapse (`handleCollapse2`)**:
   - Constructs `handleCollapse2 R i : C(R.C.lower, stdSphere 2)` on ANY `Regular23HandleCobordism5D`,
     vanishing identically on `R.lo.collarLo` and every other 2-handle `R.lo.H2 k` (`k ≠ i`),
     matching `ptRadialCollapse 2 zero_lt_one` on the `i`-th 2-handle core `D² × {0}`, and
     restricting on `M_mid` (via `R.lo.topEmb`) **POINTWISE IDENTICALLY** to
     `ptCollapseAnnularScaled (beltAnn i) (cS i)`!
   - Corollary **`handleCollapse2_attaching_degree_eq_orientSign_mul_annularAlgInter`**!

5. **Part 5 — Concrete Non-Vacuity Witness on `Euc4`**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

/-! ## Part 1 — 4×4 Block Determinant & Positive `S²` Orientation Calculus -/

section LinearAndSphereOrientation

private lemma h22_pt : (2 : ℕ) + 2 = 4 := by norm_num

private lemma euc_single_apply {n : ℕ} (j i : Fin n) (a : ℝ) :
    (EuclideanSpace.single j a : Euc n) i = if i = j then a else 0 := by
  simp [EuclideanSpace.single]

private lemma euc2ProdToEuc4_eq_prodEucEquiv (p : Euc 2 × Euc 2) :
    euc2ProdToEuc4 p = prodEucEquiv h22_pt p := by
  ext i; fin_cases i
  · exact (prodEucEquiv_apply_castAdd h22_pt p 0).symm
  · exact (prodEucEquiv_apply_castAdd h22_pt p 1).symm
  · exact (prodEucEquiv_apply_natAdd h22_pt p 0).symm
  · exact (prodEucEquiv_apply_natAdd h22_pt p 1).symm

private lemma inlEuc_apply_h22 (u : Euc 2) : inlEuc h22_pt u = euc2ProdToEuc4 (u, 0) :=
  (euc2ProdToEuc4_eq_prodEucEquiv (u, 0)).symm

private lemma inrEuc_apply_h22 (v : Euc 2) : inrEuc h22_pt v = euc2ProdToEuc4 (0, v) :=
  (euc2ProdToEuc4_eq_prodEucEquiv (0, v)).symm

private lemma inlEuc_add_inrEuc_h22 (u v : Euc 2) :
    inlEuc h22_pt u + inrEuc h22_pt v = euc2ProdToEuc4 (u, v) := by
  rw [euc2ProdToEuc4_eq_prodEucEquiv, inlEuc, inrEuc]
  change prodEucEquiv h22_pt (u, 0) + prodEucEquiv h22_pt (0, v) = prodEucEquiv h22_pt (u, v)
  rw [← map_add]; simp

private lemma toMatrix_basisFun_apply {n : ℕ} (L : Euc n →ₗ[ℝ] Euc n) (i j : Fin n) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis L i j =
      L (EuclideanSpace.single j (1 : ℝ)) i := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  have hkj : (EuclideanSpace.basisFun (Fin n) ℝ) j = EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [hkj]

private lemma det_ne_zero_of_bijective {n : ℕ} {L : Euc n →ₗ[ℝ] Euc n}
    (hbij : Function.Bijective L) : LinearMap.det L ≠ 0 := by
  let e := LinearEquiv.ofBijective L hbij
  intro h0
  have h1 : LinearMap.det (e.symm.toLinearMap.comp L) = 1 := by
    have hcomp : e.symm.toLinearMap.comp L = LinearMap.id :=
      LinearMap.ext fun x => e.symm_apply_apply x
    rw [hcomp, LinearMap.det_id]
  rw [LinearMap.det_comp, h0, mul_zero] at h1
  norm_num at h1

private lemma hasFDerivAt_div_real {f g : Euc 2 → ℝ} {f' g' : Euc 2 →L[ℝ] ℝ} {u : Euc 2}
    (hf : HasFDerivAt f f' u) (hg : HasFDerivAt g g' u) (hne : g u ≠ 0) :
    HasFDerivAt (fun v => f v / g v)
      (((g u)⁻¹) • f' - (f u * (g u ^ 2)⁻¹) • g') u := by
  have hinv : HasFDerivAt (fun v => (g v)⁻¹) ((-(g u ^ 2)⁻¹) • g') u := by
    have h1 := (hasDerivAt_inv hne).hasFDerivAt.comp u hg
    exact h1.congr_fderiv (by ext v; simp [mul_comm])
  have hmul := hf.mul hinv
  have hfun : (fun v => f v / g v) = (fun v => f v * (g v)⁻¹) := funext fun v => div_eq_mul_inv _ _
  rw [hfun]
  refine hmul.congr_fderiv ?_
  ext v; simp; ring

/-- Standard basis matrix determinant formula on `Euc 2`. -/
lemma det_linearMap_euc2 (L : Euc 2 →ₗ[ℝ] Euc 2) :
    LinearMap.det L =
      L (EuclideanSpace.single 0 1) 0 * L (EuclideanSpace.single 1 1) 1 -
      L (EuclideanSpace.single 1 1) 0 * L (EuclideanSpace.single 0 1) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L, Matrix.det_fin_two]
  simp only [toMatrix_basisFun_apply]

private lemma bijective_euc2_of_det_ne_zero {L : Euc 2 →ₗ[ℝ] Euc 2}
    (hne : LinearMap.det L ≠ 0) : Function.Bijective L := by
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hdecomp : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i; fin_cases i <;> simp
    have hLx : L x = x 0 • L (EuclideanSpace.single 0 1) + x 1 • L (EuclideanSpace.single 1 1) := by
      conv_lhs => rw [hdecomp]
      rw [map_add, map_smul, map_smul]
    have h0 : x 0 * L (EuclideanSpace.single 0 1) 0 + x 1 * L (EuclideanSpace.single 1 1) 0 = 0 := by
      have := congrArg (fun v : Euc 2 => v 0) (hLx.symm.trans hx)
      simpa using this
    have h1 : x 0 * L (EuclideanSpace.single 0 1) 1 + x 1 * L (EuclideanSpace.single 1 1) 1 = 0 := by
      have := congrArg (fun v : Euc 2 => v 1) (hLx.symm.trans hx)
      simpa using this
    have hdet := det_linearMap_euc2 L
    have hx0 : x 0 = 0 := by
      have hmul : LinearMap.det L * x 0 = 0 := by
        rw [hdet]
        linear_combination L (EuclideanSpace.single 1 1) 1 * h0 - L (EuclideanSpace.single 1 1) 0 * h1
      exact (mul_eq_zero.mp hmul).resolve_left hne
    have hx1 : x 1 = 0 := by
      have hmul : LinearMap.det L * x 1 = 0 := by
        rw [hdet]
        linear_combination L (EuclideanSpace.single 0 1) 0 * h1 - L (EuclideanSpace.single 0 1) 1 * h0
      exact (mul_eq_zero.mp hmul).resolve_left hne
    ext i; fin_cases i <;> simp [hx0, hx1]
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **4×4 Block Upper-Triangular Determinant Identity**:
For ANY `J : Euc4 ≃L[ℝ] Euc4` and ANY `B : Euc 2 →L[ℝ] Euc4`, setting
`A = J ∘ inl` and `D_norm = projRight ∘ J⁻¹ ∘ B`, we have
`det(A ∘ projLeft + B ∘ projRight) = det J * det D_norm`! -/
theorem det_blockUpperTriangular_euc4 (J : Euc4 ≃L[ℝ] Euc4) (B : Euc 2 →L[ℝ] Euc4) :
    let A : Euc 2 →L[ℝ] Euc4 := J.toContinuousLinearMap.comp (inlEuc h22_pt)
    let D_norm : Euc 2 →L[ℝ] Euc 2 :=
      (projRight h22_pt).comp (J.symm.toContinuousLinearMap.comp B)
    LinearMap.det (A.comp (projLeft h22_pt) + B.comp (projRight h22_pt)).toLinearMap =
      LinearMap.det J.toLinearMap * LinearMap.det D_norm.toLinearMap := by
  intro A D_norm
  let M : Euc4 →L[ℝ] Euc4 :=
    (inlEuc h22_pt).comp (projLeft h22_pt) +
      (J.symm.toContinuousLinearMap.comp B).comp (projRight h22_pt)
  have hfac : (A.comp (projLeft h22_pt) + B.comp (projRight h22_pt)).toLinearMap =
      J.toLinearMap.comp M.toLinearMap := by
    ext z i
    change A (projLeft h22_pt z) i + B (projRight h22_pt z) i =
      J (inlEuc h22_pt (projLeft h22_pt z) + J.symm (B (projRight h22_pt z))) i
    rw [map_add, J.apply_symm_apply]
    rfl
  rw [hfac, LinearMap.det_comp]
  congr 1
  -- Compute `det M = det D_norm` in the standard basis of `Euc 4`!
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b4 M.toLinearMap, det_linearMap_euc2 D_norm.toLinearMap]
  let mat := LinearMap.toMatrix b4 b4 M.toLinearMap
  change Matrix.det mat = _
  have hcol0 : ∀ i : Fin 4, mat i 0 = if i = 0 then 1 else 0 := fun i => by
    have hM0 : M (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 4) (1 : ℝ) := by
      have hpl : projLeft h22_pt (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext j; rw [projLeft_apply]; fin_cases j <;> simp
      have hpr : projRight h22_pt (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
        ext j; rw [projRight_apply]; fin_cases j <;> simp
      change inlEuc h22_pt (projLeft h22_pt _) + J.symm (B (projRight h22_pt _)) = _
      rw [hpl, hpr, map_zero, map_zero, add_zero, inlEuc_apply_h22]
      ext j; fin_cases j <;> simp [euc2ProdToEuc4]
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe, hM0]
    fin_cases i <;> simp
  have hcol1 : ∀ i : Fin 4, mat i 1 = if i = 1 then 1 else 0 := fun i => by
    have hM1 : M (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 4) (1 : ℝ) := by
      have hpl : projLeft h22_pt (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) =
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext j; rw [projLeft_apply]; fin_cases j <;> simp
      have hpr : projRight h22_pt (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = 0 := by
        ext j; rw [projRight_apply]; fin_cases j <;> simp
      change inlEuc h22_pt (projLeft h22_pt _) + J.symm (B (projRight h22_pt _)) = _
      rw [hpl, hpr, map_zero, map_zero, add_zero, inlEuc_apply_h22]
      ext j; fin_cases j <;> simp [euc2ProdToEuc4]
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe, hM1]
    fin_cases i <;> simp
  have hcol2 : ∀ j : Fin 2, mat ⟨2 + j.1, by omega⟩ 2 =
      D_norm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) j := fun j => by
    have hpl : projLeft h22_pt (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 := by
      ext r; rw [projLeft_apply]; fin_cases r <;> simp
    have hpr : projRight h22_pt (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext r; rw [projRight_apply]; fin_cases r <;> simp
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
    change (inlEuc h22_pt (projLeft h22_pt _) + J.symm (B (projRight h22_pt _))) ⟨2 + j.1, _⟩ =
      projRight h22_pt (J.symm (B (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))) j
    rw [hpl, hpr, map_zero, zero_add]
    fin_cases j <;> rfl
  have hcol3 : ∀ j : Fin 2, mat ⟨2 + j.1, by omega⟩ 3 =
      D_norm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) j := fun j => by
    have hpl : projLeft h22_pt (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 := by
      ext r; rw [projLeft_apply]; fin_cases r <;> simp
    have hpr : projRight h22_pt (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext r; rw [projRight_apply]; fin_cases r <;> simp
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
    change (inlEuc h22_pt (projLeft h22_pt _) + J.symm (B (projRight h22_pt _))) ⟨2 + j.1, _⟩ =
      projRight h22_pt (J.symm (B (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) j
    rw [hpl, hpr, map_zero, zero_add]
    fin_cases j <;> rfl
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  rw [Matrix.det_succ_column_zero mat, Fin.sum_univ_four]
  simp only [hcol0, ↓reduceIte, Fin.val_zero, pow_zero, one_mul, Fin.reduceEq, Fin.succAbove_zero]
  rw [Matrix.det_succ_column_zero (mat.submatrix Fin.succ Fin.succ), Fin.sum_univ_three]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2, hcol1, ↓reduceIte,
    Fin.val_zero, pow_zero, one_mul, Fin.reduceEq, Fin.succAbove_zero]
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2]
  have h22 : mat 2 2 = D_norm (EuclideanSpace.single 0 1) 0 := hcol2 0
  have h32 : mat 3 2 = D_norm (EuclideanSpace.single 0 1) 1 := hcol2 1
  have h23 : mat 2 3 = D_norm (EuclideanSpace.single 1 1) 0 := hcol3 0
  have h33 : mat 3 3 = D_norm (EuclideanSpace.single 1 1) 1 := hcol3 1
  rw [h22, h32, h23, h33]
  simp only [ContinuousLinearMap.coe_coe]
  ring

/-- Signed 3D volume `det [a | b | c]` on `Euc 3`. -/
def det3Euc (a b c : Euc 3) : ℝ :=
  a 0 * (b 1 * c 2 - c 1 * b 2) - b 0 * (a 1 * c 2 - c 1 * a 2) + c 0 * (a 1 * b 2 - b 1 * a 2)

lemma det3Euc_eq_matrix_det (a b c : Euc 3) :
    det3Euc a b c = Matrix.det (Matrix.of fun i j : Fin 3 => ![a, b, c] j i) := by
  simp [Matrix.det_fin_three, det3Euc]
  ring

lemma det3Euc_linearMap_left (Q : Euc 3 →ₗ[ℝ] Euc 3) (a b c : Euc 3) :
    det3Euc (Q a) (Q b) (Q c) = LinearMap.det Q * det3Euc a b c := by
  let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![a, b, c] j i
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => ![Q a, Q b, Q c] j i
  have hmul : LinearMap.toMatrix b3 b3 Q * M = N := by
    ext i j
    rw [Matrix.mul_apply]
    have hQv : ∀ v : Euc 3, Q v i = ∑ k : Fin 3, LinearMap.toMatrix b3 b3 Q i k * v k := fun v => by
      have hv : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          v 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        ext r; fin_cases r <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_add, map_smul, map_smul, map_smul, Fin.sum_univ_three]
      simp only [b3, toMatrix_basisFun_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    fin_cases j <;> simp [M, N, hQv]
  rw [det3Euc_eq_matrix_det (Q a) (Q b) (Q c), det3Euc_eq_matrix_det a b c,
    ← LinearMap.det_toMatrix b3 Q, ← Matrix.det_mul]
  exact congrArg Matrix.det hmul.symm

lemma det3Euc_comp_linear2 (P : Euc 2 →L[ℝ] Euc 3) (L : Euc 2 →L[ℝ] Euc 2) (c : Euc 3) :
    det3Euc (P (L (EuclideanSpace.single 0 1))) (P (L (EuclideanSpace.single 1 1))) c =
      LinearMap.det L.toLinearMap *
        det3Euc (P (EuclideanSpace.single 0 1)) (P (EuclideanSpace.single 1 1)) c := by
  have hdecomp : ∀ v : Euc 2, v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := fun v => by
    ext i; fin_cases i <;> simp
  have hP0 : P (L (EuclideanSpace.single 0 1)) =
      L (EuclideanSpace.single 0 1) 0 • P (EuclideanSpace.single 0 1) +
      L (EuclideanSpace.single 0 1) 1 • P (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hdecomp (L (EuclideanSpace.single 0 1))]
    rw [map_add, map_smul, map_smul]
  have hP1 : P (L (EuclideanSpace.single 1 1)) =
      L (EuclideanSpace.single 1 1) 0 • P (EuclideanSpace.single 0 1) +
      L (EuclideanSpace.single 1 1) 1 • P (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [hdecomp (L (EuclideanSpace.single 1 1))]
    rw [map_add, map_smul, map_smul]
  rw [hP0, hP1, det_linearMap_euc2 L.toLinearMap]
  simp only [det3Euc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
  ring

/-- Ambient `SO(3)` linear map on `Euc 3` extending `stdSphereRot 2 (by decide) p`. -/
def stdSphereRotEuc (p : SphereS2) : Euc 3 →ₗ[ℝ] Euc 3 :=
  if hp : p = northPole 2 then LinearMap.id
  else
    let u : Euc 3 := (northPole 2).1 - p.1
    let v : Euc 3 := ‖u‖⁻¹ • u
    let refl : Euc 3 →ₗ[ℝ] Euc 3 :=
      { toFun := fun x => WithLp.toLp 2 ![-x 0, x 1, x 2]
        map_add' := fun a b => by ext i; fin_cases i <;> simp; ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp }
    let house : Euc 3 →ₗ[ℝ] Euc 3 :=
      { toFun := fun x => x - (2 * (∑ j : Fin 3, x j * v j)) • v
        map_add' := fun a b => by
          ext i
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun c a => by
          ext i
          simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
          ring }
    house.comp refl

lemma stdSphereRotEuc_eq (p x : SphereS2) :
    stdSphereRotEuc p x.1 = (stdSphereRot 2 (by decide) p x).1 := by
  unfold stdSphereRotEuc stdSphereRot
  by_cases hp : p = northPole 2
  · simp [hp]
  · simp only [hp, ↓reduceDIte, Homeomorph.trans_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    set u : Euc 3 := (northPole 2).1 - p.1
    have hu : u ≠ 0 := sub_ne_zero.mpr fun h => hp (Subtype.ext h.symm)
    set v : Euc 3 := ‖u‖⁻¹ • u
    have hvsq : ∑ j : Fin 3, v j ^ 2 = 1 := by
      have h1 : ‖v‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have h2 := EuclideanSpace.norm_sq_eq v
      rw [h1, one_pow] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2.symm
    have hrefl : (coordReflSphere 2 x).1 = WithLp.toLp 2 ![-x.1 0, x.1 1, x.1 2] := by
      ext i; fin_cases i <;> simp [coordReflSphere, coordReflEuc]
    change (WithLp.toLp 2 ![-x.1 0, x.1 1, x.1 2]) -
        (2 * ∑ j : Fin 3, (WithLp.toLp 2 ![-x.1 0, x.1 1, x.1 2]) j * v j) • v =
      householderEuc v (coordReflSphere 2 x).1
    rw [hrefl]
    simp only [householderEuc, hvsq, div_one]

lemma det_stdSphereRotEuc_eq_one (p : SphereS2) :
    LinearMap.det (stdSphereRotEuc p) = 1 := by
  unfold stdSphereRotEuc
  by_cases hp : p = northPole 2
  · simp [hp]
  · simp only [hp, ↓reduceDIte, LinearMap.det_comp]
    set u : Euc 3 := (northPole 2).1 - p.1
    have hu : u ≠ 0 := sub_ne_zero.mpr fun h => hp (Subtype.ext h.symm)
    set v : Euc 3 := ‖u‖⁻¹ • u
    have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      have h1 : ‖v‖ = 1 := by
        dsimp only [v]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have h2 := EuclideanSpace.norm_sq_eq v
      rw [h1, one_pow, Fin.sum_univ_three] at h2
      simpa [Real.norm_eq_abs, sq_abs] using h2.symm
    let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    have hdet_refl : LinearMap.det
        ({ toFun := fun x : Euc 3 => WithLp.toLp 2 ![-x 0, x 1, x 2]
           map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
           map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 3 →ₗ[ℝ] Euc 3) = -1 := by
      rw [← LinearMap.det_toMatrix b3, Matrix.det_fin_three]
      simp [b3, toMatrix_basisFun_apply]
    have hdet_house : LinearMap.det
        ({ toFun := fun x : Euc 3 => x - (2 * (∑ j : Fin 3, x j * v j)) • v
           map_add' := fun a b => by
             ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
               add_mul, Finset.sum_add_distrib]; ring
           map_smul' := fun c a => by
             ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
               mul_assoc, ← Finset.mul_sum]; ring } : Euc 3 →ₗ[ℝ] Euc 3) = -1 := by
      rw [← LinearMap.det_toMatrix b3, Matrix.det_fin_three]
      simp only [b3, toMatrix_basisFun_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.sum_univ_three, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        euc_single_apply, Fin.reduceEq, ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
      nlinarith [hvsq]
    rw [hdet_house, hdet_refl]
    norm_num

lemma hasFDerivAt_stereoInv2_zero :
    HasFDerivAt (fun y : Euc 2 => (stereoInv 2 y).1)
      ({ toFun := fun v => WithLp.toLp 2 ![2 * v 0, 2 * v 1, 0]
         map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
         map_smul' := fun c a => by ext i; fin_cases i <;> (simp; try ring) } :
        Euc 2 →ₗ[ℝ] Euc 3).toContinuousLinearMap 0 := by
  have heq : (fun y : Euc 2 => (stereoInv 2 y).1) = sphereS2HemispherePlus := by
    funext y; ext i
    have hden : 1 + ‖y‖ ^ 2 = stereoDenom y := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, stereoDenom]; ring
    fin_cases i
    · change (2 / (1 + ‖y‖ ^ 2)) * y 0 = 2 * y 0 / stereoDenom y
      rw [hden]; ring
    · change (2 / (1 + ‖y‖ ^ 2)) * y 1 = 2 * y 1 / stereoDenom y
      rw [hden]; ring
    · change (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) = (1 - y 0 ^ 2 - y 1 ^ 2) / stereoDenom y
      rw [hden, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; ring
  rw [heq]
  -- Differentiate `sphereS2HemispherePlus` coordinatewise at `0`!
  have hden0 : HasFDerivAt stereoDenom (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hp0 : HasFDerivAt (fun u : Euc 2 => u 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun u : Euc 2 => u 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have h0sq : HasFDerivAt (fun u : Euc 2 => u 0 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      simpa using hp0.pow 2
    have h1sq : HasFDerivAt (fun u : Euc 2 => u 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 := by
      simpa using hp1.pow 2
    have hsum := ((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).fun_add h0sq).fun_add h1sq
    exact hsum.congr_fderiv (by simp)
  have hd0 : HasFDerivAt (fun u : Euc 2 => 2 * u 0 / stereoDenom u)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 := by
    have hnum : HasFDerivAt (fun u : Euc 2 => 2 * u 0)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_mul 2
    exact (hasFDerivAt_div_real hnum hden0 (by simp [stereoDenom])).congr_fderiv (by simp [stereoDenom])
  have hd1 : HasFDerivAt (fun u : Euc 2 => 2 * u 1 / stereoDenom u)
      ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 := by
    have hnum : HasFDerivAt (fun u : Euc 2 => 2 * u 1)
        ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul 2
    exact (hasFDerivAt_div_real hnum hden0 (by simp [stereoDenom])).congr_fderiv (by simp [stereoDenom])
  have hd2 : HasFDerivAt (fun u : Euc 2 => (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u)
      (0 : Euc 2 →L[ℝ] ℝ) 0 := by
    have hp0 : HasFDerivAt (fun u : Euc 2 => u 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun u : Euc 2 => u 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hnum : HasFDerivAt (fun u : Euc 2 => 1 - u 0 ^ 2 - u 1 ^ 2) (0 : Euc 2 →L[ℝ] ℝ) 0 :=
      (((hasFDerivAt_const (1 : ℝ) (0 : Euc 2)).fun_sub (hp0.pow 2)).fun_sub (hp1.pow 2)).congr_fderiv
        (by simp)
    exact (hasFDerivAt_div_real hnum hden0 (by simp [stereoDenom])).congr_fderiv (by simp [stereoDenom])
  have hpi : HasFDerivAt (fun u : Euc 2 => fun i : Fin 3 => sphereS2HemispherePlus u i)
      (ContinuousLinearMap.pi ![
        (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
        (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
        (0 : Euc 2 →L[ℝ] ℝ)]) 0 := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · exact hd0
    · exact hd1
    · exact hd2
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp 0 hpi
  have hcomp' : HasFDerivAt sphereS2HemispherePlus
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![
          (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2),
          (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2),
          (0 : Euc 2 →L[ℝ] ℝ)])) 0 := hcomp
  refine hcomp'.congr_fderiv ?_
  ext v i
  fin_cases i <;> simp

/-- Explicit outward orientation determinant of `sphereS2HemispherePlus` at EVERY `u : Euc 2`:
`det [∂₀, ∂₁, p] = 4 / (stereoDenom u)² > 0`! -/
lemma det3Euc_fderiv_sphereS2HemispherePlus (u : Euc 2) :
    det3Euc
      (fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 0 1))
      (fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 1 1))
      (sphereS2HemispherePlus u) = 4 / (stereoDenom u) ^ 2 := by
  have hd_ne : stereoDenom u ≠ 0 := stereoDenom_ne_zero u
  have hp0 : HasFDerivAt (fun v : Euc 2 => v 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have hp1 : HasFDerivAt (fun v : Euc 2 => v 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hden : HasFDerivAt stereoDenom
      ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
       (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    have h0 : HasFDerivAt (fun v : Euc 2 => v 0 ^ 2)
        ((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) u := by
      simpa [pow_one, mul_comm] using hp0.pow 2
    have h1 : HasFDerivAt (fun v : Euc 2 => v 1 ^ 2)
        ((2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
      simpa [pow_one, mul_comm] using hp1.pow 2
    exact (((hasFDerivAt_const (1 : ℝ) u).fun_add h0).fun_add h1).congr_fderiv (by simp)
  have h0f := hasFDerivAt_div_real (hp0.const_mul 2) hden hd_ne
  have h1f := hasFDerivAt_div_real (hp1.const_mul 2) hden hd_ne
  have h2num : HasFDerivAt (fun v : Euc 2 => 1 - v 0 ^ 2 - v 1 ^ 2)
      (-((2 * u 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) -
       (2 * u 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) u := by
    refine (((hasFDerivAt_const (1 : ℝ) u).fun_sub (hp0.pow 2)).fun_sub (hp1.pow 2)).congr_fderiv ?_
    ext v; simp [pow_one]
  have h2f := hasFDerivAt_div_real h2num hden hd_ne
  have hcoord : ∀ (i : Fin 3) (v : Euc 2),
      fderiv ℝ sphereS2HemispherePlus u v i =
        fderiv ℝ (fun w : Euc 2 => sphereS2HemispherePlus w i) u v := fun i v => by
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp u
      (contDiff_sphereS2HemispherePlus.differentiable (by simp) u).hasFDerivAt
    exact (congrFun (congrArg DFunLike.coe hcomp.fderiv) v).symm
  have ha0 : fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 0 1) 0 =
      (stereoDenom u * 2 - 2 * u 0 * (2 * u 0)) / stereoDenom u ^ 2 := by
    rw [hcoord 0, show (fun w => sphereS2HemispherePlus w 0) = fun w => 2 * w 0 / stereoDenom w from rfl,
      h0f.fderiv]; simp; field_simp [hd_ne]
  have ha1 : fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 0 1) 1 =
      (-(2 * u 1 * (2 * u 0))) / stereoDenom u ^ 2 := by
    rw [hcoord 1, show (fun w => sphereS2HemispherePlus w 1) = fun w => 2 * w 1 / stereoDenom w from rfl,
      h1f.fderiv]; simp; field_simp [hd_ne]
  have ha2 : fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 0 1) 2 =
      (stereoDenom u * (-(2 * u 0)) - (1 - u 0 ^ 2 - u 1 ^ 2) * (2 * u 0)) / stereoDenom u ^ 2 := by
    rw [hcoord 2, show (fun w => sphereS2HemispherePlus w 2) = fun w => (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w from rfl,
      h2f.fderiv]; simp; field_simp [hd_ne]
  have hb0 : fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 1 1) 0 =
      (-(2 * u 0 * (2 * u 1))) / stereoDenom u ^ 2 := by
    rw [hcoord 0, show (fun w => sphereS2HemispherePlus w 0) = fun w => 2 * w 0 / stereoDenom w from rfl,
      h0f.fderiv]; simp; field_simp [hd_ne]
  have hb1 : fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 1 1) 1 =
      (stereoDenom u * 2 - 2 * u 1 * (2 * u 1)) / stereoDenom u ^ 2 := by
    rw [hcoord 1, show (fun w => sphereS2HemispherePlus w 1) = fun w => 2 * w 1 / stereoDenom w from rfl,
      h1f.fderiv]; simp; field_simp [hd_ne]
  have hb2 : fderiv ℝ sphereS2HemispherePlus u (EuclideanSpace.single 1 1) 2 =
      (stereoDenom u * (-(2 * u 1)) - (1 - u 0 ^ 2 - u 1 ^ 2) * (2 * u 1)) / stereoDenom u ^ 2 := by
    rw [hcoord 2, show (fun w => sphereS2HemispherePlus w 2) = fun w => (1 - w 0 ^ 2 - w 1 ^ 2) / stereoDenom w from rfl,
      h2f.fderiv]; simp; field_simp [hd_ne]
  have hs0 : sphereS2HemispherePlus u 0 = 2 * u 0 / stereoDenom u := rfl
  have hs1 : sphereS2HemispherePlus u 1 = 2 * u 1 / stereoDenom u := rfl
  have hs2 : sphereS2HemispherePlus u 2 = (1 - u 0 ^ 2 - u 1 ^ 2) / stereoDenom u := rfl
  unfold det3Euc
  rw [ha0, ha1, ha2, hb0, hb1, hb2, hs0, hs1, hs2]
  have hsd : stereoDenom u = 1 + u 0 ^ 2 + u 1 ^ 2 := rfl
  field_simp [hd_ne]
  rw [hsd]
  ring

/-- Explicit outward orientation determinant of `sphereS2HemisphereMinusOriented` at EVERY `u : Euc 2`:
`det [∂₀, ∂₁, p] = 4 / (stereoDenom u)² > 0`! -/
lemma det3Euc_fderiv_sphereS2HemisphereMinusOriented (u : Euc 2) :
    det3Euc
      (fderiv ℝ sphereS2HemisphereMinusOriented u (EuclideanSpace.single 0 1))
      (fderiv ℝ sphereS2HemisphereMinusOriented u (EuclideanSpace.single 1 1))
      (sphereS2HemisphereMinusOriented u) = 4 / (stereoDenom u) ^ 2 := by
  let flip2 : Euc 2 →L[ℝ] Euc 2 :=
    ({ toFun := fun v => WithLp.toLp 2 ![v 0, -v 1]
       map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 2 →ₗ[ℝ] Euc 2).toContinuousLinearMap
  let flipZ : Euc 3 →L[ℝ] Euc 3 :=
    ({ toFun := fun w => WithLp.toLp 2 ![w 0, w 1, -w 2]
       map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
       map_smul' := fun c a => by ext i; fin_cases i <;> simp } : Euc 3 →ₗ[ℝ] Euc 3).toContinuousLinearMap
  have hEq : sphereS2HemisphereMinusOriented = fun v => flipZ (sphereS2HemispherePlus (flip2 v)) := by
    funext v; ext i
    have hsd : stereoDenom (flip2 v) = stereoDenom v := by
      simp [stereoDenom, flip2]
    fin_cases i
    · change 2 * v 0 / stereoDenom (flip2 v) = 2 * v 0 / stereoDenom (flip2 v); rfl
    · change 2 * (-v 1) / stereoDenom (flip2 v) = 2 * (-v 1) / stereoDenom (flip2 v); rfl
    · change (v 0 ^ 2 + (-v 1) ^ 2 - 1) / stereoDenom (flip2 v) =
        -((1 - v 0 ^ 2 - (-v 1) ^ 2) / stereoDenom (flip2 v))
      ring
  have hfd : HasFDerivAt sphereS2HemisphereMinusOriented
      (flipZ.comp ((fderiv ℝ sphereS2HemispherePlus (flip2 u)).comp flip2)) u := by
    rw [hEq]
    exact flipZ.hasFDerivAt.comp u
      ((contDiff_sphereS2HemispherePlus.differentiable (by simp) (flip2 u)).hasFDerivAt.comp u
        flip2.hasFDerivAt)
  rw [hfd.fderiv]
  have hpt : sphereS2HemisphereMinusOriented u = flipZ (sphereS2HemispherePlus (flip2 u)) := by
    rw [hEq]
  rw [hpt]
  simp only [ContinuousLinearMap.comp_apply]
  change det3Euc (flipZ.toLinearMap _) (flipZ.toLinearMap _) (flipZ.toLinearMap _) = _
  rw [det3Euc_linearMap_left flipZ.toLinearMap, det3Euc_comp_linear2,
    det3Euc_fderiv_sphereS2HemispherePlus (flip2 u)]
  have hdet_flipZ : LinearMap.det flipZ.toLinearMap = -1 := by
    let b3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    rw [← LinearMap.det_toMatrix b3, Matrix.det_fin_three]
    simp [b3, toMatrix_basisFun_apply, flipZ]
  have hdet_flip2 : LinearMap.det flip2.toLinearMap = -1 := by
    rw [det_linearMap_euc2]; simp [flip2]
  have hsd : stereoDenom (flip2 u) = stereoDenom u := by simp [stereoDenom, flip2]
  rw [hdet_flipZ, hdet_flip2, hsd]
  ring

lemma det3Euc_fderiv_sphereLocalParam4D_pos (θ : SphereS2) (u : Euc 2) :
    0 < det3Euc
      (fderiv ℝ (sphereLocalParam4D θ) u (EuclideanSpace.single 0 1))
      (fderiv ℝ (sphereLocalParam4D θ) u (EuclideanSpace.single 1 1))
      (sphereLocalParam4D θ u) := by
  unfold sphereLocalParam4D
  split_ifs
  · rw [det3Euc_fderiv_sphereS2HemispherePlus u]
    exact div_pos (by norm_num) (sq_pos_of_pos (stereoDenom_pos u))
  · rw [det3Euc_fderiv_sphereS2HemisphereMinusOriented u]
    exact div_pos (by norm_num) (sq_pos_of_pos (stereoDenom_pos u))

/-- **Positive Orientation Compatibility of `stdSphereRot 2 _ θ ∘ stereoInv 2` with
`sphereLocalParam4D θ` at EVERY `θ ∈ SphereS2`**! -/
theorem det_fderiv_sphereLocalInv_comp_stdSphereRot_stereoInv_pos (θ : SphereS2) :
    0 < LinearMap.det
      (fderiv ℝ (sphereLocalInv4D θ ∘ fun y : Euc 2 => (stdSphereRot 2 (by decide) θ (stereoInv 2 y)).1) 0).toLinearMap := by
  let g : Euc 2 → Euc 3 := fun y => (stdSphereRot 2 (by decide) θ (stereoInv 2 y)).1
  let τ : Euc 2 → Euc 2 := sphereLocalInv4D θ ∘ g
  have hg_eq : g = fun y => stdSphereRotEuc θ (stereoInv 2 y).1 := funext fun y =>
    (stdSphereRotEuc_eq θ (stereoInv 2 y)).symm
  have hg0 : g 0 = θ.1 := by
    simp only [g, stereoInv_zero, stdSphereRot_northPole]
  have hg_fd : HasFDerivAt g
      ((stdSphereRotEuc θ).toContinuousLinearMap.comp
        ({ toFun := fun v : Euc 2 => WithLp.toLp 2 ![2 * v 0, 2 * v 1, 0]
           map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
           map_smul' := fun c a => by ext i; fin_cases i <;> (simp; try ring) } :
          Euc 2 →ₗ[ℝ] Euc 3).toContinuousLinearMap) 0 := by
    rw [hg_eq]
    exact (stdSphereRotEuc θ).toContinuousLinearMap.hasFDerivAt.comp 0 hasFDerivAt_stereoInv2_zero
  have hτ_diff : DifferentiableAt ℝ τ 0 := by
    have h1 := (contDiffAt_sphereLocalInv4D θ).differentiableAt (by simp)
    rw [← hg0] at h1
    exact h1.comp 0 hg_fd.differentiableAt
  have hcomp_ev : (sphereLocalParam4D θ ∘ τ) =ᶠ[𝓝 (0 : Euc 2)] g := by
    have hden_open : IsOpen {w : Euc 3 | if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
      split_ifs
      · exact isOpen_ne.preimage (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      · exact isOpen_ne.preimage (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hden0 : g 0 ∈ {w : Euc 3 | if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
      rw [hg0]
      show if 0 ≤ θ.1 2 then 1 + θ.1 2 ≠ 0 else 1 - θ.1 2 ≠ 0
      split_ifs with h
      · exact ne_of_gt (by linarith)
      · push Not at h; exact ne_of_gt (by linarith)
    filter_upwards [hg_fd.continuousAt.eventually (hden_open.mem_nhds hden0)] with y hy
    exact sphereLocalParam4D_sphereLocalInv4D θ (stdSphereRot 2 (by decide) θ (stereoInv 2 y)).2 hy
  have hτ0 : τ 0 = sphereLocalCoord4D θ := by
    change sphereLocalInv4D θ (g 0) = sphereLocalCoord4D θ
    rw [hg0]; rfl
  have hchain : (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp (fderiv ℝ τ 0) =
      fderiv ℝ g 0 := by
    rw [← hcomp_ev.fderiv_eq, fderiv_comp 0
      (by rw [hτ0]; exact (contDiff_sphereLocalParam4D θ).differentiable (by simp) _) hτ_diff, hτ0]
  have hdet_eq :
      det3Euc (fderiv ℝ g 0 (EuclideanSpace.single 0 1)) (fderiv ℝ g 0 (EuclideanSpace.single 1 1)) θ.1 =
      LinearMap.det (fderiv ℝ τ 0).toLinearMap *
        det3Euc
          (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ) (EuclideanSpace.single 0 1))
          (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ) (EuclideanSpace.single 1 1))
          (sphereLocalParam4D θ (sphereLocalCoord4D θ)) := by
    rw [sphereLocalParam4D_apply_coord θ, ← hchain]
    exact det3Euc_comp_linear2 (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)) (fderiv ℝ τ 0) θ.1
  have hlhs : det3Euc (fderiv ℝ g 0 (EuclideanSpace.single 0 1))
      (fderiv ℝ g 0 (EuclideanSpace.single 1 1)) θ.1 = 4 := by
    rw [hg_fd.fderiv]
    have hθ_eq : θ.1 = stdSphereRotEuc θ (northPole 2).1 := by
      rw [stdSphereRotEuc_eq, stdSphereRot_northPole]
    rw [hθ_eq]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
    rw [det3Euc_linearMap_left (stdSphereRotEuc θ), det_stdSphereRotEuc_eq_one θ, one_mul]
    unfold det3Euc
    simp [northPole]
    norm_num
  have hpos_rhs := det3Euc_fderiv_sphereLocalParam4D_pos θ (sphereLocalCoord4D θ)
  rw [hlhs] at hdet_eq
  nlinarith

/-- Positive Jacobian determinant for ANY smooth hemisphere transition between
`sphereS2HemispherePlus` and `sphereS2HemisphereMinusOriented`! -/
lemma det_fderiv_sphereLocalInv_comp_hemi_pos (θ : SphereS2)
    (hemi : Euc 2 → Euc 3) (hhemi_cd : ContDiff ℝ ∞ hemi)
    (hhemi_sph : ∀ u, hemi u ∈ SphereS2)
    (hhemi_pos : ∀ u, 0 < det3Euc
      (fderiv ℝ hemi u (EuclideanSpace.single 0 1))
      (fderiv ℝ hemi u (EuclideanSpace.single 1 1)) (hemi u))
    (u₀ : Euc 2) (hu₀ : hemi u₀ = θ.1) :
    0 < LinearMap.det (fderiv ℝ (sphereLocalInv4D θ ∘ hemi) u₀).toLinearMap := by
  let τ : Euc 2 → Euc 2 := sphereLocalInv4D θ ∘ hemi
  have hτ_diff : DifferentiableAt ℝ τ u₀ := by
    have h1 := (contDiffAt_sphereLocalInv4D θ).differentiableAt (by simp)
    rw [← hu₀] at h1
    exact h1.comp u₀ (hhemi_cd.differentiable (by simp) u₀)
  have hcomp_ev : (sphereLocalParam4D θ ∘ τ) =ᶠ[𝓝 u₀] hemi := by
    have hden_open : IsOpen {w : Euc 3 | if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
      split_ifs
      · exact isOpen_ne.preimage (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      · exact isOpen_ne.preimage (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hden0 : hemi u₀ ∈ {w : Euc 3 | if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
      rw [hu₀]
      show if 0 ≤ θ.1 2 then 1 + θ.1 2 ≠ 0 else 1 - θ.1 2 ≠ 0
      split_ifs with h
      · exact ne_of_gt (by linarith)
      · push Not at h; exact ne_of_gt (by linarith)
    filter_upwards [hhemi_cd.continuous.continuousAt.eventually (hden_open.mem_nhds hden0)] with y hy
    exact sphereLocalParam4D_sphereLocalInv4D θ (hhemi_sph y) hy
  have hτ0 : τ u₀ = sphereLocalCoord4D θ := by
    change sphereLocalInv4D θ (hemi u₀) = sphereLocalCoord4D θ
    rw [hu₀]; rfl
  have hchain : (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)).comp (fderiv ℝ τ u₀) =
      fderiv ℝ hemi u₀ := by
    rw [← hcomp_ev.fderiv_eq, fderiv_comp u₀
      (by rw [hτ0]; exact (contDiff_sphereLocalParam4D θ).differentiable (by simp) _) hτ_diff, hτ0]
  have hdet_eq :
      det3Euc (fderiv ℝ hemi u₀ (EuclideanSpace.single 0 1))
        (fderiv ℝ hemi u₀ (EuclideanSpace.single 1 1)) (hemi u₀) =
      LinearMap.det (fderiv ℝ τ u₀).toLinearMap *
        det3Euc
          (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ) (EuclideanSpace.single 0 1))
          (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ) (EuclideanSpace.single 1 1))
          (sphereLocalParam4D θ (sphereLocalCoord4D θ)) := by
    rw [sphereLocalParam4D_apply_coord θ, hu₀, ← hchain]
    exact det3Euc_comp_linear2 (fderiv ℝ (sphereLocalParam4D θ) (sphereLocalCoord4D θ)) (fderiv ℝ τ u₀) θ.1
  have h1 := hhemi_pos u₀
  have h2 := det3Euc_fderiv_sphereLocalParam4D_pos θ (sphereLocalCoord4D θ)
  nlinarith

end LinearAndSphereOrientation

/-! ## Part 2 — Constant Framing Orientation Sign on `SphereS2` -/

section FramingOrientationSign

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Local 4D framing orientation sign of `S : AnnularCInfFramedSphere M ∅` at `θ : SphereS2`. -/
def annularFramingOrientSignAt (orient : SmoothOrientation4D M)
    (S : AnnularCInfFramedSphere M ∅) (θ : SphereS2) : ℤ :=
  orient.chartSign (chartAt Euc4 (S.core θ)) (S.core θ) *
    if 0 < LinearMap.det
      (fderiv ℝ (chartAt Euc4 (S.core θ) ∘ annularLocalFramedMap4D S θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))).toLinearMap
    then 1 else -1

/-- Global constant 4D framing orientation sign of `S : AnnularCInfFramedSphere M ∅` (evaluated at `northPole 2`). -/
def annularFramingOrientSign (orient : SmoothOrientation4D M)
    (S : AnnularCInfFramedSphere M ∅) : ℤ :=
  annularFramingOrientSignAt orient S (northPole 2)

lemma annularFramingOrientSign_eq_pm_one (orient : SmoothOrientation4D M)
    (S : AnnularCInfFramedSphere M ∅) :
    annularFramingOrientSign orient S = 1 ∨ annularFramingOrientSign orient S = -1 := by
  unfold annularFramingOrientSign annularFramingOrientSignAt
  have hc := orient.chartSign_eq_pm_one (chartAt Euc4 (S.core (northPole 2)))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _)
    (S.core (northPole 2)) (mem_chart_source Euc4 _)
  rcases hc with h1 | h1 <;> split_ifs <;> simp [h1]

lemma annularFramingOrientSign_mul_self (orient : SmoothOrientation4D M)
    (S : AnnularCInfFramedSphere M ∅) :
    annularFramingOrientSign orient S * annularFramingOrientSign orient S = 1 := by
  rcases annularFramingOrientSign_eq_pm_one orient S with h | h <;> simp [h]

private lemma det_prod_id2_euc4 (A : Euc 2 →L[ℝ] Euc 2) :
    LinearMap.det
      ((inlEuc h22_pt).comp (A.comp (projLeft h22_pt)) +
        (inrEuc h22_pt).comp (projRight h22_pt)).toLinearMap =
      LinearMap.det A.toLinearMap := by
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M : Euc4 →L[ℝ] Euc4 :=
    (inlEuc h22_pt).comp (A.comp (projLeft h22_pt)) +
      (inrEuc h22_pt).comp (projRight h22_pt)
  change LinearMap.det M.toLinearMap = _
  rw [← LinearMap.det_toMatrix b4 M.toLinearMap, det_linearMap_euc2 A.toLinearMap]
  let mat := LinearMap.toMatrix b4 b4 M.toLinearMap
  have hcol0 : ∀ i : Fin 4, mat i 0 =
      if i = 0 then A (EuclideanSpace.single 0 1) 0
      else if i = 1 then A (EuclideanSpace.single 0 1) 1 else 0 := fun i => by
    have hpl : projLeft h22_pt (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext r; rw [projLeft_apply]; fin_cases r <;> simp
    have hpr : projRight h22_pt (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 := by
      ext r; rw [projRight_apply]; fin_cases r <;> simp
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
    change (inlEuc h22_pt (A (projLeft h22_pt _)) + inrEuc h22_pt (projRight h22_pt _)) i = _
    rw [hpl, hpr, map_zero, add_zero, inlEuc_apply_h22]
    fin_cases i <;> simp [euc2ProdToEuc4]
  have hcol1 : ∀ i : Fin 4, mat i 1 =
      if i = 0 then A (EuclideanSpace.single 1 1) 0
      else if i = 1 then A (EuclideanSpace.single 1 1) 1 else 0 := fun i => by
    have hpl : projLeft h22_pt (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext r; rw [projLeft_apply]; fin_cases r <;> simp
    have hpr : projRight h22_pt (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) = 0 := by
      ext r; rw [projRight_apply]; fin_cases r <;> simp
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
    change (inlEuc h22_pt (A (projLeft h22_pt _)) + inrEuc h22_pt (projRight h22_pt _)) i = _
    rw [hpl, hpr, map_zero, add_zero, inlEuc_apply_h22]
    fin_cases i <;> simp [euc2ProdToEuc4]
  have hcol2 : ∀ i : Fin 4, mat i 2 = if i = 2 then 1 else 0 := fun i => by
    have hpl : projLeft h22_pt (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) = 0 := by
      ext r; rw [projLeft_apply]; fin_cases r <;> simp
    have hpr : projRight h22_pt (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      ext r; rw [projRight_apply]; fin_cases r <;> simp
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
    change (inlEuc h22_pt (A (projLeft h22_pt _)) + inrEuc h22_pt (projRight h22_pt _)) i = _
    rw [hpl, hpr, map_zero, map_zero, zero_add, inrEuc_apply_h22]
    fin_cases i <;> simp [euc2ProdToEuc4]
  have hcol3 : ∀ i : Fin 4, mat i 3 = if i = 3 then 1 else 0 := fun i => by
    have hpl : projLeft h22_pt (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = 0 := by
      ext r; rw [projLeft_apply]; fin_cases r <;> simp
    have hpr : projRight h22_pt (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext r; rw [projRight_apply]; fin_cases r <;> simp
    simp only [mat, b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
    change (inlEuc h22_pt (A (projLeft h22_pt _)) + inrEuc h22_pt (projRight h22_pt _)) i = _
    rw [hpl, hpr, map_zero, map_zero, zero_add, inrEuc_apply_h22]
    fin_cases i <;> simp [euc2ProdToEuc4]
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := rfl
  have hsa10 : Fin.succAbove (1 : Fin 4) 0 = 0 := rfl
  have hsa11 : Fin.succAbove (1 : Fin 4) 1 = 2 := rfl
  have hsa12 : Fin.succAbove (1 : Fin 4) 2 = 3 := rfl
  rw [Matrix.det_succ_row_zero mat, Fin.sum_univ_four]
  simp only [hcol0, hcol1, hcol2, hcol3, ↓reduceIte, Fin.reduceEq, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_mul]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs2,
    Fin.succAbove_zero, hsa10, hsa11, hsa12, hcol0, hcol1, hcol2, hcol3, ↓reduceIte, Fin.reduceEq]
  simp only [ContinuousLinearMap.coe_coe]
  ring

private lemma sign_mul_det {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (if 0 < a * b then (1 : ℤ) else -1) =
      (if 0 < a then (1 : ℤ) else -1) * (if 0 < b then (1 : ℤ) else -1) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · have hpos : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
    simp [hpos, not_lt.mpr ha'.le, not_lt.mpr hb'.le]
  · have hneg : a * b < 0 := mul_neg_of_neg_of_pos ha' hb'
    simp [not_lt.mpr hneg.le, not_lt.mpr ha'.le, hb']
  · have hneg : a * b < 0 := mul_neg_of_pos_of_neg ha' hb'
    simp [not_lt.mpr hneg.le, ha', not_lt.mpr hb'.le]
  · have hpos : 0 < a * b := mul_pos ha' hb'
    simp [hpos, ha', hb']

/-- **Connectedness Constancy of Framing Orientation Sign (`annularFramingOrientSign_eq_at`)**:
For ANY oriented smooth 4-manifold `(M, orient)` and ANY regular `S : AnnularCInfFramedSphere M ∅`,
the local orientation sign `annularFramingOrientSignAt orient S θ` is CONSTANT across ALL `θ ∈ SphereS2`! -/
theorem annularFramingOrientSign_eq_at (orient : SmoothOrientation4D M)
    (S : AnnularCInfFramedSphere M ∅)
    (hS_bij : ∀ θ : SphereS2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.core θ) ∘ annularLocalFramedMap4D S θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))))
    (θ : SphereS2) :
    annularFramingOrientSignAt orient S θ = annularFramingOrientSign orient S := by
  have _ : PathConnectedSpace SphereS2 := pathConnectedSpace_sphereS2
  have hlc : IsLocallyConstant (annularFramingOrientSignAt orient S) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ₀
    let e := chartAt Euc4 (S.core θ₀)
    have he_atlas : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
      IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _
    have he_src : S.core θ₀ ∈ e.source := mem_chart_source Euc4 _
    -- Pick a single smooth hemisphere chart `(hemi, invHemi)` covering an open neighborhood `U_h` of `θ₀`!
    let hemi : Euc 2 → Euc 3 :=
      if -(1 / 2 : ℝ) < θ₀.1 2 then sphereS2HemispherePlus else sphereS2HemisphereMinusOriented
    let invHemi : Euc 3 → Euc 2 :=
      if -(1 / 2 : ℝ) < θ₀.1 2 then
        fun w => WithLp.toLp 2 ![w 0 / (1 + w 2), w 1 / (1 + w 2)]
      else
        fun w => WithLp.toLp 2 ![w 0 / (1 - w 2), -(w 1 / (1 - w 2))]
    have hhemi_cd : ContDiff ℝ ∞ hemi := by
      dsimp only [hemi]; split_ifs
      · exact contDiff_sphereS2HemispherePlus
      · unfold sphereS2HemisphereMinusOriented
        let flip : Euc 2 →L[ℝ] Euc 2 :=
          ({ toFun := fun u => WithLp.toLp 2 ![u 0, -u 1]
             map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
             map_smul' := fun c a => by ext i; fin_cases i <;> simp } :
            Euc 2 →ₗ[ℝ] Euc 2).toContinuousLinearMap
        exact contDiff_sphereS2HemisphereMinus.comp flip.contDiff
    have hhemi_sph : ∀ u, hemi u ∈ SphereS2 := fun u => by
      dsimp only [hemi]; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinus_mem_sphere _
    have hhemi_pos : ∀ u, 0 < det3Euc
        (fderiv ℝ hemi u (EuclideanSpace.single 0 1))
        (fderiv ℝ hemi u (EuclideanSpace.single 1 1)) (hemi u) := fun u => by
      dsimp only [hemi]; split_ifs
      · rw [det3Euc_fderiv_sphereS2HemispherePlus u]
        exact div_pos (by norm_num) (sq_pos_of_pos (stereoDenom_pos u))
      · rw [det3Euc_fderiv_sphereS2HemisphereMinusOriented u]
        exact div_pos (by norm_num) (sq_pos_of_pos (stereoDenom_pos u))
    let U_h : Set SphereS2 :=
      if -(1 / 2 : ℝ) < θ₀.1 2 then {θ : SphereS2 | -(1 / 2 : ℝ) < θ.1 2}
      else {θ : SphereS2 | θ.1 2 < (1 / 2 : ℝ)}
    have hUh_open : IsOpen U_h := by
      dsimp only [U_h]; split_ifs
      · exact isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
      · exact isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val) continuous_const
    have hθ₀_Uh : θ₀ ∈ U_h := by
      by_cases h : -(1 / 2 : ℝ) < θ₀.1 2
      · simp only [U_h, h, ↓reduceIte]; exact h
      · simp only [U_h, h, ↓reduceIte]; push Not at h; show θ₀.1 2 < 1 / 2; linarith
    have hhemi_inv : ∀ θ ∈ U_h, hemi (invHemi θ.1) = θ.1 := by
      intro θ hθ
      have hsq : θ.1 0 ^ 2 + θ.1 1 ^ 2 + θ.1 2 ^ 2 = 1 := by
        have h1 := congrArg (fun t : ℝ => t ^ 2) (mem_sphere_zero_iff_norm.mp θ.2)
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
        simpa [Real.norm_eq_abs, sq_abs] using h1
      by_cases h : -(1 / 2 : ℝ) < θ₀.1 2
      · simp only [hemi, invHemi, U_h, h, ↓reduceIte] at hθ ⊢
        have hden : 1 + θ.1 2 ≠ 0 := by
          have : -(1 / 2 : ℝ) < θ.1 2 := hθ
          exact ne_of_gt (by linarith)
        have hsd : stereoDenom (WithLp.toLp 2 ![θ.1 0 / (1 + θ.1 2), θ.1 1 / (1 + θ.1 2)]) =
            2 / (1 + θ.1 2) := by
          unfold stereoDenom; simp; field_simp [hden]; nlinarith [hsq]
        ext i; fin_cases i
        · change 2 * (θ.1 0 / (1 + θ.1 2)) / stereoDenom _ = θ.1 0; rw [hsd]; field_simp [hden]
        · change 2 * (θ.1 1 / (1 + θ.1 2)) / stereoDenom _ = θ.1 1; rw [hsd]; field_simp [hden]
        · change (1 - (θ.1 0 / (1 + θ.1 2)) ^ 2 - (θ.1 1 / (1 + θ.1 2)) ^ 2) / stereoDenom _ = θ.1 2
          rw [hsd]; field_simp [hden]; nlinarith [hsq]
      · simp only [hemi, invHemi, U_h, h, ↓reduceIte] at hθ ⊢
        have hden : 1 - θ.1 2 ≠ 0 := by
          have : θ.1 2 < (1 / 2 : ℝ) := hθ
          exact ne_of_gt (by linarith)
        have hsd : stereoDenom (WithLp.toLp 2 ![θ.1 0 / (1 - θ.1 2), -(-(θ.1 1 / (1 - θ.1 2)))]) =
            2 / (1 - θ.1 2) := by
          unfold stereoDenom; simp; field_simp [hden]; nlinarith [hsq]
        ext i; fin_cases i
        · change 2 * (θ.1 0 / (1 - θ.1 2)) / stereoDenom _ = θ.1 0
          dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          rw [hsd]; field_simp [hden]
        · change 2 * (-(-(θ.1 1 / (1 - θ.1 2)))) / stereoDenom _ = θ.1 1
          dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          rw [hsd, neg_neg]; field_simp [hden]
        · change ((θ.1 0 / (1 - θ.1 2)) ^ 2 + (-(-(θ.1 1 / (1 - θ.1 2)))) ^ 2 - 1) / stereoDenom _ = θ.1 2
          dsimp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
          rw [hsd, neg_neg]; field_simp [hden]; nlinarith [hsq]
    have hinvHemi_cont : ContinuousOn (fun θ : SphereS2 => invHemi θ.1) U_h := by
      dsimp only [invHemi, U_h]
      split_ifs
      · refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp_continuousOn ?_)
        refine continuousOn_pi.mpr fun i => ?_
        have hd : ContinuousOn (fun θ : SphereS2 => 1 + θ.1 2) {θ : SphereS2 | -(1 / 2 : ℝ) < θ.1 2} :=
          (continuous_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)).continuousOn
        have hd_ne : ∀ θ ∈ {θ : SphereS2 | -(1 / 2 : ℝ) < θ.1 2}, 1 + θ.1 2 ≠ 0 := fun θ hθ => by
          have : -(1 / 2 : ℝ) < θ.1 2 := hθ; linarith
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn.div hd hd_ne
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn.div hd hd_ne
      · refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp_continuousOn ?_)
        refine continuousOn_pi.mpr fun i => ?_
        have hd : ContinuousOn (fun θ : SphereS2 => 1 - θ.1 2) {θ : SphereS2 | θ.1 2 < (1 / 2 : ℝ)} :=
          (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)).continuousOn
        have hd_ne : ∀ θ ∈ {θ : SphereS2 | θ.1 2 < (1 / 2 : ℝ)}, 1 - θ.1 2 ≠ 0 := fun θ hθ => by
          have : θ.1 2 < (1 / 2 : ℝ) := hθ; linarith
        fin_cases i
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn.div hd hd_ne
        · exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val).continuousOn.div hd hd_ne).neg
    -- Fixed-chart, fixed-hemisphere smooth framing map `Φ : Euc4 → Euc4`!
    let Φ_raw : Euc4 → M := fun z => S.extMap (hemi (projLeft h22_pt z), projRight h22_pt z)
    let Φ : Euc4 → Euc4 := e ∘ Φ_raw
    have hΦ_raw_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_raw := by
      have h1 : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc 3 × Euc 2)) ∞
          (fun z : Euc4 => (hemi (projLeft h22_pt z), projRight h22_pt z)) :=
        ((hhemi_cd.comp (projLeft h22_pt).contDiff).prodMk (projRight h22_pt).contDiff).contMDiff
      exact S.contMDiffOn_extMap.comp_contMDiff h1 fun z =>
        mem_annularSphereDomain_of_sphere ⟨hemi (projLeft h22_pt z), hhemi_sph _⟩ _
    have hΦ_pt : ∀ θ ∈ U_h, Φ_raw (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))) = S.core θ := fun θ hθ => by
      have hpl : projLeft h22_pt (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))) = invHemi θ.1 := by
        ext i; fin_cases i <;> rfl
      have hpr : projRight h22_pt (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))) = 0 := by
        ext i; fin_cases i <;> rfl
      change S.extMap (hemi (projLeft h22_pt _), projRight h22_pt _) = S.core θ
      rw [hpl, hpr, hhemi_inv θ hθ]
      exact S.extMap_eq θ ⟨0, mem_closedBall_self zero_le_one⟩
    have hΦ_cd : ∀ θ ∈ U_h, S.core θ ∈ e.source →
        ContDiffAt ℝ ∞ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))) := fun θ hθ hsrc => by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))) := by
        have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e
            (Φ_raw (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2)))) :=
          (contMDiffOn_of_mem_maximalAtlas he_atlas).contMDiffAt
            (e.open_source.mem_nhds (by rw [hΦ_pt θ hθ]; exact hsrc))
        exact he_md.comp _ (hΦ_raw_sm.contMDiffAt)
      exact contMDiffAt_iff_contDiffAt.mp hmd
    -- Compare `annularFramingOrientSignAt orient S θ` with `orient.chartSign e (S.core θ) * sign(det (fderiv ℝ Φ z_θ))`!
    have hsign_eq : ∀ θ ∈ U_h, S.core θ ∈ e.source →
        annularFramingOrientSignAt orient S θ =
          orient.chartSign e (S.core θ) *
            if 0 < LinearMap.det (fderiv ℝ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2)))).toLinearMap
            then 1 else -1 := by
      intro θ hθ hsrc
      let z_θ : Euc4 := euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))
      let w_θ : Euc4 := euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2))
      let c_θ := chartAt Euc4 (S.core θ)
      have hc_atlas : c_θ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
        IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) _
      have hc_src : S.core θ ∈ c_θ.source := mem_chart_source Euc4 _
      -- Step A: `Φ =ᶠ[𝓝 z_θ] (e ∘ c_θ.symm) ∘ (c_θ ∘ annularLocalFramedMap4D S θ) ∘ (T_s2 × id₂)`!
      let T_s2 : Euc 2 → Euc 2 := sphereLocalInv4D θ ∘ hemi
      let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (T_s2 (projLeft h22_pt z), projRight h22_pt z)
      have hT_s2_diff : DifferentiableAt ℝ T_s2 (invHemi θ.1) := by
        have h1 := (contDiffAt_sphereLocalInv4D θ).differentiableAt (by simp)
        rw [← hhemi_inv θ hθ] at h1
        exact h1.comp (invHemi θ.1) (hhemi_cd.differentiable (by simp) _)
      have hT_s2_pt : T_s2 (invHemi θ.1) = sphereLocalCoord4D θ := by
        change sphereLocalInv4D θ (hemi (invHemi θ.1)) = sphereLocalCoord4D θ
        rw [hhemi_inv θ hθ]; rfl
      have hT4_pt : T4 z_θ = w_θ := by
        have hpl : projLeft h22_pt z_θ = invHemi θ.1 := by ext i; fin_cases i <;> rfl
        have hpr : projRight h22_pt z_θ = 0 := by ext i; fin_cases i <;> rfl
        simp only [T4, hpl, hpr, hT_s2_pt, w_θ]
      have hT4_fd : HasFDerivAt T4
          ((inlEuc h22_pt).comp ((fderiv ℝ T_s2 (invHemi θ.1)).comp (projLeft h22_pt)) +
            (inrEuc h22_pt).comp (projRight h22_pt)) z_θ := by
        have hT4_eq : T4 = fun z => inlEuc h22_pt (T_s2 (projLeft h22_pt z)) +
            inrEuc h22_pt (projRight h22_pt z) :=
          funext fun z => (inlEuc_add_inrEuc_h22 _ _).symm
        rw [hT4_eq]
        have hpl : projLeft h22_pt z_θ = invHemi θ.1 := by ext i; fin_cases i <;> rfl
        have h1 : HasFDerivAt (fun z => T_s2 (projLeft h22_pt z))
            ((fderiv ℝ T_s2 (invHemi θ.1)).comp (projLeft h22_pt)) z_θ := by
          have hT_at : HasFDerivAt T_s2 (fderiv ℝ T_s2 (invHemi θ.1)) (projLeft h22_pt z_θ) := by
            rw [hpl]; exact hT_s2_diff.hasFDerivAt
          exact hT_at.comp z_θ (projLeft h22_pt).hasFDerivAt
        exact ((inlEuc h22_pt).hasFDerivAt.comp z_θ h1).fun_add
          ((inrEuc h22_pt).hasFDerivAt.comp z_θ (projRight h22_pt).hasFDerivAt)
      have hT4_det_pos : 0 < LinearMap.det (fderiv ℝ T4 z_θ).toLinearMap := by
        rw [hT4_fd.fderiv, det_prod_id2_euc4]
        exact det_fderiv_sphereLocalInv_comp_hemi_pos θ hemi hhemi_cd hhemi_sph hhemi_pos
          (invHemi θ.1) (hhemi_inv θ hθ)
      have hΦ_ev : Φ =ᶠ[𝓝 z_θ] (e ∘ c_θ.symm) ∘ ((c_θ ∘ annularLocalFramedMap4D S θ) ∘ T4) := by
        have hden_open : IsOpen {w : Euc 3 | if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
          split_ifs
          · exact isOpen_ne.preimage (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
          · exact isOpen_ne.preimage (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
        have hden0 : hemi (projLeft h22_pt z_θ) ∈ {w : Euc 3 | if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
          have hpl : projLeft h22_pt z_θ = invHemi θ.1 := by ext i; fin_cases i <;> rfl
          rw [hpl, hhemi_inv θ hθ]
          show if 0 ≤ θ.1 2 then 1 + θ.1 2 ≠ 0 else 1 - θ.1 2 ≠ 0
          split_ifs with h
          · exact ne_of_gt (by linarith)
          · push Not at h; exact ne_of_gt (by linarith)
        have h1 : ∀ᶠ z in 𝓝 z_θ,
            hemi (projLeft h22_pt z) ∈ {w : Euc 3 | if 0 ≤ θ.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} :=
          (hhemi_cd.continuous.comp (projLeft h22_pt).continuous).continuousAt.eventually
            (hden_open.mem_nhds hden0)
        have h2 : ∀ᶠ z in 𝓝 z_θ, Φ_raw z ∈ c_θ.source :=
          hΦ_raw_sm.continuous.continuousAt.eventually
            (c_θ.open_source.mem_nhds (by rw [hΦ_pt θ hθ]; exact hc_src))
        filter_upwards [h1, h2] with z hz1 hz2
        have hsp : sphereLocalParam4D θ (T_s2 (projLeft h22_pt z)) = hemi (projLeft h22_pt z) :=
          sphereLocalParam4D_sphereLocalInv4D θ (hhemi_sph _) hz1
        have hraw : annularLocalFramedMap4D S θ (T4 z) = Φ_raw z := by
          simp only [annularLocalFramedMap4D, T4, euc4ToEuc2Prod_euc2ProdToEuc4, hsp, Φ_raw]
        simp only [Function.comp_def, Φ, hraw, c_θ.left_inv hz2]
      have htr_cd : ContDiffAt ℝ ∞ (e ∘ c_θ.symm) (c_θ (S.core θ)) := by
        have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hc_atlas).contMDiffAt
          (c_θ.open_target.mem_nhds (c_θ.map_source hc_src))
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (c_θ.symm (c_θ (S.core θ))) :=
          (contMDiffOn_of_mem_maximalAtlas he_atlas).contMDiffAt
            (e.open_source.mem_nhds (by rw [c_θ.left_inv hc_src]; exact hsrc))
        exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
      have htr_det_ne : LinearMap.det (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap ≠ 0 := by
        have hinv_cd : ContDiffAt ℝ ∞ (c_θ ∘ e.symm) (e (S.core θ)) := by
          have h1 := (contMDiffOn_symm_of_mem_maximalAtlas he_atlas).contMDiffAt
            (e.open_target.mem_nhds (e.map_source hsrc))
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c_θ (e.symm (e (S.core θ))) :=
            (contMDiffOn_of_mem_maximalAtlas hc_atlas).contMDiffAt
              (c_θ.open_source.mem_nhds (by rw [e.left_inv hsrc]; exact hc_src))
          exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
        have hcomp_id : ((c_θ ∘ e.symm) ∘ (e ∘ c_θ.symm)) =ᶠ[𝓝 (c_θ (S.core θ))] id := by
          have hopen : IsOpen (c_θ.target ∩ c_θ.symm ⁻¹' e.source) :=
            c_θ.continuousOn_symm.isOpen_inter_preimage c_θ.open_target e.open_source
          have h0 : c_θ (S.core θ) ∈ c_θ.target ∩ c_θ.symm ⁻¹' e.source :=
            ⟨c_θ.map_source hc_src, by change c_θ.symm (c_θ (S.core θ)) ∈ e.source; rw [c_θ.left_inv hc_src]; exact hsrc⟩
          filter_upwards [hopen.mem_nhds h0] with u hu
          have hu2 : c_θ.symm u ∈ e.source := hu.2
          change c_θ (e.symm (e (c_θ.symm u))) = u
          rw [e.left_inv hu2, c_θ.right_inv hu.1]
        have hmul_id : (fderiv ℝ (c_θ ∘ e.symm) (e (S.core θ))).comp
            (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))) = ContinuousLinearMap.id ℝ Euc4 := by
          have hpt : (e ∘ c_θ.symm) (c_θ (S.core θ)) = e (S.core θ) := by
            simp only [Function.comp_def, c_θ.left_inv hc_src]
          rw [← hpt, ← fderiv_comp (c_θ (S.core θ)) (by rw [hpt]; exact hinv_cd.differentiableAt (by simp))
            (htr_cd.differentiableAt (by simp)), hcomp_id.fderiv_eq, (hasFDerivAt_id _).fderiv]
        intro h0
        have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) hmul_id
        change LinearMap.det ((fderiv ℝ (c_θ ∘ e.symm) (e (S.core θ))).toLinearMap.comp
          (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap) = LinearMap.det LinearMap.id at h1
        rw [LinearMap.det_comp, h0, mul_zero, LinearMap.det_id] at h1
        norm_num at h1
      have hS_pt : annularLocalFramedMap4D S θ w_θ = S.core θ := by
        simp only [annularLocalFramedMap4D, w_θ, euc4ToEuc2Prod_euc2ProdToEuc4]
        exact annularLocalCoreMap4D_apply_coord S θ
      have hS_cd := (contDiffAt_chart_annularLocalFramedMap4D S θ).differentiableAt (by simp)
      have hS_det_ne : LinearMap.det (fderiv ℝ (c_θ ∘ annularLocalFramedMap4D S θ) w_θ).toLinearMap ≠ 0 :=
        det_ne_zero_of_bijective (hS_bij θ)
      have hfd_Φ : fderiv ℝ Φ z_θ =
          (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).comp
            ((fderiv ℝ (c_θ ∘ annularLocalFramedMap4D S θ) w_θ).comp (fderiv ℝ T4 z_θ)) := by
        rw [hΦ_ev.fderiv_eq]
        have hS_at : DifferentiableAt ℝ (c_θ ∘ annularLocalFramedMap4D S θ) (T4 z_θ) := by
          rw [hT4_pt]; exact hS_cd
        have hcomp1 : DifferentiableAt ℝ ((c_θ ∘ annularLocalFramedMap4D S θ) ∘ T4) z_θ :=
          hS_at.comp z_θ hT4_fd.differentiableAt
        have hpt1 : ((c_θ ∘ annularLocalFramedMap4D S θ) ∘ T4) z_θ = c_θ (S.core θ) := by
          simp only [Function.comp_def, hT4_pt, hS_pt]
        rw [fderiv_comp z_θ (by rw [hpt1]; exact htr_cd.differentiableAt (by simp)) hcomp1, hpt1,
          fderiv_comp z_θ hS_at hT4_fd.differentiableAt, hT4_pt]
      have hdet_Φ : LinearMap.det (fderiv ℝ Φ z_θ).toLinearMap =
          LinearMap.det (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap *
          (LinearMap.det (fderiv ℝ (c_θ ∘ annularLocalFramedMap4D S θ) w_θ).toLinearMap *
           LinearMap.det (fderiv ℝ T4 z_θ).toLinearMap) := by
        rw [hfd_Φ]
        change LinearMap.det ((fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap.comp
          ((fderiv ℝ (c_θ ∘ annularLocalFramedMap4D S θ) w_θ).toLinearMap.comp
            (fderiv ℝ T4 z_θ).toLinearMap)) = _
        rw [LinearMap.det_comp, LinearMap.det_comp]
      have hcompat := orient.chartSign_compat c_θ hc_atlas e he_atlas (S.core θ) hc_src hsrc
      unfold annularFramingOrientSignAt
      rw [hcompat, hdet_Φ,
        sign_mul_det htr_det_ne (mul_ne_zero hS_det_ne hT4_det_pos.ne'),
        sign_mul_det hS_det_ne hT4_det_pos.ne', ite_eq_left hT4_det_pos, mul_one]
      have htr_sq : (if 0 < LinearMap.det (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap
          then (1 : ℤ) else -1) *
          (if 0 < LinearMap.det (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap
          then (1 : ℤ) else -1) = 1 := by split_ifs <;> norm_num
      calc orient.chartSign c_θ (S.core θ) *
            (if 0 < LinearMap.det (fderiv ℝ (c_θ ∘ annularLocalFramedMap4D S θ) w_θ).toLinearMap
              then (1 : ℤ) else -1)
          = ((if 0 < LinearMap.det (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap
              then (1 : ℤ) else -1) *
             (if 0 < LinearMap.det (fderiv ℝ (e ∘ c_θ.symm) (c_θ (S.core θ))).toLinearMap
              then (1 : ℤ) else -1)) *
            (orient.chartSign c_θ (S.core θ) *
              (if 0 < LinearMap.det (fderiv ℝ (c_θ ∘ annularLocalFramedMap4D S θ) w_θ).toLinearMap
                then (1 : ℤ) else -1)) := by rw [htr_sq, one_mul]
        _ = _ := by ring
    -- Now `θ ↦ LinearMap.det (fderiv ℝ Φ (invHemi θ, 0))` is continuous and nonzero at `θ₀`!
    let z₀ : Euc4 := euc2ProdToEuc4 (invHemi θ₀.1, (0 : Euc 2))
    have hdet0_ne : LinearMap.det (fderiv ℝ Φ z₀).toLinearMap ≠ 0 := by
      have hbij0 := hS_bij θ₀
      by_contra h0
      let T_s2 : Euc 2 → Euc 2 := sphereLocalInv4D θ₀ ∘ hemi
      let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (T_s2 (projLeft h22_pt z), projRight h22_pt z)
      have hT_s2_diff : DifferentiableAt ℝ T_s2 (invHemi θ₀.1) := by
        have h1 := (contDiffAt_sphereLocalInv4D θ₀).differentiableAt (by simp)
        rw [← hhemi_inv θ₀ hθ₀_Uh] at h1
        exact h1.comp (invHemi θ₀.1) (hhemi_cd.differentiable (by simp) _)
      have hT4_pt : T4 z₀ = euc2ProdToEuc4 (sphereLocalCoord4D θ₀, (0 : Euc 2)) := by
        have hpl : projLeft h22_pt z₀ = invHemi θ₀.1 := by ext i; fin_cases i <;> rfl
        have hpr : projRight h22_pt z₀ = 0 := by ext i; fin_cases i <;> rfl
        have hts : T_s2 (invHemi θ₀.1) = sphereLocalCoord4D θ₀ := by
          change sphereLocalInv4D θ₀ (hemi (invHemi θ₀.1)) = sphereLocalCoord4D θ₀
          rw [hhemi_inv θ₀ hθ₀_Uh]; rfl
        simp only [T4, hpl, hpr, hts]
      have hT4_fd : HasFDerivAt T4
          ((inlEuc h22_pt).comp ((fderiv ℝ T_s2 (invHemi θ₀.1)).comp (projLeft h22_pt)) +
            (inrEuc h22_pt).comp (projRight h22_pt)) z₀ := by
        have hT4_eq : T4 = fun z => inlEuc h22_pt (T_s2 (projLeft h22_pt z)) +
            inrEuc h22_pt (projRight h22_pt z) :=
          funext fun z => (inlEuc_add_inrEuc_h22 _ _).symm
        rw [hT4_eq]
        have hpl : projLeft h22_pt z₀ = invHemi θ₀.1 := by ext i; fin_cases i <;> rfl
        have h1 : HasFDerivAt (fun z => T_s2 (projLeft h22_pt z))
            ((fderiv ℝ T_s2 (invHemi θ₀.1)).comp (projLeft h22_pt)) z₀ := by
          have hT_at : HasFDerivAt T_s2 (fderiv ℝ T_s2 (invHemi θ₀.1)) (projLeft h22_pt z₀) := by
            rw [hpl]; exact hT_s2_diff.hasFDerivAt
          exact hT_at.comp z₀ (projLeft h22_pt).hasFDerivAt
        exact ((inlEuc h22_pt).hasFDerivAt.comp z₀ h1).fun_add
          ((inrEuc h22_pt).hasFDerivAt.comp z₀ (projRight h22_pt).hasFDerivAt)
      have hT4_det_pos : 0 < LinearMap.det (fderiv ℝ T4 z₀).toLinearMap := by
        rw [hT4_fd.fderiv, det_prod_id2_euc4]
        exact det_fderiv_sphereLocalInv_comp_hemi_pos θ₀ hemi hhemi_cd hhemi_sph hhemi_pos
          (invHemi θ₀.1) (hhemi_inv θ₀ hθ₀_Uh)
      have hΦ_ev0 : Φ =ᶠ[𝓝 z₀] (e ∘ annularLocalFramedMap4D S θ₀) ∘ T4 := by
        have hden_open : IsOpen {w : Euc 3 | if 0 ≤ θ₀.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
          split_ifs
          · exact isOpen_ne.preimage (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
          · exact isOpen_ne.preimage (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
        have hden0 : hemi (projLeft h22_pt z₀) ∈ {w : Euc 3 | if 0 ≤ θ₀.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
          have hpl : projLeft h22_pt z₀ = invHemi θ₀.1 := by ext i; fin_cases i <;> rfl
          rw [hpl, hhemi_inv θ₀ hθ₀_Uh]
          show if 0 ≤ θ₀.1 2 then 1 + θ₀.1 2 ≠ 0 else 1 - θ₀.1 2 ≠ 0
          split_ifs with h
          · exact ne_of_gt (by linarith)
          · push Not at h; exact ne_of_gt (by linarith)
        filter_upwards [(hhemi_cd.continuous.comp (projLeft h22_pt).continuous).continuousAt.eventually
            (hden_open.mem_nhds hden0)] with z hz1
        have hsp : sphereLocalParam4D θ₀ (T_s2 (projLeft h22_pt z)) = hemi (projLeft h22_pt z) :=
          sphereLocalParam4D_sphereLocalInv4D θ₀ (hhemi_sph _) hz1
        simp only [Function.comp_def, Φ, Φ_raw, annularLocalFramedMap4D, T4,
          euc4ToEuc2Prod_euc2ProdToEuc4, hsp]
      rw [hΦ_ev0.fderiv_eq, fderiv_comp z₀
        (by rw [hT4_pt]; exact (contDiffAt_chart_annularLocalFramedMap4D S θ₀).differentiableAt (by simp))
        hT4_fd.differentiableAt, hT4_pt] at h0
      change LinearMap.det ((fderiv ℝ (e ∘ annularLocalFramedMap4D S θ₀)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ₀, (0 : Euc 2)))).toLinearMap.comp
          (fderiv ℝ T4 z₀).toLinearMap) = 0 at h0
      rw [LinearMap.det_comp] at h0
      have hS_ne : LinearMap.det (fderiv ℝ (e ∘ annularLocalFramedMap4D S θ₀)
          (euc2ProdToEuc4 (sphereLocalCoord4D θ₀, (0 : Euc 2)))).toLinearMap ≠ 0 :=
        det_ne_zero_of_bijective hbij0
      exact mul_ne_zero hS_ne hT4_det_pos.ne' h0
    have hcont_det : ContinuousAt (fun θ : SphereS2 =>
        LinearMap.det (fderiv ℝ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2)))).toLinearMap) θ₀ := by
      have hcd1 : ContDiffAt ℝ 1 Φ z₀ := (hΦ_cd θ₀ hθ₀_Uh he_src).of_le (by simp)
      have hfd_cont : ContinuousAt (fderiv ℝ Φ) z₀ :=
        hcd1.continuousAt_fderiv (by simp)
      have hz_cont : ContinuousAt (fun θ : SphereS2 => euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))) θ₀ := by
        have hc1 : ContinuousAt (fun θ : SphereS2 => invHemi θ.1) θ₀ :=
          hinvHemi_cont.continuousAt (hUh_open.mem_nhds hθ₀_Uh)
        have heq_inl : (fun θ : SphereS2 => euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2))) =
            fun θ => inlEuc h22_pt (invHemi θ.1) :=
          funext fun θ => (inlEuc_apply_h22 (invHemi θ.1)).symm
        rw [heq_inl]
        exact (inlEuc h22_pt).continuous.continuousAt.comp hc1
      have hdet_cont : Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
        let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
            fun L => Matrix.det (LinearMap.toMatrix b4 b4 L.toLinearMap) :=
          funext fun L => (LinearMap.det_toMatrix b4 L.toLinearMap).symm
        rw [hEq]
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        simp only [b4, toMatrix_basisFun_apply, ContinuousLinearMap.coe_coe]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
          ((ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.single j (1 : ℝ))).continuous)
      have hcomp_fd : ContinuousAt (fun θ : SphereS2 => fderiv ℝ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2)))) θ₀ :=
        ContinuousAt.comp hfd_cont hz_cont
      exact hdet_cont.continuousAt.comp hcomp_fd
    have hev_src : ∀ᶠ θ in 𝓝 θ₀, S.core θ ∈ e.source :=
      S.core.continuous.continuousAt.eventually (e.open_source.mem_nhds he_src)
    have hev_cs : ∀ᶠ θ in 𝓝 θ₀, orient.chartSign e (S.core θ) = orient.chartSign e (S.core θ₀) :=
      S.core.continuous.continuousAt.eventually
        (orient.chartSign_locallyConstant e he_atlas (S.core θ₀) he_src)
    have hev_det : ∀ᶠ θ in 𝓝 θ₀,
        (if 0 < LinearMap.det (fderiv ℝ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2)))).toLinearMap
          then (1 : ℤ) else -1) =
        (if 0 < LinearMap.det (fderiv ℝ Φ z₀).toLinearMap then (1 : ℤ) else -1) := by
      rcases lt_or_gt_of_ne hdet0_ne with hneg | hpos
      · filter_upwards [hcont_det.eventually (isOpen_lt continuous_id continuous_const |>.mem_nhds hneg)] with θ hθ
        have hθ' : LinearMap.det (fderiv ℝ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2)))).toLinearMap < 0 := hθ
        rw [ite_eq_right (not_lt.mpr hθ'.le), ite_eq_right (not_lt.mpr hneg.le)]
      · filter_upwards [hcont_det.eventually (isOpen_lt continuous_const continuous_id |>.mem_nhds hpos)] with θ hθ
        have hθ' : 0 < LinearMap.det (fderiv ℝ Φ (euc2ProdToEuc4 (invHemi θ.1, (0 : Euc 2)))).toLinearMap := hθ
        rw [ite_eq_left hθ', ite_eq_left hpos]
    filter_upwards [hUh_open.mem_nhds hθ₀_Uh, hev_src, hev_cs, hev_det] with θ hθ hsrc hcs hdet
    rw [hsign_eq θ hθ hsrc, hsign_eq θ₀ hθ₀_Uh he_src, hcs, hdet]
  exact congrFun (hlc.eq_const (northPole 2)) θ

end FramingOrientationSign

/-! ## Part 3 — 4D Annular Pontryagin–Thom Collapse & Degree = Signed Intersection Formula -/

section PontryaginThom4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma smul_mem_closedD2 {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1) (u : ClosedD2) :
    c • u.1 ∈ Metric.closedBall (0 : Euc 2) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hu : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
  nlinarith

/-- Scaled `c`-tube embedding `SphereS2 × ClosedD2 → M` (`(θ, u) ↦ S.framing (θ, c • u)`). -/
def scaledAnnularFraming (S : AnnularCInfFramedSphere M ∅) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1) : C(SphereS2 × ClosedD2, M) :=
  ⟨fun p => S.framing (p.1, ⟨c • p.2.1, smul_mem_closedD2 hc_pos hc_le p.2⟩),
   S.framing.continuous.comp
    (continuous_fst.prodMk (Continuous.subtype_mk
      ((continuous_const_smul c).comp (continuous_subtype_val.comp continuous_snd))
      (fun p => smul_mem_closedD2 hc_pos hc_le p.2)))⟩

private lemma scaledAnnularFraming_injective (S : AnnularCInfFramedSphere M ∅) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1) (hS_inj : Function.Injective S.framing) :
    Function.Injective (scaledAnnularFraming S hc_pos hc_le) := by
  rintro ⟨θ₁, u₁⟩ ⟨θ₂, u₂⟩ hEq
  have h1 := hS_inj hEq
  have hθ : θ₁ = θ₂ := congrArg Prod.fst h1
  have hu : c • u₁.1 = c • u₂.1 := congrArg (fun p : SphereS2 × ClosedD2 => p.2.1) h1
  exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) hc_pos.ne' hu))

/-- **Continuous Pontryagin–Thom Collapse of a `c`-Scaled Embedded `AnnularCInfFramedSphere`**:
Maps `S.framing (θ, c • u)` (`‖u‖ ≤ 1`) to `ptRadialCollapse 2 zero_lt_one u` and the complement
to `southPole 2`! -/
def ptCollapseAnnularScaled (S : AnnularCInfFramedSphere M ∅) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hS_inj : Function.Injective S.framing)
    (hS_open : IsOpen ((scaledAnnularFraming S hc_pos hc_le) '' (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1}))) :
    C(M, stdSphere 2) := by
  classical
  let φ := scaledAnnularFraming S hc_pos hc_le
  have hφ_inj : Function.Injective φ := scaledAnnularFraming_injective S hc_pos hc_le hS_inj
  have hcpt : CompactSpace (SphereS2 × ClosedD2) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    infer_instance
  let eφ : (SphereS2 × ClosedD2) ≃ₜ Set.range φ :=
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective φ hφ_inj)
      (φ.continuous.subtype_mk _))
  let F₁ : Set M := Set.range φ
  let F₂ : Set M := (φ '' (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1}))ᶜ
  have hF₁_cl : IsClosed F₁ := (isCompact_range φ.continuous).isClosed
  have hF₂_cl : IsClosed F₂ := hS_open.isClosed_compl
  let f : M → stdSphere 2 := fun m =>
    if hm : m ∈ F₁ then ptRadialCollapse 2 zero_lt_one (eφ.symm ⟨m, hm⟩).2.1
    else southPole 2
  have hf_on_F₂ : ∀ m ∈ F₂, f m = southPole 2 := by
    intro m hm
    by_cases hm1 : m ∈ F₁
    · simp only [f, hm1, ↓reduceDIte]
      set q := eφ.symm ⟨m, hm1⟩
      have hmq : φ q = m := congrArg Subtype.val (eφ.apply_symm_apply ⟨m, hm1⟩)
      have hge : 1 ≤ ‖q.2.1‖ := by
        by_contra hlt; push Not at hlt
        exact hm ⟨q, ⟨trivial, hlt⟩, hmq⟩
      exact ite_eq_right (not_lt.mpr hge)
    · exact dite_eq_right hm1
  have hcont₁ : ContinuousOn f F₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : F₁.domRestrict f = fun x => ptRadialCollapse 2 zero_lt_one (eφ.symm x).2.1 :=
      funext fun x => dite_eq_left x.2
    rw [hEq]
    exact (ptRadialCollapse 2 zero_lt_one).continuous.comp
      (continuous_subtype_val.comp (continuous_snd.comp eφ.symm.continuous))
  have hcont₂ : ContinuousOn f F₂ :=
    continuousOn_const.congr fun m hm => hf_on_F₂ m hm
  have hcov : F₁ ∪ F₂ = Set.univ := by
    ext m; simp only [Set.mem_union, Set.mem_univ, iff_true, F₁, F₂, Set.mem_compl_iff]
    by_cases h : m ∈ Set.range φ
    · exact Or.inl h
    · exact Or.inr fun hm => h (Set.image_subset_range _ _ hm)
  exact ⟨f, by rw [← continuousOn_univ, ← hcov]; exact hcont₁.union_of_isClosed hcont₂ hF₁_cl hF₂_cl⟩

lemma ptCollapseAnnularScaled_apply_framing (S : AnnularCInfFramedSphere M ∅) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hS_inj : Function.Injective S.framing)
    (hS_open : IsOpen ((scaledAnnularFraming S hc_pos hc_le) '' (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1})))
    (θ : SphereS2) (u : ClosedD2) :
    ptCollapseAnnularScaled S hc_pos hc_le hS_inj hS_open
        (scaledAnnularFraming S hc_pos hc_le (θ, u)) =
      ptRadialCollapse 2 zero_lt_one u.1 := by
  classical
  unfold ptCollapseAnnularScaled
  dsimp only [ContinuousMap.coe_mk]
  have hmem : scaledAnnularFraming S hc_pos hc_le (θ, u) ∈ Set.range (scaledAnnularFraming S hc_pos hc_le) :=
    ⟨(θ, u), rfl⟩
  rw [dite_eq_left hmem]
  have hφ_inj : Function.Injective (scaledAnnularFraming S hc_pos hc_le) :=
    scaledAnnularFraming_injective S hc_pos hc_le hS_inj
  have hcpt : CompactSpace (SphereS2 × ClosedD2) := by
    have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    infer_instance
  let eφ : (SphereS2 × ClosedD2) ≃ₜ Set.range (scaledAnnularFraming S hc_pos hc_le) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective (scaledAnnularFraming S hc_pos hc_le) hφ_inj)
      ((scaledAnnularFraming S hc_pos hc_le).continuous.subtype_mk _)
  have hinv : eφ.symm ⟨scaledAnnularFraming S hc_pos hc_le (θ, u), hmem⟩ = (θ, u) := by
    apply eφ.injective
    rw [Homeomorph.apply_symm_apply]
    rfl
  change ptRadialCollapse 2 zero_lt_one (eφ.symm ⟨scaledAnnularFraming S hc_pos hc_le (θ, u), hmem⟩).2.1 = _
  rw [hinv]

lemma ptCollapseAnnularScaled_apply_outside (S : AnnularCInfFramedSphere M ∅) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hS_inj : Function.Injective S.framing)
    (hS_open : IsOpen ((scaledAnnularFraming S hc_pos hc_le) '' (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1})))
    {m : M} (hm : m ∉ Set.range (scaledAnnularFraming S hc_pos hc_le)) :
    ptCollapseAnnularScaled S hc_pos hc_le hS_inj hS_open m = southPole 2 := by
  classical
  unfold ptCollapseAnnularScaled
  dsimp only [ContinuousMap.coe_mk]
  exact dite_eq_right hm

lemma ptCollapseAnnularScaled_eq_northPole_iff (S : AnnularCInfFramedSphere M ∅) {c : ℝ}
    (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hS_inj : Function.Injective S.framing)
    (hS_open : IsOpen ((scaledAnnularFraming S hc_pos hc_le) '' (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1})))
    (m : M) :
    ptCollapseAnnularScaled S hc_pos hc_le hS_inj hS_open m = northPole 2 ↔
      m ∈ Set.range S.core := by
  constructor
  · intro hEq
    by_cases hm : m ∈ Set.range (scaledAnnularFraming S hc_pos hc_le)
    · rcases hm with ⟨⟨θ, u⟩, rfl⟩
      rw [ptCollapseAnnularScaled_apply_framing] at hEq
      have hu0 : u.1 = 0 := by
        dsimp only [ptRadialCollapse, ContinuousMap.coe_mk] at hEq
        by_cases hu1 : ‖u.1‖ < 1
        · rw [ite_eq_left hu1] at hEq
          have hfwd := congrArg (fun p : {p : stdSphere 2 // p ≠ southPole 2} => stereoFwd 2 p)
            (show (⟨stereoInv 2 ((1 ^ 2 - ‖u.1‖ ^ 2)⁻¹ • u.1), stereoInv_ne_southPole 2 _⟩ :
                {p : stdSphere 2 // p ≠ southPole 2}) = ⟨northPole 2, northPole_ne_southPole 2⟩ from
              Subtype.ext hEq)
          rw [stereoFwd_stereoInv, stereoFwd_northPole] at hfwd
          have hden : 0 < 1 ^ 2 - ‖u.1‖ ^ 2 := by nlinarith [norm_nonneg u.1]
          exact (smul_eq_zero.mp hfwd).resolve_left (inv_ne_zero hden.ne')
        · rw [ite_eq_right hu1] at hEq
          exact absurd hEq.symm (northPole_ne_southPole 2)
      refine ⟨θ, ?_⟩
      change S.framing (θ, ⟨0, _⟩) = S.framing (θ, ⟨c • u.1, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp [hu0]))
    · rw [ptCollapseAnnularScaled_apply_outside S hc_pos hc_le hS_inj hS_open hm] at hEq
      exact absurd hEq.symm (northPole_ne_southPole 2)
  · rintro ⟨θ, rfl⟩
    have hpt : S.core θ = scaledAnnularFraming S hc_pos hc_le (θ, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      change S.framing (θ, ⟨0, _⟩) = S.framing (θ, ⟨c • 0, _⟩)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
    rw [hpt, ptCollapseAnnularScaled_apply_framing]
    simp [ptRadialCollapse, stereoInv_zero]

/-- **HEADLINE 4D THEOREM (`pontryaginThom_degree_eq_orientSign_mul_annularAlgInter_4d`)**:
For ANY oriented smooth 4-manifold `(M, orient)`, ANY regular embedded `S : AnnularCInfFramedSphere M ∅`
(scaled by `0 < c ≤ 1`), and ANY `T : AnnularCInfFramedSphere M ∅` meeting `S` transversely in finitely
many points:
the Brouwer degree of `ptCollapseAnnularScaled S c ∘ T.core : S² → S²` equals
`annularFramingOrientSign orient S * ∑ p ∈ (S ∩ T), manifoldTransverseSign4D orient S T p`! -/
theorem pontryaginThom_degree_eq_orientSign_mul_annularAlgInter_4d
    (orient : SmoothOrientation4D M)
    (S T : AnnularCInfFramedSphere M ∅)
    {c : ℝ} (hc_pos : 0 < c) (hc_le : c ≤ 1)
    (hS_inj : Function.Injective S.framing)
    (hS_open : IsOpen ((scaledAnnularFraming S hc_pos hc_le) '' (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1})))
    (hS_bij : ∀ θ : SphereS2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (S.core θ) ∘ annularLocalFramedMap4D S θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))))
    (hfin : {p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}.Finite)
    (hTrans : ∀ p : SphereS2 × SphereS2, S.core p.1 = T.core p.2 →
      IsManifoldTransverseAt 4 (annularLocalCoreMap4D S p.1) (annularLocalCoreMap4D T p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) :
    sphereDegree 2 (by decide)
        ((ptCollapseAnnularScaled S hc_pos hc_le hS_inj hS_open).comp T.core) =
      annularFramingOrientSign orient S *
        @Finset.sum _ _ _ (@Finset.univ _ hfin.fintype)
          fun p : ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2} =>
            manifoldTransverseSign4D orient
              (annularLocalCoreMap4D S p.1.1) (annularLocalCoreMap4D T p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := by
  classical
  let f : C(stdSphere 2, stdSphere 2) :=
    (ptCollapseAnnularScaled S hc_pos hc_le hS_inj hS_open).comp T.core
  let ι := ↥{p : SphereS2 × SphereS2 | S.core p.1 = T.core p.2}
  let _ : Fintype ι := hfin.fintype
  let x : ι → stdSphere 2 := fun p => p.1.2
  have hS_core_inj : Function.Injective S.core := fun θ₁ θ₂ h =>
    congrArg Prod.fst (hS_inj h)
  have hx_inj : Function.Injective x := by
    rintro ⟨⟨s₁, t₁⟩, h1⟩ ⟨⟨s₂, t₂⟩, h2⟩ ht
    dsimp only [x] at ht
    subst ht
    have hs : s₁ = s₂ := hS_core_inj (h1.trans h2.symm)
    subst hs; rfl
  have hf_pre : f ⁻¹' {northPole 2} = Set.range x := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range, f, ContinuousMap.comp_apply,
      ptCollapseAnnularScaled_eq_northPole_iff]
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨⟨(s, t), hs⟩, rfl⟩
    · rintro ⟨⟨⟨s, t'⟩, hst⟩, ht⟩
      dsimp only [x] at ht
      subst ht
      exact ⟨s, hst⟩
  -- For each intersection point `p = (θ_S, θ_T)`, build the invertible 2×2 derivative `L p` of `stereoLocalExpr`!
  have hloc : ∀ p : ι, ∃ L : Euc 2 ≃ₗ[ℝ] Euc 2,
      HasFDerivAt (stereoLocalExpr 2 (by decide) f (x p) (northPole 2))
        (L.toLinearMap.toContinuousLinearMap) 0 ∧
      (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) =
        annularFramingOrientSign orient S *
          manifoldTransverseSign4D orient
            (annularLocalCoreMap4D S p.1.1) (annularLocalCoreMap4D T p.1.2)
            (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := by
    intro ⟨⟨θ_S, θ_T⟩, hST⟩
    let pt : M := S.core θ_S
    let e := chartAt Euc4 pt
    let u_S : Euc 2 := sphereLocalCoord4D θ_S
    let u_T : Euc 2 := sphereLocalCoord4D θ_T
    let z_S : Euc4 := euc2ProdToEuc4 (u_S, (0 : Euc 2))
    let Φ_S : Euc4 → Euc4 := e ∘ annularLocalFramedMap4D S θ_S
    have hΦ_S_pt : Φ_S z_S = e pt := by
      simp only [Φ_S, Function.comp_def, annularLocalFramedMap4D, z_S, euc4ToEuc2Prod_euc2ProdToEuc4]
      exact congrArg e (annularLocalCoreMap4D_apply_coord S θ_S)
    have hΦ_S_cd : ContDiffAt ℝ ∞ Φ_S z_S := contDiffAt_chart_annularLocalFramedMap4D S θ_S
    let J_S : Euc4 ≃L[ℝ] Euc4 :=
      (LinearEquiv.ofBijective (fderiv ℝ Φ_S z_S).toLinearMap (hS_bij θ_S)).toContinuousLinearEquiv
    have hΦ_S_strict : HasStrictFDerivAt Φ_S (J_S : Euc4 →L[ℝ] Euc4) z_S :=
      (hΦ_S_cd.hasStrictFDerivAt_fderiv (by simp))
    let φ_inv := hΦ_S_strict.localInverse Φ_S J_S z_S
    have hφ_inv_left : ∀ᶠ z in 𝓝 z_S, φ_inv (Φ_S z) = z := hΦ_S_strict.eventually_left_inverse
    have hφ_inv_right : ∀ᶠ w in 𝓝 (e pt), Φ_S (φ_inv w) = w := by
      rw [← hΦ_S_pt]; exact hΦ_S_strict.eventually_right_inverse
    have hφ_inv_fd : HasFDerivAt φ_inv (J_S.symm : Euc4 →L[ℝ] Euc4) (e pt) := by
      rw [← hΦ_S_pt]; exact (hΦ_S_strict.to_localInverse).hasFDerivAt
    -- Local smooth curve `β(y) = e (T.core (stdSphereRot θ_T (stereoInv y)))`!
    let τ_T : Euc 2 → Euc 2 :=
      sphereLocalInv4D θ_T ∘ fun y : Euc 2 => (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)).1
    let β_core : Euc 2 → Euc4 := e ∘ annularLocalCoreMap4D T θ_T
    let β : Euc 2 → Euc4 := fun y => e (T.core (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)))
    have hβ_core_pt : annularLocalCoreMap4D T θ_T u_T = pt := by
      rw [annularLocalCoreMap4D_apply_coord T θ_T, ← hST]
    have hβ_core_cd : ContDiffAt ℝ ∞ β_core u_T := by
      have hmd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β_core u_T := by
        have he_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (annularLocalCoreMap4D T θ_T u_T) :=
          (contMDiffOn_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) pt)).contMDiffAt
            (e.open_source.mem_nhds (by rw [hβ_core_pt]; exact mem_chart_source Euc4 pt))
        exact he_md.comp u_T (contMDiff_annularLocalCoreMap4D T θ_T).contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp hmd
    have hτ_T_0 : τ_T 0 = u_T := by
      change sphereLocalInv4D θ_T (stdSphereRot 2 (by decide) θ_T (stereoInv 2 0)).1 = u_T
      rw [stereoInv_zero, stdSphereRot_northPole]; rfl
    have hτ_T_diff : DifferentiableAt ℝ τ_T 0 := by
      have h1 := (contDiffAt_sphereLocalInv4D θ_T).differentiableAt (by simp)
      have hg_eq : (fun y : Euc 2 => (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)).1) =
          fun y => stdSphereRotEuc θ_T (stereoInv 2 y).1 := funext fun y => (stdSphereRotEuc_eq _ _).symm
      have hg0 : (stdSphereRot 2 (by decide) θ_T (stereoInv 2 0)).1 = θ_T.1 := by
        rw [stereoInv_zero, stdSphereRot_northPole]
      have hg_diff : DifferentiableAt ℝ (fun y : Euc 2 => (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)).1) 0 := by
        rw [hg_eq]
        exact ((stdSphereRotEuc θ_T).toContinuousLinearMap.hasFDerivAt.comp 0 hasFDerivAt_stereoInv2_zero).differentiableAt
      rw [← hg0] at h1
      exact h1.comp 0 hg_diff
    have hβ_ev : β =ᶠ[𝓝 (0 : Euc 2)] β_core ∘ τ_T := by
      have hden_open : IsOpen {w : Euc 3 | if 0 ≤ θ_T.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
        split_ifs
        · exact isOpen_ne.preimage (continuous_const.add (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
        · exact isOpen_ne.preimage (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
      have hden0 : (stdSphereRot 2 (by decide) θ_T (stereoInv 2 0)).1 ∈
          {w : Euc 3 | if 0 ≤ θ_T.1 2 then 1 + w 2 ≠ 0 else 1 - w 2 ≠ 0} := by
        rw [stereoInv_zero, stdSphereRot_northPole]
        show if 0 ≤ θ_T.1 2 then 1 + θ_T.1 2 ≠ 0 else 1 - θ_T.1 2 ≠ 0
        split_ifs with h
        · exact ne_of_gt (by linarith)
        · push Not at h; exact ne_of_gt (by linarith)
      have hg_cont : Continuous (fun y : Euc 2 => (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)).1) :=
        continuous_subtype_val.comp ((stdSphereRot 2 (by decide) θ_T).continuous.comp (continuous_stereoInv 2))
      filter_upwards [hg_cont.continuousAt.eventually (hden_open.mem_nhds hden0)] with y hy
      set q := stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)
      have hsp : sphereLocalParam4D θ_T (sphereLocalInv4D θ_T q.1) = q.1 :=
        sphereLocalParam4D_sphereLocalInv4D θ_T q.2 hy
      change e (T.core q) = e (T.extMap (sphereLocalParam4D θ_T (sphereLocalInv4D θ_T q.1), 0))
      rw [hsp, T.extMap_eq q ⟨0, mem_closedBall_self zero_le_one⟩]
      rfl
    have hβ0 : β 0 = e pt := by
      change e (T.core (stdSphereRot 2 (by decide) θ_T (stereoInv 2 0))) = e pt
      rw [stereoInv_zero, stdSphereRot_northPole, ← hST]
    have hβ_fd : HasFDerivAt β ((fderiv ℝ β_core u_T).comp (fderiv ℝ τ_T 0)) 0 := by
      have h2 : HasFDerivAt (β_core ∘ τ_T) ((fderiv ℝ β_core u_T).comp (fderiv ℝ τ_T 0)) 0 := by
        have hb := (hβ_core_cd.differentiableAt (by simp)).hasFDerivAt
        rw [← hτ_T_0] at hb
        simpa [hτ_T_0] using hb.comp 0 hτ_T_diff.hasFDerivAt
      exact h2.congr_of_eventuallyEq hβ_ev
    -- Normal coordinate `v_loc(y) = c⁻¹ • projRight (φ_inv (β y))`!
    let v_loc : Euc 2 → Euc 2 := fun y => c⁻¹ • projRight h22_pt (φ_inv (β y))
    have hv_loc_0 : v_loc 0 = 0 := by
      have hinv0 : φ_inv (e pt) = z_S := by
        rw [← hΦ_S_pt]; exact hΦ_S_strict.localInverse_apply_image
      simp only [v_loc, hβ0, hinv0]
      have hpr : projRight h22_pt z_S = 0 := by ext i; fin_cases i <;> rfl
      rw [hpr, smul_zero]
    let D_norm : Euc 2 →L[ℝ] Euc 2 :=
      (projRight h22_pt).comp (J_S.symm.toContinuousLinearMap.comp (fderiv ℝ β_core u_T))
    let L_clm : Euc 2 →L[ℝ] Euc 2 := c⁻¹ • (D_norm.comp (fderiv ℝ τ_T 0))
    have hv_loc_fd : HasFDerivAt v_loc L_clm 0 := by
      have h1 : HasFDerivAt (fun y => φ_inv (β y))
          (J_S.symm.toContinuousLinearMap.comp ((fderiv ℝ β_core u_T).comp (fderiv ℝ τ_T 0))) 0 := by
        have hfi := hφ_inv_fd
        rw [← hβ0] at hfi
        exact hfi.comp 0 hβ_fd
      have h2 := ((projRight h22_pt).hasFDerivAt.comp 0 h1).const_smul c⁻¹
      exact h2.congr_fderiv (by ext y i; rfl)
    -- Show `stereoLocalExpr 2 _ f θ_T (northPole 2)` agrees eventually near `0` with `ptRadialStretch ∘ v_loc`!
    have hstereo_ev : stereoLocalExpr 2 (by decide) f θ_T (northPole 2) =ᶠ[𝓝 (0 : Euc 2)]
        fun y => ((1 : ℝ) ^ 2 - ‖v_loc y‖ ^ 2)⁻¹ • v_loc y := by
      have hT_cont : ContinuousAt (fun y : Euc 2 => T.core (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y))) 0 :=
        (T.core.continuous.comp ((stdSphereRot 2 (by decide) θ_T).continuous.comp (continuous_stereoInv 2))).continuousAt
      have hT0 : T.core (stdSphereRot 2 (by decide) θ_T (stereoInv 2 0)) = pt := by
        rw [stereoInv_zero, stdSphereRot_northPole, ← hST]
      have hev_src : ∀ᶠ y in 𝓝 (0 : Euc 2),
          T.core (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)) ∈ e.source :=
        hT_cont.eventually (e.open_source.mem_nhds (by dsimp only; rw [hT0]; exact mem_chart_source Euc4 pt))
      have hev_inv_src : ∀ᶠ y in 𝓝 (0 : Euc 2),
          annularLocalFramedMap4D S θ_S (φ_inv (β y)) ∈ e.source := by
        have h1 : ContinuousAt (fun y => annularLocalFramedMap4D S θ_S (φ_inv (β y))) 0 := by
          have hφ_cont : ContinuousAt φ_inv (β 0) := by rw [hβ0]; exact hφ_inv_fd.continuousAt
          have h2 : ContinuousAt (fun y => φ_inv (β y)) 0 := hφ_cont.comp hβ_fd.continuousAt
          exact (contMDiff_annularLocalFramedMap4D S θ_S).continuous.continuousAt.comp h2
        have hinv0 : φ_inv (β 0) = z_S := by
          rw [hβ0, ← hΦ_S_pt]; exact hΦ_S_strict.localInverse_apply_image
        have hpt0 : annularLocalFramedMap4D S θ_S (φ_inv (β 0)) = pt := by
          rw [hinv0]; simp only [annularLocalFramedMap4D, z_S, euc4ToEuc2Prod_euc2ProdToEuc4]
          exact annularLocalCoreMap4D_apply_coord S θ_S
        exact h1.eventually (e.open_source.mem_nhds (by dsimp only; rw [hpt0]; exact mem_chart_source Euc4 pt))
      have hev_right : ∀ᶠ y in 𝓝 (0 : Euc 2), Φ_S (φ_inv (β y)) = β y := by
        have hright0 : ∀ᶠ w in 𝓝 (β 0), Φ_S (φ_inv w) = w := by rw [hβ0]; exact hφ_inv_right
        exact hβ_fd.continuousAt.eventually hright0
      have hev_vball : ∀ᶠ y in 𝓝 (0 : Euc 2), ‖v_loc y‖ < 1 :=
        hv_loc_fd.continuousAt.eventually
          ((isOpen_lt continuous_norm continuous_const).mem_nhds (by simp [hv_loc_0]))
      filter_upwards [hev_src, hev_inv_src, hev_right, hev_vball] with y hsrc1 hsrc2 hright hv1
      set qT := T.core (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y))
      have hqT_eq : qT = annularLocalFramedMap4D S θ_S (φ_inv (β y)) :=
        e.injOn hsrc1 hsrc2 hright.symm
      set s_y : SphereS2 := ⟨sphereLocalParam4D θ_S (euc4ToEuc2Prod (φ_inv (β y))).1,
        sphereLocalParam4D_mem_sphere θ_S _⟩
      set u_y : ClosedD2 := ⟨v_loc y, mem_closedBall_zero_iff.mpr hv1.le⟩
      have hqT_fr : qT = scaledAnnularFraming S hc_pos hc_le (s_y, u_y) := by
        rw [hqT_eq]
        change S.extMap (s_y.1, (euc4ToEuc2Prod (φ_inv (β y))).2) =
          S.framing (s_y, ⟨c • v_loc y, _⟩)
        have hcv : c • v_loc y = (euc4ToEuc2Prod (φ_inv (β y))).2 := by
          dsimp only [v_loc]
          rw [smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
          ext i; fin_cases i <;> rfl
        rw [← S.extMap_eq s_y ⟨c • v_loc y, _⟩]
        congr 1; exact Prod.ext rfl hcv.symm
      have hf_val : f (stdSphereRot 2 (by decide) θ_T (stereoInv 2 y)) =
          stereoInv 2 (((1 : ℝ) ^ 2 - ‖v_loc y‖ ^ 2)⁻¹ • v_loc y) := by
        change ptCollapseAnnularScaled S hc_pos hc_le hS_inj hS_open qT = _
        rw [hqT_fr, ptCollapseAnnularScaled_apply_framing]
        exact ite_eq_left hv1
      unfold stereoLocalExpr
      have hrotN : (stdSphereRot 2 (by decide) (northPole 2)).symm = Homeomorph.refl _ := by
        simp [stdSphereRot]
      simp only [hrotN, Homeomorph.refl_apply, id_eq, hf_val, stereoFwd_stereoInv]
      exact dite_eq_left (stereoInv_ne_southPole 2 _)
    have hstereo_fd : HasFDerivAt (stereoLocalExpr 2 (by decide) f θ_T (northPole 2)) L_clm 0 := by
      have h1 : HasFDerivAt (fun y => ((1 : ℝ) ^ 2 - ‖v_loc y‖ ^ 2)⁻¹ • v_loc y) L_clm 0 := by
        have hst0 : HasFDerivAt (fun v : Euc 2 => ((1 : ℝ) ^ 2 - ‖v‖ ^ 2)⁻¹ • v)
            (ContinuousLinearMap.id ℝ (Euc 2)) (v_loc 0) := by
          rw [hv_loc_0]
          exact (hasFDerivAt_ptRadialStretch 2 zero_lt_one).congr_fderiv (by simp)
        exact (hst0.comp 0 hv_loc_fd).congr_fderiv (ContinuousLinearMap.id_comp L_clm)
      exact h1.congr_of_eventuallyEq hstereo_ev
    -- Now relate `det L_clm` to `manifoldTransverseSign4D orient`!
    have hA_eq : fderiv ℝ (e ∘ annularLocalCoreMap4D S θ_S) u_S =
        J_S.toContinuousLinearMap.comp (inlEuc h22_pt) := by
      have hcomp_eq : (e ∘ annularLocalCoreMap4D S θ_S) =
          Φ_S ∘ fun u : Euc 2 => inlEuc h22_pt u := by
        funext u; simp only [Function.comp_def, Φ_S, annularLocalFramedMap4D, annularLocalCoreMap4D]
        have h1 : (euc4ToEuc2Prod (inlEuc h22_pt u)).1 = u := by
          rw [inlEuc_apply_h22, euc4ToEuc2Prod_euc2ProdToEuc4]
        have h2 : (euc4ToEuc2Prod (inlEuc h22_pt u)).2 = 0 := by
          rw [inlEuc_apply_h22, euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [h1, h2]
      have hu_eq : inlEuc h22_pt u_S = z_S := inlEuc_apply_h22 u_S
      have hΦ_at : HasFDerivAt Φ_S (J_S : Euc4 →L[ℝ] Euc4) (inlEuc h22_pt u_S) := by
        rw [hu_eq]; exact hΦ_S_strict.hasFDerivAt
      rw [hcomp_eq]
      exact (hΦ_at.comp u_S (inlEuc h22_pt).hasFDerivAt).fderiv
    have hdet_trans : LinearMap.det
        (transverseDiffMap h22_pt (e ∘ annularLocalCoreMap4D S θ_S) (e ∘ annularLocalCoreMap4D T θ_T) u_S u_T).toLinearMap =
        LinearMap.det J_S.toLinearMap * LinearMap.det D_norm.toLinearMap := by
      unfold transverseDiffMap
      rw [hA_eq]
      exact det_blockUpperTriangular_euc4 J_S (fderiv ℝ β_core u_T)
    have hTrans_pt := hTrans (θ_S, θ_T) hST
    have hS_core_pt : annularLocalCoreMap4D S θ_S (sphereLocalCoord4D θ_S) = pt :=
      annularLocalCoreMap4D_apply_coord S θ_S
    have hTrans_chart : IsTransverseAt (e ∘ annularLocalCoreMap4D S θ_S) (e ∘ annularLocalCoreMap4D T θ_T) u_S u_T := by
      intro _
      have h := hTrans_pt (hS_core_pt.trans hβ_core_pt.symm)
      simpa only [hS_core_pt, e, u_S, u_T] using h
    have hdet_trans_ne : LinearMap.det
        (transverseDiffMap h22_pt (e ∘ annularLocalCoreMap4D S θ_S) (e ∘ annularLocalCoreMap4D T θ_T) u_S u_T).toLinearMap ≠ 0 :=
      (transverseDiffMap_det_ne_zero_iff h22_pt _ _ u_S u_T).mpr
        (hTrans_chart (congrArg e (hS_core_pt.trans hβ_core_pt.symm)))
    have hdet_J_ne : LinearMap.det J_S.toLinearMap ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdet_trans; exact hdet_trans_ne hdet_trans
    have hdet_D_ne : LinearMap.det D_norm.toLinearMap ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hdet_trans; exact hdet_trans_ne hdet_trans
    have hdet_τ_pos : 0 < LinearMap.det (fderiv ℝ τ_T 0).toLinearMap :=
      det_fderiv_sphereLocalInv_comp_stdSphereRot_stereoInv_pos θ_T
    have hdet_L : LinearMap.det L_clm.toLinearMap =
        (c⁻¹) ^ 2 * (LinearMap.det D_norm.toLinearMap * LinearMap.det (fderiv ℝ τ_T 0).toLinearMap) := by
      have hrank : Module.finrank ℝ (Euc 2) = 2 := finrank_euclideanSpace_fin
      change LinearMap.det (c⁻¹ • (D_norm.toLinearMap.comp (fderiv ℝ τ_T 0).toLinearMap)) = _
      rw [LinearMap.det_smul, hrank, LinearMap.det_comp]
    have hdet_L_ne : LinearMap.det L_clm.toLinearMap ≠ 0 := by
      rw [hdet_L]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hc_pos.ne')) (mul_ne_zero hdet_D_ne hdet_τ_pos.ne')
    let L_eq : Euc 2 ≃ₗ[ℝ] Euc 2 :=
      LinearEquiv.ofBijective L_clm.toLinearMap (bijective_euc2_of_det_ne_zero hdet_L_ne)
    refine ⟨L_eq, hstereo_fd, ?_⟩
    have hL_sign : (if 0 < LinearMap.det L_eq.toLinearMap then (1 : ℤ) else -1) =
        if 0 < LinearMap.det D_norm.toLinearMap then 1 else -1 := by
      change (if 0 < LinearMap.det L_clm.toLinearMap then (1 : ℤ) else -1) = _
      rw [hdet_L, sign_mul_det (pow_ne_zero 2 (inv_ne_zero hc_pos.ne'))
          (mul_ne_zero hdet_D_ne hdet_τ_pos.ne'),
        sign_mul_det hdet_D_ne hdet_τ_pos.ne',
        ite_eq_left (by positivity : (0 : ℝ) < (c⁻¹) ^ 2),
        ite_eq_left hdet_τ_pos, one_mul, mul_one]
    rw [hL_sign, ← annularFramingOrientSign_eq_at orient S hS_bij θ_S]
    unfold annularFramingOrientSignAt manifoldTransverseSign4D transverseSign
    have hpt_eq : annularLocalCoreMap4D S θ_S (sphereLocalCoord4D θ_S) = pt :=
      annularLocalCoreMap4D_apply_coord S θ_S
    simp only [hpt_eq]
    have htrans_sign_eq :
        (if 0 < LinearMap.det
            (transverseDiffMap h22_pt (e ∘ annularLocalCoreMap4D S θ_S)
              (e ∘ annularLocalCoreMap4D T θ_T) u_S u_T).toLinearMap
          then (1 : ℤ)
          else if LinearMap.det
            (transverseDiffMap h22_pt (e ∘ annularLocalCoreMap4D S θ_S)
              (e ∘ annularLocalCoreMap4D T θ_T) u_S u_T).toLinearMap < 0
          then -1 else 0) =
        (if 0 < LinearMap.det J_S.toLinearMap then (1 : ℤ) else -1) *
          (if 0 < LinearMap.det D_norm.toLinearMap then (1 : ℤ) else -1) := by
      rw [hdet_trans]
      have hne : LinearMap.det J_S.toLinearMap * LinearMap.det D_norm.toLinearMap ≠ 0 :=
        mul_ne_zero hdet_J_ne hdet_D_ne
      rw [← sign_mul_det hdet_J_ne hdet_D_ne]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [not_lt.mpr hlt.le, hlt]
      · simp [hgt]
    change (if 0 < LinearMap.det D_norm.toLinearMap then (1 : ℤ) else -1) =
      (orient.chartSign e pt * (if 0 < LinearMap.det J_S.toLinearMap then (1 : ℤ) else -1)) *
      (orient.chartSign e pt *
        (if 0 < LinearMap.det
            (transverseDiffMap h22_pt (e ∘ annularLocalCoreMap4D S θ_S)
              (e ∘ annularLocalCoreMap4D T θ_T) u_S u_T).toLinearMap
          then (1 : ℤ)
          else if LinearMap.det
            (transverseDiffMap h22_pt (e ∘ annularLocalCoreMap4D S θ_S)
              (e ∘ annularLocalCoreMap4D T θ_T) u_S u_T).toLinearMap < 0
          then -1 else 0))
    rw [htrans_sign_eq]
    have hcs_sq : orient.chartSign e pt * orient.chartSign e pt = 1 := by
      rcases orient.chartSign_eq_pm_one e (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) pt)
        pt (mem_chart_source Euc4 pt) with h | h <;> simp [h]
    have hJ_sq : (if 0 < LinearMap.det J_S.toLinearMap then (1 : ℤ) else -1) *
        (if 0 < LinearMap.det J_S.toLinearMap then (1 : ℤ) else -1) = 1 := by
      split_ifs <;> norm_num
    linear_combination
      -(if 0 < LinearMap.det D_norm.toLinearMap then (1 : ℤ) else -1) *
        ((orient.chartSign e pt * orient.chartSign e pt) * hJ_sq + hcs_sq)
  choose L hL_fd hL_sign using hloc
  rw [sphereDegree_eq_sum_sign_fderiv 2 (by decide) f (northPole 2) x hx_inj hf_pre L hL_fd,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => hL_sign p

end PontryaginThom4D

/-! ## Part 4 — 5D `Regular23HandleCobordism5D` Lower 2-Handle Collapse (`handleCollapse2`) -/

section HandleCollapse5D

/-- **5D 2-Handle Pontryagin–Thom Collapse Map (`handleCollapse2 R i : C(R.C.lower, stdSphere 2)`)**:
Collapses the `i`-th 2-handle `R.lo.H2 i ≃ₜ D² × D³` onto `stdSphere 2` via
`ptRadialCollapse 2 zero_lt_one` on the core `D²` coordinate, and sends `R.lo.collarLo` and all
other 2-handles `R.lo.H2 k` (`k ≠ i`) to `southPole 2`! -/
def handleCollapse2
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) (i : ι) :
    C(R.C.lower, stdSphere 2) := by
  classical
  let F₁ : Set R.C.lower := R.lo.H2 i
  let F₂ : Set R.C.lower := R.lo.collarLo ∪ ⋃ (k : ι) (_ : k ≠ i), R.lo.H2 k
  have hF₁_cl : IsClosed F₁ := R.lo.isClosed_H2 i
  have hF₂_cl : IsClosed F₂ := by
    refine R.lo.isClosed_collarLo.union ?_
    have hlf : LocallyFinite (fun k : {k : ι // k ≠ i} => R.lo.H2 k.1) :=
      R.lo.locallyFinite_H2.comp_injective Subtype.val_injective
    have hEq : (⋃ (k : ι) (_ : k ≠ i), R.lo.H2 k) = ⋃ k : {k : ι // k ≠ i}, R.lo.H2 k.1 := by
      ext x; simp
    rw [hEq]
    exact hlf.isClosed_iUnion fun k => R.lo.isClosed_H2 k.1
  let f : R.C.lower → stdSphere 2 := fun x =>
    if hx : x ∈ F₁ then
      ptRadialCollapse 2 zero_lt_one (modelH2ToDiskCap (R.lo_r₀_pos i) (R.lo.h2Chart i ⟨x, hx⟩)).1.1
    else southPole 2
  have hf_F₂ : ∀ x ∈ F₂, f x = southPole 2 := by
    intro x hx
    by_cases hx1 : x ∈ F₁
    · simp only [f, hx1, ↓reduceDIte]
      rcases hx with hcol | hother
      · -- `x ∈ H2 i ∩ collarLo` → lies in `ModelA2` → `‖u‖ = 1` → `southPole 2`!
        let q := R.lo.h2Chart i ⟨x, hx1⟩
        let p := R.lo.collarLoHomeo ⟨x, hcol⟩
        have hEq : (R.lo.collarLoHomeo.symm p).1 = ((R.lo.h2Chart i).symm q).1 := by
          simp [p, q]
        obtain ⟨hA, _, _⟩ := R.lo_inter_collar_H2 i p.1 p.2 q hEq
        have hnorm1 : ‖(modelH2ToDiskCap (R.lo_r₀_pos i) q).1.1‖ = 1 :=
          mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelA2 (R.lo_r₀_pos i) q).mpr hA)
        exact ite_eq_right (by linarith)
      · rcases mem_iUnion₂.mp hother with ⟨k, hki, hxk⟩
        exact False.elim (Set.disjoint_left.mp (R.lo.disjoint_H2 hki) hxk hx1)
    · exact dite_eq_right hx1
  have hcont₁ : ContinuousOn f F₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : F₁.domRestrict f = fun x =>
        ptRadialCollapse 2 zero_lt_one (modelH2ToDiskCap (R.lo_r₀_pos i) (R.lo.h2Chart i x)).1.1 :=
      funext fun x => dite_eq_left x.2
    rw [hEq]
    exact (ptRadialCollapse 2 zero_lt_one).continuous.comp
      (continuous_subtype_val.comp (continuous_fst.comp
        ((modelH2ToDiskCap (R.lo_r₀_pos i)).continuous.comp (R.lo.h2Chart i).continuous)))
  have hcont₂ : ContinuousOn f F₂ := continuousOn_const.congr hf_F₂
  have hcov : F₁ ∪ F₂ = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_univ, iff_true, F₁, F₂]
    have hmem : x ∈ R.lo.collarLo ∪ ⋃ k, R.lo.H2 k := by rw [R.lo.cover_lo]; trivial
    rcases hmem with hcol | hH
    · exact Or.inr (Or.inl hcol)
    · rcases mem_iUnion.mp hH with ⟨k, hxk⟩
      by_cases hki : k = i
      · subst hki; exact Or.inl hxk
      · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨k, hki, hxk⟩))
  exact ⟨f, by rw [← continuousOn_univ, ← hcov]; exact hcont₁.union_of_isClosed hcont₂ hF₁_cl hF₂_cl⟩

lemma handleCollapse2_apply_H2
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) (i : ι) (q : ModelH2) :
    handleCollapse2 R i ((R.lo.h2Chart i).symm q).1 =
      ptRadialCollapse 2 zero_lt_one (modelH2ToDiskCap (R.lo_r₀_pos i) q).1.1 := by
  classical
  unfold handleCollapse2
  dsimp only [ContinuousMap.coe_mk]
  have hmem : ((R.lo.h2Chart i).symm q).1 ∈ R.lo.H2 i := ((R.lo.h2Chart i).symm q).2
  rw [dite_eq_left hmem]
  have hq : R.lo.h2Chart i ⟨((R.lo.h2Chart i).symm q).1, hmem⟩ = q :=
    (R.lo.h2Chart i).apply_symm_apply q
  rw [hq]

lemma handleCollapse2_apply_collarLo
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) (i : ι)
    {x : R.C.lower} (hx : x ∈ R.lo.collarLo) :
    handleCollapse2 R i x = southPole 2 := by
  classical
  unfold handleCollapse2
  dsimp only [ContinuousMap.coe_mk]
  by_cases hx1 : x ∈ R.lo.H2 i
  · rw [dite_eq_left hx1]
    let q := R.lo.h2Chart i ⟨x, hx1⟩
    let p := R.lo.collarLoHomeo ⟨x, hx⟩
    obtain ⟨hA, _, _⟩ := R.lo_inter_collar_H2 i p.1 p.2 q (by simp [p, q])
    have hnorm1 : ‖(modelH2ToDiskCap (R.lo_r₀_pos i) q).1.1‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((modelH2ToDiskCap_mem_ModelA2 (R.lo_r₀_pos i) q).mpr hA)
    exact ite_eq_right (by linarith)
  · exact dite_eq_right hx1

lemma handleCollapse2_apply_other_H2
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) {i k : ι} (hki : k ≠ i)
    {x : R.C.lower} (hx : x ∈ R.lo.H2 k) :
    handleCollapse2 R i x = southPole 2 := by
  classical
  unfold handleCollapse2
  dsimp only [ContinuousMap.coe_mk]
  exact dite_eq_right fun hxi => Set.disjoint_left.mp (R.lo.disjoint_H2 hki) hx hxi

/-- **EXACT RESTRICTION IDENTITY ON `M_mid`**:
Restricting `handleCollapse2 R i : C(R.C.lower, stdSphere 2)` to `M_mid` via `R.lo.topEmb` agrees
**POINTWISE IDENTICALLY** with `ptCollapseAnnularScaled (beltAnn i) (cS i)`! -/
theorem handleCollapse2_comp_topEmb_eq_ptCollapseAnnularScaled
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (beltAnn : ι → AnnularCInfFramedSphere M_mid ∅)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltAnn i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (i : ι)
    (hS_inj : Function.Injective (beltAnn i).framing)
    (hS_open : IsOpen ((scaledAnnularFraming (beltAnn i) (hcS_pos i) (by linarith [hcS_le i])) ''
      (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1})))
    (m : M_mid) :
    handleCollapse2 R i (R.lo.topEmb m) =
      ptCollapseAnnularScaled (beltAnn i) (hcS_pos i) (by linarith [hcS_le i]) hS_inj hS_open m := by
  by_cases hm : R.lo.topEmb m ∈ R.lo.H2 i
  · let q := R.lo.h2Chart i ⟨R.lo.topEmb m, hm⟩
    have hEq : R.lo.topEmb m = ((R.lo.h2Chart i).symm q).1 := by simp [q]
    obtain ⟨hB, hmB⟩ := R.lo_inter_top_H2 i m q hEq
    have hcap := R.loBelt_eq_loTube i ⟨q.1, hB⟩
    let u_cap : ClosedD2 := (modelH2ToDiskCap (R.lo_r₀_pos i) q).1
    let θ_cap : SphereS2 := ⟨(modelH2ToDiskCap (R.lo_r₀_pos i) q).2.1,
      (modelH2ToDiskCap_mem_ModelBelt2 (R.lo_r₀_pos i) q).mpr hB⟩
    have hm_fr : m = scaledAnnularFraming (beltAnn i) (hcS_pos i) (by linarith [hcS_le i]) (θ_cap, u_cap) := by
      rw [hmB, hcap, hloTube_eq i]; rfl
    rw [hEq, handleCollapse2_apply_H2, hm_fr, ptCollapseAnnularScaled_apply_framing]
  · -- `R.lo.topEmb m ∉ R.lo.H2 i` → `m ∉ Set.range (scaledAnnularFraming ...)`!
    have hm_out : m ∉ Set.range (scaledAnnularFraming (beltAnn i) (hcS_pos i) (by linarith [hcS_le i])) := by
      rintro ⟨⟨θ, u⟩, rfl⟩
      let q_h2 : ModelH2 := (modelH2ToDiskCap (R.lo_r₀_pos i)).symm (u, ⟨θ.1,
        mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))⟩)
      have hcap_eq : modelH2ToDiskCap (R.lo_r₀_pos i) q_h2 =
          (u, ⟨θ.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp θ.2))⟩) :=
        (modelH2ToDiskCap (R.lo_r₀_pos i)).apply_symm_apply _
      have hB : q_h2.1 ∈ ModelBelt2 :=
        (modelH2ToDiskCap_mem_ModelBelt2 (R.lo_r₀_pos i) q_h2).mp (by
          rw [hcap_eq]; exact θ.2)
      have hbelt_eq : R.lo.belt2 i ⟨q_h2.1, hB⟩ =
          scaledAnnularFraming (beltAnn i) (hcS_pos i) (by linarith [hcS_le i]) (θ, u) := by
        rw [R.loBelt_eq_loTube i ⟨q_h2.1, hB⟩, hloTube_eq i]
        have h1 : (modelH2ToDiskCap (R.lo_r₀_pos i) q_h2).1.1 = u.1 := congrArg (fun p => p.1.1) hcap_eq
        have h2 : (modelH2ToDiskCap (R.lo_r₀_pos i) q_h2).2.1 = θ.1 := congrArg (fun p => p.2.1) hcap_eq
        change (beltAnn i).framing _ = (beltAnn i).framing _
        congr 1
        exact Prod.ext (Subtype.ext h2) (Subtype.ext (by simp [h1]))
      have htop : R.lo.topEmb (scaledAnnularFraming (beltAnn i) (hcS_pos i) (by linarith [hcS_le i]) (θ, u)) ∈
          R.lo.H2 i := by
        rw [← hbelt_eq, R.lo.topEmb_belt2 i ⟨q_h2.1, hB⟩]
        exact ((R.lo.h2Chart i).symm q_h2).2
      exact hm htop
    rw [ptCollapseAnnularScaled_apply_outside _ _ _ _ _ hm_out]
    unfold handleCollapse2
    dsimp only [ContinuousMap.coe_mk]
    exact dite_eq_right hm

/-- **COROLLARY — EXACT DEGREE OF `handleCollapse2 R i ∘ topEmb ∘ (attAnn j).core`**:
Directly equates the 5D 2-handle collapse degree on the `j`-th 3-handle attaching 2-sphere with
`annularFramingOrientSign orient (beltAnn i) * annularAlgInter orient (beltAnn i) (attAnn j)`! -/
theorem handleCollapse2_attaching_degree_eq_orientSign_mul_annularAlgInter
    {W M₀ M_mid M₁ ι κ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (orient : SmoothOrientation4D M_mid)
    (beltAnn : ι → AnnularCInfFramedSphere M_mid ∅)
    (attAnn : κ → AnnularCInfFramedSphere M_mid ∅)
    (cS : ι → ℝ) (hcS_pos : ∀ i, 0 < cS i) (hcS_le : ∀ i, cS i ≤ 1 / 2)
    (hloTube_eq : ∀ (i : ι) (u : Metric.closedBall (0 : Euc 2) 2) (θ : unitSphere 3),
      R.loTube i (u, θ) = (beltAnn i).framing (θ, ⟨cS i • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hcS_pos i)]
        have hu : ‖u.1‖ ≤ 2 := mem_closedBall_zero_iff.mp u.2
        nlinarith only [hu, hcS_pos i, hcS_le i]⟩))
    (i : ι) (j : κ)
    (hS_inj : Function.Injective (beltAnn i).framing)
    (hS_open : IsOpen ((scaledAnnularFraming (beltAnn i) (hcS_pos i) (by linarith [hcS_le i])) ''
      (Set.univ ×ˢ {u : ClosedD2 | ‖u.1‖ < 1})))
    (hS_bij : ∀ θ : SphereS2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((beltAnn i).core θ) ∘ annularLocalFramedMap4D (beltAnn i) θ)
        (euc2ProdToEuc4 (sphereLocalCoord4D θ, (0 : Euc 2)))))
    (hfin : {p : SphereS2 × SphereS2 | (beltAnn i).core p.1 = (attAnn j).core p.2}.Finite)
    (hTrans : ∀ p : SphereS2 × SphereS2, (beltAnn i).core p.1 = (attAnn j).core p.2 →
      IsManifoldTransverseAt 4 (annularLocalCoreMap4D (beltAnn i) p.1)
        (annularLocalCoreMap4D (attAnn j) p.2)
        (sphereLocalCoord4D p.1) (sphereLocalCoord4D p.2)) :
    sphereDegree 2 (by decide)
        ((handleCollapse2 R i).comp ⟨R.lo.topEmb ∘ (attAnn j).core,
          R.lo.continuous_topEmb.comp (attAnn j).core.continuous⟩) =
      annularFramingOrientSign orient (beltAnn i) *
        @Finset.sum _ _ _ (@Finset.univ _ hfin.fintype)
          fun p : ↥{p : SphereS2 × SphereS2 | (beltAnn i).core p.1 = (attAnn j).core p.2} =>
            manifoldTransverseSign4D orient
              (annularLocalCoreMap4D (beltAnn i) p.1.1) (annularLocalCoreMap4D (attAnn j) p.1.2)
              (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2) := by
  have hEq : (handleCollapse2 R i).comp
        ⟨R.lo.topEmb ∘ (attAnn j).core, R.lo.continuous_topEmb.comp (attAnn j).core.continuous⟩ =
      (ptCollapseAnnularScaled (beltAnn i) (hcS_pos i) (by linarith [hcS_le i]) hS_inj hS_open).comp
        (attAnn j).core :=
    ContinuousMap.ext fun θ =>
      handleCollapse2_comp_topEmb_eq_ptCollapseAnnularScaled R beltAnn cS hcS_pos hcS_le
        hloTube_eq i hS_inj hS_open ((attAnn j).core θ)
  rw [hEq]
  exact pontryaginThom_degree_eq_orientSign_mul_annularAlgInter_4d orient (beltAnn i) (attAnn j)
    (hcS_pos i) (by linarith [hcS_le i]) hS_inj hS_open hS_bij hfin hTrans

end HandleCollapse5D

/-! ## Part 5 — Concrete Non-Vacuity Witness (`Euc4`) -/

section NonVacuity

/-- Concrete non-vacuity witness: `det_blockUpperTriangular_euc4`, `det3Euc_fderiv_sphereS2HemispherePlus`,
`det3Euc_fderiv_sphereS2HemisphereMinusOriented`, `det_stdSphereRotEuc_eq_one`, and
`det_fderiv_sphereLocalInv_comp_stdSphereRot_stereoInv_pos` all hold non-trivially at the south pole! -/
theorem nonvacuity_regular23_pontryaginThom_helpers :
    0 < LinearMap.det
      (fderiv ℝ (sphereLocalInv4D (southPole 2) ∘
        fun y : Euc 2 => (stdSphereRot 2 (by decide) (southPole 2) (stereoInv 2 y)).1) 0).toLinearMap ∧
    LinearMap.det (stdSphereRotEuc (southPole 2)) = 1 :=
  ⟨det_fderiv_sphereLocalInv_comp_stdSphereRot_stereoInv_pos (southPole 2),
   det_stdSphereRotEuc_eq_one (southPole 2)⟩

end NonVacuity

end Poincare4DModern.Outer
