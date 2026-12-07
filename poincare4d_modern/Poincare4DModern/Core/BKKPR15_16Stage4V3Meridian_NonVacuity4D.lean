import Poincare4DModern.Core.BKKPR15_16Stage4V3MeridianGeometry4D
import Poincare4DModern.DiffTop.TubularAndMorse
import Poincare4DModern.Outer.BKKPR20_Step3_CliffordTubingAndSardDuals5D

/-! A concrete smooth sphere with a flat meridian cap. The auxiliary
3-dimensional normal field interpolates from the radial outward field to
the constant vertical field on the northern cap. Its thickening is
regular by a direct derivative calculation; small thickening scales are
chosen uniformly by compactness. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff RealInnerProductSpace

private def nvV3Axis : Euc3 := WithLp.toLp 2 ![(0:ℝ),0,1]

private def nvV3Cut (t : ℝ) : ℝ := Real.smoothTransition (4*t-1)

private def nvV3Normal (w : Euc3) : Euc3 :=
  (1-nvV3Cut (w 2)) • w + nvV3Cut (w 2) • nvV3Axis

private lemma nvV3Normal_cd : ContDiff ℝ ∞ nvV3Normal := by
  have hCut : ContDiff ℝ ∞ (fun w : Euc3 => nvV3Cut (w 2)) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2:Fin 3)).contDiff).sub contDiff_const)
  exact ((contDiff_const.sub hCut).smul contDiff_id).add (hCut.smul contDiff_const)

private lemma nvV3Normal_eq_axis (w : Euc3) (h : (1/2:ℝ) ≤ w 2) :
    nvV3Normal w = nvV3Axis := by
  unfold nvV3Normal nvV3Cut
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  simp

private lemma nvV3Normal_eq_radial (w : Euc3) (h : w 2 ≤ 1/4) :
    nvV3Normal w = w := by
  unfold nvV3Normal nvV3Cut
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

private lemma nvV3Normal_inner_pos (w : SphereS2) :
    0 < inner ℝ w.1 (nvV3Normal w.1) := by
  by_cases ht : w.1 2 ≤ 1/4
  · rw [nvV3Normal_eq_radial _ ht,real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp w.2]
    norm_num
  · have ht' : 1/4 < w.1 2 := lt_of_not_ge ht
    have h0 : 0 ≤ nvV3Cut (w.1 2) := Real.smoothTransition.nonneg _
    have h1 : nvV3Cut (w.1 2) ≤ 1 := Real.smoothTransition.le_one _
    have hInner : inner ℝ w.1 nvV3Axis = w.1 2 := by
      simp [nvV3Axis,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
    unfold nvV3Normal
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,mem_sphere_zero_iff_norm.mp w.2,one_pow,mul_one,hInner]
    nlinarith [mul_nonneg h0 (show 0 ≤ w.1 2 - 1/4 by linarith)]

/-- Augment the normal-field map by its sphere-radius coordinate, so
regularity is a square derivative calculation in ambient coordinates. -/
private def nvV3Aux (p : Euc3 × ℝ) : Euc3 × ℝ :=
  (p.1-p.2 • nvV3Normal p.1, ‖p.1‖^2)

private lemma nvV3Aux_cd : ContDiff ℝ ∞ nvV3Aux :=
  (contDiff_fst.sub (contDiff_snd.smul (nvV3Normal_cd.comp contDiff_fst))).prodMk (contDiff_fst.norm_sq ℝ)

private lemma nvV3Aux_bij_at_core (w : SphereS2) :
    Function.Bijective (fderiv ℝ nvV3Aux (w.1,(0:ℝ))) := by
  let E := Euc3 × ℝ
  let p : E := (w.1,0)
  let L1 : E →L[ℝ] Euc3 :=
    ContinuousLinearMap.fst ℝ Euc3 ℝ - (ContinuousLinearMap.snd ℝ Euc3 ℝ).smulRight (nvV3Normal w.1)
  let L2 : E →L[ℝ] ℝ := ((2:ℝ) • innerSL ℝ w.1).comp (ContinuousLinearMap.fst ℝ Euc3 ℝ)
  let L : E →L[ℝ] E := L1.prod L2
  have hNorm : HasFDerivAt (fun q : E => ‖q.1‖^2)
      (((2:ℝ) • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ Euc3 ℝ)) p :=
    (hasFDerivAt_norm_sq_euc p.1).comp p (ContinuousLinearMap.fst ℝ Euc3 ℝ).hasFDerivAt
  have hFirst : HasFDerivAt (fun q : E => q.1-q.2 • nvV3Normal q.1) L1 p := by
    have hN := (nvV3Normal_cd.differentiable (by simp) w.1).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ Euc3 ℝ).hasFDerivAt
    have hSmul := (ContinuousLinearMap.snd ℝ Euc3 ℝ).hasFDerivAt.smul hN
    have hSub := (ContinuousLinearMap.fst ℝ Euc3 ℝ).hasFDerivAt.sub hSmul
    have hEq : (ContinuousLinearMap.fst ℝ Euc3 ℝ -
        ((ContinuousLinearMap.snd ℝ Euc3 ℝ) p •
            (fderiv ℝ nvV3Normal w.1).comp (ContinuousLinearMap.fst ℝ Euc3 ℝ) +
          (ContinuousLinearMap.snd ℝ Euc3 ℝ).smulRight
            ((nvV3Normal ∘ ⇑(ContinuousLinearMap.fst ℝ Euc3 ℝ)) p))) = L1 := by
      change _ - ((0:ℝ) • _ + _) = _
      rw [zero_smul,zero_add]
      rfl
    rw [hEq] at hSub
    exact hSub
  have hD : HasFDerivAt nvV3Aux L p := hFirst.prodMk hNorm
  have hinj : Function.Injective L := by
    change Function.Injective L.toLinearMap
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    have h0 : L q = 0 := hq
    have h1 : q.1=q.2 • nvV3Normal w.1 := by
      have h := congrArg Prod.fst h0
      change q.1-q.2 • nvV3Normal w.1=0 at h
      exact sub_eq_zero.mp h
    have h2 : inner ℝ w.1 q.1 = 0 := by
      have h := congrArg Prod.snd h0
      change (2:ℝ) * inner ℝ w.1 q.1=0 at h
      linarith
    rw [h1,real_inner_smul_right] at h2
    have hq2 : q.2=0 := (mul_eq_zero.mp h2).resolve_right (nvV3Normal_inner_pos w).ne'
    rw [hq2,zero_smul] at h1
    exact Prod.ext h1 hq2
  rw [hD.fderiv]
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- Positive normal width of the explicit flattened-meridian source sphere,
uniform over its entire compact core. -/
theorem nvV3_aux_uniform_regular_nonvacuous :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/64 ∧
      ∀ (w : SphereS2) (s : ℝ), |s| ≤ ε →
        Function.Bijective (fderiv ℝ nvV3Aux (w.1,s)) := by
  let A : Set (Euc3 × ℝ) := range (fun w : SphereS2 => (w.1,(0:ℝ)))
  let U : Set (Euc3 × ℝ) := {p | Function.Bijective (fderiv ℝ nvV3Aux p)}
  have hU : IsOpen U := by
    have h := isOpen_bijective_clm_on isOpen_univ
      (nvV3Aux_cd.continuous_fderiv (by simp)).continuousOn
    simpa only [Set.mem_univ, true_and] using h
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc3) 1)
  have hA : IsCompact A := isCompact_range (continuous_subtype_val.prodMk continuous_const)
  have hAU : A ⊆ U := by
    rintro _ ⟨w,rfl⟩
    exact nvV3Aux_bij_at_core w
  obtain ⟨d,hd,hth⟩ := hA.exists_thickening_subset_open hU hAU
  let ε := min (d/2) (1/64)
  refine ⟨ε,lt_min (half_pos hd) (by norm_num),min_le_right _ _,?_⟩
  intro w s hs
  apply hth
  refine Metric.mem_thickening_iff.mpr ⟨(w.1,0),⟨w,rfl⟩,?_⟩
  have hε : ε < d := (min_le_left _ _).trans_lt (by linarith)
  simpa [Prod.dist_eq,Real.dist_eq] using hs.trans_lt hε

/-- The planar cap-flattening height. It equals sqrt(1-x²-y²)
throughout the northern cap's projected disk and stays positive globally. -/
private def nvV3HeightSq (w : Euc3) : ℝ :=
  let r := w 0 ^ 2 + w 1 ^ 2
  let χ := Real.smoothTransition (8 * (7/8-r))
  χ * (1-r) + (1-χ)

private lemma nvV3HeightSq_pos (w : Euc3) : 0 < nvV3HeightSq w := by
  let r := w 0 ^ 2 + w 1 ^ 2
  let χ := Real.smoothTransition (8 * (7/8-r))
  change 0 < χ*(1-r)+(1-χ)
  have hχ0 : 0 ≤ χ := Real.smoothTransition.nonneg _
  have hχ1 : χ ≤ 1 := Real.smoothTransition.le_one _
  by_cases hr : r < 7/8
  · nlinarith [mul_nonneg hχ0 (show 0≤7/8-r by linarith)]
  · have hc : χ=0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hc]
    norm_num

private def nvV3Height (w : Euc3) : ℝ := Real.sqrt (nvV3HeightSq w)

private lemma nvV3Height_cd : ContDiff ℝ ∞ nvV3Height := by
  let q := fun w : Euc3 => w 0 ^ 2 + w 1 ^ 2
  have hq : ContDiff ℝ ∞ q := ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 3)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 3)).contDiff.pow 2)
  let χ := fun w : Euc3 => Real.smoothTransition (8*(7/8-q w))
  have hc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (contDiff_const.mul (contDiff_const.sub hq))
  have h : ContDiff ℝ ∞ nvV3HeightSq :=
    (hc.mul (contDiff_const.sub hq)).add (contDiff_const.sub hc)
  exact h.sqrt fun w => (nvV3HeightSq_pos w).ne'

private lemma nvV3Height_depend (w w' : Euc3) (h0 : w 0=w' 0) (h1 : w 1=w' 1) :
    nvV3Height w = nvV3Height w' := by
  simp [nvV3Height,nvV3HeightSq,h0,h1]

private lemma nvV3Height_eq_pos_latitude (w : SphereS2) (ht : (1/2:ℝ) ≤ w.1 2) :
    nvV3Height w.1 = w.1 2 := by
  have hsq : w.1 0^2+w.1 1^2+w.1 2^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs,sq_abs] using h
  have hq : w.1 0^2+w.1 1^2 ≤ 3/4 := by nlinarith
  change Real.sqrt (Real.smoothTransition (8*(7/8-(w.1 0^2+w.1 1^2))) *
      (1-(w.1 0^2+w.1 1^2)) + (1-Real.smoothTransition (8*(7/8-(w.1 0^2+w.1 1^2))))) = _
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  have heq : 1 * (1-(w.1 0^2+w.1 1^2)) + (1-1) = w.1 2^2 := by linarith
  rw [heq,Real.sqrt_sq (by linarith)]

private lemma nvV3Height_sq_lower (w : Euc3) : (1:ℝ) - (w 0^2+w 1^2) ≤ (nvV3Height w)^2 := by
  rw [nvV3Height,Real.sq_sqrt (nvV3HeightSq_pos w).le]
  let r := w 0^2+w 1^2
  let χ := Real.smoothTransition (8*(7/8-r))
  have hc : χ ≤ 1 := Real.smoothTransition.le_one _
  have hr : 0 ≤ r := add_nonneg (sq_nonneg _) (sq_nonneg _)
  change 1-r ≤ χ*(1-r)+(1-χ)
  nlinarith [mul_nonneg (show 0≤1-χ by linarith) hr]

private lemma nvV3Height_ge_latitude (w : SphereS2) :
    w.1 2 ≤ nvV3Height w.1 := by
  have hsq : w.1 0^2+w.1 1^2+w.1 2^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs,sq_abs] using h
  have hs := nvV3Height_sq_lower w.1
  have hpos : 0 ≤ nvV3Height w.1 := Real.sqrt_nonneg _
  by_cases h : 0 ≤ w.1 2
  · have hs' : w.1 2 ^ 2 ≤ (nvV3Height w.1)^2 := by nlinarith
    exact (pow_le_pow_iff_left₀ h hpos (by norm_num : (2:ℕ) ≠ 0)).mp hs' 
  · linarith

/-- Explicit triangular smooth diffeomorphism stretching the normal
coordinates by 4/3 and flattening the north cap to base x₀=1/3. -/
private def nvV3Flatten (p : Euc3 × ℝ) : Euc4 :=
  WithLp.toLp 2 ![(1/3:ℝ)+4*(nvV3Height p.1-p.1 2),4*p.2,(4/3:ℝ)*p.1 0,(4/3:ℝ)*p.1 1]

private def nvV3FlattenInv (z : Euc4) : Euc3 × ℝ :=
  let w : Euc3 := WithLp.toLp 2 ![z 2/(4/3),z 3/(4/3),(0:ℝ)]
  (WithLp.toLp 2 ![z 2/(4/3),z 3/(4/3),nvV3Height w-(z 0-1/3)/4], z 1/4)

private lemma nvV3Flatten_cd : ContDiff ℝ ∞ nvV3Flatten := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun p : Euc3 × ℝ => p.1 i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul ((nvV3Height_cd.comp contDiff_fst).sub (h 2)))
  · exact contDiff_const.mul contDiff_snd
  · exact contDiff_const.mul (h 0)
  · exact contDiff_const.mul (h 1)

private lemma nvV3FlattenInv_cd : ContDiff ℝ ∞ nvV3FlattenInv := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hw : ContDiff ℝ ∞ (fun z : Euc4 => (WithLp.toLp 2 ![z 2/(4/3),z 3/(4/3),(0:ℝ)] : Euc3)) := by
    apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (h 2).div_const _
    · exact (h 3).div_const _
    · exact contDiff_const
  apply ContDiff.prodMk ?_ ((h 1).div_const _)
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (h 2).div_const _
  · exact (h 3).div_const _
  · exact (nvV3Height_cd.comp hw).sub (((h 0).sub contDiff_const).div_const _)

private lemma nvV3Flatten_left : LeftInverse nvV3FlattenInv nvV3Flatten := by
  intro p
  have hHeight : nvV3Height (WithLp.toLp 2 ![((4/3:ℝ)*p.1 0)/(4/3),((4/3:ℝ)*p.1 1)/(4/3),(0:ℝ)]) = nvV3Height p.1 :=
    nvV3Height_depend _ _ 
      (by change ((4/3:ℝ)*p.1 0)/(4/3) = p.1 0; ring)
      (by change ((4/3:ℝ)*p.1 1)/(4/3) = p.1 1; ring)
  apply Prod.ext
  · ext i; fin_cases i
    · change ((4/3:ℝ)*p.1 0)/(4/3) = p.1 0
      ring
    · change ((4/3:ℝ)*p.1 1)/(4/3) = p.1 1
      ring
    · change nvV3Height (WithLp.toLp 2 ![((4/3:ℝ)*p.1 0)/(4/3),((4/3:ℝ)*p.1 1)/(4/3),(0:ℝ)]) -
        (((1/3:ℝ)+4*(nvV3Height p.1-p.1 2))-1/3)/4 = p.1 2
      rw [hHeight] <;> ring
  · change 4*p.2/4 = p.2
    ring

private lemma nvV3Flatten_bij_deriv (z : Euc3 × ℝ) :
    Function.Bijective (fderiv ℝ nvV3Flatten z) := by
  have hl : nvV3FlattenInv ∘ nvV3Flatten = id := funext nvV3Flatten_left
  have hc : (fderiv ℝ nvV3FlattenInv (nvV3Flatten z)).comp (fderiv ℝ nvV3Flatten z) =
      ContinuousLinearMap.id ℝ (Euc3 × ℝ) := by
    rw [← fderiv_comp z ((nvV3FlattenInv_cd.differentiable (by simp)) _)
      ((nvV3Flatten_cd.differentiable (by simp)) _),hl,fderiv_id]
  have hi : Function.Injective (fderiv ℝ nvV3Flatten z) := by
    intro x y hxy
    have hx := congrArg (fun (L : Euc3 × ℝ →L[ℝ] Euc3 × ℝ) => L x) hc
    have hy := congrArg (fun (L : Euc3 × ℝ →L[ℝ] Euc3 × ℝ) => L y) hc
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hx hy
    rw [← hx,hxy,hy]
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod])).mp hi⟩

private def nvV3PreFrame (ε : ℝ) (p : Euc3 × Euc2) : Euc3 × ℝ :=
  (p.1-(ε*p.2 0) • nvV3Normal p.1,ε*p.2 1)

private def nvV3SphereExt (ε : ℝ) : Euc3 × Euc2 → Euc4 :=
  nvV3Flatten ∘ nvV3PreFrame ε

private lemma nvV3PreFrame_cd (ε : ℝ) : ContDiff ℝ ∞ (nvV3PreFrame ε) := by
  have hf (i : Fin 2) : ContDiff ℝ ∞ (fun p : Euc3 × Euc2 => ε*p.2 i) :=
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)
  exact (contDiff_fst.sub ((hf 0).smul (nvV3Normal_cd.comp contDiff_fst))).prodMk (hf 1)

private lemma nvV3SphereExt_cd (ε : ℝ) : ContDiff ℝ ∞ (nvV3SphereExt ε) :=
  nvV3Flatten_cd.comp (nvV3PreFrame_cd ε)

private lemma nvV3Sphere_localInj (ε : ℝ) (hε : 0<ε)
    (hAux : ∀ (w : SphereS2) (s : ℝ), |s|≤ε →
      Function.Bijective (fderiv ℝ nvV3Aux (w.1,s))) :
    ∀ p : SphereS2 × ClosedD2, ∃ U ∈ 𝓝 p, InjOn (fun q : SphereS2 × ClosedD2 => nvV3SphereExt ε (q.1.1,q.2.1)) U := by
  intro p
  let qMap : SphereS2 × ClosedD2 → Euc3 × ℝ := fun p => (p.1.1,ε*p.2.1 0)
  have hQ : Continuous qMap := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))
  have hp : |ε*p.2.1 0|≤ε := by
    rw [abs_mul,abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2.1 0).trans
      (mem_closedBall_zero_iff.mp p.2.2))
  have hBij := hAux p.1 (ε*p.2.1 0) hp
  let L : (Euc3 × ℝ) ≃L[ℝ] (Euc3 × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ nvV3Aux (qMap p)).toLinearMap hBij).toContinuousLinearEquiv
  have hStrict : HasStrictFDerivAt nvV3Aux (L : (Euc3 × ℝ) →L[ℝ] (Euc3 × ℝ)) (qMap p) :=
    (nvV3Aux_cd.contDiffAt (x := qMap p)).hasStrictFDerivAt (by simp)
  let e := hStrict.toOpenPartialHomeomorph nvV3Aux
  have hmem : qMap p ∈ e.source := hStrict.mem_toOpenPartialHomeomorph_source
  refine ⟨qMap ⁻¹' e.source,(e.open_source.preimage hQ).mem_nhds hmem,?_⟩
  intro x hx y hy heq
  have hPre := nvV3Flatten_left.injective heq
  have hEqAux : nvV3Aux (qMap x) = nvV3Aux (qMap y) := by
    apply Prod.ext
    · have h := congrArg Prod.fst hPre
      exact h
    · change ‖x.1.1‖^2=‖y.1.1‖^2
      rw [mem_sphere_zero_iff_norm.mp x.1.2,mem_sphere_zero_iff_norm.mp y.1.2]
  have hEqQ := e.injOn hx hy hEqAux
  apply Prod.ext (Subtype.ext (congrArg Prod.fst hEqQ))
  apply Subtype.ext
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hε.ne' (congrArg Prod.snd hEqQ)
  · exact mul_left_cancel₀ hε.ne' (congrArg Prod.snd hPre)

def nvV3Sphere (ε : ℝ) (hε : 0<ε)
    (hAux : ∀ (w : SphereS2) (s : ℝ), |s|≤ε →
      Function.Bijective (fderiv ℝ nvV3Aux (w.1,s))) :
    CInfFramedSphere Euc4 ∅ where
  framing := ⟨fun p => nvV3SphereExt ε (p.1.1,p.2.1),
    (nvV3SphereExt_cd ε).continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)⟩
  disjoint_K := disjoint_empty _
  locally_injective := nvV3Sphere_localInj ε hε hAux
  extMap := nvV3SphereExt ε
  contMDiff_extMap := (nvV3SphereExt_cd ε).contMDiff
  extMap_eq _ _ := rfl

private lemma nvV3Param_cd (x : SphereS2) : ContDiff ℝ ∞ (sphereLocalParam4D x) := by
  unfold sphereLocalParam4D
  split_ifs
  · exact contDiff_sphereS2HemispherePlus
  · apply contDiff_sphereS2HemisphereMinus.comp
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1:Fin 2)).contDiff.neg

/-- The concrete flattened meridian sphere has a bijective framed
chart derivative on the entire closed normal disk. The auxiliary
normal-field derivative controls the first three coordinates and
the missing fourth coordinate is the independent normal fiber. -/
theorem nvV3Sphere_reg (ε : ℝ) (hε : 0<ε)
    (hAux : ∀ (w : SphereS2) (s : ℝ), |s|≤ε →
      Function.Bijective (fderiv ℝ nvV3Aux (w.1,s)))
    (x : SphereS2) (v : ClosedD2) :
    Function.Bijective (fderiv ℝ
      (chartAt Euc4 ((nvV3Sphere ε hε hAux).framing (x,v)) ∘
        sphereLocalFramedMap4D (nvV3Sphere ε hε hAux) x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x,v.1))) := by
  let ψ := sphereLocalParam4D x
  let z₀ := euc2ProdToEuc4 (sphereLocalCoord4D x,v.1)
  let q : Euc4 → Euc3 × ℝ := fun z => (ψ (euc4FstCLM z), ε*(euc4SndCLM z) 0)
  let pre : Euc4 → Euc3 × ℝ := fun z => nvV3PreFrame ε (ψ (euc4FstCLM z),euc4SndCLM z)
  have hψ : ContDiff ℝ ∞ ψ := nvV3Param_cd x
  have hq : ContDiff ℝ ∞ q := (hψ.comp euc4FstCLM.contDiff).prodMk
    (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 2)).contDiff.comp euc4SndCLM.contDiff))
  have hp : ContDiff ℝ ∞ pre :=
    (nvV3PreFrame_cd ε).comp ((hψ.comp euc4FstCLM.contDiff).prodMk euc4SndCLM.contDiff)
  have hSphere (u : Euc2) : ψ u ∈ SphereS2 := by
    change sphereLocalParam4D x u ∈ SphereS2
    unfold sphereLocalParam4D
    split_ifs
    · exact sphereS2HemispherePlus_mem_sphere u
    · exact sphereS2HemisphereMinus_mem_sphere _
  have hComp : nvV3Aux ∘ q = fun z => ((pre z).1,(1:ℝ)) := by
    funext z
    apply Prod.ext
    · rfl
    · change ‖ψ (euc4FstCLM z)‖^2 = 1
      rw [mem_sphere_zero_iff_norm.mp (hSphere _),one_pow]
  have hq₀ : q z₀ = (x.1,ε*v.1 0) := by
    change (ψ (euc4ToEuc2Prod z₀).1,ε*(euc4ToEuc2Prod z₀).2 0) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change (sphereLocalParam4D x (sphereLocalCoord4D x),ε*v.1 0) = _
    rw [sphereLocalParam4D_sphereLocalCoord4D]
  have hv : |ε*v.1 0|≤ε := by
    rw [abs_mul,abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans
      (mem_closedBall_zero_iff.mp v.2))
  have hAuxBij : Function.Bijective (fderiv ℝ nvV3Aux (q z₀)) := by
    rw [hq₀]
    exact hAux x _ hv
  let Lp := fderiv ℝ pre z₀
  let Lq := fderiv ℝ q z₀
  have hpD : HasFDerivAt pre Lp z₀ := (hp.differentiable (by simp) z₀).hasFDerivAt
  have hqD : HasFDerivAt q Lq z₀ := (hq.differentiable (by simp) z₀).hasFDerivAt
  have hEqD : (fderiv ℝ nvV3Aux (q z₀)).comp Lq =
      ((ContinuousLinearMap.fst ℝ Euc3 ℝ).comp Lp).prod (0 : Euc4 →L[ℝ] ℝ) := by
    have h := ((nvV3Aux_cd.differentiable (by simp) _).hasFDerivAt.comp z₀ hqD)
    rw [hComp] at h
    exact h.unique (((ContinuousLinearMap.fst ℝ Euc3 ℝ).hasFDerivAt.comp z₀ hpD).prodMk
      (hasFDerivAt_const (1:ℝ) z₀))
  let Lψ := fderiv ℝ ψ (euc4FstCLM z₀)
  have hψD : HasFDerivAt (fun z : Euc4 => ψ (euc4FstCLM z)) (Lψ.comp euc4FstCLM) z₀ :=
    (hψ.differentiable (by simp) _).hasFDerivAt.comp z₀ euc4FstCLM.hasFDerivAt
  let L0 := ε • ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).comp euc4SndCLM)
  let L1 := ε • ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).comp euc4SndCLM)
  have h0 : HasFDerivAt (fun z : Euc4 => ε*(euc4SndCLM z) 0) L0 z₀ :=
    (((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).hasFDerivAt.comp z₀ euc4SndCLM.hasFDerivAt).const_mul ε)
  have h1 : HasFDerivAt (fun z : Euc4 => ε*(euc4SndCLM z) 1) L1 z₀ :=
    (((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).hasFDerivAt.comp z₀ euc4SndCLM.hasFDerivAt).const_mul ε)
  have hQDeriv : Lq = (Lψ.comp euc4FstCLM).prod L0 :=
    hqD.unique (hψD.prodMk h0)
  have hPreLast : (ContinuousLinearMap.snd ℝ Euc3 ℝ).comp Lp = L1 :=
    ((ContinuousLinearMap.snd ℝ Euc3 ℝ).hasFDerivAt.comp z₀ hpD).unique h1
  have hPreInj : Function.Injective Lp := by
    change Function.Injective Lp.toLinearMap
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro w hw
    have hwp : Lp w=0 := hw
    have hqzero : Lq w=0 := by
      apply hAuxBij.1
      have h := congrArg (fun (T : Euc4 →L[ℝ] Euc3 × ℝ) => T w) hEqD
      have hh : (fderiv ℝ nvV3Aux (q z₀)) (Lq w) = (0,0) := by
        simpa [hwp] using h
      rw [map_zero]
      exact hh
    have hfst : Lψ (euc4FstCLM w)=0 := by
      rw [hQDeriv] at hqzero
      have h := congrArg Prod.fst hqzero
      simpa using h
    have hF0 : euc4FstCLM w=0 :=
      (injective_fderiv_sphereLocalParam4D x _) (hfst.trans (map_zero _).symm)
    have hs0 : ε*(euc4SndCLM w) 0=0 := by
      rw [hQDeriv] at hqzero
      have h := congrArg Prod.snd hqzero
      simpa [L0] using h
    have hs1 : ε*(euc4SndCLM w) 1=0 := by
      have h := congrArg (fun L : Euc4 →L[ℝ] ℝ => L w) hPreLast
      simpa [hwp,L1] using h.symm
    have hS0 : euc4SndCLM w=0 := by
      ext i; fin_cases i
      · exact (mul_eq_zero.mp hs0).resolve_left hε.ne'
      · exact (mul_eq_zero.mp hs1).resolve_left hε.ne'
    have hw0 : (euc4ToEuc2Prod w) = (0,0) := Prod.ext hF0 hS0
    have heq := congrArg euc2ProdToEuc4 hw0
    rw [euc2ProdToEuc4_euc4ToEuc2Prod] at heq
    change w = euc2ProdToEuc4CLM 0 at heq
    simpa only [map_zero] using heq
  have hPreBij : Function.Bijective Lp := ⟨hPreInj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Module.finrank_prod])).mp hPreInj⟩
  have hFinal : Function.Bijective (fderiv ℝ (nvV3Flatten ∘ pre) z₀) := by
    rw [fderiv_comp z₀ (nvV3Flatten_cd.differentiable (by simp) _) (hp.differentiable (by simp) _)]
    exact (nvV3Flatten_bij_deriv _).comp hPreBij
  rw [chartAt_self_eq]
  change Function.Bijective (fderiv ℝ (nvV3Flatten ∘ pre) z₀)
  exact hFinal

/-- Project the full closed disk to a northern latitude cap on S². -/
def nvV3GraphPatch : C(ClosedD2,SphereS2) := by
  let F : ClosedD2 → Euc3 := fun u =>
    WithLp.toLp 2 ![(3/4:ℝ)*u.1 0,(3/4:ℝ)*u.1 1,Real.sqrt (1-(9/16:ℝ)*‖u.1‖^2)]
  have hF (u : ClosedD2) : F u ∈ SphereS2 := by
    rw [mem_sphere_zero_iff_norm]
    have hn : ‖u.1‖≤1 := mem_closedBall_zero_iff.mp u.2
    have hsqle : ‖u.1‖^2≤1 := by nlinarith [norm_nonneg u.1]
    have hR : 0≤1-(9/16:ℝ)*‖u.1‖^2 := by linarith
    have hsq : ‖F u‖^2=1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
      simp only [Real.norm_eq_abs,sq_abs]
      change ((3/4:ℝ)*u.1 0)^2+((3/4:ℝ)*u.1 1)^2+
        (Real.sqrt (1-(9/16:ℝ)*‖u.1‖^2))^2=1
      rw [Real.sq_sqrt hR]
      have h := EuclideanSpace.norm_sq_eq u.1
      rw [Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs,sq_abs] at h
      nlinarith only [h]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  refine ⟨fun u => ⟨F u,hF u⟩,Continuous.subtype_mk ?_ _⟩
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).continuous.comp continuous_subtype_val)
  · exact continuous_const.mul ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.comp continuous_subtype_val)
  · exact (continuous_const.sub (continuous_const.mul ((continuous_norm.comp continuous_subtype_val).pow 2))).sqrt

theorem nvV3GraphPatch_embedding : IsEmbedding nvV3GraphPatch := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply (nvV3GraphPatch.continuous.isClosedEmbedding ?_).isEmbedding
  intro u v h
  apply Subtype.ext
  ext i
  fin_cases i
  · have h0 := congrArg (fun w : SphereS2 => w.1 0) h
    change (3/4:ℝ)*u.1 0=(3/4:ℝ)*v.1 0 at h0
    change u.1 0=v.1 0
    linarith
  · have h1 := congrArg (fun w : SphereS2 => w.1 1) h
    change (3/4:ℝ)*u.1 1=(3/4:ℝ)*v.1 1 at h1
    change u.1 1=v.1 1
    linarith

private theorem nvV3GraphPatch_latitude (u : ClosedD2) :
    (1/2:ℝ)≤(nvV3GraphPatch u).1 2 := by
  change 1/2≤Real.sqrt (1-(9/16:ℝ)*‖u.1‖^2)
  apply Real.le_sqrt_of_sq_le
  have hsqle : ‖u.1‖^2≤1 := by nlinarith [mem_closedBall_zero_iff.mp u.2,norm_nonneg u.1]
  linarith

def nvV3Center : Euc2 := WithLp.toLp 2 ![(1/3:ℝ),0]

theorem nvV3Sphere_exact_patch (ε : ℝ) (hε : 0<ε)
    (hAux : ∀ (w : SphereS2) (s : ℝ), |s|≤ε →
      Function.Bijective (fderiv ℝ nvV3Aux (w.1,s))) (u v : ClosedD2) :
    (nvV3Sphere ε hε hAux).framing (nvV3GraphPatch u,v) =
      euc2ProdToEuc4 (nvV3Center+(4*ε)•v.1,u.1) := by
  let w := nvV3GraphPatch u
  have hw : (1/2:ℝ)≤w.1 2 := nvV3GraphPatch_latitude u
  have hN := nvV3Normal_eq_axis w.1 hw
  have hH := nvV3Height_eq_pos_latitude w hw
  have hH' : nvV3Height (w.1-(ε*v.1 0)•nvV3Normal w.1)=w.1 2 := by
    rw [hN, nvV3Height_depend _ w.1 (by simp [nvV3Axis]) (by simp [nvV3Axis]),hH]
  have h0 : w.1 0 = (3/4:ℝ)*u.1 0 := rfl
  have h1 : w.1 1 = (3/4:ℝ)*u.1 1 := rfl
  change nvV3Flatten (nvV3PreFrame ε (w.1,v.1)) = _
  unfold nvV3Flatten nvV3PreFrame
  rw [hH',hN]
  ext i; fin_cases i <;>
    simp [nvV3Axis,nvV3Center,euc2ProdToEuc4,h0,h1] <;> ring

private theorem nvV3GraphPatch_contains (w : SphereS2) (ht : (1/2:ℝ)≤w.1 2)
    (hR : w.1 0^2+w.1 1^2≤(3/4)^2) : w ∈ range nvV3GraphPatch := by
  let z : Euc2 := WithLp.toLp 2 ![(4/3:ℝ)*w.1 0,(4/3:ℝ)*w.1 1]
  have hsq : ‖z‖^2=(16/9:ℝ)*(w.1 0^2+w.1 1^2) := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    change ((4/3:ℝ)*w.1 0)^2+((4/3:ℝ)*w.1 1)^2 = _
    ring
  have hz : ‖z‖≤1 := by nlinarith [norm_nonneg z]
  let u : ClosedD2 := ⟨z,mem_closedBall_zero_iff.mpr hz⟩
  refine ⟨u,Subtype.ext ?_⟩
  have hw_sq : w.1 0^2+w.1 1^2+w.1 2^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs,sq_abs] using h
  ext i
  fin_cases i
  · change (3/4:ℝ)*((4/3:ℝ)*w.1 0)=w.1 0; ring
  · change (3/4:ℝ)*((4/3:ℝ)*w.1 1)=w.1 1; ring
  · change Real.sqrt (1-(9/16:ℝ)*‖z‖^2)=w.1 2
    have h : 1-(9/16:ℝ)*‖z‖^2=w.1 2^2 := by linarith
    rw [h,Real.sqrt_sq (by linarith)]

/-- The entire closing part of the sphere avoids the thickened cylinder
whose base coordinates have radius at most two and normal coordinates
radius at most one. The top cap is the only place it meets that cylinder;
the bound remains true for the whole closed normal frame, not only the
core sphere. -/
theorem nvV3Sphere_offpatch (ε : ℝ) (hε : 0<ε) (hεle : ε≤1/64)
    (hAux : ∀ (w : SphereS2) (s : ℝ), |s|≤ε →
      Function.Bijective (fderiv ℝ nvV3Aux (w.1,s)))
    (w : SphereS2) (v : ClosedD2) (hw : w ∉ range nvV3GraphPatch) :
    let z := (nvV3Sphere ε hε hAux).framing (w,v)
    (2:ℝ)<z 0 ∨ (1:ℝ)<‖(euc4ToEuc2Prod z).2‖ := by
  let q := w.1-(ε*v.1 0)•nvV3Normal w.1
  let z := nvV3Flatten (q,ε*v.1 1)
  have hv : |ε*v.1 0|≤1/64 := by
    rw [abs_mul,abs_of_pos hε]
    exact (mul_le_of_le_one_right hε.le ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 0).trans
      (mem_closedBall_zero_iff.mp v.2))).trans hεle
  have hwSq : w.1 0^2+w.1 1^2+w.1 2^2=1 := by
    have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp w.2)
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs,sq_abs] using h
  have hNorm : ‖(euc4ToEuc2Prod z).2‖^2=(16/9:ℝ)*(q 0^2+q 1^2) := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
    change ((4/3:ℝ)*q 0)^2+((4/3:ℝ)*q 1)^2=_
    ring
  change 2<z 0 ∨ 1<‖(euc4ToEuc2Prod z).2‖
  by_cases ht : (1/2:ℝ)≤w.1 2
  · right
    have hR : (3/4)^2 < w.1 0^2+w.1 1^2 :=
      lt_of_not_ge fun h => hw (nvV3GraphPatch_contains w ht h)
    have h0 : q 0=w.1 0 := by simp [q,nvV3Normal_eq_axis _ ht,nvV3Axis]
    have h1 : q 1=w.1 1 := by simp [q,nvV3Normal_eq_axis _ ht,nvV3Axis]
    rw [h0,h1] at hNorm
    nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
  · by_cases hmid : -(1/2:ℝ)≤w.1 2
    · right
      let s := 1-(ε*v.1 0)*(1-nvV3Cut (w.1 2))
      have h0 : q 0=s*w.1 0 := by
        simp [q,s,nvV3Normal,nvV3Axis] <;> ring
      have h1 : q 1=s*w.1 1 := by
        simp [q,s,nvV3Normal,nvV3Axis] <;> ring
      have hCut0 : 0≤nvV3Cut (w.1 2) := Real.smoothTransition.nonneg _
      have hCut1 : nvV3Cut (w.1 2)≤1 := Real.smoothTransition.le_one _
      have hs : 63/64≤s := by
        have h := mul_le_mul_of_nonneg_right (abs_le.mp hv).2 (show 0≤1-nvV3Cut (w.1 2) by linarith)
        dsimp [s]; nlinarith
      have hR : 3/4≤w.1 0^2+w.1 1^2 := by
        have hT : |w.1 2|≤1/2 := abs_le.mpr ⟨hmid,le_of_lt (lt_of_not_ge ht)⟩
        have hs := pow_le_pow_left₀ (abs_nonneg (w.1 2)) hT 2
        rw [sq_abs] at hs
        linarith
      have hSqS : (63/64:ℝ)^2≤s^2 := pow_le_pow_left₀ (by norm_num) hs 2
      rw [h0,h1] at hNorm
      have hlow := mul_le_mul hSqS hR (by norm_num) (sq_nonneg s)
      have hsq : ‖(euc4ToEuc2Prod z).2‖^2=(16/9:ℝ)*s^2*(w.1 0^2+w.1 1^2) := by
        calc _ = (16/9:ℝ)*((s*w.1 0)^2+(s*w.1 1)^2) := hNorm
             _ = _ := by ring
      nlinarith [norm_nonneg (euc4ToEuc2Prod z).2]
    · left
      have ht' : w.1 2 < -(1/2:ℝ) := lt_of_not_ge hmid
      have hN := nvV3Normal_eq_radial w.1 (by linarith)
      have h2 : q 2=(1-ε*v.1 0)*w.1 2 := by simp [q,hN] <;> ring
      have hfac : 63/64≤1-ε*v.1 0 := by linarith [(abs_le.mp hv).2]
      have hqlt : q 2 ≤ -(63/128:ℝ) := by
        rw [h2]
        have h := mul_le_mul_of_nonneg_left (le_of_lt ht') (show 0≤1-ε*v.1 0 by linarith)
        linarith
      have hh : 0≤nvV3Height q := Real.sqrt_nonneg _
      change 2 < 1/3+4*(nvV3Height q-q 2)
      linarith

private theorem nvV3GraphPatch_center :
    nvV3GraphPatch ⟨0,mem_closedBall_self zero_le_one⟩ = v3MeridianPole := by
  apply Subtype.ext
  ext i
  fin_cases i
  · change (3/4:ℝ)*(0:Euc2) 0 = 2*(0:Euc2) 0/stereoDenom 0
    simp [stereoDenom]
  · change (3/4:ℝ)*(0:Euc2) 1 = 2*(0:Euc2) 1/stereoDenom 0
    simp [stereoDenom]
  · change Real.sqrt (1-(9/16:ℝ)*‖(0:Euc2)‖^2) =
      (1-(0:Euc2) 0^2-(0:Euc2) 1^2)/stereoDenom 0
    simp [stereoDenom]

private theorem nvV3_core_support (w : SphereS2) :
    (1/4:ℝ)<(nvV3Flatten (w.1,0)) 0 ∧ ‖(euc4ToEuc2Prod (nvV3Flatten (w.1,0))).2‖<3/2 := by
  constructor
  · change (1/4:ℝ)<1/3+4*(nvV3Height w.1-w.1 2)
    linarith [nvV3Height_ge_latitude w]
  · have hwSq : w.1 0^2+w.1 1^2+w.1 2^2=1 := by
      have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp w.2)
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] at h
      simpa [Real.norm_eq_abs,sq_abs] using h
    let z := nvV3Flatten (w.1,0)
    have hn : ‖(euc4ToEuc2Prod z).2‖^2=(16/9:ℝ)*(w.1 0^2+w.1 1^2) := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp only [Real.norm_eq_abs,sq_abs]
      change ((4/3:ℝ)*w.1 0)^2+((4/3:ℝ)*w.1 1)^2=_
      ring
    change ‖(euc4ToEuc2Prod z).2‖<3/2
    nlinarith [norm_nonneg (euc4ToEuc2Prod z).2,sq_nonneg (w.1 2)]

private theorem nvV3_box_support (U : Set Euc4) (hU : IsOpen U)
    (f : (Euc3 × ℝ) × ℝ → Euc4) (hf : Continuous f)
    (hcore : ∀ w : SphereS2, f ((w.1,0),0) ∈ U) :
    ∃ ε : ℝ, 0<ε ∧ ∀ (w : SphereS2) (s t : ℝ), |s|≤ε → |t|≤ε →
      f ((w.1,s),t) ∈ U := by
  let A : Set ((Euc3 × ℝ) × ℝ) := range (fun w : SphereS2 => ((w.1,(0:ℝ)),(0:ℝ)))
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0:Euc3) 1)
  have hA : IsCompact A := isCompact_range ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
  have hAU : A⊆f ⁻¹' U := by
    rintro _ ⟨w,rfl⟩
    exact hcore w
  obtain ⟨d,hd,hsub⟩ := hA.exists_thickening_subset_open (hU.preimage hf) hAU
  refine ⟨d/2,half_pos hd,?_⟩
  intro w s t hs ht
  have hmem : ((w.1,s),t) ∈ Metric.thickening d A := by
    refine Metric.mem_thickening_iff.mpr ⟨((w.1,0),0),⟨w,rfl⟩,?_⟩
    change max (max (dist w.1 w.1) (dist s 0)) (dist t 0) < d
    rw [dist_self,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,max_eq_right (abs_nonneg s),max_lt_iff]
    constructor <;> linarith
  exact hsub hmem

/-- Uniformly choose the thickening sufficiently small that the whole
sphere stays in the positive base chart and its normal coordinates have
norm below 3/2. This will fit the explicit Euclidean model's punctured
base-inversion chart and preserve the positive-positive torus quadrant. -/
private theorem nvV3_uniform_support :
    ∃ ε : ℝ, 0<ε ∧ ∀ (w : SphereS2) (s t : ℝ), |s|≤ε → |t|≤ε →
      let z := nvV3Flatten (w.1-s•nvV3Normal w.1,t)
      (1/4:ℝ)<z 0 ∧ ‖(euc4ToEuc2Prod z).2‖<3/2 := by
  let ψ : (Euc3 × ℝ) × ℝ → Euc4 :=
    fun p => nvV3Flatten (p.1.1-p.1.2•nvV3Normal p.1.1,p.2)
  have h₁ : Continuous (fun p : (Euc3 × ℝ) × ℝ => p.1.1) :=
    continuous_fst.comp continuous_fst
  have h₂ : Continuous (fun p : (Euc3 × ℝ) × ℝ => p.1.2) :=
    continuous_snd.comp continuous_fst
  have h₃ : Continuous (fun p : (Euc3 × ℝ) × ℝ => p.2) := continuous_snd
  have hψ : Continuous ψ := nvV3Flatten_cd.continuous.comp
    (((h₁.sub (h₂.smul (nvV3Normal_cd.continuous.comp h₁))).prodMk h₃))
  let U : Set Euc4 := {z | (1/4:ℝ)<z 0 ∧ ‖(euc4ToEuc2Prod z).2‖<3/2}
  have hU : IsOpen U := (isOpen_lt continuous_const
    (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hcore (w : SphereS2) : ψ ((w.1,0),0) ∈ U := by
    have hEq : ψ ((w.1,0),0) = nvV3Flatten (w.1,0) := by
      simp only [ψ,zero_smul,sub_zero]
    rw [hEq]
    exact nvV3_core_support w
  exact nvV3_box_support U hU ψ hψ hcore

/-- Concrete non-vacuity of the local V3 geometric product-meridian
requirement. This is a regular smooth framed sphere in the actual
Euclidean coordinates, with a complete planar product patch and
geometrically clear closing part. The non-vacuity of the full OG/G_W
family is a further theorem, using the model-stage chart. -/
theorem v3_meridian_euclidean_nonvacuous :
    ∃ (D : CInfFramedSphere Euc4 ∅) (ρ : ℝ) (patch : C(ClosedD2,SphereS2)),
      0<ρ ∧ ρ≤1/16 ∧ IsEmbedding patch ∧
      patch ⟨0,mem_closedBall_self zero_le_one⟩ = v3MeridianPole ∧
      (∀ w : SphereS2, ∀ v : ClosedD2,
        Function.Bijective (fderiv ℝ
          (chartAt Euc4 (D.framing (w,v)) ∘ sphereLocalFramedMap4D D w)
          (euc2ProdToEuc4 (sphereLocalCoord4D w,v.1)))) ∧
      (∀ u v : ClosedD2, D.framing (patch u,v) =
        euc2ProdToEuc4 (nvV3Center+ρ•v.1,u.1)) ∧
      (∀ w v, w ∉ range patch →
        let z := D.framing (w,v)
        (2:ℝ)<z 0 ∨ 1<‖(euc4ToEuc2Prod z).2‖) ∧
      (∀ w v, let z := D.framing (w,v)
        (1/4:ℝ)<z 0 ∧ ‖(euc4ToEuc2Prod z).2‖<3/2 ∧ |z 1|≤1/16) := by
  obtain ⟨ε₁,hε₁,hε₁le,hAux⟩ := nvV3_aux_uniform_regular_nonvacuous
  obtain ⟨ε₂,hε₂,hSupp⟩ := nvV3_uniform_support
  let ε := min ε₁ ε₂
  have hε : 0<ε := lt_min hε₁ hε₂
  have hεle : ε≤1/64 := (min_le_left _ _).trans hε₁le
  have hAux' (w : SphereS2) (s : ℝ) (hs : |s|≤ε) :
      Function.Bijective (fderiv ℝ nvV3Aux (w.1,s)) :=
    hAux w s (hs.trans (min_le_left _ _))
  let D := nvV3Sphere ε hε hAux'
  refine ⟨D,4*ε,nvV3GraphPatch,by positivity,by linarith,
    nvV3GraphPatch_embedding,nvV3GraphPatch_center,nvV3Sphere_reg ε hε hAux',
    nvV3Sphere_exact_patch ε hε hAux',nvV3Sphere_offpatch ε hε hεle hAux',?_⟩
  intro w v
  have hv (i : Fin 2) : |ε*v.1 i|≤ε := by
    rw [abs_mul,abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 i).trans
      (mem_closedBall_zero_iff.mp v.2))
  have h := hSupp w (ε*v.1 0) (ε*v.1 1)
    ((hv 0).trans (min_le_right _ _)) ((hv 1).trans (min_le_right _ _))
  refine ⟨h.1,h.2,?_⟩
  change |4*(ε*v.1 1)|≤1/16
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith [hv 1]

#print axioms nvV3_aux_uniform_regular_nonvacuous
#print axioms nvV3Sphere_reg
#print axioms v3_meridian_euclidean_nonvacuous

end Poincare4DModern.Core
