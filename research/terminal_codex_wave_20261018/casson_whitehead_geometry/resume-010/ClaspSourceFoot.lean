import ClaspSourceBoundary

/-! Complete common foot coordinates after the one actual boundary map.
The square-root formula and inverse are derived from the original co-core;
no target foot map or recognition certificate is assumed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspSourcePlacement
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut

def footScale (y : ℝ) : ℝ := (1+Real.sqrt (9+8*y^2))/(1+y^2)

theorem footScale_pos (y : ℝ) : 0<footScale y := by unfold footScale; positivity

theorem footScale_equation (y : ℝ) : (1+y^2)*footScale y^2-2*footScale y=8 := by
  have hd : (1+y^2)≠0 := ne_of_gt (by positivity : 0<1+y^2)
  have hs:=Real.sq_sqrt (show 0≤9+8*y^2 by positivity)
  rw [mul_comm (8:ℝ) (y^2)] at hs
  unfold footScale
  field_simp
  nlinarith

def footValue (y : ℝ) : ℂ := ⟨(1-footScale y)/3,footScale y*y/3⟩

theorem footValue_norm (y : ℝ) : ‖footValue y‖=1 := by
  have hn:=Complex.normSq_eq_norm_sq (footValue y)
  have hs:=footScale_equation y
  simp only [Complex.normSq_apply] at hn
  change ((1-footScale y)/3)*((1-footScale y)/3)+
    (footScale y*y/3)*(footScale y*y/3)=‖footValue y‖^2 at hn
  nlinarith [norm_nonneg (footValue y)]

def footCircle (y : ℝ) : Circle := ⟨footValue y,mem_sphere_zero_iff_norm.mpr (footValue_norm y)⟩

theorem ray_footCircle (y : Icc (-3:ℝ) 3) :
    ray (unitDisplacement false) (footCircle y)=footPhase false y := by
  apply Subtype.ext
  have he : (footCircle y:ℂ)-(unitDisplacement false:ℝ)=
      (footScale y/3:ℝ) • (ActualParentKirbyBridge.imaginaryPoint y-GlobalSelfPlumbing.center false) := by
    apply Complex.ext <;> simp [footCircle,footValue,unitDisplacement,
      ActualParentKirbyBridge.imaginaryPoint,GlobalSelfPlumbing.center] <;> ring
  change (‖(footCircle y:ℂ)-(unitDisplacement false:ℝ)‖⁻¹:ℝ) •
    ((footCircle y:ℂ)-(unitDisplacement false:ℝ))=_
  rw [he,footPhase_formula,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos (footScale_pos y) (by norm_num)),smul_smul]
  congr 1
  have hs:=ne_of_gt (footScale_pos y)
  field_simp

/-- Closed formula for the SAME common full-foot function in cutMap_feet. -/
theorem commonFootPhase_formula (y : Icc (-3:ℝ) 3) :
    (commonFootPhase y:ℂ)=footValue y := by
  have h:=congrArg (angular (unitDisplacement false)) (ray_footCircle y)
  change unray (unitDisplacement false) (ray (unitDisplacement false) (footCircle y))=commonFootPhase y at h
  rw [unray_ray] at h
  exact congrArg (fun q : Circle => (q:ℂ)) h.symm

theorem footScale_ge_one (y : Icc (-3:ℝ) 3) : 1≤footScale y := by
  have hy : (y:ℝ)^2≤9 := by nlinarith [y.property.1,y.property.2]
  have hs:=footScale_equation y
  have hp:=footScale_pos y
  have hb:=mul_le_mul_of_nonneg_right hy (sq_nonneg (footScale y))
  by_contra h
  have hh : footScale y<1 := lt_of_not_ge h
  have hh': 0<(1-footScale y)*(10*footScale y+8) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem commonFootPhase_half (y : Icc (-3:ℝ) 3) : (commonFootPhase y:ℂ).re≤0 := by
  rw [commonFootPhase_formula]
  change (1-footScale y)/3≤0
  linarith [footScale_ge_one y]

theorem commonFootPhase_inverse (y : Icc (-3:ℝ) 3) :
    3*(commonFootPhase y:ℂ).im/(1-3*(commonFootPhase y:ℂ).re)=(y:ℝ) := by
  rw [commonFootPhase_formula]
  change 3*(footScale y*y/3)/(1-3*((1-footScale y)/3))=(y:ℝ)
  have he : 1-3*((1-footScale y)/3)=footScale y := by ring
  rw [he]
  field_simp [ne_of_gt (footScale_pos y)]

/-- End disks of the full co-core are carried to the exact two circle poles,
with all normal parameters untouched by the same map. -/
theorem commonFootPhase_end (upper : Bool) :
    commonFootPhase ⟨if upper then 3 else -3,by cases upper <;> norm_num⟩=pole upper := by
  apply Subtype.ext
  rw [commonFootPhase_formula]
  cases upper <;> apply Complex.ext <;> norm_num [footValue,footScale,pole]

abbrev LeftArc := {q : Circle // (q:ℂ).re≤0}

def footInverse (q : LeftArc) : Icc (-3:ℝ) 3 :=
  ⟨3*(q.val:ℂ).im/(1-3*(q.val:ℂ).re),by
    have hd : 0<1-3*(q.val:ℂ).re := by linarith [q.property]
    have hi:=abs_le.mp ((Complex.abs_im_le_norm (q.val:ℂ)).trans_eq (Circle.norm_coe q.val))
    constructor
    · apply (le_div_iff₀ hd).mpr
      nlinarith [q.property]
    · apply (div_le_iff₀ hd).mpr
      nlinarith [q.property]⟩

theorem commonFootPhase_footInverse (q : LeftArc) : commonFootPhase (footInverse q)=q.val := by
  apply ray_injective (unitDisplacement false)
  change ray (unitDisplacement false) (unray (unitDisplacement false) (footPhase false (footInverse q)))=_
  rw [ray_unray]
  apply Subtype.ext
  rw [footPhase_formula]
  let d : ℝ:=1-3*(q.val:ℂ).re
  have hd : 0<d := by dsimp [d]; linarith [q.property]
  have he : ActualParentKirbyBridge.imaginaryPoint (footInverse q)-GlobalSelfPlumbing.center false=
      (3/d:ℝ) • ((q.val:ℂ)-(unitDisplacement false:ℝ)) := by
    apply Complex.ext
    · norm_num [ActualParentKirbyBridge.imaginaryPoint,GlobalSelfPlumbing.center,unitDisplacement]
      change -1=(3/d)*((q.val:ℂ).re-1/3)
      field_simp [ne_of_gt hd]
      dsimp [d]
      ring
    · norm_num [ActualParentKirbyBridge.imaginaryPoint,GlobalSelfPlumbing.center,unitDisplacement,footInverse]
      have hc : (3*((q.val:ℂ).im:ℂ)/(1-3*((q.val:ℂ).re:ℂ)):ℂ)=
          ((3*(q.val:ℂ).im/(1-3*(q.val:ℂ).re):ℝ):ℂ) := by push_cast; rfl
      rw [hc,Complex.ofReal_re]
      dsimp [d]
      ring
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) hd),smul_smul]
  change _=(‖(q.val:ℂ)-(unitDisplacement false:ℝ)‖⁻¹:ℝ) • ((q.val:ℂ)-(unitDisplacement false:ℝ))
  congr 1
  field_simp

theorem continuous_commonFootPhase : Continuous commonFootPhase := by
  have hc : Continuous footValue := by
    have hs : Continuous footScale := by
      unfold footScale
      apply Continuous.div
      · fun_prop
      · fun_prop
      · intro y; positivity
    have hre : Continuous (fun y : ℝ => (1-footScale y)/3) := (continuous_const.sub hs).div_const 3
    have him : Continuous (fun y : ℝ => footScale y*y/3) := (hs.mul continuous_id).div_const 3
    have he : footValue=fun y : ℝ => (((1-footScale y)/3:ℝ):ℂ)+
        ((footScale y*y/3:ℝ):ℂ)*Complex.I := by
      funext y
      apply Complex.ext <;> simp [footValue]
    rw [he]
    exact (Complex.continuous_ofReal.comp hre).add ((Complex.continuous_ofReal.comp him).mul continuous_const)
  have he : commonFootPhase=fun y : Icc (-3:ℝ) 3 => footCircle y :=
    funext (fun y => Subtype.ext (commonFootPhase_formula y))
  rw [he]
  exact (hc.comp continuous_subtype_val).subtype_mk _

/-- Entire co-core longitudinal parameter, with a literal inverse and no
choice of an unknown target chart. The same map is used on both feet. -/
def footCoordinates : Icc (-3:ℝ) 3 ≃ₜ LeftArc := by
  let e : Icc (-3:ℝ) 3 ≃ LeftArc :=
    { toFun y:=⟨commonFootPhase y,commonFootPhase_half y⟩
      invFun:=footInverse
      left_inv y:=Subtype.ext (commonFootPhase_inverse y)
      right_inv q:=Subtype.ext (commonFootPhase_footInverse q) }
  have hc : Continuous e := continuous_commonFootPhase.subtype_mk _
  exact hc.homeoOfEquivCompactToT2

theorem normalizedFoot_common_parameters (b : Bool) (p : ActualParentKirbyBridge.Cocore) :
    normalizedFoot b false p=(((footCoordinates p.1).val:ℂ),(p.2:ℂ)) ∧
      normalizedFoot b true p=KinkyPlumbing.signedSwap b
        (-star ((footCoordinates p.1).val:ℂ),(p.2:ℂ)) := ⟨rfl,rfl⟩

abbrev OriginalNormal := closedBall (0:ℂ) GlobalSelfPlumbing.normalRadius

def signedAxisTube (b side : Bool) (q : Circle) (n : OriginalNormal) : ℂ × ℂ :=
  if side then KinkyPlumbing.signedSwap b ((q:ℂ),(n:ℂ)) else ((q:ℂ),(n:ℂ))

/-- The transformed original band and its complete foot cover the ENTIRE
corresponding signed coordinate solid torus, with the actual normal radius.
This is a literal geometric coverage theorem, not a linking invariant. -/
theorem normalized_band_foot_cover (b side : Bool) (q : Circle) (n : OriginalNormal) :
    (∃ p : Band side, normalizedBand b side p=signedAxisTube b side q n) ∨
      (∃ p : ActualParentKirbyBridge.Cocore, normalizedFoot b side p=signedAxisTube b side q n) := by
  by_cases hq : q∈halfCircle side
  · left
    let v : Disk:=⟨(2/25:ℝ) • (n:ℂ),mem_closedBall_zero_iff.mpr (by
      have hn:=mem_closedBall_zero_iff.mp n.property
      rw [norm_smul,Real.norm_eq_abs]
      norm_num [GlobalSelfPlumbing.normalRadius] at hn ⊢
      linarith)⟩
    refine ⟨(⟨q,hq⟩,v),?_⟩
    have hn : (25/2:ℂ)*(v:ℂ)=(n:ℂ) := by
      change (25/2:ℂ)*((2/25:ℝ) • (n:ℂ))=(n:ℂ)
      rw [Complex.real_smul]
      norm_num
      ring
    cases side <;> simp only [normalizedBand,signedAxisTube,Bool.false_eq_true,ite_false,ite_true,hn]
  · right
    let u : Circle:=if side then -(q⁻¹) else q
    have hu : (u:ℂ).re≤0 := by
      cases side
      · change ¬(0≤(q:ℂ).re) at hq
        exact (lt_of_not_ge hq).le
      · change ¬((q:ℂ).re≤0) at hq
        change ((-(q⁻¹):Circle):ℂ).re≤0
        rw [Circle.coe_neg,Circle.coe_inv_eq_conj]
        simp only [Complex.neg_re,Complex.conj_re]
        linarith
    let y := footCoordinates.symm ⟨u,hu⟩
    have hy : commonFootPhase y=u :=
      congrArg Subtype.val (footCoordinates.apply_symm_apply ⟨u,hu⟩)
    refine ⟨(y,n),?_⟩
    cases side
    · change ((commonFootPhase y:ℂ),(n:ℂ))=((q:ℂ),(n:ℂ))
      rw [hy]
      rfl
    · change KinkyPlumbing.signedSwap b (-star (commonFootPhase y:ℂ),(n:ℂ))=
        KinkyPlumbing.signedSwap b ((q:ℂ),(n:ℂ))
      rw [hy]
      apply congrArg (KinkyPlumbing.signedSwap b)
      apply Prod.ext
      · change -star ((-(q⁻¹):Circle):ℂ)=(q:ℂ)
        rw [Circle.coe_neg,Circle.coe_inv_eq_conj]
        change -star (-star (q:ℂ))=(q:ℂ)
        simp
      · rfl

end Poincare4D.ClaspSourcePlacement
