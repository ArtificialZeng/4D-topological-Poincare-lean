import PinnedPantsSemicircles
import PinnedPantsCircleInversion

/-! Actual normalized hole-direction maps on the reference CLOSED circular pants.
The half-circle contraction is a source port of TwoFillingDetection:311--344;
the outer translation family is PantsDegrees:333--348.
Neither boundary words nor successful homotopies are inputs. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
open DifferentialGeometry.Topology
open scoped ContinuousMap Topology unitInterval ComplexConjugate
namespace Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants

theorem circleRead_eq_one {Y : Type*} [TopologicalSpace Y] (f : C(Y, Circle)) (c : Circle)
    (hf : ∀ y, 0 < ((f y : ℂ) * conj (c : ℂ)).re) (y : Y) (a : FundamentalGroup Y y) :
    circleRead f y a = 1 := by
  have hc : ((c : ℂ) * conj (c : ℂ)).re = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  let V : I × Y → ℂ := fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * f p.2 + ((p.1 : ℝ) : ℂ) * c
  have hV : Continuous V := by fun_prop
  have h0 : ∀ p, V p ≠ 0 := by
    intro p hp
    have h := congrArg (fun w => (w * conj (c : ℂ)).re) hp
    have h1 := hf p.2
    have hs0 := p.1.2.1
    have hs1 := p.1.2.2
    simp only [V, add_mul, mul_assoc, Complex.add_re, Complex.re_ofReal_mul, zero_mul,
      Complex.zero_re] at h
    rw [hc] at h
    rcases eq_or_lt_of_le hs0 with he | hlt
    · rw [← he] at h
      simp [Complex.mul_re] at h h1
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs1) h1.le]
  let H : f.Homotopy (ContinuousMap.const Y c) :=
    { toFun := circleNormalize V hV h0
      continuous_toFun := (circleNormalize V hV h0).continuous
      map_zero_left := fun y => by
        apply Circle.coe_injective
        simp [coe_circleNormalize, V]
      map_one_left := fun y => by
        apply Circle.coe_injective
        simp [coe_circleNormalize, V] }
  exact (circleRead_homotopy f _ H y a).trans (circleRead_const c y a)

def closedPantsRetraction (j : Fin 3) (hj : j.val ≠ 0) : C(ClosedPants,Circle) :=
  circleNormalize (fun z => conj ((z:ℂ)-(planarCenter 3 j:ℂ))) (by fun_prop) (by
    intro z
    rw [map_ne_zero]
    have hz := z.property.2 j hj
    intro he
    rw [he,norm_zero] at hz
    norm_num at hz)

theorem closedPantsRetraction_circle (j : Fin 3) (hj : j.val ≠ 0) :
    (closedPantsRetraction j hj).comp (closedPantsCircle j) = ContinuousMap.id Circle := by
  apply ContinuousMap.ext
  intro z
  apply Circle.coe_injective
  change conj (planarCircleMap 3 j z-(planarCenter 3 j:ℂ)) /
    (‖conj (planarCircleMap 3 j z-(planarCenter 3 j:ℂ))‖:ℂ) = (z:ℂ)
  have hv : conj (planarCircleMap 3 j z-(planarCenter 3 j:ℂ)) = (1/2:ℂ)*(z:ℂ) := by
    simp [planarCircleMap,planarRadius,hj,map_ofNat]
  rw [hv]
  simpa only [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
    (circleNormalize_real_mul (by norm_num : (0:ℝ)<1/2) (Circle.norm_coe z))

theorem closedPantsLeftCircle_toAmbient :
    (subsetToAmbient closedPantsLeft).comp closedPantsLeftCircle = closedPantsCircle 2 := by
  apply ContinuousMap.ext
  intro t
  exact Subtype.ext (closedPantsLeftCircle_val t)
theorem closedPantsRightCircle_toAmbient :
    (subsetToAmbient closedPantsRight).comp closedPantsRightCircle = closedPantsCircle 1 := by
  apply ContinuousMap.ext
  intro t
  exact Subtype.ext (closedPantsRightCircle_val t)

theorem leftRetraction_circle :
    ((closedPantsRetraction 2 (by decide)).comp (subsetToAmbient closedPantsLeft)).comp
      closedPantsLeftCircle = ContinuousMap.id Circle := by
  rw [ContinuousMap.comp_assoc,closedPantsLeftCircle_toAmbient]
  exact closedPantsRetraction_circle 2 (by decide)

theorem rightRetraction_circle :
    ((closedPantsRetraction 1 (by decide)).comp (subsetToAmbient closedPantsRight)).comp
      closedPantsRightCircle = ContinuousMap.id Circle := by
  rw [ContinuousMap.comp_assoc,closedPantsRightCircle_toAmbient]
  exact closedPantsRetraction_circle 1 (by decide)


theorem re_closedPantsRetraction (j : Fin 3) (hj : j.val ≠ 0) (z : ClosedPants) :
    (closedPantsRetraction j hj z : ℂ).re =
      ((z:ℂ).re-planarCenter 3 j)/‖(z:ℂ)-(planarCenter 3 j:ℂ)‖ := by
  change (conj ((z:ℂ)-(planarCenter 3 j:ℂ)) /
    (‖conj ((z:ℂ)-(planarCenter 3 j:ℂ))‖:ℂ)).re = _
  simp only [Complex.norm_conj,Complex.div_ofReal_re,Complex.conj_re,
    Complex.sub_re,Complex.ofReal_re]

theorem norm_sub_center_pos (j : Fin 3) (hj : j.val ≠ 0) (z : ClosedPants) :
    0 < ‖(z:ℂ)-(planarCenter 3 j:ℂ)‖ := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (z.property.2 j hj)

theorem rightRetraction_left (y : ↥closedPantsLeft) (a : FundamentalGroup ↥closedPantsLeft y) :
    circleRead ((closedPantsRetraction 1 (by decide)).comp (subsetToAmbient closedPantsLeft)) y a = 1 := by
  refine circleRead_eq_one _ (Circle.exp Real.pi) (fun x => ?_) y a
  have hc : ((Circle.exp Real.pi : Circle):ℂ) = -1 := by
    rw [Circle.coe_exp]; exact Complex.exp_pi_mul_I
  have hre := re_closedPantsRetraction 1 (by decide) x.1
  have hn := norm_sub_center_pos 1 (by decide) x.1
  have hx : (x.1:ℂ).re < 1/2 := x.2
  change 0 < ((closedPantsRetraction 1 (by decide) x.1:ℂ)*conj ((Circle.exp Real.pi:Circle):ℂ)).re
  rw [hc,map_neg,map_one,mul_neg_one,Complex.neg_re,hre]
  have hp : planarCenter 3 1 = 3/2 := by norm_num [planarCenter]
  rw [hp] at hn ⊢
  have : ((x.1:ℂ).re-3/2)/‖(x.1:ℂ)-((3/2:ℝ):ℂ)‖<0 :=
    div_neg_of_neg_of_pos (by linarith) hn
  linarith

theorem leftRetraction_right (y : ↥closedPantsRight) (a : FundamentalGroup ↥closedPantsRight y) :
    circleRead ((closedPantsRetraction 2 (by decide)).comp (subsetToAmbient closedPantsRight)) y a = 1 := by
  refine circleRead_eq_one _ 1 (fun x => ?_) y a
  have hre := re_closedPantsRetraction 2 (by decide) x.1
  have hn := norm_sub_center_pos 2 (by decide) x.1
  have hx : -(1/2) < (x.1:ℂ).re := x.2
  change 0 < ((closedPantsRetraction 2 (by decide) x.1:ℂ)*conj ((1:Circle):ℂ)).re
  rw [Circle.coe_one,map_one,mul_one,hre]
  have hp : planarCenter 3 2 = -(3/2) := by norm_num [planarCenter]
  rw [hp] at hn ⊢
  exact div_pos (by linarith) hn

theorem norm_three_mul_sub_ne_zero {c : ℝ} (hc : |c|<3) (t : unitInterval) (z : Circle) :
    conj (3*(z:ℂ)-((t:ℝ)*c:ℝ)) ≠ 0 := by
  rw [map_ne_zero]
  intro h
  have h₁ := congrArg (fun w => ‖w‖) h
  have h₂ := norm_sub_norm_le (3*(z:ℂ)) (((t:ℝ)*c:ℝ):ℂ)
  simp only [norm_zero] at h₁
  rw [h₁,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg t.2.1] at h₂
  have h₃ : (t:ℝ)*|c|≤|c| := mul_le_of_le_one_left (abs_nonneg c) t.2.2
  norm_num at h₂
  linarith

/-- The actual entire outer-circle translation, retaining normalization throughout. -/
def outerRetractionHomotopy (j : Fin 3) (hj : j.val ≠ 0)
    (hc : |planarCenter 3 j|<3) :
    circleInverse.Homotopy ((closedPantsRetraction j hj).comp (closedPantsCircle 0)) where
  toFun := circleNormalize
    (fun p : unitInterval×Circle => conj (3*(p.2:ℂ)-((p.1:ℝ)*planarCenter 3 j:ℝ)))
    (by fun_prop) (fun p => norm_three_mul_sub_ne_zero hc p.1 p.2)
  continuous_toFun := by fun_prop
  map_zero_left z := by
    apply Circle.coe_injective
    change conj (3*(z:ℂ)-(0*planarCenter 3 j:ℝ)) /
      (‖conj (3*(z:ℂ)-(0*planarCenter 3 j:ℝ))‖:ℂ) = (z⁻¹:Circle)
    simp only [zero_mul,Complex.ofReal_zero,sub_zero,map_mul,map_ofNat,Circle.coe_inv_eq_conj]
    simpa only [Complex.ofReal_ofNat] using
      (circleNormalize_real_mul (z:=conj (z:ℂ)) (by norm_num : (0:ℝ)<3)
        (by simpa only [Complex.norm_conj] using Circle.norm_coe z))
  map_one_left z := by
    apply Circle.coe_injective
    change conj (3*(z:ℂ)-(1*planarCenter 3 j:ℝ)) /
      (‖conj (3*(z:ℂ)-(1*planarCenter 3 j:ℝ))‖:ℂ) =
      conj (planarCircleMap 3 0 z-(planarCenter 3 j:ℂ)) /
        (‖conj (planarCircleMap 3 0 z-(planarCenter 3 j:ℂ))‖:ℂ)
    simp [planarCircleMap,planarCenter,planarRadius]

def preRotateHomotopy {Y : Type*} [TopologicalSpace Y] (f : C(Circle,Y)) (c : Circle) :
    f.Homotopy (f.comp (circleRotate c)) where
  toFun p := f (PathConnectedSpace.somePath 1 c p.1 * p.2)
  continuous_toFun := by fun_prop
  map_zero_left z := by simp
  map_one_left z := by simp [circleRotate]

theorem outerRetraction_generator (j : Fin 3) (hj : j.val ≠ 0)
    (hc : |planarCenter 3 j|<3) :
    circleRead ((closedPantsRetraction j hj).comp closedPantsOuter) 1
      (FundamentalGroup.fromPath ⟦circleLoop⟧) =
      (fundamentalGroupCircleEquivInt (FundamentalGroup.fromPath ⟦circleLoop⟧))⁻¹ := by
  let f := (closedPantsRetraction j hj).comp (closedPantsCircle 0)
  have hr := circleRead_homotopy f (f.comp (circleRotate pantsQuarter))
    (preRotateHomotopy f pantsQuarter) 1 (FundamentalGroup.fromPath ⟦circleLoop⟧)
  have hn := circleRead_homotopy circleInverse f (outerRetractionHomotopy j hj hc) 1
    (FundamentalGroup.fromPath ⟦circleLoop⟧)
  exact hr.symm.trans (hn.symm.trans circleRead_inverse_generator)

theorem leftHalf_generator :
    circleRead ((closedPantsRetraction 2 (by decide)).comp (subsetToAmbient closedPantsLeft))
      (interToLeft closedPantsLeft closedPantsRight closedPantsBase)
      (FundamentalGroup.fromPath ⟦closedPantsLoopLeft⟧) =
      (fundamentalGroupCircleEquivInt (FundamentalGroup.fromPath ⟦circleLoop⟧))⁻¹ := by
  let ρ := closedPantsRetraction 2 (by decide)
  let pL := interToLeft closedPantsLeft closedPantsRight closedPantsBase
  let pR := interToRight closedPantsLeft closedPantsRight closedPantsBase
  let aL := FundamentalGroup.fromPath ⟦closedPantsLoopLeft⟧
  let aR := FundamentalGroup.fromPath ⟦closedPantsLoopRight⟧
  let g := FundamentalGroup.fromPath ⟦circleLoop⟧
  have h : circleRead ρ closedPantsBase.1 (FundamentalGroup.map closedPantsOuter 1 g) =
      circleRead ρ closedPantsBase.1 (FundamentalGroup.map (subsetToAmbient closedPantsRight) pR aR)*
      circleRead ρ closedPantsBase.1 (FundamentalGroup.map (subsetToAmbient closedPantsLeft) pL aL) := by
    dsimp only [g,pR,pL,aR,aL]
    rw [closedPantsOuter_map_circleLoop,map_mul,←map_closedPantsLoopLeft,←map_closedPantsLoopRight]
    rfl
  have hR := (circleRead_map ρ (subsetToAmbient closedPantsRight) pR aR).trans
    (leftRetraction_right pR aR)
  have hL := circleRead_map ρ (subsetToAmbient closedPantsLeft) pL aL
  have hO := (circleRead_map ρ closedPantsOuter 1 g).trans
    (outerRetraction_generator 2 (by decide) (by norm_num [planarCenter]))
  have hh := hO.symm.trans (h.trans (congrArg₂ (fun a b : Multiplicative ℤ => a*b) hR hL))
  simpa only [one_mul] using hh.symm

theorem rightHalf_generator :
    circleRead ((closedPantsRetraction 1 (by decide)).comp (subsetToAmbient closedPantsRight))
      (interToRight closedPantsLeft closedPantsRight closedPantsBase)
      (FundamentalGroup.fromPath ⟦closedPantsLoopRight⟧) =
      (fundamentalGroupCircleEquivInt (FundamentalGroup.fromPath ⟦circleLoop⟧))⁻¹ := by
  let ρ := closedPantsRetraction 1 (by decide)
  let pL := interToLeft closedPantsLeft closedPantsRight closedPantsBase
  let pR := interToRight closedPantsLeft closedPantsRight closedPantsBase
  let aL := FundamentalGroup.fromPath ⟦closedPantsLoopLeft⟧
  let aR := FundamentalGroup.fromPath ⟦closedPantsLoopRight⟧
  let g := FundamentalGroup.fromPath ⟦circleLoop⟧
  have h : circleRead ρ closedPantsBase.1 (FundamentalGroup.map closedPantsOuter 1 g) =
      circleRead ρ closedPantsBase.1 (FundamentalGroup.map (subsetToAmbient closedPantsRight) pR aR)*
      circleRead ρ closedPantsBase.1 (FundamentalGroup.map (subsetToAmbient closedPantsLeft) pL aL) := by
    dsimp only [g,pR,pL,aR,aL]
    rw [closedPantsOuter_map_circleLoop,map_mul,←map_closedPantsLoopLeft,←map_closedPantsLoopRight]
    rfl
  have hR := circleRead_map ρ (subsetToAmbient closedPantsRight) pR aR
  have hL := (circleRead_map ρ (subsetToAmbient closedPantsLeft) pL aL).trans
    (rightRetraction_left pL aL)
  have hO := (circleRead_map ρ closedPantsOuter 1 g).trans
    (outerRetraction_generator 1 (by decide) (by norm_num [planarCenter]))
  have hh := hO.symm.trans (h.trans (congrArg₂ (fun a b : Multiplicative ℤ => a*b) hR hL))
  simpa only [mul_one] using hh.symm

end Poincare4D.PreferredFramingPantsBoundaryCell.ReferencePants
