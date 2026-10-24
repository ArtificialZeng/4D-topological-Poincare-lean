import NegativeLocalZeroReadout
import JunctionFormula

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace Poincare4D.ActualNegativeLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas BoundaryPeriodicLocal
open ActualFullLocalArcFormula
open GlobalSelfPlumbing (normalRadius)

def inversePoint (d : ℝ) (p : ℝ × ℝ) : ℂ × ℂ :=
  let b := collarBaseInv true d p
  (⟨(b.1-leftParameter true)/(rightParameter true-leftParameter true)/2,-d⟩,⟨b.2,0⟩)

theorem inversePoint_realization (d : ℝ) (p : ℝ × ℝ) :
    crossParent true (inversePoint d p) =
      (collarRadius1 d p.1 • (Circle.exp p.2 : ℂ),
       collarRadius2 d p.1 • (Circle.exp p.2 : ℂ)) := by
  have hn : rightParameter true-leftParameter true≠0 := ne_of_gt (right_sub_left_pos true)
  have hs : AffineMap.lineMap (leftParameter true) (rightParameter true)
      (2*((collarBaseInv true d p).1-leftParameter true)/(rightParameter true-leftParameter true)/2)=
        (collarBaseInv true d p).1 := by
    rw [lineMap_real]
    field_simp
    ring
  have hs' : AffineMap.lineMap (leftParameter true) (rightParameter true)
      (2*(((collarBaseInv true d p).1-leftParameter true)/(rightParameter true-leftParameter true)/2))=
        (collarBaseInv true d p).1 := by
    convert hs using 1; ring
  unfold crossParent inversePoint collarReal
  dsimp only
  rw [neg_neg, hs']
  change (collarRadius1 d
    (collarAngle true d ((collarBase true d (collarBaseInv true d p)).1,
      (collarBase true d (collarBaseInv true d p)).2,0)).1 • _,_) = _
  rw [collarBase_baseInv]
  simp only [collarAngle,epsilon,phaseConstant,ite_true,mul_zero,add_zero,neg_neg,one_mul]

theorem inversePoint_zero (τ : ℝ) :
    inversePoint 0 (collarBase true 0 (arcLongitudinal true τ,0)) = ((τ:ℂ),0) := by
  have hn : rightParameter true-leftParameter true≠0 := ne_of_gt (right_sub_left_pos true)
  unfold inversePoint
  rw [collarBaseInv_base]
  have he : (arcLongitudinal true τ-leftParameter true)/(rightParameter true-leftParameter true)/2=τ := by
    rw [arcLongitudinal_eq]
    field_simp
    ring
  simp only [he,neg_zero]
  rfl

theorem continuous_inversePoint : Continuous (fun x : ℝ × ℝ × ℝ => inversePoint x.1 x.2) := by
  have hG : Continuous (fun x : ℝ × ℝ × ℝ => smoothGraph x.1 (x.2.2-x.2.1)) := by
    unfold smoothGraph smoothMax
    fun_prop
  have hu : Continuous (fun x : ℝ × ℝ × ℝ => x.2.2+x.2.1-smoothGraph x.1 (x.2.2-x.2.1)) := by fun_prop
  change Continuous (fun x : ℝ × ℝ × ℝ =>
    (Complex.equivRealProdCLM.symm
      ((x.2.2-x.2.1-(x.2.2+x.2.1-smoothGraph x.1 (x.2.2-x.2.1))/2-leftParameter true)/
        (rightParameter true-leftParameter true)/2,-x.1),
     Complex.equivRealProdCLM.symm (x.2.2+x.2.1-smoothGraph x.1 (x.2.2-x.2.1),0)))
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    (((continuous_snd.snd.sub continuous_snd.fst |>.sub (hu.div_const 2)).sub continuous_const
      |>.div_const _ |>.div_const 2).prodMk continuous_fst.neg)).prodMk
    (Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk continuous_const))

theorem inversePoint_smooth {x : ℝ × ℝ × ℝ}
    (h1 : x.2.2-x.2.1-Real.pi/2≠0) (h3 : x.2.2-x.2.1-3*Real.pi/2≠0) :
    ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ => inversePoint y.1 y.2) x := by
  have hG := cda_smoothGraph' (f:=fun y:ℝ×ℝ×ℝ=>y.1)
    (g:=fun y:ℝ×ℝ×ℝ=>y.2.2-y.2.1)
    contDiffAt_fst (contDiffAt_snd.snd.sub contDiffAt_snd.fst) h1 h3
  have hu := (contDiffAt_snd.snd.add contDiffAt_snd.fst).sub hG
  change ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ =>
    (Complex.equivRealProdCLM.symm
      ((y.2.2-y.2.1-(y.2.2+y.2.1-smoothGraph y.1 (y.2.2-y.2.1))/2-leftParameter true)/
        (rightParameter true-leftParameter true)/2,-y.1),
     Complex.equivRealProdCLM.symm (y.2.2+y.2.1-smoothGraph y.1 (y.2.2-y.2.1),0))) x
  exact (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x
    (((contDiffAt_snd.snd.sub contDiffAt_snd.fst |>.sub (hu.div_const 2)).sub contDiffAt_const
      |>.div_const _ |>.div_const 2).prodMk contDiffAt_fst.neg)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp x (hu.prodMk contDiffAt_const))

/-- The actual common radial inverse. It stays nonnegative at every nonnegative SDR time. -/
def arcDepth (t τ : ℝ) : ℝ := (collarRadialInv (arcRadii t τ).1 (arcRadii t τ).2).2

theorem arcDepth_nonneg (t τ : ℝ) (ht : 0≤t) : 0≤arcDepth t τ := by
  apply collarRadialInv_nonneg
  by_cases hs : 0≤(arcCoordinates true τ).1
  · right
    simp only [arcRadii, max_eq_right (neg_nonpos.mpr hs), mul_zero, add_zero]
    norm_num [normalRadius]
    linarith
  · left
    simp only [arcRadii, max_eq_right (le_of_not_ge hs), mul_zero, add_zero]
    norm_num [normalRadius]
    linarith

theorem arcRadii_difference (t τ : ℝ) :
    (arcRadii t τ).1-(arcRadii t τ).2=(1+t)*(arcCoordinates true τ).1 := by
  dsimp [arcRadii]
  by_cases hs : 0≤(arcCoordinates true τ).1
  · rw [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]; ring
  · rw [max_eq_right (le_of_not_ge hs),max_eq_left (neg_nonneg.mpr (le_of_not_ge hs))]; ring

theorem continuous_arcCoordinates : Continuous (arcCoordinates true) := by
  have he : arcCoordinates true = fun τ =>
      ((smoothGraph 0 (arcLongitudinal true τ)-arcLongitudinal true τ)/2,
       (smoothGraph 0 (arcLongitudinal true τ)+arcLongitudinal true τ)/2,
       (smoothGraph 0 (arcLongitudinal true τ)+arcLongitudinal true τ)/2) := by
    funext τ
    rw [arcCoordinates, ActualC3NegativeCornerFormula.localCoordinates_true_axis, smoothGraph_zero]
  rw [he]
  unfold smoothGraph smoothMax arcLongitudinal
  fun_prop

theorem arc_phases_eq (τ : ℝ) : (arcCoordinates true τ).2.1=(arcCoordinates true τ).2.2 := by
  rw [arcCoordinates, ActualC3NegativeCornerFormula.localCoordinates_true_axis]

theorem continuous_arcDepth : Continuous (fun x : ℝ × ℝ => arcDepth x.1 x.2) := by
  have hs : Continuous (fun x : ℝ × ℝ => (arcCoordinates true x.2).1) := continuous_arcCoordinates.fst.comp continuous_snd
  unfold arcDepth arcRadii collarRadialInv
  fun_prop

theorem arcDepth_zero (τ : ℝ) : arcDepth 0 τ=0 := by
  have h1 : (arcRadii 0 τ).1=collarRadius1 0 (arcCoordinates true τ).1 := by
    rw [collarRadius1_zero]
    simp [arcRadii, LocalPlumbingBoundary.firstRadius, normalRadius]
  have h2 : (arcRadii 0 τ).2=collarRadius2 0 (arcCoordinates true τ).1 := by
    rw [collarRadius2_zero]
    simp [arcRadii, LocalPlumbingBoundary.secondRadius, normalRadius]
  unfold arcDepth
  rw [h1,h2,collarRadialInv_radius]

def arcPair (t τ : ℝ) : ℝ × ℝ := ((1+t)*(arcCoordinates true τ).1,(arcCoordinates true τ).2.1)

def arcQ (x : ℝ × ℝ) : ℂ × ℂ := inversePoint (arcDepth x.1 x.2) (arcPair x.1 x.2)

theorem continuous_arcQ : Continuous arcQ := by
  have hs : Continuous (fun x : ℝ × ℝ => (arcCoordinates true x.2).1) := continuous_arcCoordinates.fst.comp continuous_snd
  have ha : Continuous (fun x : ℝ × ℝ => (arcCoordinates true x.2).2.1) := continuous_arcCoordinates.snd.fst.comp continuous_snd
  exact continuous_inversePoint.comp
    (continuous_arcDepth.prodMk (((continuous_const.add continuous_fst).mul hs).prodMk ha))

theorem arcQ_zero (τ : ℝ) : arcQ (0,τ)=((τ:ℂ),0) := by
  have hp : arcPair 0 τ=collarBase true 0 (arcLongitudinal true τ,0) := by
    rw [collarBase_zero]
    simp only [arcPair,add_zero,one_mul,arcCoordinates,
      ActualC3NegativeCornerFormula.localCoordinates_true_axis]
    change _ = BoundaryPeriodicLocal.negativeBaseMap (arcLongitudinal true τ,0)
    simp [BoundaryPeriodicLocal.negativeBaseMap]
  unfold arcQ
  rw [arcDepth_zero,hp,inversePoint_zero]

theorem arcQ_realization (t τ : ℝ) : crossParent true (arcQ (t,τ))=arcPhysical t τ := by
  rw [arcQ,inversePoint_realization]
  have h := collarRadius_radialInv (arcRadii t τ).1 (arcRadii t τ).2
  change collarRadius1 (arcDepth t τ) ((arcRadii t τ).1-(arcRadii t τ).2)=_ ∧
    collarRadius2 (arcDepth t τ) ((arcRadii t τ).1-(arcRadii t τ).2)=_ at h
  rw [arcRadii_difference] at h
  simp only [arcPair,arcPhysical,h.1,h.2,arc_phases_eq]

end Poincare4D.ActualNegativeLocalZeroCover
