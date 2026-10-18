import Poincare4D.StandardCapAttachment
import Poincare4D.StandardSliceCut
import Poincare4D.SquareThreeSideStraightening

/-! Whole coordinates for the independent cut-space in a triangular product.
The same marked cap coordinates preserve both complete feet and the full
reference tube, including every closed complex transverse parameter. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.StandardCutTriangularCoordinates
open Set Metric Topology unitInterval
open StandardDottedComplement

abbrev Raw : Type := (ℝ × ℝ) × ℂ
def squareProduct (r:ℝ) : Set Raw :=
  (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1)×ˢclosedBall (0:ℂ) r

def triangularProduct (r:ℝ) : Set Raw :=
  SquareThreeSideStraightening.triangle×ˢclosedBall (0:ℂ) r

theorem tubeBody_eq_domeDisk {ε r:ℝ} (hε:0<ε) (hr:0<r) (hr1:r<1)
    (hsmall:ε^2+r^2<1) (w:closedBall (0:ℂ) r) :
    StandardSliceCut.tubeBody hε hr hr1 hsmall.le w=
      StandardCapAttachment.domeDisk hε hr hsmall w := by
  apply Subtype.ext
  rw [StandardSliceCut.tubeBody_value,StandardCapAttachment.domeDisk_value]
  rfl

/-- Both interval factors and the whole complex disk have their actual
product/subspace topology in these square coordinates. -/
def squareCoordinates {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r)
    (hsmall:ε^2+r^2<1) : StandardSliceCut.CutSpace ε≃ₜsquareProduct r :=
  (((Homeomorph.refl I).prodCongr (StandardCapAttachment.markedCoordinates hε hε1 hr hsmall)).trans
    (Homeomorph.prodAssoc I I (closedBall (0:ℂ) r)).symm).trans
      ((((Homeomorph.Set.prod (Icc (0:ℝ) 1) (Icc (0:ℝ) 1)).symm.prodCongr
        (Homeomorph.refl (closedBall (0:ℂ) r)))).trans
          (Homeomorph.Set.prod (Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1) (closedBall (0:ℂ) r)).symm)

@[simp] theorem squareCoordinates_value {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r)
    (hsmall:ε^2+r^2<1) (p:StandardSliceCut.CutSpace ε) :
    (squareCoordinates hε hε1 hr hsmall p:Raw)=
      (((p.1:ℝ),((StandardCapAttachment.markedCoordinates hε hε1 hr hsmall p.2).1:ℝ)),
        ((StandardCapAttachment.markedCoordinates hε hε1 hr hsmall p.2).2:ℂ)) := rfl

/-- This is a whole cut-space homeomorphism, not merely a marked-side map. -/
def coordinates {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r)
    (hsmall:ε^2+r^2<1) : StandardSliceCut.CutSpace ε≃ₜtriangularProduct r :=
  (squareCoordinates hε hε1 hr hsmall).trans
    ((SquareThreeSideStraightening.normalExtension.image (squareProduct r)).trans
      (Homeomorph.setCongr (SquareThreeSideStraightening.normalExtension_image r)))

@[simp] theorem coordinates_value {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r)
    (hsmall:ε^2+r^2<1) (p:StandardSliceCut.CutSpace ε) :
    (coordinates hε hε1 hr hsmall p:Raw)=
      SquareThreeSideStraightening.normalExtension
        (((p.1:ℝ),((StandardCapAttachment.markedCoordinates hε hε1 hr hsmall p.2).1:ℝ)),
          ((StandardCapAttachment.markedCoordinates hε hε1 hr hsmall p.2).2:ℂ)) := rfl

/-- The two entire marked feet, with the right longitudinal coordinate
reversed and the full complex coordinate unchanged. -/
def triangleFoot (r:ℝ) (b:Bool) : C(I×closedBall (0:ℂ) r,triangularProduct r) where
  toFun q:=⟨(((if b then 3-(q.1:ℝ) else (q.1:ℝ)),0),(q.2:ℂ)),by
    refine ⟨?_,q.2.property⟩
    change (0:ℝ)≤0 ∧ 0≤(if b then 3-(q.1:ℝ) else (q.1:ℝ))+3*0 ∧
      2*(if b then 3-(q.1:ℝ) else (q.1:ℝ))-3*0≤6
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> try norm_num
    all_goals constructor <;> linarith [q.1.property.1,q.1.property.2]⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop

/-- The whole joining tube lies in the same marked horizontal face. -/
def triangleTube (r:ℝ) : C(I×closedBall (0:ℂ) r,triangularProduct r) where
  toFun q:=⟨((1+(q.1:ℝ),0),(q.2:ℂ)),by
    refine ⟨?_,q.2.property⟩
    change (0:ℝ)≤0 ∧ 0≤1+(q.1:ℝ)+3*0 ∧ 2*(1+(q.1:ℝ))-3*0≤6
    constructor
    · exact le_rfl
    · constructor <;> linarith [q.1.property.1,q.1.property.2]⟩
  continuous_toFun:=by
    apply Continuous.subtype_mk
    fun_prop

@[simp] theorem triangleFoot_value (r:ℝ) (b:Bool) (q:I×closedBall (0:ℂ) r) :
    (triangleFoot r b q:Raw)=(((if b then 3-(q.1:ℝ) else (q.1:ℝ)),0),(q.2:ℂ)) := rfl

@[simp] theorem triangleTube_value (r:ℝ) (q:I×closedBall (0:ℂ) r) :
    (triangleTube r q:Raw)=((1+(q.1:ℝ),0),(q.2:ℂ)) := rfl

/-- The same cap marking is used on both complete feet. -/
theorem coordinates_feet {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r)
    (hsmall:ε^2+r^2<1) (b:Bool) (p:radialBody ε) :
    coordinates hε hε1 hr hsmall (StandardSliceCut.feet ε b p)=
      triangleFoot r b (StandardCapAttachment.markedCoordinates hε hε1 hr hsmall p) := by
  apply Subtype.ext
  rw [coordinates_value,triangleFoot_value]
  let q:=StandardCapAttachment.markedCoordinates hε hε1 hr hsmall p
  cases b
  · change SquareThreeSideStraightening.normalExtension
      (((0:ℝ),(q.1:ℝ)),(q.2:ℂ))=(((q.1:ℝ),0),(q.2:ℂ))
    exact SquareThreeSideStraightening.normalExtension_left q.1 q.2
  · change SquareThreeSideStraightening.normalExtension
      (((1:ℝ),(q.1:ℝ)),(q.2:ℂ))=(((3-(q.1:ℝ)),0),(q.2:ℂ))
    exact SquareThreeSideStraightening.normalExtension_right q.1 q.2

/-- Every original reference-tube parameter, not only its center, has the
literal coordinate ((1+t,0),w). -/
theorem coordinates_tubeLift {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r) (hr1:r<1)
    (hsmall:ε^2+r^2<1) (q:I×closedBall (0:ℂ) r) :
    coordinates hε hε1 hr hsmall (StandardSliceCut.tubeLift hε hr hr1 hsmall.le q)=
      triangleTube r q := by
  apply Subtype.ext
  rw [coordinates_value,triangleTube_value]
  change SquareThreeSideStraightening.normalExtension
    (((q.1:ℝ),((StandardCapAttachment.markedCoordinates hε hε1 hr hsmall
      (StandardSliceCut.tubeBody hε hr hr1 hsmall.le q.2)).1:ℝ)),
      ((StandardCapAttachment.markedCoordinates hε hε1 hr hsmall
        (StandardSliceCut.tubeBody hε hr hr1 hsmall.le q.2)).2:ℂ))=_
  rw [tubeBody_eq_domeDisk hε hr hr1 hsmall,StandardCapAttachment.markedCoordinates_domeDisk]
  exact SquareThreeSideStraightening.normalExtension_top q.1 q.2

theorem coordinates_symm_foot {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r)
    (hsmall:ε^2+r^2<1) (b:Bool) (q:I×closedBall (0:ℂ) r) :
    (coordinates hε hε1 hr hsmall).symm (triangleFoot r b q)=
      StandardSliceCut.feet ε b ((StandardCapAttachment.markedCoordinates hε hε1 hr hsmall).symm q) := by
  apply (coordinates hε hε1 hr hsmall).injective
  rw [Homeomorph.apply_symm_apply,coordinates_feet,Homeomorph.apply_symm_apply]

theorem coordinates_symm_tube {ε r:ℝ} (hε:0<ε) (hε1:ε<1) (hr:0<r) (hr1:r<1)
    (hsmall:ε^2+r^2<1) (q:I×closedBall (0:ℂ) r) :
    (coordinates hε hε1 hr hsmall).symm (triangleTube r q)=
      StandardSliceCut.tubeLift hε hr hr1 hsmall.le q := by
  rw [←coordinates_tubeLift hε hε1 hr hr1 hsmall q,Homeomorph.symm_apply_apply]

end Poincare4D.StandardCutTriangularCoordinates
