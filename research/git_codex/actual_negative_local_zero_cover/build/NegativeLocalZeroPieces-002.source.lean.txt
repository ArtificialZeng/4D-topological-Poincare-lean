import NegativeLocalZeroGeometry
import NegativeBlowupPlaneCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
namespace Poincare4D.ActualNegativeLocalZeroCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open ThreeStageSmoothAtlas BoundaryPeriodicLocal
open ActualFullLocalArcFormula ActualNegativeCornerBlowup

def phasePair (inner right : Bool) (k : ℝ) : ℝ × ℝ :=
  if inner then (0, if right then 3*Real.pi/2-k else Real.pi/2+k)
  else (if right then -k else k, if right then 3*Real.pi/2 else Real.pi/2)

def pieceDomain (inner right : Bool) (τ : ℝ) : Prop :=
  if inner then Real.pi/2≤arcLongitudinal true τ ∧ arcLongitudinal true τ≤3*Real.pi/2
  else if right then 3*Real.pi/2≤arcLongitudinal true τ else arcLongitudinal true τ≤Real.pi/2

def pieceK (inner right : Bool) (x : ℝ × ℝ) : ℝ :=
  if inner then (if right then 3*Real.pi/2-arcLongitudinal true x.2 else arcLongitudinal true x.2-Real.pi/2)
  else (1+x.1)*(if right then arcLongitudinal true x.2-3*Real.pi/2 else Real.pi/2-arcLongitudinal true x.2)

def pieceParameter (inner right : Bool) (x : ℝ × ℝ) : ℂ := ⟨pieceK inner right x,arcDepth x.1 x.2⟩

def piecePoint (inner right : Bool) (z : ℂ) : ℂ × ℂ := inversePoint z.im (phasePair inner right z.re)

theorem phasePair_smooth (inner right : Bool) : ContDiff ℝ ∞ (phasePair inner right) := by
  cases inner <;> cases right <;> unfold phasePair <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem continuous_pieceK (inner right : Bool) : Continuous (pieceK inner right) := by
  cases inner <;> cases right <;> unfold pieceK <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    unfold arcLongitudinal <;> fun_prop

theorem continuous_pieceParameter (inner right : Bool) : Continuous (pieceParameter inner right) :=
  Complex.equivRealProdCLM.symm.continuous.comp ((continuous_pieceK inner right).prodMk continuous_arcDepth)

theorem continuous_piecePoint (inner right : Bool) : Continuous (piecePoint inner right) :=
  continuous_inversePoint.comp (Complex.continuous_im.prodMk
    ((phasePair_smooth inner right).continuous.comp Complex.continuous_re))

theorem piecePoint_smooth (inner right : Bool) (z : ℂ)
    (h1 : (phasePair inner right z.re).2-(phasePair inner right z.re).1-Real.pi/2≠0)
    (h3 : (phasePair inner right z.re).2-(phasePair inner right z.re).1-3*Real.pi/2≠0) :
    ContDiffAt ℝ ∞ (piecePoint inner right) z :=
  (inversePoint_smooth h1 h3).comp z
    ((Complex.imCLM.contDiff).prodMk ((phasePair_smooth inner right).comp Complex.reCLM.contDiff)).contDiffAt

theorem piecePair_eq (inner right : Bool) (t τ : ℝ) (hτ : pieceDomain inner right τ) :
    phasePair inner right (pieceK inner right (t,τ))=arcPair t τ := by
  cases inner <;> cases right
  · have he := localCoordinates_true_left (L:=arcLongitudinal true τ) hτ
    simp only [arcPair,arcCoordinates,he,phasePair,pieceK,ite_false,Bool.false_eq_true]
  · have he := localCoordinates_true_right (L:=arcLongitudinal true τ) hτ
    simp only [arcPair,arcCoordinates,he,phasePair,pieceK,ite_false,ite_true,Bool.false_eq_true]
    congr 1
    ring
  · have he := localCoordinates_true_middle (L:=arcLongitudinal true τ) hτ.1 hτ.2
    simp only [arcPair,arcCoordinates,he,phasePair,pieceK,ite_false,ite_true,Bool.false_eq_true,mul_zero]
    congr 1
    ring
  · have he := localCoordinates_true_middle (L:=arcLongitudinal true τ) hτ.1 hτ.2
    simp only [arcPair,arcCoordinates,he,phasePair,pieceK,ite_true,mul_zero]
    congr 1
    ring

theorem piecePoint_parameter (inner right : Bool) (x : ℝ × ℝ) (hτ : pieceDomain inner right x.2) :
    piecePoint inner right (pieceParameter inner right x)=arcQ x := by
  unfold piecePoint pieceParameter
  dsimp only
  rw [piecePair_eq inner right x.1 x.2 hτ]
  rfl

theorem pieceK_nonneg (inner right : Bool) (t τ : ℝ) (ht : 0≤t) (hτ : pieceDomain inner right τ) :
    0≤pieceK inner right (t,τ) := by
  cases inner <;> cases right
  · exact mul_nonneg (by linarith) (sub_nonneg.mpr hτ)
  · exact mul_nonneg (by linarith) (sub_nonneg.mpr hτ)
  · exact sub_nonneg.mpr hτ.1
  · exact sub_nonneg.mpr hτ.2

theorem phasePair_polar (inner right : Bool) (R A : ℝ) :
    phasePair inner right (R*Real.cos A)=phaseSigma inner right R A := by
  cases inner <;> cases right <;> simp [phasePair,phaseSigma,neg_mul]

theorem blowupPlane_parameter (inner right : Bool) (x : ℝ × ℝ) (hτ : pieceDomain inner right x.2)
    (R A : ℝ) (hR : 0≤R) (hR' : R≤Real.pi/8)
    (hk : pieceK inner right x=R*Real.cos A) (hd : arcDepth x.1 x.2=R*Real.sin A) :
    blowupPlane inner right (⟨R,A⟩:ℂ)=arcQ x := by
  rw [blowupPlane_eq inner right R A hR hR']
  change _=inversePoint (arcDepth x.1 x.2) (arcPair x.1 x.2)
  rw [←piecePair_eq inner right x.1 x.2 hτ,hk,hd,phasePair_polar]
  unfold rawBlowupPoint inversePoint
  rw [blowup_inverse inner right R A hR]
  simp only [neg_mul]

end Poincare4D.ActualNegativeLocalZeroCover
