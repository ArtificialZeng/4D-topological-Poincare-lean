import Poincare4D.FiniteZeroGerms
import Poincare4D.ComplexNormalIndex
import Mathlib.Algebra.BigOperators.Finprod

/-! The native determinant-sign sum over the actual finite-kink image
intersection, using the specified genuine outside and crossing charts.
No assertion of independence from arbitrary ambient charts is made here. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.FiniteSignedCount
open Set Metric Topology
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkCore
open FiniteKinkPorts (Label outerRadius)
open FiniteNormalPushOff
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

abbrev Index (n : ℕ) (f : Plane → Plane) := Sum (zeroSet n f) (Label n)

def point (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk) :
    Index n f → FiniteKinkPlumbing.Space sign
  | Sum.inl z => zeroImage sign f z
  | Sum.inr a => crossing sign w a

theorem point_injective (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane)) :
    Function.Injective (point sign f w) := by
  intro p q h
  cases p with
  | inl z =>
    cases q with
    | inl v => exact congrArg Sum.inl (zeroImage_injective sign f w hw hh h)
    | inr a => exact (zeroImage_ne_crossing sign f hf hb w hw hh z a h).elim
  | inr a =>
    cases q with
    | inl z => exact (zeroImage_ne_crossing sign f hf hb w hw hh z a h.symm).elim
    | inr b => exact congrArg Sum.inr (crossing_injective sign w hw h)

theorem range_point (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane)) :
    range (point sign f w) =
      range (fieldPush sign f hf hb) ∩ range (coreDisk sign) := by
  rw [intersection_eq_zeroImage_union_crossings sign f hf hb w hw hh]
  ext q
  constructor
  · rintro ⟨z | a, rfl⟩
    · exact Or.inl ⟨z, rfl⟩
    · exact Or.inr ⟨a, rfl⟩
  · rintro (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨Sum.inl z, rfl⟩
    · exact ⟨Sum.inr a, rfl⟩

/-- Ordered derivatives read in the actual ambient charts of the two sheets. -/
def pointFrame (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk) :
    Index n f → Ambient →L[ℝ] Ambient
  | Sum.inl z => FiniteNormalGerms.outsideDerivativeFrame f z
  | Sum.inr a => FiniteNormalGerms.intersectionFrame sign a w

theorem pointFrame_zero_eq_actual (sign : Fin n → Bool) (f : Plane → Plane)
    (w : NormalDisk) (z : zeroSet n f) :
    pointFrame sign f w (Sum.inl z) = FiniteNormalGerms.outsideDerivativeFrame f z := rfl

theorem pointFrame_crossing_eq_actual (sign : Fin n → Bool) (f : Plane → Plane)
    (w : NormalDisk) (a : Label n) :
    pointFrame sign f w (Sum.inr a) = FiniteNormalGerms.intersectionFrame sign a w := rfl

theorem pointFrame_bijective (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (hr : ∀ z ∈ zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0) (p : Index n f) :
    Function.Bijective (pointFrame sign f w p) := by
  cases p with
  | inl z =>
    exact FiniteNormalGerms.bijective_outsideDerivativeFrame f z
      (hd z z.property) (hr z z.property)
  | inr a => exact FiniteNormalGerms.bijective_intersectionFrame sign a w

/-- This is a sign of an actual derivative frame, not a prescribed kink sign. -/
def pointSign (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk)
    (p : FiniteKinkPlumbing.Space sign) : ℤ := by
  classical
  exact if h : p ∈ range (point sign f w) then
    (SignType.sign (pointFrame sign f w (Classical.choose h)).toLinearMap.det : ℤ) else 0

/-- Sum once over each actual image point; no multiplicity from parametrization. -/
def signedCount (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk) : ℤ :=
  ∑ᶠ p : range (point sign f w), pointSign sign f w p

theorem signedCount_eq_actual_intersection_sum (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane)) :
    signedCount sign f w =
      ∑ᶠ p : ↥(range (fieldPush sign f hf hb) ∩ range (coreDisk sign)), pointSign sign f w p := by
  unfold signedCount
  rw [range_point sign f hf hb w hw hh]

theorem pointSign_point (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (p : Index n f) :
    pointSign sign f w (point sign f w p) =
      (SignType.sign (pointFrame sign f w p).toLinearMap.det : ℤ) := by
  classical
  unfold pointSign
  split_ifs with h
  · have he : Classical.choose h = p :=
      point_injective sign f hf hb w hw hh (Classical.choose_spec h)
    rw [he]
  · exact (h (mem_range_self p)).elim

theorem signedCount_eq_parameter_sum (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane)) :
    signedCount sign f w =
      ∑ᶠ p : Index n f, (SignType.sign (pointFrame sign f w p).toLinearMap.det : ℤ) := by
  let e := Equiv.ofInjective (point sign f w) (point_injective sign f hf hb w hw hh)
  rw [signedCount, ← finsum_comp_equiv e]
  exact finsum_congr (pointSign_point sign f hf hb w hw hh)

theorem zero_frame_sign (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk)
    (z : zeroSet n f) (hd : DifferentiableAt ℝ f z) :
    (SignType.sign (pointFrame sign f w (Sum.inl z)).toLinearMap.det : ℤ) =
      (SignType.sign (fderiv ℝ f z).toLinearMap.det : ℤ) := by
  rw [pointFrame, FiniteNormalGerms.det_outsideDerivativeFrame f z hd]

theorem crossing_frame_sign (sign : Fin n → Bool) (f : Plane → Plane) (w : NormalDisk)
    (a : Label n) :
    (SignType.sign (pointFrame sign f w (Sum.inr a)).toLinearMap.det : ℤ) =
      if sign a.1 then -1 else 1 := by
  rw [pointFrame, FiniteNormalGerms.det_intersectionFrame]
  cases sign a.1 <;> norm_num

/-- Finiteness prevents the `finsum` junk value. Differentiability identifies
the actual outside derivative signs with the real normal-zero indices. -/
theorem signedCount_eq_normalIndex (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet n f).Finite)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z) :
    signedCount sign f w = ComplexNormalIndex.normalIndex (outerRadius n) f +
      2 * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) := by
  classical
  let := hfinite.fintype
  rw [signedCount_eq_parameter_sum sign f hf hb w hw hh,
    finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
  have hz : (∑ z : zeroSet n f,
      (SignType.sign (pointFrame sign f w (Sum.inl z)).toLinearMap.det : ℤ)) =
        ComplexNormalIndex.normalIndex (outerRadius n) f := by
    change _ = ∑ᶠ z : zeroSet n f, (SignType.sign (fderiv ℝ f z).toLinearMap.det : ℤ)
    rw [finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro z _
    exact zero_frame_sign sign f w z (hd z z.property)
  rw [hz]
  congr 1
  simp only [crossing_frame_sign, Fintype.sum_prod_type, Fintype.sum_bool]
  simp_rw [← two_mul]
  rw [← Finset.mul_sum]

/-- Under the natural boundary and regularity assumptions the preceding
algebraic formula is accompanied by genuine open ambient charts, complete
neighborhood formulas for both sheets, and nondegenerate ordered frames.
In particular a normal zero cannot silently sit on the source boundary. -/
theorem signedCount_with_actual_charts (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (w : NormalDisk) (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hboundary : ∀ z, ‖z‖ = outerRadius n → f z ≠ 0)
    (hfinite : (zeroSet n f).Finite)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    signedCount sign f w = ComplexNormalIndex.normalIndex (outerRadius n) f +
        2 * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) ∧
      IsOpenEmbedding (FiniteNormalGerms.outsideChart sign) ∧
      (∀ k, IsOpenEmbedding (FiniteNormalGerms.localChart sign k)) ∧
      (∀ z : zeroSet n f, ∃ ε > 0,
        ∃ hε : ball (z : Plane) ε ⊆ closedBall (0 : Plane) (outerRadius n),
        ∀ v : ball (z : Plane) ε,
          ∃ hg : FiniteNormalGerms.graph f (v : Plane) ∈ FiniteNormalGerms.outsideSource n,
          ∃ hc : ((v : Plane), (0 : Plane)) ∈ FiniteNormalGerms.outsideSource n,
            fieldPush sign f hf hb (FiniteNormalGerms.sourceChart z ε hε v) =
                FiniteNormalGerms.outsideChart sign ⟨FiniteNormalGerms.graph f v, hg⟩ ∧
              coreDisk sign (FiniteNormalGerms.sourceChart z ε hε v) =
                FiniteNormalGerms.outsideChart sign ⟨((v : Plane), 0), hc⟩) ∧
      (∀ a : Label n,
        crossing sign w a ∈ range (FiniteNormalGerms.localChart sign a.1) ∧
        (∀ v : ball (0 : Plane) normalRadius,
          fieldPush sign f hf hb (FiniteNormalGerms.holeSourceChart normalRadius (by norm_num) a v) =
            FiniteNormalGerms.localChart sign a.1
              ⟨GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 w v,
                GlobalPushOffCoordinates.affineSheet_mem_localSource (sign a.1) a.2 w
                  (mem_ball_zero_iff.mp v.property)⟩) ∧
        (∀ v : ball (0 : Plane) portRadius,
          coreDisk sign (FiniteNormalGerms.holeSourceChart portRadius le_rfl a v) =
            FiniteNormalGerms.localChart sign a.1
              ⟨GlobalPushOffCoordinates.affineSheet (sign a.1) a.2 0 v,
                GlobalPushOffCoordinates.affineCore_mem_localSource (sign a.1) a.2
                  (mem_ball_zero_iff.mp v.property)⟩)) ∧
      (∀ p : Index n f, Function.Bijective (pointFrame sign f w p)) := by
  refine ⟨signedCount_eq_normalIndex sign f hf hb w hw hh hfinite hd,
    FiniteNormalGerms.isOpenEmbedding_outsideChart sign,
    FiniteNormalGerms.isOpenEmbedding_localChart sign, ?_, ?_,
    pointFrame_bijective sign f w hd hdet⟩
  · exact fun z => FiniteNormalGerms.exists_zero_outside_germs sign f hf hb w hw hh hboundary z
  · intro a
    exact ⟨FiniteNormalGerms.crossing_in_open_chart sign a w,
      FiniteNormalGerms.push_holeSourceChart sign f hf hb w hh a,
      FiniteNormalGerms.core_holeSourceChart sign a⟩

end Poincare4D.FiniteSignedCount
