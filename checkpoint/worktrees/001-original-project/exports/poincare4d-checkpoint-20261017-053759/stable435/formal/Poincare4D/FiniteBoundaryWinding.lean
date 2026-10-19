import Poincare4D.FiniteSignedCount
import Poincare4D.CircleDegreeWinding
import Poincare4D.FiniteOuterCoordinates

/-! The complete boundary-winding formula for the actual finite-kink
normal-graph intersection count. The boundary is read in the original
outer marking, with no restriction on its initial normal phase. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteBoundaryWinding
open Set Metric Topology
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius outerRadius_pos)
open FiniteNormalPushOff FramingInvariant
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

def outerSource (n : ℕ) :
    C(sphere (0 : Plane) (outerRadius n), FiniteKinkCore.SourceDisk n) where
  toFun z := ⟨z, sphere_subset_closedBall z.property⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

def boundaryMap (n : ℕ) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) :
    C(loopCircle, PuncturedDisk normalRadius) where
  toFun θ := ⟨boundedSection n f hf hb
      (outerSource n ((FiniteOuterCoordinates.circleCoordinate n).symm θ)),
    hn _ ((FiniteOuterCoordinates.circleCoordinate n).symm θ).property⟩
  continuous_toFun := ((boundedSection n f hf hb).continuous.comp
    ((outerSource n).continuous.comp
      (FiniteOuterCoordinates.circleCoordinate n).symm.continuous)).subtype_mk _

theorem boundaryMap_apply (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) (θ : loopCircle) :
    ((boundaryMap n f hf hb hn θ).val : Plane) =
      f ((FiniteOuterCoordinates.circleCoordinate n).symm θ) := rfl

theorem boundaryMap_canonical (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0)
    (z : sphere (0 : Plane) (outerRadius n)) :
    ((boundaryMap n f hf hb hn (FiniteOuterCoordinates.circleCoordinate n z)).val : Plane) =
      f z := by
  rw [boundaryMap_apply, Homeomorph.symm_apply_apply]

theorem actual_push_boundary (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) (θ : loopCircle) :
    fieldPush sign f hf hb
        (outerSource n ((FiniteOuterCoordinates.circleCoordinate n).symm θ)) =
      FiniteKinkPlumbing.outerMark sign
        ((FiniteOuterCoordinates.circleCoordinate n).symm θ, (boundaryMap n f hf hb hn θ).val) :=
  sectionPush_outerCircle sign (boundedSection n f hf hb)
    ((FiniteOuterCoordinates.circleCoordinate n).symm θ)

theorem normalAngle_boundaryMap (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) :
    (normalAngle normalRadius).comp (boundaryMap n f hf hb hn) =
      ComplexBoundaryDegree.boundaryAngle (outerRadius_pos n) hf hn := by
  apply ContinuousMap.ext
  intro θ
  rw [ComplexBoundaryDegree.boundaryAngle_apply]
  change FiniteOuterTorusTwist.phaseCoordinate.symm
    (phase (f ((FiniteOuterCoordinates.circleCoordinate n).symm θ))
      (hn _ ((FiniteOuterCoordinates.circleCoordinate n).symm θ).property)) = _
  apply congrArg FiniteOuterTorusTwist.phaseCoordinate.symm
  apply Subtype.ext
  simp only [phase_coe, FiniteOuterCoordinates.circleCoordinate_symm_coe]
  rfl

theorem boundaryWinding_eq_actual_normalWinding (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) :
    ComplexBoundaryDegree.boundaryWinding (outerRadius_pos n) hf hn =
      normalWinding (baseCircleLoop.map (boundaryMap n f hf hb hn).continuous) := by
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hp : (baseCircleLoop.map (boundaryMap n f hf hb hn).continuous).map
      (normalAngle normalRadius).continuous =
        baseCircleLoop.map
          ((normalAngle normalRadius).comp (boundaryMap n f hf hb hn)).continuous := by
    ext t
    rfl
  unfold normalWinding
  rw [hp]
  have h := congrArg (fun ρ : C(loopCircle, loopCircle) =>
    AddCircle.windingNumber (FundamentalGroup.fromPath ⟦baseCircleLoop.map ρ.continuous⟧))
      (normalAngle_boundaryMap f hf hb hn)
  exact h.symm

theorem signedCount_eq_actual_normalWinding (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet n f).Finite)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    FiniteSignedCount.signedCount sign f w =
      normalWinding (baseCircleLoop.map (boundaryMap n f hf hb hn).continuous) +
        2 * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) := by
  rw [FiniteSignedCount.signedCount_eq_normalIndex sign f hf hb w hw hh hfinite hd,
    CircleDegreeWinding.normalIndex_eq_boundaryWinding (outerRadius_pos n) hf hfinite hn hd hdet,
    boundaryWinding_eq_actual_normalWinding f hf hb hn]

theorem signedCount_zero_iff_winding (sign : Fin n → Bool) (f : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hb : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hn : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0) (w : NormalDisk)
    (hw : (w : Plane) ≠ 0)
    (hh : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hfinite : (zeroSet n f).Finite)
    (hd : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (hdet : ∀ z ∈ zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0) :
    FiniteSignedCount.signedCount sign f w = 0 ↔
      normalWinding (baseCircleLoop.map (boundaryMap n f hf hb hn).continuous) =
        -(2 * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1)) := by
  rw [signedCount_eq_actual_normalWinding sign f hf hb hn w hw hh hfinite hd hdet]
  omega

theorem signedCount_eq_iff_winding_eq (sign : Fin n → Bool) (f g : Plane → Plane)
    (hf : ContinuousOn f (closedBall (0 : Plane) (outerRadius n)))
    (hg : ContinuousOn g (closedBall (0 : Plane) (outerRadius n)))
    (hbf : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖f z‖ ≤ normalRadius)
    (hbg : ∀ z ∈ closedBall (0 : Plane) (outerRadius n), ‖g z‖ ≤ normalRadius)
    (hnf : ∀ z ∈ sphere (0 : Plane) (outerRadius n), f z ≠ 0)
    (hng : ∀ z ∈ sphere (0 : Plane) (outerRadius n), g z ≠ 0)
    (w v : NormalDisk) (hw : (w : Plane) ≠ 0) (hv : (v : Plane) ≠ 0)
    (hhf : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → f z = (w : Plane))
    (hhg : ∀ a : Label n, ∀ z, dist z (FiniteKinkPorts.center a) ≤ portRadius → g z = (v : Plane))
    (hfinitef : (zeroSet n f).Finite) (hfiniteg : (zeroSet n g).Finite)
    (hdf : ∀ z ∈ zeroSet n f, DifferentiableAt ℝ f z)
    (hdg : ∀ z ∈ zeroSet n g, DifferentiableAt ℝ g z)
    (hdetf : ∀ z ∈ zeroSet n f, (fderiv ℝ f z).toLinearMap.det ≠ 0)
    (hdetg : ∀ z ∈ zeroSet n g, (fderiv ℝ g z).toLinearMap.det ≠ 0) :
    FiniteSignedCount.signedCount sign f w = FiniteSignedCount.signedCount sign g v ↔
      normalWinding (baseCircleLoop.map (boundaryMap n f hf hbf hnf).continuous) =
        normalWinding (baseCircleLoop.map (boundaryMap n g hg hbg hng).continuous) := by
  rw [signedCount_eq_actual_normalWinding sign f hf hbf hnf w hw hhf hfinitef hdf hdetf,
    signedCount_eq_actual_normalWinding sign g hg hbg hng v hv hhg hfiniteg hdg hdetg]
  exact add_right_cancel_iff

end Poincare4D.FiniteBoundaryWinding
