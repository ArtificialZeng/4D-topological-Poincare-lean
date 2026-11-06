import RetainedWhitneyLensFillingLiteral
import PoincareLib.Topology.Homotopy.Sphere.SphereDiskExtension

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology

namespace Poincare4D.ActualRetainedWhitneyLensFilling
open Poincare4D.WhitneyBoundaryCircle
open ActualWhitneyCircle (ClosedDisk circleTime continuous_circleTime circleTime_eq_of_im_zero)
open WholeWhitneyCollar (Lens lensDiam lensUpper sourceComparisonTarget_holds)

private theorem halves_agree_on_seam (z : Circle) (hz : z.val.im = 0) :
    firstHalf (circleTime z) = secondHalf (circleTime z) := by
  rcases circleTime_eq_of_im_zero z hz with h | h
  · rw [h]
    change ((0 / 2 : ℝ) : AddCircle (1 : ℝ)) = ((1 - 0 / 2 : ℝ) : AddCircle (1 : ℝ))
    rw [zero_div, sub_zero, AddCircle.coe_zero, AddCircle.coe_period]
  · rw [h]
    apply congrArg (fun r : ℝ => (r : loopCircle))
    change (1 : ℝ) / 2 = 1 - 1 / 2
    norm_num

theorem continuous_retained_whitney_circle_read : Continuous retainedWhitneyCircleRead := by
  have hf : Continuous firstHalf := by
    apply (AddCircle.continuous_mk' (1 : ℝ)).comp
    exact continuous_subtype_val.div_const 2
  have hs : Continuous secondHalf := by
    apply (AddCircle.continuous_mk' (1 : ℝ)).comp
    exact continuous_const.sub (continuous_subtype_val.div_const 2)
  exact (hf.comp continuous_circleTime).if_le
    (hs.comp continuous_circleTime) continuous_const
    (Complex.continuous_im.comp continuous_subtype_val)
    (fun z hz => halves_agree_on_seam z hz.symm)

private theorem circle_read_lower (z : Circle) (hz : z.val.im ≤ 0) :
    retainedWhitneyCircleRead z = secondHalf (circleTime z) := by
  unfold retainedWhitneyCircleRead
  split_ifs with h
  · exact halves_agree_on_seam z (le_antisymm hz h)
  · rfl

theorem retainedWhitneyLensFillingTarget_holds : retainedWhitneyLensFillingTarget := by
  intro X _ A B e hNull hA hB
  let read : C(Circle,loopCircle) := ⟨retainedWhitneyCircleRead,continuous_retained_whitney_circle_read⟩
  obtain ⟨D,hD⟩ := Poincare.Topology.exists_disk_extension_of_nullhomotopic
    (e.comp read) (hNull.comp_left read)
  have hBoundary (z : Circle) :
      D ⟨z.val,sphere_subset_closedBall z.property⟩ = e (retainedWhitneyCircleRead z) :=
    hD z
  obtain ⟨E,hE⟩ := sourceComparisonTarget_holds
  let F : C(Lens,X) := D.comp ⟨E,E.continuous⟩
  refine ⟨E,D,F,hE,hBoundary,fun _ => rfl,?_,?_⟩
  · intro t
    obtain ⟨z,hz,ht,hUpper⟩ := hE.1 t
    have hValue : e (retainedWhitneyCircleRead z) = A t := by
      rw [retainedWhitneyCircleRead, ite_eq_left hUpper, ht]
      exact hA t
    exact (congrArg (fun y : ClosedDisk => D y) hz).trans ((hBoundary z).trans hValue)
  · intro t
    obtain ⟨z,hz,ht,hLower⟩ := hE.2 t
    have hValue : e (retainedWhitneyCircleRead z) = B t := by
      rw [circle_read_lower z hLower, ht]
      exact hB t
    exact (congrArg (fun y : ClosedDisk => D y) hz).trans ((hBoundary z).trans hValue)

/-- Extend the supplied witness without changing the two original arcs or the circle. -/
theorem matchedCircleLensFillingTarget_holds : matchedCircleLensFillingTarget := by
  intro X ι _ _ _ _ S g R E i j hPair
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull⟩ := hPair
  exact ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,hΓreg,hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,hRange,hLeft,hRight,
    hLeftSm,hRightSm,hLeftReg,hRightReg,hNull,
    retainedWhitneyLensFillingTarget_holds X (S ∘ Γ) (g ∘ Δ) e hNull hFirst hSecond⟩

end Poincare4D.ActualRetainedWhitneyLensFilling
#print axioms Poincare4D.ActualRetainedWhitneyLensFilling.retainedWhitneyLensFillingTarget_holds
#print axioms Poincare4D.ActualRetainedWhitneyLensFilling.matchedCircleLensFillingTarget_holds
