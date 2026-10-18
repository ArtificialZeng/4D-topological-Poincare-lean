import MarkedDiskIntersection
import MarkedDiskGeometry

/-! A marked local Casson move. The initial disk intersection is transverse,
the whole marked edge stays fixed, and the entire disk interior is cleared.
This is an explicit model, not the assertion for every weak Whitney disk. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CoreReembedding.MarkedCassonMove
open Set Metric Topology KinkyPlumbing
open RelativeConnectedFinger (a a_pos)
open MarkedAuxiliaryDisk MarkedDiskIntersection
open scoped ContDiff Manifold

def diskExtension (w : Plane) : Ambient := raw w.re w.im

private def pack (f g : Plane →L[ℝ] ℝ) : Plane →L[ℝ] Plane :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp (f.prod g)

def diskDerivative (w : Plane) : Plane →L[ℝ] Ambient :=
  (pack 0 Complex.reCLM).prod
    (pack (w.im • Complex.reCLM + w.re • Complex.imCLM)
      ((-(2 * (b + w.re))) • Complex.reCLM + Complex.imCLM))

theorem diskDerivative_apply (w v : Plane) :
    diskDerivative w v =
      (⟨0, v.re⟩, ⟨w.im * v.re + w.re * v.im, -(2 * (b + w.re)) * v.re + v.im⟩) := rfl

theorem hasFDerivAt_diskExtension (w : Plane) :
    HasFDerivAt diskExtension (diskDerivative w) w := by
  have hr := Complex.reCLM.hasFDerivAt (x := w)
  have hi := Complex.imCLM.hasFDerivAt (x := w)
  have hfirst := Complex.equivRealProdCLM.symm.hasFDerivAt.comp w
    ((hasFDerivAt_const (1 : ℝ) w).prodMk (hr.const_add b))
  have hsecond := Complex.equivRealProdCLM.symm.hasFDerivAt.comp w
    ((hr.mul hi).prodMk ((((hr.const_add b).pow 2).add_const a).neg.add hi))
  convert hfirst.prodMk hsecond using 1
  · rfl
  · ext v <;> simp [diskDerivative, pack]
    all_goals (ring_nf; simp)

theorem contDiff_diskExtension : ContDiff ℝ ∞ diskExtension := by
  exact (Complex.equivRealProdCLM.symm.contDiff.comp
    (contDiff_const.prodMk (contDiff_const.add Complex.reCLM.contDiff))).prodMk
      (Complex.equivRealProdCLM.symm.contDiff.comp
        ((Complex.reCLM.contDiff.mul Complex.imCLM.contDiff).prodMk
          ((((contDiff_const.add Complex.reCLM.contDiff).pow 2).add contDiff_const).neg.add
            Complex.imCLM.contDiff)))

def initialParameter : Plane := ⟨0, 5 * a / 2⟩

def initialFrame : Ambient →L[ℝ] Ambient :=
  (ConnectedFinger.derivative (-a) (ConnectedFinger.positiveSource b)).coprod
    (diskDerivative initialParameter)

theorem initialFrame_injective : Function.Injective initialFrame := by
  intro p q he
  have hx := congrArg (fun v : Ambient => v.1.re) he
  have hy := congrArg (fun v : Ambient => v.1.im) he
  have hz := congrArg (fun v : Ambient => v.2.re) he
  simp only [initialFrame, ContinuousLinearMap.coprod_apply, Prod.fst_add, Prod.snd_add,
    Complex.add_re, Complex.add_im, ConnectedFinger.derivative_fst_re,
    ConnectedFinger.derivative_fst_im, ConnectedFinger.derivative_snd_re,
    diskDerivative_apply, initialParameter, ConnectedFinger.positiveSource_re,
    mul_one, add_zero, zero_mul] at hx hy hz
  have hp : p.1.re = q.1.re := by linarith
  have hr : p.2.re = q.2.re := by
    apply mul_left_cancel₀ (show (5 * a / 2 : ℝ) ≠ 0 by linarith [a_pos])
    linarith [hz]
  have hi : p.1.im = q.1.im := by linarith
  have hpq : p.1 = q.1 := Complex.ext hp hi
  have hv := congrArg Prod.snd he
  simp only [initialFrame, ContinuousLinearMap.coprod_apply, Prod.snd_add, hpq] at hv
  have hv' := congrArg Complex.im (add_left_cancel hv)
  rw [diskDerivative_apply, diskDerivative_apply, hr] at hv'
  exact Prod.ext hpq (Complex.ext hr (by linarith))

/-- The frame is the derivative of the actual two maps, not a transverse
frame supplied independently from them. -/
theorem initialFrame_eq_actual : initialFrame =
    (fderiv ℝ (MarkedFinger.map 0) (ConnectedFinger.positiveSource b)).coprod
      (fderiv ℝ diskExtension initialParameter) := by
  have he : MarkedFinger.map 0 = ConnectedFinger.map (-a) := funext MarkedFinger.map_initial
  rw [he, ConnectedFinger.fderiv_map, (hasFDerivAt_diskExtension initialParameter).fderiv]
  rfl

theorem initial_transverse : Function.Bijective
    ((fderiv ℝ (MarkedFinger.map 0) (ConnectedFinger.positiveSource b)).coprod
      (fderiv ℝ diskExtension initialParameter)) := by
  rw [← initialFrame_eq_actual]
  exact (LinearEquiv.ofInjectiveEndo initialFrame.toLinearMap initialFrame_injective).bijective

/-- Jointly smooth deformation through immersions, with the entire marked
edge fixed and the whole auxiliary disk interior clear at the final time. -/
theorem marked_casson_move :
    Nonempty (Disk ≃ₜ closedBall (0 : Plane) 1) ∧ IsClosedEmbedding diskMap ∧
    ContDiff ℝ ∞ (fun p : ℝ × Plane => MarkedFinger.map p.1 p.2) ∧
    (∀ c z, _root_.Manifold.IsImmersionAt 𝓘(ℝ, Plane) 𝓘(ℝ, Ambient) ∞
      (MarkedFinger.map c) z) ∧
    (∀ c (u : Icc (-b / 16) (b / 16)), MarkedFinger.map c (ConnectedFinger.negativeSource (b + u)) =
      diskMap (lowerPoint u)) ∧
    (∀ t : unitInterval, MarkedFinger.map ((t : ℝ) * (5 * a / 2))
      (ConnectedFinger.positiveSource b) = diskMap (exitArc t)) ∧
    (∀ z p, (MarkedDiskGeometry.planeCoordinates p : Plane) ∈
      interior MarkedDiskGeometry.rectangle →
      MarkedFinger.map MarkedFinger.maximum z ≠ diskMap p) ∧
    (∀ z p, MarkedFinger.map MarkedFinger.maximum z = diskMap p ↔
      z = ConnectedFinger.negativeSource (b + p.1) ∧ (p.2 : ℝ) = 0) ∧
    Function.Bijective ((fderiv ℝ (MarkedFinger.map 0) (ConnectedFinger.positiveSource b)).coprod
      (fderiv ℝ diskExtension initialParameter)) ∧
    (∀ c z, z ∉ closedBall (0 : Plane) (7 / 4) → MarkedFinger.map c z = MarkedFinger.map 0 z) ∧
    (∀ z v, MarkedFinger.map MarkedFinger.maximum z = MarkedFinger.map MarkedFinger.maximum v ↔
      z = v ∨ (z.im = v.im ∧ (z.im = MarkedFinger.root ∨ z.im = -MarkedFinger.root) ∧
        ((z.re = 1 ∧ v.re = -1) ∨ (z.re = -1 ∧ v.re = 1)))) ∧
    ((MarkedFinger.crossingFrame MarkedFinger.maximum MarkedFinger.root).toLinearMap.det < 0 ∧
      0 < (MarkedFinger.crossingFrame MarkedFinger.maximum (-MarkedFinger.root)).toLinearMap.det) := by
  refine ⟨⟨MarkedDiskGeometry.diskCoordinates⟩, isClosedEmbedding_diskMap,
    MarkedFinger.contDiff_joint, MarkedFinger.isImmersionAt_map, marked_boundary_fixed,
    intersection_tracks_exitArc, ?_, final_whole_intersection_iff, initial_transverse, ?_,
    MarkedFinger.final_fibers, MarkedFinger.opposite_final_determinants⟩
  · intro z p hp
    exact final_off_edge_disjoint z p ((MarkedDiskGeometry.interior_iff p).1 hp).2.2.1
  · intro c z hz
    exact MarkedFinger.fixed_of_norm_ge c
      (le_of_lt (not_le.mp (by simpa only [mem_closedBall_zero_iff] using hz)))

end Poincare4D.CoreReembedding.MarkedCassonMove
