import OutsideDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOutsideStripImmersion
open Set GlobalSelfPlumbing BoundaryPeriodicOutside BoundaryPeriodicOutsideInverse
open ActualPeriodicBoundarySmoothPieces ActualBoundaryPieceImmersion
open scoped ContDiff

def planarProjection : Coordinates →L[ℝ] PlanarSource :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

def phaseBase (negative : Bool) (q : PlanarSource) : ℝ :=
  Real.pi / 2 - BoundaryPeriodicLocal.epsilon negative * (1-2*smoothstep q.1)*q.2/2

theorem phaseBase_contDiff (negative : Bool) : ContDiff ℝ ∞ (phaseBase negative) := by
  unfold phaseBase smoothstep
  fun_prop

theorem normalAngle_contDiff (negative : Bool) :
    ContDiff ℝ ∞ (fun p : Coordinates => BoundaryPeriodicFamily.normalAngle negative p.1 p.2.1 p.2.2) := by
  unfold BoundaryPeriodicFamily.normalAngle smoothstep
  fun_prop

theorem outside_derivative_kernel (negative : Bool) (p v : Coordinates)
    (ht : p.1 ∈ Icc 0 1) (hu : |p.2.1| ≤ BoundaryPeriodicLocal.gap/2)
    (hz : fderiv ℝ (outsidePhysical negative) p v = 0) : v = 0 := by
  have hg : DifferentiableAt ℝ planarMap (planarProjection p) :=
    contDiff_gamma.differentiable (by simp) _
  have hbase : DifferentiableAt ℝ (fun x : Coordinates => gamma x.1 x.2.1) p :=
    hg.comp p planarProjection.differentiableAt
  have ha := (normalAngle_contDiff negative).differentiable (by simp) p
  have hr : DifferentiableAt ℝ (fun _ : Coordinates => normalRadius) p := differentiableAt_const _
  have hphase := (contDiff_phase (normalAngle_contDiff negative)).differentiable (by simp) p
  have hnormal : DifferentiableAt ℝ (fun x : Coordinates => normalRadius •
      (Circle.exp (BoundaryPeriodicFamily.normalAngle negative x.1 x.2.1 x.2.2) : Plane)) p := by
    simpa only [Pi.smul_def'] using hr.smul hphase
  change fderiv ℝ (fun x : Coordinates => (gamma x.1 x.2.1,
    normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative x.1 x.2.1 x.2.2) : Plane))) p v = 0 at hz
  rw [hbase.fderiv_prodMk hnormal] at hz
  have hfirst := congrArg Prod.fst hz
  have hsecond := congrArg Prod.snd hz
  change fderiv ℝ (planarMap ∘ planarProjection) p v = 0 at hfirst
  rw [fderiv_comp p hg planarProjection.differentiableAt, planarProjection.fderiv] at hfirst
  have hpr : planarProjection v = 0 := by
    apply stripDerivative_injective ht hu
    rw [map_zero]
    exact hfirst
  have hangle := (radial_phase_kernel hr ha (by norm_num : normalRadius ≠ 0) hsecond).2
  have hb := (phaseBase_contDiff negative).differentiable (by simp) (planarProjection p)
  let last : Coordinates →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hd := (hb.hasFDerivAt.comp p planarProjection.hasFDerivAt).add (last.hasFDerivAt (x := p))
  simp only [Pi.add_def,Function.comp_def] at hd
  change fderiv ℝ (fun x => phaseBase negative (planarProjection x) + last x) p v = 0 at hangle
  rw [hd.fderiv] at hangle
  simp only [add_apply,ContinuousLinearMap.comp_apply,hpr,map_zero,zero_add] at hangle
  have hv1 : v.1 = 0 := congrArg (fun x : PlanarSource => x.1) hpr
  have hv2 : v.2.1 = 0 := congrArg (fun x : PlanarSource => x.2) hpr
  have hv3 : v.2.2 = 0 := hangle
  exact Prod.ext hv1 (Prod.ext hv2 hv3)

/-- Full original outside branch rank, including both seam endpoints. -/
theorem outsideStripImmersionTarget_holds : outsideStripImmersionTarget := by
  intro negative p ht hu x y hxy
  apply sub_eq_zero.mp
  apply outside_derivative_kernel negative p (x-y) ht hu
  rw [map_sub,hxy,sub_self]

/-- Consumes the actual pre-existing transverse interval: no radius is changed. -/
theorem original_outside_immersion (negative : Bool) (t : unitInterval)
    (q : BoundaryPeriodicFamily.Transverse) :
    Function.Injective (fderiv ℝ (outsidePhysical negative) ((t:ℝ),(q.1:ℝ),q.2)) := by
  apply outsideStripImmersionTarget_holds negative _ t.2
  exact (abs_lt.mpr q.1.2).le.trans (min_le_left _ _)

end Poincare4D.ActualOutsideStripImmersion
