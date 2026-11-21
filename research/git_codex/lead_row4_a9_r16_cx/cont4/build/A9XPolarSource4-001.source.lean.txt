import A9XNegativeBendChart4

noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open DifferentialGeometry.Topology (loopCircle)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)

private abbrev generatorWidth : ℝ := rightParameter true - leftParameter true

def leftBendSlope : ℝ := Real.pi / generatorWidth
def leftBendAngleOffset : ℝ := leftBendSlope * gap

def polarCoreSource (r α β : ℝ) (p : ℝ × ℝ) : Plane :=
  (r / p.1) • (Circle.exp (α + β*p.2) : ℂ)

theorem leftBendSlope_pos : 0 < leftBendSlope :=
  div_pos Real.pi_pos (sub_pos.mpr (generatorParameter_width true))

private theorem radius_mark_apply (n : ℕ) (q : ℝ) :
    ((FiniteOuterCoordinates.circleCoordinate n).symm (q : loopCircle)).val =
      FiniteKinkPorts.outerRadius n • (Circle.exp (2*Real.pi*q) : ℂ) := by
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk]
  have h : 2 * Real.pi / 1 * q = 2 * Real.pi * q := by ring
  first | rw [h] | rfl | congr 2 <;> ring_nf

theorem leftBendSourcePoint_polar {Q : LevelTree} (a : PortIndex Q 1)
    (u : unitInterval) (s : LeftBendParameter) :
    bendSourcePoint (leftBendMark a s) u =
      polarCoreSource (FiniteKinkPorts.outerRadius (childCount Q 1 a))
        leftBendAngleOffset leftBendSlope (u.val,s.val) := by
  unfold bendSourcePoint polarCoreSource
  rw [leftBendMark_read]
  change u.val⁻¹ •
    ((FiniteOuterCoordinates.circleCoordinate _).symm ((↑((leftBendTime s).val/2)) : loopCircle)).val = _
  rw [radius_mark_apply,smul_smul]
  have h : 2*Real.pi*((leftBendTime s).val/2) = leftBendAngleOffset+leftBendSlope*s.val := by
    change 2*Real.pi*((Real.pi/2+s.val-leftParameter true)/generatorWidth/2) =
      leftBendAngleOffset+leftBendSlope*s.val
    rw [show leftParameter true = Real.pi/2-gap from rfl]
    unfold leftBendAngleOffset leftBendSlope
    ring
  rw [h,show FiniteKinkPorts.outerRadius (childCount Q 1 a) / u.val =
    u.val⁻¹ * FiniteKinkPorts.outerRadius (childCount Q 1 a) from div_eq_inv_mul _ _]

theorem rightBendSourcePoint_polar {Q : LevelTree} (a : PortIndex Q 1)
    (u : unitInterval) (s : LeftBendParameter) :
    bendSourcePoint (rightBendMark a s) u =
      polarCoreSource (FiniteKinkPorts.outerRadius (childCount Q 1 a))
        (Real.pi-leftBendAngleOffset) (-leftBendSlope) (u.val,s.val) := by
  unfold bendSourcePoint polarCoreSource
  rw [rightBendMark_read]
  change u.val⁻¹ •
    ((FiniteOuterCoordinates.circleCoordinate _).symm ((↑((rightBendTime s).val/2)) : loopCircle)).val = _
  rw [radius_mark_apply,smul_smul]
  have h : 2*Real.pi*((rightBendTime s).val/2) =
      (Real.pi-leftBendAngleOffset)+(-leftBendSlope)*s.val := by
    rw [rightBendTime_read]
    change 2*Real.pi*((1-(Real.pi/2+s.val-leftParameter true)/generatorWidth)/2) =
      (Real.pi-leftBendAngleOffset)+(-leftBendSlope)*s.val
    rw [show leftParameter true = Real.pi/2-gap from rfl]
    unfold leftBendAngleOffset leftBendSlope
    ring
  rw [h,show FiniteKinkPorts.outerRadius (childCount Q 1 a) / u.val =
    u.val⁻¹ * FiniteKinkPorts.outerRadius (childCount Q 1 a) from div_eq_inv_mul _ _]

/-- The source charts used by the rounded core are genuine local smooth
coordinates of the original parameter plane, with nonzero radial and
angular derivatives. -/
theorem polarCoreSource_regular (r α β : ℝ) (hr : 0 < r) (hβ : β ≠ 0)
    (p : ℝ × ℝ) (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (polarCoreSource r α β) p ∧
      Function.Bijective (fderiv ℝ (polarCoreSource r α β) p) := by
  let w := fun q : ℝ × ℝ =>
    ((Real.log r - Real.log q.1 : ℝ) : ℂ) + ((α+β*q.2 : ℝ) : ℂ)*Complex.I
  let F := Complex.exp ∘ w
  have he : polarCoreSource r α β =ᶠ[𝓝 p] F := by
    apply Filter.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_fst).mem_nhds hp)
    intro q hq
    change (r / q.1) • (Circle.exp (α+β*q.2) : ℂ) = (w q).exp
    change ((r / q.1 : ℝ) : ℂ) * Complex.exp (((α+β*q.2 : ℝ) : ℂ)*Complex.I) =
      Complex.exp (((Real.log r - Real.log q.1 : ℝ) : ℂ) + ((α+β*q.2 : ℝ) : ℂ)*Complex.I)
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_sub,Real.exp_log hr,Real.exp_log hq]
  have hlog := (Real.contDiffAt_log (n := ∞)).mpr hp.ne'
  have ha : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Real.log r - Real.log q.1) p :=
    contDiffAt_const.sub (hlog.comp p contDiffAt_fst)
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => α+β*q.2) p :=
    contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd)
  have hc : ContDiffAt ℝ ∞ w p :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp p ha).add
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp p hb).mul contDiffAt_const)
  refine ⟨hc.cexp.congr_of_eventuallyEq he,?_⟩
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA : HasFDerivAt (fun q : ℝ × ℝ => q.1) A p := A.hasFDerivAt
  have hB : HasFDerivAt (fun q : ℝ × ℝ => q.2) B p := B.hasFDerivAt
  have hda : HasFDerivAt (fun q : ℝ × ℝ => Real.log r - Real.log q.1) (-(p.1⁻¹ • A)) p :=
    ((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt p hA).const_sub _
  have hdb : HasFDerivAt (fun q : ℝ × ℝ => α+β*q.2) (β • B) p :=
    (hB.const_mul β).const_add α
  have hdw := (Complex.ofRealCLM.hasFDerivAt.comp p hda).add
    ((Complex.ofRealCLM.hasFDerivAt.comp p hdb).mul_const Complex.I)
  have hd := (Complex.hasDerivAt_exp (w p)).comp_hasFDerivAt p hdw
  rw [he.fderiv_eq,hd.fderiv]
  have hinj : Function.Injective
      (fderiv ℝ F p) := by
    rw [hd.fderiv]
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change (w p).exp * (((-(p.1⁻¹ * v.1) : ℝ) : ℂ) + Complex.I*((β*v.2 : ℝ) : ℂ)) = 0 at hv
    have hzero := (mul_eq_zero.mp hv).resolve_left (Complex.exp_ne_zero _)
    have h₁ := congrArg Complex.re hzero
    have h₂ := congrArg Complex.im hzero
    simp [Complex.add_re,Complex.mul_re] at h₁
    simp [Complex.add_im,Complex.mul_im] at h₂
    exact Prod.ext (h₁.resolve_left hp.ne') (h₂.resolve_left hβ)
  have hfin : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    rw [Module.finrank_prod,Complex.finrank_real_complex]
    simp
  rw [← hd.fderiv]
  exact ⟨hinj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj⟩

end Poincare4D.A9X
