import A9XMeridianBand
import A9XRimRank

noncomputable section
set_option autoImplicit false
open Set Metric Topology
open scoped ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def angularInterval : Set ℝ := Ioo (-(Real.pi / 2)) (Real.pi / 2)

private def rightArc : Set Circle := {u | 0 < (u : ℂ).re}

private def angleChartZero : OpenPartialHomeomorph ℝ Circle where
  toFun := Circle.exp
  invFun := fun u => Complex.arg (u : ℂ)
  source := angularInterval
  target := rightArc
  map_source' := by
    intro θ hθ
    change 0 < (Circle.exp θ : ℂ).re
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    exact Real.cos_pos_of_mem_Ioo hθ
  map_target' := by
    intro u hu
    exact abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  left_inv' := by
    intro θ hθ
    exact Circle.arg_exp (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.pi_pos])
  right_inv' u _ := Circle.exp_arg u
  open_source := isOpen_Ioo
  open_target := isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  continuousOn_toFun := Circle.exp.continuous.continuousOn
  continuousOn_invFun := by
    intro u hu
    exact ((Complex.continuousAt_arg (Or.inl hu)).comp continuous_subtype_val.continuousAt).continuousWithinAt

private def angleChart (θ₀ : ℝ) : OpenPartialHomeomorph ℝ S1 :=
  angleChartZero.transHomeomorph (Homeomorph.mulLeft (Circle.exp θ₀))

private theorem angleChart_source (θ₀ : ℝ) : (angleChart θ₀).source = angularInterval := rfl

private theorem angleChart_apply (θ₀ θ : ℝ) : angleChart θ₀ θ = Circle.exp (θ₀ + θ) := by
  change Circle.exp θ₀ * Circle.exp θ = Circle.exp (θ₀ + θ)
  exact (Circle.exp_add θ₀ θ).symm

theorem signedRimDepth_open : IsOpen signedRimDepth := isOpen_lt continuous_abs continuous_const

private def depthOpens : TopologicalSpace.Opens ℝ := ⟨signedRimDepth,signedRimDepth_open⟩

private theorem depth_nonempty : Nonempty depthOpens :=
  ⟨⟨0,by change |(0 : ℝ)| < rimWindowWidth; norm_num [rimWindowWidth]⟩⟩

private def depthChart : OpenPartialHomeomorph ℝ signedRimDepth :=
  (depthOpens.openPartialHomeomorphSubtypeCoe depth_nonempty).symm

private theorem depthChart_source : depthChart.source = signedRimDepth := by
  rw [depthChart,OpenPartialHomeomorph.symm_source,
    TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_target]
  rfl

private theorem depthChart_apply {s : ℝ} (hs : s ∈ signedRimDepth) :
    (depthChart s).val = s := by
  let p : depthOpens := ⟨s,hs⟩
  have h := (depthOpens.openPartialHomeomorphSubtypeCoe depth_nonempty).left_inv
    (x := p) (by simp)
  exact congrArg Subtype.val h

private def rimOpens (b : Bool) : TopologicalSpace.Opens CylinderSphere :=
  ⟨rimSourceOpen b,isOpen_rimSourceOpen b⟩

private theorem rimOpens_nonempty (b : Bool) : Nonempty (rimOpens b) :=
  ⟨rimSourceHomeomorph b (1,Classical.choice depth_nonempty)⟩

private def rimIn (b : Bool) : OpenPartialHomeomorph (rimSourceOpen b) CylinderSphere :=
  (rimOpens b).openPartialHomeomorphSubtypeCoe (rimOpens_nonempty b)

/-- Open coordinates in the literal CylinderSphere. Their inverse angular
parametrizations are the same signed meridians used in the repair. -/
def angularRimChart (b : Bool) (θ₀ : ℝ) : OpenPartialHomeomorph (ℝ × ℝ) CylinderSphere :=
  (((angleChart θ₀).prod depthChart).transHomeomorph (rimSourceHomeomorph b)).trans (rimIn b)

theorem angularRimChart_source (b : Bool) (θ₀ : ℝ) :
    (angularRimChart b θ₀).source = angularInterval ×ˢ signedRimDepth := by
  have hr : (rimIn b).source = (Set.univ : Set (rimSourceOpen b)) := rfl
  rw [angularRimChart,OpenPartialHomeomorph.trans_source,hr,preimage_univ,inter_univ]
  change (angleChart θ₀).source ×ˢ depthChart.source = _
  rw [angleChart_source,depthChart_source]

theorem angularRimChart_apply (b : Bool) (θ₀ : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ angularInterval ×ˢ signedRimDepth) :
    angularRimChart b θ₀ q = compressionMeridian (Circle.exp (θ₀ + q.1)) b q.2 := by
  change (rimSourceHomeomorph b (angleChart θ₀ q.1,depthChart q.2)).val = _
  rw [rimSourceHomeomorph_apply,angleChart_apply,depthChart_apply hq.2]

theorem angularRimChart_center (b : Bool) (θ₀ : ℝ) {s : ℝ} (hs : |s| < rimWindowWidth) :
    (0,s) ∈ (angularRimChart b θ₀).source ∧
      angularRimChart b θ₀ (0,s) = compressionMeridian (Circle.exp θ₀) b s := by
  have h : ((0 : ℝ),s) ∈ angularInterval ×ˢ signedRimDepth :=
    ⟨⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩,hs⟩
  exact ⟨angularRimChart_source b θ₀ ▸ h, by rw [angularRimChart_apply b θ₀ h]; simp⟩

/-- A witnessed rim read in genuine open source coordinates. The target
coordinates are in the relative strip, where the marked rim is allowed. -/
theorem markedCompression_rim_openChart {Q : LevelTree} {S : SmoothStage Q 2}
    {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {a : PortIndex Q 1}
    (P : MarkedOneSidedCompression S R a) (b : Bool) (θ₀ : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ (angularRimChart b θ₀).source) :
    let F := fun p : ℝ × ℝ => rimModel R a b (θ₀ + p.1,p.2)
    (∃ x : row3InwardStrip, x.val = F q ∧ P.sphere (angularRimChart b θ₀ q) = row3InwardStripMap Q a x) ∧
    ContDiffAt ℝ ∞ F q ∧ Function.Injective (fderiv ℝ F q) := by
  have h : q ∈ angularInterval ×ˢ signedRimDepth := angularRimChart_source b θ₀ ▸ hq
  let shift (p : ℝ × ℝ) := (θ₀,0) + p
  let v := (θ₀ + q.1,q.2)
  have hv : shift q = v := Prod.ext rfl (zero_add _)
  have hf : (fun p : ℝ × ℝ => rimModel R a b (θ₀ + p.1,p.2)) = rimModel R a b ∘ shift := by
    funext p
    apply congrArg (rimModel R a b)
    change (θ₀ + p.1,p.2) = (θ₀,0) + p
    exact Prod.ext rfl (zero_add p.2).symm
  have hs : ContDiffAt ℝ ∞ shift q := (contDiff_const.add contDiff_id).contDiffAt
  have hder : HasFDerivAt shift (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
    (hasFDerivAt_id q).const_add _
  have hP := P.rim_regular b v h.2
  rw [hf]
  refine ⟨?_,(hv.symm ▸ hP.1).comp q hs,?_⟩
  · rw [angularRimChart_apply b θ₀ h]
    simpa only [Function.comp_apply,hv] using P.rim_read b (θ₀ + q.1) q.2 h.2
  · have hp : ContDiffAt ℝ ∞ (rimModel R a b) (shift q) := hv.symm ▸ hP.1
    rw [((hp.differentiableAt (by simp)).hasFDerivAt.comp q hder).fderiv,hv]
    exact hP.2

end Poincare4D.A9X
