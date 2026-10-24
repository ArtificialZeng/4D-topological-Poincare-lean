import ClosedSeamHalfspaceTarget
import ClosedNormalSeam
import OutsideSheetRank


/-!
# CL-ACTUAL-CLOSED-SEAM-HALFSPACE-PS: proof

Standard half-space boundary charts on the original closed ports with normal norm `r`. These lie INSIDE my full
closed-normal seam (`977e69632`); its source is not shrunk.

- **Chart.** `chartPoint c` is factored through canonical pieces: root's parameter pattern (`parameters`), then the
  canonical `PlumbingCorner.radialWindow` (an open embedding), then the subtype/product homeomorphism
  `sourceProduct : band × closedBall 0 r ≃ₜ ClosedSource`. No openness or chart is assumed.
- **Finite.** `halfspaceChart = finiteClosedSeamMap ∘ chartPoint` is an open embedding into the SAME quotient
  (`isOpenEmbedding_finiteClosedSeamMap`). Its boundary is `h = 0`, since `finite_mem_boundary_iff` and
  `‖w‖ = r − h`.
- **Ports.** For `‖p.2‖ = r` take `c = arg p.2`, `h = θ = 0`, `z = p.1`; then `w = p.2` by
  `Complex.norm_mul_exp_arg_mul_I`. The chart point IS `portPoint p`, and `finite_port` gives both original
  inclusions.
- **Readouts.** The low piece uses `finite_low` + `tubeMap_realization`; the high piece uses `finite_high` +
  `finite_high_coordinates`.
- **Rank.** The branches are `localChange ∘ physical 0 false c` and `physical 0 false c + (center a, 0)`, with root's
  `ActualFiniteOutsideSheetPS.physical` (`seamPair = physical 0 false`, by rfl). Smoothness is root's
  `physical_contDiff`. Injectivity is root's GLOBAL `physical_derivative_kernel`, needing only `r − h ≠ 0`, through
  `ContinuousLinearEquiv.comp_fderiv` / `fderiv_add_const`. The polar derivative is not re-derived.

NOT claimed: global differentiability of the quotient, Stage PS transitions, framing, DET.
-/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualClosedSeamHalfspaceProof
open Set Metric Topology Function
open scoped ContDiff
open GlobalSelfPlumbing (Plane normalRadius portRadius Ambient Torus LocalPatch localPorts)
open ActualFiniteOutsideSheetPS (E H raw)
open PlumbingCorner BoundaryPhaseCoordinates
open ActualClosedSeamHalfspaceNext

section Chart

/-- The open seam band of base coordinates. -/
def band : Set ℂ := {z | portRadius - GlobalPlumbingSeam.width < ‖z‖ ∧ ‖z‖ < portRadius + GlobalPlumbingSeam.width}

theorem isOpen_band : IsOpen band :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem isOpen_domain : IsOpen domain :=
  (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
    ((isOpen_Ioo.preimage continuous_snd.fst).inter
      (isOpen_band.preimage (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd.snd)))

abbrev Source := (Deficit (normalRadius / 2) × AngleWindow) × band

/-- Root's parameter homeomorphism pattern, on the seam band. -/
def parameters : domain ≃ₜ Source where
  toFun p := ((⟨p.val.1.val, p.val.1.property, p.property.1⟩, ⟨p.val.2.1, p.property.2.1⟩),
    ⟨Complex.equivRealProdCLM.symm p.val.2.2, p.property.2.2⟩)
  invFun p := ⟨(⟨p.1.1.val, p.1.1.property.1⟩, (p.1.2.val, Complex.equivRealProdCLM p.2.val)),
    p.1.1.property.2, p.1.2.property, by
      simp only [Complex.equivRealProdCLM.symm_apply_apply]
      exact p.2.property⟩
  left_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl (Prod.ext rfl (Complex.equivRealProdCLM.apply_symm_apply p.val.2.2))
  right_inv p := by
    exact Prod.ext rfl (Subtype.ext (Complex.equivRealProdCLM.symm_apply_apply p.2.val))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The closed-normal seam source is literally `band × closedBall 0 r` (subtype/product homeomorphism). -/
def sourceProduct : band × closedBall (0 : ℂ) normalRadius ≃ₜ ActualClosedNormalSeamNext.ClosedSource where
  toFun q := ⟨((q.1 : ℂ), (q.2 : ℂ)), q.1.2.1, q.1.2.2, mem_closedBall_zero_iff.mp q.2.2⟩
  invFun s := (⟨(s : Ambient).1, s.2.1, s.2.2.1⟩, ⟨(s : Ambient).2, mem_closedBall_zero_iff.mpr s.2.2.2⟩)
  left_inv q := rfl
  right_inv s := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart through canonical pieces: parameters, the canonical `radialWindow`, then the source product. -/
def chartFactor (c : ℝ) : domain → ActualClosedNormalSeamNext.ClosedSource :=
  sourceProduct ∘ Prod.map id (radialWindow normalRadius (normalRadius / 2) (by norm_num) c) ∘
    Prod.swap ∘ parameters

theorem isOpenEmbedding_chartFactor (c : ℝ) : IsOpenEmbedding (chartFactor c) :=
  sourceProduct.isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap (isOpenEmbedding_radialWindow normalRadius (normalRadius / 2) (by norm_num) c)).comp
      ((Homeomorph.prodComm _ _).isOpenEmbedding.comp parameters.isOpenEmbedding))

theorem chartPoint_eq_factor (c : ℝ) : chartPoint c = chartFactor c := by
  funext d
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change wOf c d.val = ((normalRadius - d.val.1.val) • (phaseWindow c ⟨d.val.2.1, d.property.2.1⟩ : ℂ))
  rw [phaseWindow_coe]
  rfl

theorem isOpenEmbedding_chartPoint (c : ℝ) : IsOpenEmbedding (chartPoint c) := by
  rw [chartPoint_eq_factor]
  exact isOpenEmbedding_chartFactor c

theorem seamPair_eq_physical (c : ℝ) (x : E) : seamPair c x = ActualFiniteOutsideSheetPS.physical 0 false c x := rfl

theorem chartPoint_coe (c : ℝ) (d : domain) :
    ((chartPoint c d : ActualClosedNormalSeamNext.ClosedSource) : Ambient) = seamPair c (raw d.val) := rfl

theorem radius_pos (d : domain) : 0 < normalRadius - d.val.1.val := by
  have h := d.property.1
  norm_num [normalRadius] at *
  linarith

theorem norm_wOf (c : ℝ) (d : domain) : ‖wOf c d.val‖ = normalRadius - d.val.1.val := by
  change ‖(normalRadius - d.val.1.val) • (Circle.exp (c + d.val.2.1) : ℂ)‖ = _
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos (radius_pos d)]

end Chart

section Finite
variable {n : ℕ} (sign : Fin n → Bool) (a : FiniteKinkPorts.Label n)

theorem isOpenEmbedding_halfspaceChart (c : ℝ) : IsOpenEmbedding (halfspaceChart sign a c) :=
  (ActualClosedNormalSeamProof.isOpenEmbedding_finiteClosedSeamMap sign a).comp (isOpenEmbedding_chartPoint c)

theorem halfspaceChart_mem_boundary_iff (c : ℝ) (d : domain) :
    halfspaceChart sign a c d ∈ FiniteKinkBoundary.boundarySet sign ↔ d.val.1.val = 0 := by
  change ActualClosedNormalSeamNext.finiteClosedSeamMap sign a (chartPoint c d) ∈ _ ↔ _
  rw [ActualClosedNormalSeamProof.finite_mem_boundary_iff]
  change ‖wOf c d.val‖ = normalRadius ↔ _
  rw [norm_wOf]
  constructor <;> intro h <;> linarith

/-- Every original rim port is hit at height = angle = 0, with its own `z` and `w`. -/
theorem port_hit (p : Torus) (hp : ‖(p.2 : ℂ)‖ = normalRadius) :
    ∃ (c : ℝ) (d : domain),
      d.val.1.val = 0 ∧ d.val.2.1 = 0 ∧ zOf d.val = (p.1 : ℂ) ∧ wOf c d.val = (p.2 : ℂ) ∧
      halfspaceChart sign a c d = FiniteKinkPlumbing.localInclusion sign a.1 (localPorts (sign a.1) (a.2, p)) ∧
      halfspaceChart sign a c d = FiniteKinkPlumbing.outsideInclusion sign (FiniteKinkPorts.outsidePort ⟨a, p⟩) := by
  have hz : ‖(p.1 : ℂ)‖ = portRadius := mem_sphere_zero_iff_norm.mp p.1.2
  have hmem : ((⟨0, mem_Ici.mpr le_rfl⟩, (0, Complex.equivRealProdCLM (p.1 : ℂ))) : H) ∈ domain := by
    refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
    · show (0:ℝ) < normalRadius / 2
      norm_num [normalRadius]
    · show -Real.pi < 0
      linarith [Real.pi_pos]
    · show (0:ℝ) < Real.pi
      exact Real.pi_pos
    · show portRadius - GlobalPlumbingSeam.width <
        ‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (p.1 : ℂ))‖
      rw [Complex.equivRealProdCLM.symm_apply_apply, hz]
      norm_num [portRadius, GlobalPlumbingSeam.width]
    · show ‖Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (p.1 : ℂ))‖ <
        portRadius + GlobalPlumbingSeam.width
      rw [Complex.equivRealProdCLM.symm_apply_apply, hz]
      norm_num [portRadius, GlobalPlumbingSeam.width]
  let d : domain := ⟨_, hmem⟩
  have hzd : zOf d.val = (p.1 : ℂ) := Complex.equivRealProdCLM.symm_apply_apply _
  have hwd : wOf (Complex.arg (p.2 : ℂ)) d.val = (p.2 : ℂ) := by
    change (normalRadius - 0) • (Circle.exp (Complex.arg (p.2 : ℂ) + 0) : ℂ) = _
    rw [sub_zero, add_zero, Circle.coe_exp, Complex.real_smul]
    have he := Complex.norm_mul_exp_arg_mul_I (p.2 : ℂ)
    rw [hp] at he
    exact he
  have hpt : chartPoint (Complex.arg (p.2 : ℂ)) d = ActualClosedNormalSeamProof.portPoint p :=
    Subtype.ext (Prod.ext hzd hwd)
  obtain ⟨hl, ho⟩ := ActualClosedNormalSeamProof.finite_port sign a p
  refine ⟨Complex.arg (p.2 : ℂ), d, rfl, rfl, hzd, hwd, ?_, ?_⟩
  · change ActualClosedNormalSeamNext.finiteClosedSeamMap sign a (chartPoint _ d) = _
    rw [hpt]; exact hl
  · change ActualClosedNormalSeamNext.finiteClosedSeamMap sign a (chartPoint _ d) = _
    rw [hpt]; exact ho

theorem low_readout (c : ℝ) (d : domain) (h : ‖zOf d.val‖ ≤ portRadius) :
    ∃ q : LocalPatch (sign a.1),
      halfspaceChart sign a c d = FiniteKinkPlumbing.localInclusion sign a.1 q ∧
      KinkyPlumbing.closedRealization (sign a.1) (by norm_num : normalRadius ≤ portRadius) q =
        lowPhysical sign a c (raw d.val) := by
  let pl : ActualClosedNormalSeamNext.lowPiece := ⟨chartPoint c d, h⟩
  refine ⟨GlobalPlumbingSeam.tubeMap (sign a.1) a.2 (ActualClosedNormalSeamNext.lowTube pl),
    ActualClosedNormalSeamProof.finite_low sign a pl, ?_⟩
  rw [GlobalPlumbingSeam.tubeMap_realization]
  rfl

theorem high_readout (c : ℝ) (d : domain) (h : portRadius ≤ ‖zOf d.val‖) :
    ∃ r : FiniteKinkPorts.Outside n,
      halfspaceChart sign a c d = FiniteKinkPlumbing.outsideInclusion sign r ∧
      ((r.1 : ℂ), (r.2 : ℂ)) = highPhysical a c (raw d.val) := by
  let ph : ActualClosedNormalSeamNext.highPiece := ⟨chartPoint c d, h⟩
  refine ⟨FiniteKinkGeneratorTubes.translatedOutside a.1 (ActualClosedNormalSeamNext.highCorridor a.2 ph),
    ActualClosedNormalSeamProof.finite_high sign a ph, ?_⟩
  obtain ⟨h1, h2⟩ := ActualClosedNormalSeamProof.finite_high_coordinates a ph
  exact Prod.ext h1 h2

/-- The low branch is the canonical linear switch of root's sheet map. -/
theorem lowPhysical_eq (c : ℝ) :
    lowPhysical sign a c = PlumbingOrientationTransitions.localChange (sign a.1) a.2 ∘
      ActualFiniteOutsideSheetPS.physical 0 false c := by
  funext x
  rcases a with ⟨k, b⟩
  cases b <;> rfl

/-- The high branch is root's sheet map plus the finite port centre. -/
theorem highPhysical_eq (c : ℝ) :
    highPhysical a c = fun x => ActualFiniteOutsideSheetPS.physical 0 false c x + (FiniteKinkPorts.center a, 0) := by
  funext x
  exact Prod.ext (add_comm _ _) (add_zero _).symm

theorem physical_injective (c : ℝ) (d : domain) :
    Injective (fderiv ℝ (ActualFiniteOutsideSheetPS.physical 0 false c) (raw d.val)) := by
  intro x y hxy
  apply sub_eq_zero.mp
  apply ActualFiniteOutsideSheetPS.physical_derivative_kernel 0 false c (raw d.val) (x - y) (ne_of_gt (radius_pos d))
  rw [map_sub, hxy, sub_self]

theorem contDiff_lowPhysical (c : ℝ) : ContDiff ℝ ∞ (lowPhysical sign a c) := by
  rw [lowPhysical_eq]
  exact (PlumbingOrientationTransitions.localChange (sign a.1) a.2).contDiff.comp
    (ActualFiniteOutsideSheetPS.physical_contDiff 0 false c)

theorem contDiff_highPhysical (c : ℝ) : ContDiff ℝ ∞ (highPhysical a c) := by
  rw [highPhysical_eq]
  exact (ActualFiniteOutsideSheetPS.physical_contDiff 0 false c).add contDiff_const

theorem injective_fderiv_lowPhysical (c : ℝ) (d : domain) :
    Injective (fderiv ℝ (lowPhysical sign a c) (raw d.val)) := by
  rw [lowPhysical_eq, ContinuousLinearEquiv.comp_fderiv]
  exact (PlumbingOrientationTransitions.localChange (sign a.1) a.2).injective.comp (physical_injective c d)

theorem injective_fderiv_highPhysical (c : ℝ) (d : domain) :
    Injective (fderiv ℝ (highPhysical a c) (raw d.val)) := by
  rw [highPhysical_eq, fderiv_add_const]
  exact physical_injective c d

end Finite

/-- **The frozen target.** -/
theorem closedSeamHalfspaceTarget_holds : closedSeamHalfspaceTarget :=
  ⟨seamPair_eq_physical, isOpen_domain, fun c => ⟨isOpenEmbedding_chartPoint c, chartPoint_coe c⟩,
    fun _ sign a c => ⟨isOpenEmbedding_halfspaceChart sign a c, halfspaceChart_mem_boundary_iff sign a c⟩,
    fun _ sign a p hp => port_hit sign a p hp,
    fun _ sign a c => ⟨low_readout sign a c, high_readout sign a c, contDiff_lowPhysical sign a c,
      contDiff_highPhysical a c,
      fun d => ⟨injective_fderiv_lowPhysical sign a c d, injective_fderiv_highPhysical a c d⟩⟩⟩

end Poincare4D.ActualClosedSeamHalfspaceProof

#print axioms Poincare4D.ActualClosedSeamHalfspaceProof.closedSeamHalfspaceTarget_holds
