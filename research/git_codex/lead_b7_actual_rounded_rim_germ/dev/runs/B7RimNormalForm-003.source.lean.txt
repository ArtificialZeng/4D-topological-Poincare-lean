import SSRimCompat
import SSLeafCrossing

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.B7RimGerm

open GlobalSelfPlumbing (Ambient)
open InteriorHalfSpace (E4)
open GlobalPlumbingInteriorAtlas (ambientEquiv)
open ThreeStageSmoothAtlas (expMap logMap contDiff_expMap contDiffOn_logMap expMap_zero)
open SmoothStageLead (argNear)
open SSRimCharts (polar norm_polar polar_argNear polar_rotate polar_reconstruct polar_mem_slitPlane)

def multiplier (c : ℝ) : ℂ := -(c : ℂ) * (Circle.exp (Real.pi / 6) : ℂ)

theorem multiplier_ne_zero {c : ℝ} (hc : c ≠ 0) : multiplier c ≠ 0 := by
  simp [multiplier, hc]

def normal (w : E4) : ℂ := (w 0 : ℂ) + (w 2 : ℂ) * Complex.I
def Y (c : ℝ) (z : ℂ) : ℂ := multiplier c * z
def invY (c : ℝ) (z : ℂ) : ℂ := (multiplier c)⁻¹ * z

theorem invY_Y {c : ℝ} (hc : c ≠ 0) (z : ℂ) : invY c (Y c z) = z := by
  rw [invY, Y, ← mul_assoc, inv_mul_cancel₀ (multiplier_ne_zero hc), one_mul]

theorem Y_invY {c : ℝ} (hc : c ≠ 0) (z : ℂ) : Y c (invY c z) = z := by
  rw [invY, Y, ← mul_assoc, mul_inv_cancel₀ (multiplier_ne_zero hc), one_mul]

def targetRadius (r c : ℝ) (w : E4) : ℝ := r + (Y c (normal w)).re

/-- The full-model extension uses the original real phase and angular lifts. -/
def forward (r c : ℝ) (w : E4) : Ambient :=
  ((w 1 : ℂ) + ((Y c (normal w)).im : ℂ) * Complex.I, polar (targetRadius r c w) (w 3))

def radialDepth (r : ℝ) (q : Ambient) : ℂ :=
  ((‖q.2‖ - r : ℝ) : ℂ) + (q.1.im : ℂ) * Complex.I

def defining (r c : ℝ) (q : Ambient) : ℝ := (invY c (radialDepth r q)).re

def inverse (r c θ : ℝ) (q : Ambient) : E4 :=
  !₂[defining r c q, q.1.re, (invY c (radialDepth r q)).im, argNear θ q.2]

def polarSource (r c θ : ℝ) : Set E4 :=
  {w | 0 < targetRadius r c w ∧ |w 3 - θ| < Real.pi}

def polarTarget (θ : ℝ) : Set Ambient :=
  {q | q.2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane}

theorem forward_phase (r c : ℝ) (w : E4) : (forward r c w).1.re = w 1 := by simp [forward]
theorem forward_depth (r c : ℝ) (w : E4) :
    (forward r c w).1.im = (Y c (normal w)).im := by simp [forward]

theorem radialDepth_forward (r c : ℝ) {w : E4} (hw : 0 ≤ targetRadius r c w) :
    radialDepth r (forward r c w) = Y c (normal w) := by
  unfold radialDepth
  rw [show ‖(forward r c w).2‖ = targetRadius r c w from norm_polar hw _,
    forward_depth]
  simp only [targetRadius, add_sub_cancel_left, Complex.re_add_im]

theorem defining_forward {r c : ℝ} (hc : c ≠ 0) {w : E4} (hw : 0 ≤ targetRadius r c w) :
    defining r c (forward r c w) = w 0 := by
  rw [defining, radialDepth_forward r c hw, invY_Y hc]
  simp [normal]

theorem inverse_forward {r c θ : ℝ} (hc : c ≠ 0) {w : E4} (hw : w ∈ polarSource r c θ) :
    inverse r c θ (forward r c w) = w := by
  rw [inverse, defining_forward hc hw.1.le, forward_phase, radialDepth_forward r c hw.1.le, invY_Y hc]
  have harg : argNear θ (forward r c w).2 = w 3 := polar_argNear hw.1 hw.2
  rw [harg]
  ext i
  fin_cases i <;> simp [normal]

theorem normal_inverse (r c θ : ℝ) (q : Ambient) :
    normal (inverse r c θ q) = invY c (radialDepth r q) := by
  unfold normal inverse defining
  exact Complex.re_add_im _

theorem forward_inverse {r c : ℝ} (hc : c ≠ 0) (θ : ℝ) (q : Ambient) :
    forward r c (inverse r c θ q) = q := by
  unfold forward targetRadius
  rw [normal_inverse, Y_invY hc]
  apply Prod.ext
  · change (q.1.re : ℂ) + (((radialDepth r q).im : ℝ) : ℂ) * Complex.I = q.1
    simp [radialDepth, Complex.re_add_im]
  · change polar (r + (radialDepth r q).re) (argNear θ q.2) = q.2
    rw [show r + (radialDepth r q).re = ‖q.2‖ by simp [radialDepth]]
    exact polar_reconstruct θ q.2

private theorem radialDepth_contDiffAt (r : ℝ) {q : Ambient} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (radialDepth r) q := by
  have hn : ContDiffAt ℝ ∞ (fun q : Ambient => ‖q.2‖) q :=
    (contDiffAt_norm ℝ hq).comp q contDiffAt_snd
  have hi : ContDiffAt ℝ ∞ (fun q : Ambient => q.1.im) q :=
    Complex.imCLM.contDiff.contDiffAt.comp q (f := Prod.fst) contDiffAt_fst
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q (hn.sub contDiffAt_const)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp q hi).mul contDiffAt_const)

theorem defining_contDiffAt (r c : ℝ) {q : Ambient} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (defining r c) q :=
  Complex.reCLM.contDiff.contDiffAt.comp q (f := fun p => invY c (radialDepth r p))
    (contDiffAt_const.mul (radialDepth_contDiffAt r hq))

theorem forward_contDiff (r c : ℝ) : ContDiff ℝ ∞ (forward r c) := by
  have hproj (i : Fin 4) : ContDiff ℝ ∞ (fun w : E4 => w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hcoe (i : Fin 4) : ContDiff ℝ ∞ (fun w : E4 => (w i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hproj i)
  have hy : ContDiff ℝ ∞ (fun w => Y c (normal w)) :=
    contDiff_const.mul ((hcoe 0).add ((hcoe 2).mul contDiff_const))
  have hr : ContDiff ℝ ∞ (targetRadius r c) := contDiff_const.add (Complex.reCLM.contDiff.comp hy)
  have hi : ContDiff ℝ ∞ (fun w => (Y c (normal w)).im) := Complex.imCLM.contDiff.comp hy
  have hphase : ContDiff ℝ ∞ (fun w : E4 => (Circle.exp (w 3) : ℂ)) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((hcoe 3).mul contDiff_const)
  exact ((hcoe 1).add ((Complex.ofRealCLM.contDiff.comp hi).mul contDiff_const)).prodMk
    ((Complex.ofRealCLM.contDiff.comp hr).mul hphase)

theorem polarSource_open (r c θ : ℝ) : IsOpen (polarSource r c θ) := by
  have hr : Continuous (targetRadius r c) := by
    unfold targetRadius normal Y
    fun_prop
  have hband : Continuous (fun w : E4 => |w 3 - θ|) := by fun_prop
  exact (isOpen_lt continuous_const hr).inter (isOpen_lt hband continuous_const)

theorem polarTarget_open (θ : ℝ) : IsOpen (polarTarget θ) :=
  Complex.isOpen_slitPlane.preimage (by fun_prop)

theorem forward_mem_polarTarget {r c θ : ℝ} {w : E4} (hw : w ∈ polarSource r c θ) :
    forward r c w ∈ polarTarget θ := by
  change polar (targetRadius r c w) (w 3) * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane
  rw [polar_rotate]
  exact polar_mem_slitPlane hw.1 hw.2

theorem inverse_mem_polarSource {r c θ : ℝ} (hc : c ≠ 0) {q : Ambient} (hq : q ∈ polarTarget θ) :
    inverse r c θ q ∈ polarSource r c θ := by
  have hz : q.2 ≠ 0 := by
    intro h
    apply (Complex.mem_slitPlane_iff_arg.mp hq).2
    rw [h, zero_mul]
  constructor
  · unfold targetRadius
    rw [normal_inverse, Y_invY hc]
    simpa [radialDepth] using (norm_pos_iff.mpr hz)
  · change |argNear θ q.2 - θ| < Real.pi
    rw [show argNear θ q.2 - θ = Complex.arg (q.2 * (Circle.exp (-θ) : ℂ)) by simp [argNear]]
    exact abs_lt.mpr ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.mem_slitPlane_iff_arg.mp hq).1⟩

theorem inverse_contDiffAt (r c θ : ℝ) {q : Ambient} (hq : q ∈ polarTarget θ) :
    ContDiffAt ℝ ∞ (inverse r c θ) q := by
  have hz : q.2 ≠ 0 := by
    intro h
    apply (Complex.mem_slitPlane_iff_arg.mp hq).2
    rw [h, zero_mul]
  have hh := radialDepth_contDiffAt r hz
  apply (contDiffAt_piLp 2).mpr
  intro i
  fin_cases i
  · exact defining_contDiffAt r c hz
  · change ContDiffAt ℝ ∞ (fun q : Ambient => q.1.re) q
    exact Complex.reCLM.contDiff.contDiffAt.comp q (f := Prod.fst) contDiffAt_fst
  · change ContDiffAt ℝ ∞ (fun q : Ambient => (invY c (radialDepth r q)).im) q
    exact Complex.imCLM.contDiff.contDiffAt.comp q (f := fun p => invY c (radialDepth r p))
      (contDiffAt_const.mul hh)
  · exact (SSRimCompat.contDiffAt_argNear θ hq).comp q contDiffAt_snd

/-- An open full-model change of coordinates, restricted later to the actual half chart. -/
def polarChart (r c θ : ℝ) (hc : c ≠ 0) : OpenPartialHomeomorph E4 Ambient where
  toFun := forward r c
  invFun := inverse r c θ
  source := polarSource r c θ
  target := polarTarget θ
  map_source' := by intro w hw; exact forward_mem_polarTarget hw
  map_target' := by intro q hq; exact inverse_mem_polarSource hc hq
  left_inv' := by intro w hw; exact inverse_forward hc hw
  right_inv' := by intro q _; exact forward_inverse hc θ q
  open_source := polarSource_open r c θ
  open_target := polarTarget_open θ
  continuousOn_toFun := (forward_contDiff r c).continuous.continuousOn
  continuousOn_invFun := fun _ h => (inverse_contDiffAt r c θ h).continuousAt.continuousWithinAt

private theorem fderiv_leftInverse {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {g : F → E} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g (f x))
    (h : g ∘ f =ᶠ[𝓝 x] id) :
    (fderiv ℝ g (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E :=
  ((hg.hasFDerivAt.comp x hf.hasFDerivAt).congr_of_eventuallyEq h.symm).unique (hasFDerivAt_id x)

theorem forward_fderiv_injective {r c θ : ℝ} (hc : c ≠ 0) {w : E4} (hw : w ∈ polarSource r c θ) :
    Injective (fderiv ℝ (forward r c) w) := by
  have hLeft : inverse r c θ ∘ forward r c =ᶠ[𝓝 w] id := by
    filter_upwards [(polarSource_open r c θ).mem_nhds hw] with z hz
    exact inverse_forward hc hz
  have he := fderiv_leftInverse ((forward_contDiff r c).contDiffAt.differentiableAt (by simp))
    ((inverse_contDiffAt r c θ (forward_mem_polarTarget hw)).differentiableAt (by simp)) hLeft
  intro u v huv
  have h := congrArg (fderiv ℝ (inverse r c θ) (forward r c w)) huv
  change ((fderiv ℝ (inverse r c θ) (forward r c w)).comp (fderiv ℝ (forward r c) w)) u =
    ((fderiv ℝ (inverse r c θ) (forward r c w)).comp (fderiv ℝ (forward r c) w)) v at h
  simpa only [he, ContinuousLinearMap.id_apply] using h

theorem defining_regular {r c θ : ℝ} (hc : c ≠ 0) {w : E4} (hw : w ∈ polarSource r c θ) :
    fderiv ℝ (defining r c) (forward r c w) ≠ 0 := by
  have hf := (forward_contDiff r c).contDiffAt.differentiableAt (x := w) (by simp)
  have hz : (forward r c w).2 ≠ 0 := by
    apply norm_pos_iff.mp
    change 0 < ‖polar (targetRadius r c w) (w 3)‖
    rw [norm_polar hw.1.le]
    exact hw.1
  have hd := (defining_contDiffAt r c hz).differentiableAt (by simp)
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  have he : (fderiv ℝ (defining r c) (forward r c w)).comp (fderiv ℝ (forward r c) w) = L := by
    have hh : (fun w : E4 => w 0) =ᶠ[𝓝 w] defining r c ∘ forward r c :=
      by
        filter_upwards [(polarSource_open r c θ).mem_nhds hw] with z hz
        exact (defining_forward hc hz.1.le).symm
    exact ((hd.hasFDerivAt.comp w hf.hasFDerivAt).congr_of_eventuallyEq hh).unique L.hasFDerivAt
  intro h
  have hv := congrArg (fun p : E4 →L[ℝ] ℝ => p !₂[1,0,0,0]) he
  rw [h] at hv
  simp [L] at hv

/-- The ordinary Euclidean expression of the actual host half chart. -/
def hostCoordinates (r c : ℝ) (w : E4) : E4 := expMap (ambientEquiv (forward r c w))

theorem hostCoordinates_contDiff (r c : ℝ) : ContDiff ℝ ∞ (hostCoordinates r c) :=
  contDiff_expMap.comp (ambientEquiv.contDiff.comp (forward_contDiff r c))

theorem hostCoordinates_fderiv_injective {r c θ : ℝ} (hc : c ≠ 0)
    {w : E4} (hw : w ∈ polarSource r c θ) :
    Injective (fderiv ℝ (hostCoordinates r c) w) := by
  let g : E4 → E4 := fun z => inverse r c θ (ambientEquiv.symm (logMap z))
  have hpos : 0 < hostCoordinates r c w 0 := by
    rw [hostCoordinates, expMap_zero]
    exact Real.exp_pos _
  have hh : ContDiffAt ℝ ∞ logMap (hostCoordinates r c w) :=
    contDiffOn_logMap.contDiffAt ((isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous)).mem_nhds hpos)
  have hi : ContDiffAt ℝ ∞ g (hostCoordinates r c w) := by
    have hq : ambientEquiv.symm (logMap (hostCoordinates r c w)) = forward r c w := by
      rw [hostCoordinates, SmoothStageLead.AmbientPatch.logMap_expMap, ContinuousLinearEquiv.symm_apply_apply]
    have hk : ContDiffAt ℝ ∞ (fun z : E4 => ambientEquiv.symm (logMap z)) (hostCoordinates r c w) :=
      ambientEquiv.symm.contDiff.contDiffAt.comp (hostCoordinates r c w) (f := logMap) hh
    refine (inverse_contDiffAt r c θ (q := ambientEquiv.symm (logMap (hostCoordinates r c w))) ?_).comp
      (hostCoordinates r c w) (f := fun z => ambientEquiv.symm (logMap z)) hk
    exact hq ▸ forward_mem_polarTarget hw
  have hLeft : g ∘ hostCoordinates r c =ᶠ[𝓝 w] id := by
    filter_upwards [(polarSource_open r c θ).mem_nhds hw] with z hz
    change inverse r c θ (ambientEquiv.symm (logMap (expMap (ambientEquiv (forward r c z))))) = z
    rw [SmoothStageLead.AmbientPatch.logMap_expMap, ContinuousLinearEquiv.symm_apply_apply]
    exact inverse_forward hc hz
  have he := fderiv_leftInverse ((hostCoordinates_contDiff r c).contDiffAt.differentiableAt (by simp))
    (hi.differentiableAt (by simp)) hLeft
  intro u v huv
  have h := congrArg (fderiv ℝ g (hostCoordinates r c w)) huv
  change ((fderiv ℝ g (hostCoordinates r c w)).comp (fderiv ℝ (hostCoordinates r c) w)) u =
    ((fderiv ℝ g (hostCoordinates r c w)).comp (fderiv ℝ (hostCoordinates r c) w)) v at h
  simpa only [he, ContinuousLinearMap.id_apply] using h

end Poincare4D.B7RimGerm
