import ConnectedWhitneyFraming
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! A whole-plane thickening of the actual Whitney lens, with an exact
sheet collar on BOTH arcs. The normal neighborhood is uniform over the
entire base plane. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreWhitneyFraming
open Set Metric Topology KinkyPlumbing CoreReembedding
open scoped ContDiff

/-- The two normal coordinates of the nonlinear thickening. -/
def normalMap (w : Plane) : Plane :=
  ⟨-2*w.re+2*w.im+w.re^2+w.im^2,
    2*w.re+2*w.im-3*w.re^2+3*w.im^2+w.re^3+w.im^3⟩

def normalDerivative : Plane →L[ℝ] Plane :=
  Complex.reCLM.smulRight (⟨-2,2⟩ : Plane) +
    Complex.imCLM.smulRight (⟨2,2⟩ : Plane)

theorem contDiff_normalMap {n : WithTop ℕ∞} : ContDiff ℝ n normalMap := by
  have hX : ContDiff ℝ n (fun w : Plane => -2*Complex.reCLM w+2*Complex.imCLM w+(Complex.reCLM w)^2+(Complex.imCLM w)^2) := by fun_prop
  have hZ : ContDiff ℝ n (fun w : Plane => 2*Complex.reCLM w+2*Complex.imCLM w-3*(Complex.reCLM w)^2+3*(Complex.imCLM w)^2+(Complex.reCLM w)^3+(Complex.imCLM w)^3) := by fun_prop
  exact Complex.equivRealProdCLM.symm.contDiff.comp (hX.prodMk hZ)

theorem hasFDerivAt_normalMap : HasFDerivAt normalMap normalDerivative 0 := by
  have hr := Complex.reCLM.hasFDerivAt (x := (0 : Plane))
  have hi := Complex.imCLM.hasFDerivAt (x := (0 : Plane))
  have hX := (((hr.const_mul (-2)).add (hi.const_mul 2)).add (hr.pow 2)).add (hi.pow 2)
  have hZ := (((((hr.const_mul 2).add (hi.const_mul 2)).sub
    ((hr.pow 2).const_mul 3)).add ((hi.pow 2).const_mul 3)).add (hr.pow 3)).add (hi.pow 3)
  convert (Complex.ofRealCLM.hasFDerivAt.comp 0 hX).add
    ((Complex.ofRealCLM.hasFDerivAt.comp 0 hZ).mul_const Complex.I) using 1
  · funext u; apply Complex.ext <;> simp [normalMap, -Complex.ofReal_pow]
  · ext u
    simp [normalDerivative, Complex.ext_iff]
    ring_nf
    simp

theorem normalDerivative_injective : Function.Injective normalDerivative := by
  intro u v h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [normalDerivative] at h1 h2
  apply Complex.ext <;> linarith

def normalEquiv : Plane ≃L[ℝ] Plane :=
  (LinearEquiv.ofInjectiveEndo normalDerivative.toLinearMap
    normalDerivative_injective).toContinuousLinearEquiv

theorem strict_normalMap : HasStrictFDerivAt normalMap (normalEquiv : Plane →L[ℝ] Plane) 0 :=
  (contDiff_normalMap (n := ∞)).contDiffAt.hasStrictFDerivAt' hasFDerivAt_normalMap (by simp)

def rawNormalChart : OpenPartialHomeomorph Plane Plane :=
  strict_normalMap.toOpenPartialHomeomorph normalMap

theorem zero_mem_rawNormalChart_source : (0 : Plane) ∈ rawNormalChart.source :=
  strict_normalMap.mem_toOpenPartialHomeomorph_source

theorem rawNormalChart_zero : rawNormalChart 0 = 0 := by
  change normalMap 0 = 0
  apply Complex.ext <;> norm_num [normalMap]

theorem smooth_inverse_neighborhood : ∃ V : Set Plane, IsOpen V ∧ (0 : Plane) ∈ V ∧
    ContDiffOn ℝ ∞ rawNormalChart.symm V := by
  have hz := rawNormalChart.left_inv zero_mem_rawNormalChart_source
  rw [rawNormalChart_zero] at hz
  have hd : HasFDerivAt rawNormalChart (normalEquiv : Plane →L[ℝ] Plane)
      (rawNormalChart.symm 0) := by
    rw [hz]
    exact hasFDerivAt_normalMap
  have hc : ContDiffAt ℝ ω rawNormalChart (rawNormalChart.symm 0) :=
    (contDiff_normalMap (n := ω)).contDiffAt
  have hi := rawNormalChart.contDiffAt_symm
    (by simpa only [rawNormalChart_zero] using rawNormalChart.map_source zero_mem_rawNormalChart_source) hd hc
  obtain ⟨V,hV,hCV⟩ := hi.contDiffOn (m := ∞) (by simp) (by simp)
  obtain ⟨W,hWV,hW,h0W⟩ := _root_.mem_nhds_iff.mp hV
  exact ⟨W,hW,h0W,hCV.mono hWV⟩

def smoothInverseTarget : Set Plane := Classical.choose smooth_inverse_neighborhood

theorem smoothInverseTarget_spec : IsOpen smoothInverseTarget ∧ (0 : Plane) ∈ smoothInverseTarget ∧
    ContDiffOn ℝ ∞ rawNormalChart.symm smoothInverseTarget :=
  Classical.choose_spec smooth_inverse_neighborhood

/-- The raw inverse-function chart is restricted to an ACTUAL smooth
inverse neighborhood. No smoothness is extrapolated from one point. -/
def normalChart : OpenPartialHomeomorph Plane Plane :=
  (rawNormalChart.symm.restrOpen smoothInverseTarget smoothInverseTarget_spec.1).symm

theorem zero_mem_normalChart_source : (0 : Plane) ∈ normalChart.source := by
  change 0 ∈ rawNormalChart.source ∩ rawNormalChart ⁻¹' smoothInverseTarget
  exact ⟨zero_mem_rawNormalChart_source,by rw [mem_preimage,rawNormalChart_zero]; exact smoothInverseTarget_spec.2.1⟩

theorem contDiffOn_normalChart_symm : ContDiffOn ℝ ∞ normalChart.symm normalChart.target :=
  smoothInverseTarget_spec.2.2.mono (fun _ h => h.2)

def coefficient (w : Plane) : ℝ := 2-w.re+w.im

def shearMap (s : ℝ) (p : Ambient) : Ambient :=
  (⟨p.1.re,coefficient p.2*p.1.im+(p.2.re-1)*(p.1.re^2-s^2)⟩,p.2)

def shearInverse (s : ℝ) (p : Ambient) : Ambient :=
  (⟨p.1.re,(p.1.im-(p.2.re-1)*(p.1.re^2-s^2))/coefficient p.2⟩,p.2)

def shear (s : ℝ) : OpenPartialHomeomorph Ambient Ambient where
  toFun := shearMap s
  invFun := shearInverse s
  source := {p | 0 < coefficient p.2}
  target := {p | 0 < coefficient p.2}
  map_source' p hp := hp
  map_target' p hp := hp
  left_inv' p hp := by
    change 0 < coefficient p.2 at hp
    have hn := ne_of_gt hp
    apply Prod.ext
    · apply Complex.ext <;> simp [shearMap,shearInverse,coefficient, -Complex.ofReal_pow] at *
      all_goals field_simp
    · rfl
  right_inv' p hp := by
    change 0 < coefficient p.2 at hp
    have hn := ne_of_gt hp
    apply Prod.ext
    · apply Complex.ext <;> simp [shearMap,shearInverse,coefficient, -Complex.ofReal_pow] at *
      all_goals field_simp
      all_goals ring
    · rfl
  open_source := isOpen_lt continuous_const (by unfold coefficient; fun_prop)
  open_target := isOpen_lt continuous_const (by unfold coefficient; fun_prop)
  continuousOn_toFun := by
    have h2 : Continuous (fun p : Ambient => coefficient p.2*p.1.im+(p.2.re-1)*(p.1.re^2-s^2)) := by
      unfold coefficient
      fun_prop
    exact ((Complex.equivRealProdCLM.symm.continuous.comp
      ((Complex.continuous_re.comp continuous_fst).prodMk h2)).prodMk continuous_snd).continuousOn
  continuousOn_invFun := by
    have hc : ContinuousOn (fun p : Ambient => coefficient p.2)
        {p : Ambient | 0 < coefficient p.2} := by unfold coefficient; fun_prop
    have hd : ContinuousOn (fun p : Ambient =>
        (p.1.im-(p.2.re-1)*(p.1.re^2-s^2))/coefficient p.2)
        {p : Ambient | 0 < coefficient p.2} := by
      apply ContinuousOn.div _ hc (fun p hp => ne_of_gt hp)
      fun_prop
    apply ContinuousOn.prodMk _ continuous_snd.continuousOn
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((Complex.continuous_re.comp continuous_fst).continuousOn).prodMk hd)


/-- Put the normal output back in X,Z, retaining Y and the sheared V. -/
def assemble : Ambient ≃ₜ Ambient where
  toFun p := (⟨1+p.2.re,p.1.re⟩,⟨p.2.im,p.1.im⟩)
  invFun p := (⟨p.1.im,p.2.im⟩,⟨p.1.re-1,p.2.re⟩)
  left_inv p := by apply Prod.ext <;> apply Complex.ext <;> simp
  right_inv p := by apply Prod.ext <;> apply Complex.ext <;> simp
  continuous_toFun := by
    apply Continuous.prodMk
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((continuous_const.add (Complex.continuous_re.comp continuous_snd)).prodMk
          (Complex.continuous_re.comp continuous_fst))
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_im.comp continuous_snd).prodMk
          (Complex.continuous_im.comp continuous_fst))
  continuous_invFun := by
    apply Continuous.prodMk
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        ((Complex.continuous_im.comp continuous_fst).prodMk
          (Complex.continuous_im.comp continuous_snd))
    · exact Complex.equivRealProdCLM.symm.continuous.comp
        (((Complex.continuous_re.comp continuous_fst).sub continuous_const).prodMk
          (Complex.continuous_re.comp continuous_snd))

/-- This is the actual uniform thickening, not a tangent-plane substitute. -/
def thickeningChart (s : ℝ) : OpenPartialHomeomorph Ambient Ambient :=
  ((shear s).trans ((OpenPartialHomeomorph.refl Plane).prod normalChart)).transHomeomorph assemble

def thickening (s : ℝ) (p : Ambient) : Ambient :=
  vector (1-2*p.2.re+2*p.2.im+p.2.re^2+p.2.im^2) p.1.re
    (2*p.2.re+2*p.2.im-3*p.2.re^2+3*p.2.im^2+p.2.re^3+p.2.im^3)
    ((2-p.2.re+p.2.im)*p.1.im+(p.2.re-1)*(p.1.re^2-s^2))

theorem thickeningChart_apply (s : ℝ) (p : Ambient) :
    thickeningChart s p = thickening s p := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [thickeningChart,thickening,shear,shearMap,normalChart,rawNormalChart,normalMap,coefficient,assemble,vector, -Complex.ofReal_pow]
  all_goals ring

theorem mem_thickeningChart_source (s : ℝ) (p : Ambient) :
    p ∈ (thickeningChart s).source ↔ 0 < coefficient p.2 ∧ p.2 ∈ normalChart.source := by
  simp [thickeningChart,shear,shearMap]

theorem whole_zero_in_source (s : ℝ) (z : Plane) :
    (z,0) ∈ (thickeningChart s).source := by
  rw [mem_thickeningChart_source]
  exact ⟨by norm_num [coefficient],zero_mem_normalChart_source⟩

theorem thickening_zero (s : ℝ) (z : Plane) :
    thickening s (z,0) = ConnectedWhitneyDisk.diskPoint s z := by
  apply Prod.ext <;> apply Complex.ext <;>
    simp [thickening,vector,ConnectedWhitneyDisk.diskPoint]; ring

theorem thickening_upper_sheet (s r a : ℝ) :
    thickening s ((r : Plane),(a : Plane)) =
      ConnectedFinger.map (s^2) (ConnectedFinger.negativeSource r+(a : Plane)) := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [thickening,vector,ConnectedFinger.map,ConnectedFinger.negativeSource,
      -Complex.ofReal_pow]
  all_goals ring_nf
  all_goals simp

theorem thickening_lower_sheet (s r b : ℝ) :
    thickening s ((⟨r,r^2-s^2⟩ : Plane),(b : Plane)*Complex.I) =
      ConnectedFinger.map (s^2) (ConnectedFinger.positiveSource r+(b : Plane)) := by
  apply Prod.ext <;> apply Complex.ext <;>
    norm_num [thickening,vector,ConnectedFinger.map,ConnectedFinger.positiveSource,
      -Complex.ofReal_pow]
  all_goals ring

theorem contDiff_thickening (s : ℝ) : ContDiff ℝ ∞ (thickening s) := by
  have hX : ContDiff ℝ ∞ (fun p : Ambient =>
      1-2*Complex.reCLM p.2+2*Complex.imCLM p.2+(Complex.reCLM p.2)^2+(Complex.imCLM p.2)^2) := by fun_prop
  have hY : ContDiff ℝ ∞ (fun p : Ambient => Complex.reCLM p.1) := by fun_prop
  have hZ : ContDiff ℝ ∞ (fun p : Ambient =>
      2*Complex.reCLM p.2+2*Complex.imCLM p.2-3*(Complex.reCLM p.2)^2+
      3*(Complex.imCLM p.2)^2+(Complex.reCLM p.2)^3+(Complex.imCLM p.2)^3) := by fun_prop
  have hV : ContDiff ℝ ∞ (fun p : Ambient =>
      (2-Complex.reCLM p.2+Complex.imCLM p.2)*Complex.imCLM p.1+
      (Complex.reCLM p.2-1)*((Complex.reCLM p.1)^2-s^2)) := by fun_prop
  exact (Complex.equivRealProdCLM.symm.contDiff.comp (hX.prodMk hY)).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp (hZ.prodMk hV))

theorem contDiffOn_thickeningChart (s : ℝ) :
    ContDiffOn ℝ ∞ (thickeningChart s) (thickeningChart s).source := by
  have he : (thickeningChart s : Ambient → Ambient) = thickening s := funext (thickeningChart_apply s)
  rw [he]
  exact (contDiff_thickening s).contDiffOn

theorem contDiff_assemble_symm : ContDiff ℝ ∞ (assemble.symm : Ambient → Ambient) := by
  have h1 : ContDiff ℝ ∞ (fun p : Ambient => (Complex.imCLM p.1,Complex.imCLM p.2)) := by fun_prop
  have h2 : ContDiff ℝ ∞ (fun p : Ambient => (Complex.reCLM p.1-1,Complex.reCLM p.2)) := by fun_prop
  exact (Complex.equivRealProdCLM.symm.contDiff.comp h1).prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp h2)

theorem contDiffOn_shearInverse (s : ℝ) : ContDiffOn ℝ ∞ (shearInverse s)
    {p : Ambient | 0 < coefficient p.2} := by
  have hR : ContDiffOn ℝ ∞ (fun p : Ambient => Complex.reCLM p.1)
      {p : Ambient | 0 < coefficient p.2} := by fun_prop
  have hN : ContDiffOn ℝ ∞ (fun p : Ambient =>
      Complex.imCLM p.1-(Complex.reCLM p.2-1)*((Complex.reCLM p.1)^2-s^2))
      {p : Ambient | 0 < coefficient p.2} := by fun_prop
  have hD : ContDiffOn ℝ ∞ (fun p : Ambient => coefficient p.2)
      {p : Ambient | 0 < coefficient p.2} := by unfold coefficient; change ContDiffOn ℝ ∞ (fun p : Ambient => 2-Complex.reCLM p.2+Complex.imCLM p.2) _; fun_prop
  have hQ := hN.div hD (fun p hp => ne_of_gt hp)
  exact (Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hR.prodMk hQ)).prodMk
    contDiff_snd.contDiffOn

theorem contDiffOn_thickeningChart_symm (s : ℝ) :
    ContDiffOn ℝ ∞ (thickeningChart s).symm (thickeningChart s).target := by
  have hM : MapsTo assemble.symm (thickeningChart s).target (univ ×ˢ normalChart.target) := by
    intro p hp
    simpa [thickeningChart,OpenPartialHomeomorph.trans_target] using hp.1
  have hM2 : MapsTo
      (fun p : Ambient => ((assemble.symm p).1,normalChart.symm (assemble.symm p).2))
      (thickeningChart s).target {p : Ambient | 0 < coefficient p.2} := by
    intro p hp
    simpa [thickeningChart,OpenPartialHomeomorph.trans_target,shear] using hp.2
  have hN : ContDiffOn ℝ ∞ (fun p : Ambient => (p.1,normalChart.symm p.2))
      (univ ×ˢ normalChart.target) := contDiff_id.contDiffOn.prodMap contDiffOn_normalChart_symm
  exact (contDiffOn_shearInverse s).comp
    (hN.comp contDiff_assemble_symm.contDiffOn hM) hM2

/-- Uniform in the ENTIRE base plane, hence in particular over the whole
compact lens including both arcs and their two corners. -/
theorem exists_uniform_normal_disk : ∃ δ : ℝ, 0 < δ ∧
    ∀ (s : ℝ) (z w : Plane), ‖w‖ < δ → (z,w) ∈ (thickeningChart s).source := by
  have ho : IsOpen {w : Plane | 0 < coefficient w} :=
    isOpen_lt continuous_const (by unfold coefficient; fun_prop)
  have hz : (0 : Plane) ∈ {w : Plane | 0 < coefficient w} ∩ normalChart.source :=
    ⟨by norm_num [coefficient],zero_mem_normalChart_source⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((ho.inter normalChart.open_source).mem_nhds hz)
  refine ⟨δ,hδ,fun s z w hw => ?_⟩
  rw [mem_thickeningChart_source]
  exact hd (by simpa using hw)

end Poincare4D.CoreWhitneyFraming
