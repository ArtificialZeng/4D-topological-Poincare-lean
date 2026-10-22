import NegativePatchTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualNegativeLocalWinding
open ActualIntegerFramingObstruction ActualFramingCoordinateNaturality
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch

theorem coefficient_at_center {τ : ℝ} (ht : flatTime τ=1/4) : aCoeff (τ,1/4)=1 := by
  rw [a_formula]
  dsimp
  rw [amplitude_deriv_low (by norm_num : (1/4:ℝ)<1/2),(crossing_trig ht).1]
  norm_num

theorem section_continuousOn : ContinuousOn sectionReading {q | aCoeff q≠0} := by
  have hc := joint_reading_smooth.continuousOn.comp
    (continuous_id.prodMk (continuous_const : Continuous (fun _ : Plane=>ClosedBoundaryTwistPatch.e1))).continuousOn
    (show MapsTo (fun q : Plane=>(q,ClosedBoundaryTwistPatch.e1)) {q | aCoeff q≠0} {z | aCoeff z.1≠0} by
      intro q hq; exact hq)
  simpa only [Function.comp_def,id_eq,ClosedBoundaryTwistPatch.reading_e1] using hc

theorem patch_neighborhood {τ : ℝ} (h0 : 1/4<τ) (h1 : τ<3/4) (ht : flatTime τ=1/4) :
    ∃ R : ℝ, 0<R ∧
      (∀ z ∈ ball (center τ) R,
        (z.re,z.im)∈interior rectangle ∧ aCoeff (z.re,z.im)≠0) ∧
      ContinuousOn patchSection (ball (center τ) R) := by
  let U : Set ℂ := {z | (z.re,z.im)∈interior rectangle ∧ aCoeff (z.re,z.im)≠0}
  have hU : IsOpen U :=
    (isOpen_interior.inter reading_domain_open).preimage Complex.equivRealProdCLM.continuous
  have hcoords : (center τ).re=τ ∧ (center τ).im=1/4 := by constructor <;> simp [center]
  have hmem : center τ∈U := by
    dsimp [U]
    rw [hcoords.1,hcoords.2]
    constructor
    · rw [rectangle,interior_prod_eq,interior_Icc,interior_Icc]
      constructor <;> constructor <;> dsimp <;> linarith
    · rw [coefficient_at_center ht]; norm_num
  obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hU (center τ) hmem
  refine ⟨R,hR,hball,?_⟩
  have hc := section_continuousOn.comp Complex.equivRealProdCLM.continuous.continuousOn
    (show MapsTo (fun z : ℂ=>(z.re,z.im)) (ball (center τ) R) {q | aCoeff q≠0} by
      intro z hz; exact (hball hz).2)
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn hc
end Poincare4D.ActualNegativeLocalWinding
