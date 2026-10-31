import UnitSourcePolarInverse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitSourcePolarCoordinates
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
lemma source_scale_smooth (eps : ℝ) : ContDiff ℝ ∞ (sourceScale eps) := by
  exact (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).prodMk
    (contDiff_const.mul contDiff_snd)
lemma source_scale_injective (eps : ℝ) (he : eps≠0) : Injective (sourceScale eps) := by
  intro p q hpq
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  dsimp [sourceScale] at h1 h2
  apply Prod.ext
  · have hh := mul_left_cancel₀ he (add_left_cancel h1)
    linarith
  · exact mul_left_cancel₀ he h2
lemma source_scale_identity (eps : ℝ) (q : Plane) :
    sourceScale eps q=sourceCenter+eps • (q-sourceCenter) := by
  ext <;> simp [sourceScale,sourceCenter,smul_eq_mul]

lemma source_scaled_fit (theta0 : Circle) (a : ℝ) (D : SourcePolarData theta0 a)
    (bound : ℝ) (hb : 0<bound) :
    ∃ eps : ℝ,0<eps ∧ eps<bound ∧ eps<1/4 ∧
    ∃ V : Set Plane, IsOpen V ∧ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2)⊆V ∧
      (∀ q∈V,sourceScale eps q∈D.chart.source) ∧
      (∀ q∈V,D.chart (sourceScale eps q)=scaledSourcePolar theta0 eps q) ∧
      (∀ q∈V,D.chart.symm (scaledSourcePolar theta0 eps q)=sourceScale eps q) ∧
      InjOn (scaledSourcePolar theta0 eps) V ∧
      (∀ q∈V,scaledSourcePolar theta0 eps q∈closedBall (0 : ℂ) 1 ↔ 0≤q.2) ∧
      (∀ q∈V,scaledSourcePolar theta0 eps q∈ball (0 : ℂ) 1 ↔ 0<q.2) ∧
      (∀ q∈V,scaledSourcePolar theta0 eps q∈sphere (0 : ℂ) 1 ↔ q.2=0) := by
  let K : Set Plane := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := (hK.image (continuous_id.sub continuous_const)).isBounded.subset_ball (0 : Plane)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (D.chart.open_source.mem_nhds D.center_source)
  let eps := min (bound/2) (min (1/8) (d/(2*(|M|+1))))
  have he : 0<eps := by dsimp [eps]; positivity
  have heb : eps<bound := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hequarter : eps<1/4 := by
    have hh : eps≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hed : eps*(2*(|M|+1))≤d := by
    apply (le_div_iff₀ (by positivity : 0<2*(|M|+1))).mp
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hfit : ∀ q∈K,sourceScale eps q∈D.chart.source := by
    intro q hq
    have hm := hM (mem_image_of_mem (fun x : Plane => x-sourceCenter) hq)
    have hn : ‖q-sourceCenter‖ < |M|+1 := by
      have : ‖q-sourceCenter‖<M := by simpa [Metric.mem_ball,dist_eq_norm] using hm
      linarith [le_abs_self M]
    apply hball
    rw [Metric.mem_ball,source_scale_identity,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos he]
    have hh := mul_lt_mul_of_pos_left hn he
    nlinarith
  let V : Set Plane := sourceScale eps ⁻¹' D.chart.source
  have hV : IsOpen V := D.chart.open_source.preimage (source_scale_smooth eps).continuous
  have hv : ∀ q∈V,sourceScale eps q∈D.chart.source := fun _ hq => hq
  have hform : ∀ q∈V,D.chart (sourceScale eps q)=scaledSourcePolar theta0 eps q := by
    intro q _
    exact D.formula _
  refine ⟨eps,he,heb,hequarter,V,hV,hfit,hv,hform,?_,?_,?_,?_,?_⟩
  · intro q hq
    rw [←hform q hq]
    exact D.chart.left_inv (hv q hq)
  · intro p hp q hq hpq
    apply source_scale_injective eps he.ne'
    exact D.chart.injOn (hv p hp) (hv q hq)
      ((hform p hp).trans (hpq.trans (hform q hq).symm))
  · intro q hq
    rw [←hform q hq,D.disk_iff _ (hv q hq)]
    change 0≤eps*q.2 ↔ 0≤q.2
    exact mul_nonneg_iff_of_pos_left he
  · intro q hq
    rw [←hform q hq,D.interior_iff _ (hv q hq)]
    change 0<eps*q.2 ↔ 0<q.2
    exact mul_pos_iff_of_pos_left he
  · intro q hq
    rw [←hform q hq,D.boundary_iff _ (hv q hq)]
    change eps*q.2=0 ↔ q.2=0
    exact mul_eq_zero_iff_left he.ne'
end Poincare4D.ActualUnitSourcePolarCoordinates
#print axioms Poincare4D.ActualUnitSourcePolarCoordinates.source_scaled_fit
