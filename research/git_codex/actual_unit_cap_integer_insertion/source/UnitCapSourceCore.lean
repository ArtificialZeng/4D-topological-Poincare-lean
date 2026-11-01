import UnitCapInsertionTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapIntegerInsertion
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom
open ActualUnitSourcePolarCoordinates ActualUnitPolarTwistPatch

lemma unscale_scale (epsilon : ℝ) (he : epsilon≠0) (q : Plane) :
    sourceUnscale epsilon (sourceScale epsilon q)=q := by
  apply Prod.ext
  · dsimp [sourceUnscale,sourceScale]
    field_simp
    ring
  · dsimp [sourceUnscale,sourceScale]
    field_simp
lemma scale_unscale (epsilon : ℝ) (he : epsilon≠0) (q : Plane) :
    sourceScale epsilon (sourceUnscale epsilon q)=q := by
  apply Prod.ext
  · dsimp [sourceUnscale,sourceScale]
    field_simp
    ring
  · dsimp [sourceUnscale,sourceScale]
    field_simp
lemma unscale_smooth (epsilon : ℝ) : ContDiff ℝ ∞ (sourceUnscale epsilon) := by
  exact (contDiff_const.add ((contDiff_fst.sub contDiff_const).div_const epsilon)).prodMk
    (contDiff_snd.div_const epsilon)

def sourceScalePartial (epsilon : ℝ) (he : epsilon≠0) :
    PartialDiffeomorph planeModel planeModel Plane Plane ∞ where
  toPartialEquiv := {
    toFun := sourceScale epsilon
    invFun := sourceUnscale epsilon
    source := univ
    target := univ
    map_source' := fun _ _=>mem_univ _
    map_target' := fun _ _=>mem_univ _
    left_inv' := fun q _=>unscale_scale epsilon he q
    right_inv' := fun q _=>scale_unscale epsilon he q }
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun := (source_scale_smooth epsilon).contMDiff.contMDiffOn
  contMDiffOn_invFun := (unscale_smooth epsilon).contMDiff.contMDiffOn

lemma scaled_polar_eq_unit (theta0 : Circle) (epsilon : ℝ) (q : Plane) :
    scaledSourcePolar theta0 epsilon q=unitSource theta0 epsilon q := by
  have hangle : (((1/2+epsilon*(q.1-1/2) : ℝ) : ℂ)-1/2)=
      ((epsilon*(q.1-1/2) : ℝ) : ℂ) := by push_cast;ring
  dsimp [scaledSourcePolar,sourcePolar,sourceScale,unitSource]
  rw [hangle]

def scaledSourceChart {theta0 : Circle} {a : ℝ}
    (D : SourcePolarData theta0 a) (epsilon : ℝ) (he : epsilon≠0) :
    PartialDiffeomorph planeModel IPlane Plane ℂ ∞ :=
  (sourceScalePartial epsilon he).trans D.chart

lemma scaled_chart_formula {theta0 : Circle} {a : ℝ}
    (D : SourcePolarData theta0 a) (epsilon : ℝ) (he : epsilon≠0) (q : Plane) :
    scaledSourceChart D epsilon he q=unitSource theta0 epsilon q := by
  change D.chart (sourceScale epsilon q)=_
  rw [D.formula]
  exact scaled_polar_eq_unit theta0 epsilon q
lemma scaled_chart_source {theta0 : Circle} {a : ℝ}
    (D : SourcePolarData theta0 a) (epsilon : ℝ) (he : epsilon≠0) :
    (scaledSourceChart D epsilon he).source=sourceScale epsilon ⁻¹' D.chart.source := by
  change univ ∩ sourceScale epsilon ⁻¹' D.chart.source=_
  exact univ_inter _
lemma scaled_chart_target {theta0 : Circle} {a : ℝ}
    (D : SourcePolarData theta0 a) (epsilon : ℝ) (he : epsilon≠0) :
    (scaledSourceChart D epsilon he).target=D.chart.target := by
  change D.chart.target ∩ D.chart.symm ⁻¹' univ=_
  simp
lemma scaled_chart_inverse {theta0 : Circle} {a : ℝ}
    (D : SourcePolarData theta0 a) (epsilon : ℝ) (he : epsilon≠0) (z : ℂ) :
    (scaledSourceChart D epsilon he).symm z=sourceUnscale epsilon (D.chart.symm z) := rfl
lemma scaled_chart_disk {theta0 : Circle} {a : ℝ}
    (D : SourcePolarData theta0 a) (epsilon : ℝ) (he : 0<epsilon) (q : Plane)
    (hq : q∈(scaledSourceChart D epsilon he.ne').source) :
    scaledSourceChart D epsilon he.ne' q∈closedBall (0 : ℂ) 1 ↔ 0≤q.2 := by
  have hs : sourceScale epsilon q∈D.chart.source := by simpa only [scaled_chart_source,Set.mem_preimage] using hq
  change D.chart (sourceScale epsilon q)∈closedBall (0 : ℂ) 1 ↔ _
  rw [D.disk_iff _ hs]
  change 0≤epsilon*q.2 ↔ _
  exact mul_nonneg_iff_of_pos_left he
lemma scaled_chart_boundary {theta0 : Circle} {a : ℝ}
    (D : SourcePolarData theta0 a) (epsilon : ℝ) (he : 0<epsilon) (q : Plane)
    (hq : q∈(scaledSourceChart D epsilon he.ne').source) :
    scaledSourceChart D epsilon he.ne' q∈sphere (0 : ℂ) 1 ↔ q.2=0 := by
  have hs : sourceScale epsilon q∈D.chart.source := by simpa only [scaled_chart_source,Set.mem_preimage] using hq
  change D.chart (sourceScale epsilon q)∈sphere (0 : ℂ) 1 ↔ _
  rw [D.boundary_iff _ hs]
  change epsilon*q.2=0 ↔ _
  exact mul_eq_zero_iff_left he.ne'
end Poincare4D.ActualUnitCapIntegerInsertion
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.scaledSourceChart
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.scaled_chart_formula
