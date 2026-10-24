import TwoLiftWhitneyLoopTarget
import DifferentialGeometry.Topology.FundamentalGroup.Sphere

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open DifferentialGeometry.Topology ActualCompressionCapPairing CompressionSphere

/-- A fixed point on the actual source equator, fixed by the literal cap reflection. -/
def sourceEquator : CellBoundary 3 :=
  ⟨!₂[1,0,0],by simp [EuclideanSpace.norm_eq,Fin.sum_univ_three]⟩

theorem sourceEquator_height : sh sourceEquator=0 := rfl
theorem sourceEquator_horizontal : sxy sourceEquator=(1:ℂ) := rfl
theorem reflect_sourceEquator : capReflect sourceEquator=sourceEquator := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [capReflect,sourceEquator]

def halfSegment (q : CellBoundary 3) (t : unitInterval) : EuclideanSpace ℝ (Fin 3) :=
  (1-(t:ℝ)) • q.val + (t:ℝ) • sourceEquator.val

theorem halfSegment_ne_zero (q : CellBoundary 3) (hq : sh q<0) (t : unitInterval) :
    halfSegment q t≠0 := by
  intro he
  have hz:=congrArg (fun x : EuclideanSpace ℝ (Fin 3)=>x 2) he
  have ht:=t.property.2
  change (1-(t:ℝ))*sh q+(t:ℝ)*0=0 at hz
  have ht1 : (t:ℝ)=1 := by nlinarith
  have hu : t=1:=Subtype.ext ht1
  rw [hu] at he
  have hx:=congrArg (fun x : EuclideanSpace ℝ (Fin 3)=>x 0) he
  norm_num [halfSegment,sourceEquator] at hx

/-- Normalized straight segment to the equator. It never crosses the upper
hemisphere and remains defined even when q is the south pole. -/
def lowerHalfPath (q : CellBoundary 3) (hq : sh q<0) : Path q sourceEquator where
  toFun t := ⟨‖halfSegment q t‖⁻¹ • halfSegment q t,by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr (halfSegment_ne_zero q hq t)⟩
  continuous_toFun := by
    have hs : Continuous (halfSegment q) := by unfold halfSegment;fun_prop
    exact ((hs.norm.inv₀ (fun t=>norm_ne_zero_iff.mpr (halfSegment_ne_zero q hq t))).smul hs).subtype_mk _
  source' := by
    apply Subtype.ext
    simp [halfSegment,q.property]
  target' := by
    apply Subtype.ext
    simp [halfSegment,sourceEquator.property]

theorem lowerHalfPath_height (q : CellBoundary 3) (hq : sh q<0) (t : unitInterval) :
    sh (lowerHalfPath q hq t)≤0 := by
  change ‖halfSegment q t‖⁻¹ * ((1-(t:ℝ))*sh q+(t:ℝ)*0)≤0
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
  simpa only [mul_zero,add_zero] using mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr t.property.2) hq.le

/-- Reuse the established two-sphere simple connectivity with the literal
norm-one source, rather than assuming path-independence of our image loops. -/
theorem sourceSphere_simplyConnected : SimplyConnectedSpace (CellBoundary 3) := by
  let e : CellBoundary 3 ≃ₜ SphereTwo :=
    { toFun := fun x=>⟨x.val,by simpa only [Metric.mem_sphere,dist_zero_right] using x.property⟩
      invFun := fun x=>⟨x.val,by simpa only [Metric.mem_sphere,dist_zero_right] using x.property⟩
      left_inv := fun x=>Subtype.ext rfl
      right_inv := fun x=>Subtype.ext rfl
      continuous_toFun := continuous_subtype_val.subtype_mk (fun x=>by simpa only [Metric.mem_sphere,dist_zero_right] using x.property)
      continuous_invFun := continuous_subtype_val.subtype_mk (fun x=>by simpa only [Metric.mem_sphere,dist_zero_right] using x.property) }
  exact e.toHomotopyEquiv.simplyConnectedSpace
end Poincare4D.ActualPhaseLiftCompression
