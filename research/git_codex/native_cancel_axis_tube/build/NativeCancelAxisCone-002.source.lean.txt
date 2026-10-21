import NativeAxisConeGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
  {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}
namespace AxisData
variable (B : AxisData D F hp hq)

/-- The actual tube and actual transverse coordinate, not a supplied open set. -/
def coneDomain (δ' : ℝ) : Set (CappedCylinder (U:Set P)) :=
  nativeTransverseTube F hq B.lo B.hi (g q-B.ν) ∩
    (nativeTransverseZeta F hq (g q-B.ν)) ⁻¹' Metric.ball 0 δ'

theorem isOpen_coneDomain (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (δ' : ℝ) :
    IsOpen (B.coneDomain δ') := by
  exact (TransverseField.contMDiffOn_ζ F hq hg B.lo B.hi (g q-B.ν)).continuousOn.isOpen_inter_preimage
    (TransverseField.isOpen_tube F hq hg B.lo B.hi (g q-B.ν)) Metric.isOpen_ball

theorem axis_mem_coneDomain (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {δ' : ℝ} (hδ' : 0<δ') {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    (D.chart p hp).χ (ρ • B.axis)∈B.coneDomain δ' := by
  refine ⟨B.axis_mem_tube hg hρ,?_⟩
  change nativeTransverseZeta F hq (g q-B.ν) _∈Metric.ball 0 δ'
  rw [B.zeta_axis hg hρ]
  exact Metric.mem_ball_self hδ'

/-- Literal reference dot/axial/perpSq convention in actual p-coordinates. -/
def axial (y : Fin 5→ℝ) : ℝ :=
  inner ℝ ((EuclideanSpace.equiv (Fin 5) ℝ).symm y)
    ((EuclideanSpace.equiv (Fin 5) ℝ).symm B.axis)

def perpSq (y : Fin 5→ℝ) : ℝ := morseNorm 5 y^2-B.axial y^2

/-- Stage2: the actual whole closed conical annulus enters the actual tube with
arbitrarily small actual zeta. There is no cone-domain certificate input. -/
theorem exists_cone_control (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {δ' : ℝ} (hδ' : 0<δ') :
    ∃ δ τ : ℝ, 0<δ ∧ 0<τ ∧ τ^2≤1/4 ∧ δ<B.ρA/2 ∧
      ∀ y : Fin 5→ℝ, B.ρA≤morseNorm 5 y → morseNorm 5 y≤B.ρB →
        B.perpSq y≤τ^2*B.axial y^2+2*δ^2 → -δ≤B.axial y →
        (D.chart p hp).χ y∈B.coneDomain δ' := by
  let V : Set (Fin 5→ℝ) := Metric.ball 0 (D.chart p hp).R' ∩
    (D.chart p hp).χ ⁻¹' B.coneDomain δ'
  have hVo : IsOpen V :=
    ((D.chart p hp).χ.continuousOn.mono (D.chart p hp).hball).isOpen_inter_preimage
      Metric.isOpen_ball (B.isOpen_coneDomain hg δ')
  have haxis : ∀ ρ∈Icc B.ρA B.ρB, ρ • B.axis∈V := by
    intro ρ hρ
    refine ⟨?_,B.axis_mem_coneDomain hg hδ' hρ⟩
    apply mem_ball_of_morseNorm_lt
    rw [B.axis_radius_norm hρ]
    exact (hρ.2.trans_lt B.right).trans (D.rm_lt_R' p hp)
  let e : EuclideanSpace ℝ (Fin 5) := (EuclideanSpace.equiv (Fin 5) ℝ).symm B.axis
  let W : Set (EuclideanSpace ℝ (Fin 5)) := (EuclideanSpace.equiv (Fin 5) ℝ) ⁻¹' V
  have he : ‖e‖=1 := by change morseNorm 5 B.axis=1;exact B.axis_norm
  have hW : IsOpen W := hVo.preimage (EuclideanSpace.equiv (Fin 5) ℝ).continuous
  have haxisW : ∀ ρ∈Icc B.ρA B.ρB, ρ • e∈W := by
    intro ρ hρ
    change (EuclideanSpace.equiv (Fin 5) ℝ) (ρ • e)∈V
    simpa only [map_smul,e,ContinuousLinearEquiv.apply_symm_apply] using haxis ρ hρ
  have hAB : B.ρA≤B.ρB := B.base_bounds.1.trans B.base_bounds.2
  obtain ⟨δ,τ,hδ,hτ,hτ1,hδA,hcone⟩ := compact_axis_cone he B.rhoA_pos hAB hW haxisW
  refine ⟨δ,τ,hδ,hτ,hτ1,hδA,fun y hyA hyB hc ha => ?_⟩
  have hx := hcone ((EuclideanSpace.equiv (Fin 5) ℝ).symm y) hyA hyB hc ha
  have hyV : y∈V := by
    change (EuclideanSpace.equiv (Fin 5) ℝ) ((EuclideanSpace.equiv (Fin 5) ℝ).symm y)∈V at hx
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hx
  exact hyV.2

end AxisData
end Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube
