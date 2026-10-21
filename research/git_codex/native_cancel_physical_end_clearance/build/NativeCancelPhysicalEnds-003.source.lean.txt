import NativeCancelPhysicalEndsTarget
import NativeCancelDynamicsTools
import NativeNormalChartInterior

/-! Frozen raw physical-end agreement for the SAME supplied cancellation flow
on the original capped W. Existing support clearance is not a new premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

section ActualFlow
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  (k : NativeCancelFieldAssembly.Parameters D F hp hq)
  (Φ : Flow ℝ (CappedCylinder (U:Set P)))
  (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field)

/-- The old physical-end trajectory is an actual integral curve of the
new canonical field: old F.ends and existing pointwise end agreement suffice. -/
theorem old_end_curve_is_new_curve {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P))) :
    IsMIntegralCurve (fun t=>F.flow t x) k.field := by
  intro t
  have hxF : F.flow t x∈range (bottom (U:Set P))∪range (top (U:Set P)) := by
    rcases hx with hx|hx
    · exact Or.inl ((F.ends x t).1.mpr hx)
    · exact Or.inr ((F.ends x t).2.mpr hx)
  rw [k.field_eq_old_on_ends hxF]
  exact F.integral x t

include k hcurve

/-- Actual SAME supplied flow agrees with the old flow on both literal
physical ends, for ALL real times. No end-preservation input for Φ is assumed. -/
theorem given_flow_eq_old_on_physical_ends {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P))∪range (top (U:Set P))) (t : ℝ) :
    Φ t x=F.flow t x := by
  have hs : ContMDiff fiveModel fiveModel.tangent 1
      (fun z=>(⟨z,k.field z⟩ : TangentBundle fiveModel (CappedCylinder (U:Set P)))) :=
    k.contMDiff_field.of_le (by simp : (1:ℕ∞ω)≤∞)
  exact congrFun (NativeFlow.integralCurve_eq (I:=fiveModel) (t₀:=0) hs
    (hcurve x) (old_end_curve_is_new_curve k hx)
    (by simp only [Φ.map_zero_apply,F.initial])) t

/-- Thus the supplied Φ really preserves the original bottom and top faces.
The converse uses its inverse flow, not an assumed end iff certificate. -/
theorem given_flow_physical_ends_iff (x : CappedCylinder (U:Set P)) (t : ℝ) :
    (Φ t x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (Φ t x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P))) := by
  have hback : Φ (-t) (Φ t x)=x := by
    rw [←Φ.map_add,neg_add_cancel,Φ.map_zero_apply]
  constructor
  · constructor
    · intro hx
      have H := given_flow_eq_old_on_physical_ends k Φ hcurve (Or.inl hx) (-t)
      have h := (F.ends (Φ t x) (-t)).1.mpr hx
      rw [←H,hback] at h
      exact h
    · intro hx
      rw [given_flow_eq_old_on_physical_ends k Φ hcurve (Or.inl hx) t]
      exact (F.ends x t).1.mpr hx
  · constructor
    · intro hx
      have H := given_flow_eq_old_on_physical_ends k Φ hcurve (Or.inr hx) (-t)
      have h := (F.ends (Φ t x) (-t)).2.mpr hx
      rw [←H,hback] at h
      exact h
    · intro hx
      rw [given_flow_eq_old_on_physical_ends k Φ hcurve (Or.inr hx) t]
      exact (F.ends x t).2.mpr hx

end ActualFlow

/-- The exact raw contract is instantiated on the original canonical data. -/
theorem nativeGivenFlowPhysicalEndAgreementTarget_holds :
    nativeGivenFlowPhysicalEndAgreementTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K Φ k hcurve x hx t
  exact given_flow_eq_old_on_physical_ends k Φ hcurve hx t

#print axioms nativeGivenFlowPhysicalEndAgreementTarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeCancelPhysicalEnds
