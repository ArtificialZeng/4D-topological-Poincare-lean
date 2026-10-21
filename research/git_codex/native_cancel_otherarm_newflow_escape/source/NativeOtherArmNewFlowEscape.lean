import NativeOtherArmNewFlowEscapeTarget

/-! The actual new cancellation flow escapes on the opposite epsilon sheet.
The old-flow whole-carrier avoidance and finite exit are internally supplied
by Claude's proved producer. Existing native local uniqueness is reused; the
DS173 closed-set comparison pattern is specialized to the actual S. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.OtherArmNewFlowEscape
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeOtherArmEscapeTargets
open NativeOtherArmNewFlowEscapeTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- DS173's closed-set step comparison, using the already proved native
local uniqueness directly for the actual fiveModel cancellation field.
This private helper is consumed below with internally produced hypotheses. -/
private theorem flow_eq_old_of_avoid {p q : CappedCylinder (U:Set P)}
    {D : GradientLikeStrip fiveModel g a b {p,q}} (F : RelativeGradientFlow D)
    {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))}
    (k : NativeCancelFieldAssembly.Parameters D F hp hq)
    (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hΦ : ∀x, IsMIntegralCurve (fun t => Φ t x) k.field)
    {x : CappedCylinder (U:Set P)} {T : ℝ}
    (havoid : ∀s∈Icc 0 T, F.flow s x∉k.carrier) :
    ∀s∈Icc 0 T, Φ s x=F.flow s x := by
  have hQ : IsClosed {s:ℝ | Φ s x=F.flow s x} :=
    isClosed_eq (hΦ x).continuous (F.integral x).continuous
  refine Icc_subset_of_isClosed_of_step hQ
    (by
      change Φ 0 x=F.flow 0 x
      exact (Φ.map_zero_apply x).trans (F.initial x).symm) fun t ht hIcc => ?_
  have hxt : Φ t x=F.flow t x := hIcc (right_mem_Icc.mpr ht.1)
  have hxout : Φ t x∉k.carrier := by
    rw [hxt]
    exact havoid t ⟨ht.1,ht.2.le⟩
  have hγ₂ : IsMIntegralCurveAt (fun s => Φ s x) D.V t := by
    have hev : ∀ᶠs in 𝓝 t, Φ s x∉k.carrier :=
      (hΦ x).continuous.continuousAt.preimage_mem_nhds
        (k.isClosed_carrier.isOpen_compl.mem_nhds hxout)
    filter_upwards [hev] with s hs
    exact (hΦ x s).congr_mfderiv
      (congrArg ((1:ℝ→L[ℝ]ℝ).smulRight) (k.field_eq_old_of_notMem hs))
  have heq := NativeFlow.integralCurveAt_eventuallyEq (I:=fiveModel)
    ((D.smooth.of_le (by simp : (1:ℕ∞ω)≤∞)).contMDiffAt)
    ((F.integral x).isMIntegralCurveAt t) hγ₂ hxt.symm
  exact nhdsWithin_le_nhds (heq.mono fun _ hs => hs.symm)

/-- Width, radius, finite time and the actual new flow are all outputs from
raw good-pair data. Every permitted opposite-sheet point follows the old
trajectory over the WHOLE closed interval and exits strictly below a. -/
theorem nativeOtherArmNewFlowEscapeTarget_holds :
    nativeOtherArmNewFlowEscapeTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  unfold nativeOtherArmNewFlowEscapeTarget
  intro p q D F hp hq hg ε hε hgood hchart hlt C
  obtain ⟨r,hr,hfull⟩ :=
    OtherArmSupportEscape.nativeOtherArmSupportEscapeTarget_holds
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)
      D F hp hq hg hε hgood hchart hlt C
  refine ⟨r,hr,fun K hK => ?_⟩
  intro CC k
  obtain ⟨ρ₁,T₂,hρ₁,hT₂,hρ₁ε,_,hsheet⟩ := hfull K hK
  obtain ⟨Φ,hΦ,hsm,_,_⟩ := NativeCancelFlowLaws.exists_canonical_field_flow
    D F hp hq hg hε hchart hlt CC
  refine ⟨Φ,hΦ,hsm,ρ₁,T₂,hρ₁,hT₂,hρ₁ε,?_⟩
  intro y hnf hop hprod
  obtain ⟨havoid,hexit⟩ := hsheet y hnf hop hprod
  have hcomp := flow_eq_old_of_avoid F k Φ hΦ havoid
  refine ⟨hcomp,?_,?_⟩
  · intro s hs
    rw [hcomp s hs]
    exact havoid s hs
  · rw [hcomp T₂ (right_mem_Icc.mpr hT₂)]
    exact hexit
end Poincare4D.NativeRelativeCriticalSwap.OtherArmNewFlowEscape
