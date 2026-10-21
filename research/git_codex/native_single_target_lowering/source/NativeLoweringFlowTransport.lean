import NativeLoweringModelRadii
import NativePositiveTimeChange
import NativeGoodPairScale

/-! Actual native flow, end, and basin consumers of the separately produced
rescaled strip. The scalar time change is DS179; the strip construction is
the separate native rescale supplier. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g g₁ : CappedCylinder (U:Set P)→ℝ}
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The actual rescaled compact strip has a genuine native relative flow.
DS179 then supplies complete, direction-preserving reparametrizations of
the old physical trajectories. -/
theorem exists_native_lowering_flow_of_scalar
    {D : GradientLikeStrip fiveModel g a b crit}
    {D₁ : GradientLikeStrip fiveModel g₁ a b crit} (F : RelativeGradientFlow D)
    (htan₁ : NativeFlow.TangentToEnds U (toNativeField D₁.V))
    {φ : CappedCylinder (U:Set P)→ℝ} (hφ : Continuous φ) {m M₀ : ℝ}
    (hm : 0<m) (hb : ∀ x, m≤φ x ∧ φ x≤M₀)
    (hV : ∀ x, D₁.V x=φ x • D.V x) :
    ∃ F₁ : RelativeGradientFlow D₁,
      NativeFlow.TangentToEnds U (toNativeField D₁.V) ∧
      ∀ x, ∃ τ : ℝ→ℝ, StrictMono τ ∧ τ 0=0 ∧ Surjective τ ∧
        ∀ t, F₁.flow t x=F.flow (τ t) x := by
  obtain ⟨F₁⟩ := exists_relative_gradient_flow D₁ htan₁
  exact ⟨F₁,htan₁,fun x => PositiveTimeChange.exists_native_reparam F F₁ hφ hm hb hV x⟩

/-- Equality of physical end fields implies equality of the two genuine
native flows for every real time, even when their Morse functions differ. -/
theorem native_flow_eq_on_ends_of_field_eq
    {D : GradientLikeStrip fiveModel g a b crit}
    {D₁ : GradientLikeStrip fiveModel g₁ a b crit}
    (F : RelativeGradientFlow D) (F₁ : RelativeGradientFlow D₁)
    (hV : ∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
      toNativeField D₁.V x=toNativeField D.V x)
    {x : CappedCylinder (U:Set P)}
    (hx : x∈range (bottom (U:Set P)) ∪ range (top (U:Set P))) (t : ℝ) :
    F₁.flow t x=F.flow t x := by
  have hmem : ∀ s, F₁.flow s x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)) := by
    intro s
    rcases hx with hx | hx
    · exact Or.inl ((F₁.ends x s).1.2 hx)
    · exact Or.inr ((F₁.ends x s).2.2 hx)
  have hγ : IsMIntegralCurve (fun s => F₁.flow s x) (toNativeField D.V) := by
    intro s
    exact (F₁.native_integral x s).congr_mfderiv
      (congrArg ((1:ℝ→L[ℝ]ℝ).smulRight) (hV _ (hmem s)))
  have heq := NativeFlow.integralCurve_eq (I:=nativeModel)
    ((toNativeField_smooth D.V D.smooth).of_le (by simp : (1:ℕ∞ω)≤∞))
    hγ (F.native_integral x) (t₀:=0) (by rw [F₁.initial,F.initial])
  exact congrFun heq t

/-- The basin used by the bridge is preserved by DS179's actual positive
bounded time change whenever its original target chart and rm are retained. -/
theorem native_indexZeroBasin_eq_of_positive_scalar
    {D : GradientLikeStrip fiveModel g a b crit}
    {D₁ : GradientLikeStrip fiveModel g₁ a b crit}
    (F : RelativeGradientFlow D) (F₁ : RelativeGradientFlow D₁)
    {φ : CappedCylinder (U:Set P)→ℝ} (hφ : Continuous φ) {m M₀ : ℝ}
    (hm : 0<m) (hb : ∀ x, m≤φ x ∧ φ x≤M₀)
    (hV : ∀ x, D₁.V x=φ x • D.V x)
    {p : CappedCylinder (U:Set P)} {hp : p∈crit}
    (hχp : (D₁.chart p hp).χ=(D.chart p hp).χ) (hrmp : D₁.rm p hp=D.rm p hp) :
    F₁.indexZeroBasin p hp=F.indexZeroBasin p hp := by
  ext x
  simp only [RelativeGradientFlow.indexZeroBasin,mem_ofPred_eq,hχp,hrmp]
  exact PositiveTimeChange.exists_native_nonneg_flow_mem_iff F F₁ hφ hm hb hV x _

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
/-- Canonical coordinates of the actual index-one arm; this removes chart
proof data when comparing two functions with the same chart map and index. -/
theorem native_armPt_eq_ite {q : CappedCylinder (U:Set P)}
    (d : MorseNormalChart fiveModel g q) (hk : d.k=1) (ε : ℝ) (i : Fin 2) :
    NativeBridgeArmGeometry.armPt d hk ε i=fun j : Fin 5 =>
      if (j:ℕ)=0 then (if i=0 then 1 else -1)*Real.sqrt (2*ε) else 0 := by
  funext j
  unfold NativeBridgeArmGeometry.armPt recombine
  by_cases hj : (j:ℕ)<d.k
  · rw [dite_eq_left hj,ite_eq_left (by omega : (j:ℕ)=0)]
    have hj0 : (⟨(j:ℕ),hj⟩ : Fin d.k)=⟨0,by omega⟩ := Fin.ext (by omega)
    rw [hj0]
    split_ifs <;> simp
  · rw [dite_eq_right hj,ite_eq_right (by omega : ¬(j:ℕ)=0)]
    rfl

/-- The exact native good-pair predicate transports through unchanged arm
coordinates and the proved positive-time basin equality. -/
theorem nativeGoodPairAt_of_positive_scalar
    {D : GradientLikeStrip fiveModel g a b crit}
    {D₁ : GradientLikeStrip fiveModel g₁ a b crit}
    (F : RelativeGradientFlow D) (F₁ : RelativeGradientFlow D₁)
    {φ : CappedCylinder (U:Set P)→ℝ} (hφ : Continuous φ) {m M₀ : ℝ}
    (hm : 0<m) (hb : ∀ x, m≤φ x ∧ φ x≤M₀)
    (hV : ∀ x, D₁.V x=φ x • D.V x)
    {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}
    (hχp : (D₁.chart p hp).χ=(D.chart p hp).χ)
    (hχq : (D₁.chart q hq).χ=(D.chart q hq).χ)
    (hkp : (D₁.chart p hp).k=(D.chart p hp).k)
    (hkq : (D₁.chart q hq).k=(D.chart q hq).k)
    (hrmp : D₁.rm p hp=D.rm p hp) {ε : ℝ}
    (hgood : F.nativeGoodPairAt ε p q hp hq) : F₁.nativeGoodPairAt ε p q hp hq := by
  have hbasin := native_indexZeroBasin_eq_of_positive_scalar F F₁ hφ hm hb hV hχp hrmp
  obtain ⟨h0,h1,i,hi,hi'⟩ := hgood
  have h1' : (D₁.chart q hq).k=1 := hkq.trans h1
  refine ⟨hkp.trans h0,h1',i,?_,?_⟩
  · rw [hχq,native_armPt_eq_ite,←native_armPt_eq_ite (D.chart q hq) h1,hbasin]
    exact hi
  · rw [hχq,native_armPt_eq_ite,←native_armPt_eq_ite (D.chart q hq) h1,hbasin]
    exact hi'

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
