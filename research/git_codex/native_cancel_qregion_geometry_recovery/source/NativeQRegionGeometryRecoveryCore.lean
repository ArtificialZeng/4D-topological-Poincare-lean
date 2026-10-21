import NativeQRegionGeometryTarget

/-! Actual geometric recovery of ORIGINAL DS199. The two reserved numerical
outputs are explicit temporary inputs only to this core. No compactness,
chart-source, height-band, or desired geometry certificate is an input. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryRecoveryCore
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance


open GoodCancelConsts
section SameData
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}

open NativeQRegionGeometryTargets
variable (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
local notation "k" => GoodCancelConsts.parameters C K hg hε hchart hlt
local notation "ρ" => GoodCancelConsts.νMax C K hg hε hchart hlt
local notation "Qcoord" => NativeQRegionGeometryTargets.qCoordinateRegion C K hg hε hchart hlt

/-- Genuine geometric four-field producer, assembled with exactly the two
reserved numerical outputs. The final recovery will eliminate these inputs
using the separate DS200 actual numeric producer from the SAME G. -/
theorem geometry_of_numeric
    (hνsq : (ρ)^2=(GoodCancelConsts.νm C K)^2+K.τ^2*(k).uB^2+2*K.δ^2)
    (hwidth : (k).uB^2+2*(ρ)^2<3*ε) :
    NativeQRegionGeometry C K hg hε hchart hlt := by
  have hnorm : ∀ y∈Qcoord, morseNorm 5 y^2<3*ε := by
    intro y hy
    have h1 := CancelModel.morseNorm_sq_eq_uq (D.chart q hq).hk C.data.hkq y
    have h2 := hy.2.1
    have h3 : ‖posPart (D.chart q hq).hk y‖^2≤(ρ)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy.2.2 2
    nlinarith
  have hclosed : IsClosed Qcoord :=
    (isClosed_le continuous_const (continuous_const.mul
      (CancelModel.continuous_uq (D.chart q hq).hk C.data.hkq))).inter
      ((isClosed_le ((CancelModel.continuous_uq (D.chart q hq).hk C.data.hkq).pow 2)
        (continuous_const.add (CancelModel.continuous_normSq_posPart (D.chart q hq).hk))).inter
          (isClosed_le (ModelField.posPartL (D.chart q hq).hk).continuous.norm continuous_const))
  have hbound : Qcoord⊆{y | morseNorm 5 y≤Real.sqrt (3*ε)} :=
    fun y hy=>Real.le_sqrt_of_sq_le (hnorm y hy).le
  have hcompact : IsCompact Qcoord :=
    (isCompact_morseNorm_le (Real.sqrt (3*ε))).of_isClosed_subset hclosed hbound
  have hsrc : Qcoord⊆(D.chart q hq).χ.source := by
    intro y hy
    exact (D.chart q hq).hsrc y
      (((k).norm_lt_rm_of_sq_lt_three_ε hq (hnorm y hy)).le.trans (D.hrm q hq).2)
  have himage : IsCompact (NativeQRegionGeometryTargets.qRegion C K hg hε hchart hlt) :=
    hcompact.image_of_continuousOn ((D.chart q hq).χ.continuousOn.mono hsrc)
  refine ⟨hνsq,hwidth,hnorm,hcompact,himage,?_⟩
  intro y hy hv
  have hyR := ((k).norm_lt_rm_of_sq_lt_three_ε hq (hnorm y hy)).le.trans (D.hrm q hq).2
  have hfx : g ((D.chart q hq).χ y)=g q-CancelModel.uq (D.chart q hq).hk C.data.hkq y^2/2 := by
    rw [(D.chart q hq).hnorm y hyR,morseNormalForm_split,hv,norm_zero,
      CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq]
    ring
  have buf := CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt
  have hη : 0<bufferEta D hp hq ε := buf.eta_pos
  have hUB : (k).uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by
    rw [C.nu_eq]
    rfl
  have hUBsq : (k).uB^2=2*C.data.ν+bufferEta D hp hq ε/2 := by
    rw [hUB,Real.sq_sqrt (by linarith [C.data.hν] : 0≤2*C.data.ν+bufferEta D hp hq ε/2)]
  have hu : CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤(k).uB^2 := by
    simpa only [hv,norm_zero,show (0:ℝ)^2=0 by norm_num,add_zero] using hy.2.1
  change g q-C.data.ν-bufferEta D hp hq ε/4≤g ((D.chart q hq).χ y)
  rw [hfx]
  linarith

#print axioms geometry_of_numeric
end SameData
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionGeometryRecoveryCore
