import NativeCrossingRegionTarget
import NativeQPositiveFaceFinal
import NativeMiddleNewFlowEscape
import NativePNormalizedDefect

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativeLevelTransitionTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

open NativeCrossingRegionTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)
  (G : NativeGood C K hg hε hchart hlt)
local notation "k" => (parameters C K hg hε hchart hlt)

theorem pClosedAnnulus_subset_closedBall (ρs : ℝ) :
    pClosedAnnulus C ρs⊆NativePFirstAxialEntryTargets.pClosedBall C :=
  image_mono (fun _ hy=>hy.2)

include hε hchart in
theorem pClosedAnnulus_subset_pBall (ρs : ℝ) : pClosedAnnulus C ρs⊆pBall C := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,(pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) hy.2 2).trans_lt
    (PInnerAngularExit.rhoB_sq_lt_three C hε hchart),rfl⟩

theorem isCompact_pClosedAnnulus (ρs : ℝ) : IsCompact (pClosedAnnulus C ρs) := by
  have hc : IsCompact {y : Fin 5→ℝ | ρs≤morseNorm 5 y ∧ morseNorm 5 y≤C.data.ρB} :=
    (isCompact_morseNorm_le C.data.ρB).of_isClosed_subset
      ((isClosed_le continuous_const continuous_morseNorm).inter
        (isClosed_le continuous_morseNorm continuous_const)) (fun _ hy=>hy.2)
  exact hc.image_of_continuousOn ((D.chart p hp).χ.continuousOn.mono
    (fun _ hy=>PFirstAxialEntry.closed_coordinate_source C hy.2))

theorem pClosedAnnulus_inverse {ρs : ℝ} {x : CappedCylinder (U:Set P)}
    (hx : x∈pClosedAnnulus C ρs) :
    ρs≤morseNorm 5 ((D.chart p hp).χ.symm x) ∧
      morseNorm 5 ((D.chart p hp).χ.symm x)≤C.data.ρB := by
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [(D.chart p hp).χ.left_inv (PFirstAxialEntry.closed_coordinate_source C hy.2)]

include G

theorem qPositive_subset_qBall :
    NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt⊆qBall C := by
  intro x hx
  have hQ := NativeQPositiveFaceCore.positive_subset D F hp hq hg hε hchart hlt C K hx
  obtain ⟨_,hsq,hχ⟩ := NativeQPositiveFaceCore.q_inverse D F hp hq hg hε hchart hlt C K G hQ
  exact ⟨(D.chart q hq).χ.symm x,hsq,hχ⟩

theorem qPositive_inverse {x : CappedCylinder (U:Set P)}
    (hx : x∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt) :
    (D.chart q hq).χ.symm x∈NativeQPositiveFaceTargets.qPositiveCoordinateRegion C K hg hε hchart hlt := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hyQ : y∈NativeQRegionGeometryTargets.qCoordinateRegion C K hg hε hchart hlt :=
    ⟨by linarith [hy.1,K.hδ],hy.2.1,hy.2.2.1⟩
  have hs := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
    D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hyQ
  rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y
    (((k).norm_lt_rm_of_sq_lt_three_ε hq hs).le.trans (D.hrm q hq).2))]
  exact hy

theorem hi₁_le_of_qPositive {x : CappedCylinder (U:Set P)}
    (hx : x∈NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt) :
    (k).middle.hi₁≤g x := by
  obtain ⟨y,hy,rfl⟩ := hx
  have hyQ : y∈NativeQRegionGeometryTargets.qCoordinateRegion C K hg hε hchart hlt :=
    ⟨by linarith [hy.1,K.hδ],hy.2.1,hy.2.2.1⟩
  have hs := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
    D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hyQ
  have hform := (D.chart q hq).hnorm y (((k).norm_lt_rm_of_sq_lt_three_ε hq hs).le.trans (D.hrm q hq).2)
  rw [morseNormalForm_split,CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq] at hform
  change g q-C.data.ν-bufferEta D hp hq ε/4≤_
  have hb : (k).uB^2=2*C.data.ν+bufferEta D hp hq ε/2 := by
    have hUB : (k).uB=Real.sqrt (2*C.data.ν+bufferEta D hp hq ε/2) := by
      rw [C.nu_eq]
      rfl
    have hη : 0<bufferEta D hp hq ε := (k).middle.hη
    rw [hUB,Real.sq_sqrt (by linarith [C.data.hν])]
  have hy2 : CancelModel.uq (D.chart q hq).hk C.data.hkq y^2≤
      (k).uB^2+‖posPart (D.chart q hq).hk y‖^2 := hy.2.1
  rw [hb] at hy2
  linarith

theorem isCompact_qPositive :
    IsCompact (NativeQPositiveFaceTargets.qPositiveRegion C K hg hε hchart hlt) := by
  let Qc := NativeQPositiveFaceTargets.qPositiveCoordinateRegion C K hg hε hchart hlt
  have hu : Continuous (fun y : Fin 5→ℝ => CancelModel.uq (D.chart q hq).hk C.data.hkq y) :=
    (CancelModel.contDiff_uq _ _).continuous
  have hv : Continuous (fun y : Fin 5→ℝ => ‖posPart (D.chart q hq).hk y‖) :=
    (ModelField.posPartL (D.chart q hq).hk).continuous.norm
  have hQ : Continuous (NativeQPositiveFaceTargets.qNormProductSq C) :=
    ((ModelField.negPartL (D.chart q hq).hk).continuous.norm.pow 2).mul (hv.pow 2)
  have hcl : IsClosed Qc :=
    (isClosed_le continuous_const (continuous_const.mul hu)).inter
      ((isClosed_le (hu.pow 2) (continuous_const.add (hv.pow 2))).inter
        ((isClosed_le hv continuous_const).inter (isClosed_le hQ continuous_const)))
  have hsq : ∀ y∈Qc, morseNorm 5 y^2<3*ε := by
    intro y hy
    exact (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof
      D F hp hq hg hε hchart hlt C K G).norm_sq_lt y
        ⟨by linarith [hy.1,K.hδ],hy.2.1,hy.2.2.1⟩
  have hc : IsCompact Qc := (isCompact_morseNorm_le (Real.sqrt (3*ε))).of_isClosed_subset
    hcl (fun y hy=>Real.le_sqrt_of_sq_le (hsq y hy).le)
  exact hc.image_of_continuousOn ((D.chart q hq).χ.continuousOn.mono (fun y hy=>
    (D.chart q hq).hsrc y (((k).norm_lt_rm_of_sq_lt_three_ε hq (hsq y hy)).le.trans (D.hrm q hq).2)))

theorem isCompact_crossingRegion (ρs : ℝ) :
    IsCompact (crossingRegion C K hg hε hchart hlt ρs) :=
  ((isCompact_pClosedAnnulus D F hp hq C ρs).union
    (NativeMiddleNewFlowEscape.compact_middle D F hp hq hg hε hchart hlt ⟨C,K⟩)).union
      (isCompact_qPositive D F hg hp hq hε hchart hlt C K G)

theorem isCompact_qNonpositive : IsCompact (qNonpositiveChartRegion C) := by
  have hcl : IsClosed {y : Fin 5→ℝ | morseNorm 5 y^2≤3*ε ∧
      C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq y≤0} :=
    (isClosed_le (continuous_morseNorm.pow 2) continuous_const).inter
      (isClosed_le (continuous_const.mul (CancelModel.contDiff_uq _ _).continuous) continuous_const)
  have hc := (isCompact_morseNorm_le (Real.sqrt (3*ε))).of_isClosed_subset hcl
    (fun y hy=>Real.le_sqrt_of_sq_le hy.1)
  exact hc.image_of_continuousOn ((D.chart q hq).χ.continuousOn.mono (fun y hy=>by
    apply (D.chart q hq).hsrc y
    have hlt : morseNorm 5 y<D.rm q hq := by
      apply lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le
      linarith [(hchart q hq).2,hy.1]
    exact hlt.le.trans (D.hrm q hq).2))

theorem isClosed_crossingExitSet {ρs : ℝ} (hsB : ρs<C.data.ρB) :
    IsClosed (crossingExitSet C K hg hε hchart hlt ρs) := by
  have hc := (isCompact_morseNorm_le C.data.ρB).of_isClosed_subset
    (isClosed_eq continuous_morseNorm continuous_const)
    (fun y (hy : morseNorm 5 y=ρs)=>hy.le.trans hsB.le)
  have hpcl : IsCompact ((D.chart p hp).χ '' {y | morseNorm 5 y=ρs}) :=
    hc.image_of_continuousOn ((D.chart p hp).χ.continuousOn.mono
      (fun _ hy=>PFirstAxialEntry.closed_coordinate_source C (hy.le.trans hsB.le)))
  exact hpcl.isClosed.union ((isCompact_qPositive D F hg hp hq hε hchart hlt C K G).isClosed.inter
    (isCompact_qNonpositive D F hg hp hq hε hchart hlt C K G).isClosed)

end Poincare4D.NativeRelativeCriticalSwap.CrossingRegion
