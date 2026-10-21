import NativeQSideGeometry

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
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


open GoodCancelConsts NativeQRegionGeometryTargets NativeQPositiveFaceTargets NativeQSideBottomTargets
open NativeQChartFlowODETargets NativeQPositiveCoefficientTargets NativeTransverseFieldTargets NativeQChartZTargets
variable [T2Space P] {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε) (G : NativeGood C K hg hε hchart hlt)
local notation "ν" => (GoodCancelConsts.νMax C K hg hε hchart hlt)
local notation "Q" => (qRegion C K hg hε hchart hlt)
local notation "N" => (qNegativeRegion C K hg hε hchart hlt)
local notation "A" => (qAxis C K hg hε hchart hlt)
local notation "Bq" => ((D.chart q hq).χ '' {y | morseNorm 5 y^2<3*ε})

include G

theorem ball_inverse {x : CappedCylinder (U:Set P)} (hx : x∈Bq) :
    morseNorm 5 ((D.chart q hq).χ.symm x)^2<3*ε ∧ (D.chart q hq).χ ((D.chart q hq).χ.symm x)=x := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y
    (((GoodCancelConsts.parameters C K hg hε hchart hlt).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2))]
  exact ⟨hy,rfl⟩

theorem region_ball : Q⊆Bq := by
  rintro x ⟨y,hy,rfl⟩
  exact ⟨y,(NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).norm_sq_lt y hy,rfl⟩

theorem ball_open : IsOpen Bq := by
  exact (D.chart q hq).χ.isOpen_image_of_subset_source
    (isOpen_lt (continuous_morseNorm.pow 2) continuous_const)
    (fun y hy=>(D.chart q hq).hsrc y (((GoodCancelConsts.parameters C K hg hε hchart hlt).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2))

theorem ball_symm_cont : ContinuousOn (D.chart q hq).χ.symm Bq := by
  apply (D.chart q hq).χ.continuousOn_symm.mono
  rintro x ⟨y,hy,rfl⟩
  exact (D.chart q hq).χ.map_source ((D.chart q hq).hsrc y (((GoodCancelConsts.parameters C K hg hε hchart hlt).norm_lt_rm_of_sq_lt_three_ε hq hy).le.trans (D.hrm q hq).2))

theorem ball_open_signed {P' : ℝ→Prop} (hP : IsOpen {u | P' u}) :
    IsOpen (Bq∩{x | P' (C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm x))}) :=
  ContinuousOn.isOpen_inter_preimage
    (continuousOn_const.mul ((CancelModel.continuous_uq _ _).comp_continuousOn
      (ball_symm_cont D F hg hp hq hε hchart hlt C K G)))
    (ball_open D F hg hp hq hε hchart hlt C K G) hP

theorem compact_image_of_le {S : Set (Fin 5→ℝ)} (hc : IsClosed S)
    (hb : ∀ y∈S, morseNorm 5 y^2≤3*ε) : IsCompact ((D.chart q hq).χ '' S) := by
  have hsrc : S⊆(D.chart q hq).χ.source := by
    intro y hy
    apply (D.chart q hq).hsrc
    have hlt : morseNorm 5 y<D.rm q hq := lt_of_pow_lt_pow_left₀ 2 (D.rm_pos q hq).le (by linarith [hb y hy,(hchart q hq).2])
    exact hlt.le.trans (D.hrm q hq).2
  exact ((isCompact_morseNorm_le (Real.sqrt (3*ε))).of_isClosed_subset hc
    (fun y hy=>Real.le_sqrt_of_sq_le (hb y hy))).image_of_continuousOn ((D.chart q hq).χ.continuousOn.mono hsrc)

theorem negative_compact : IsCompact N := by
  apply compact_image_of_le D F hg hp hq hε hchart hlt C K G
  · exact (isClosed_le continuous_const (continuous_const.mul (CancelModel.continuous_uq _ _))).inter
      ((isClosed_le (continuous_const.mul (CancelModel.continuous_uq _ _)) continuous_const).inter
        (isClosed_le (ModelField.posPartL (D.chart q hq).hk).continuous.norm continuous_const))
  · intro y hy
    exact ((NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).norm_sq_lt y
      (negative_coordinates_subset D F hg hp hq hε hchart hlt C K G hy)).le

theorem axis_compact : IsCompact A := by
  apply compact_image_of_le D F hg hp hq hε hchart hlt C K G
  · exact (isClosed_eq (ModelField.posPartL (D.chart q hq).hk).continuous continuous_const).inter
      ((isClosed_le continuous_const (continuous_const.mul (CancelModel.continuous_uq _ _))).inter
        (isClosed_le ((CancelModel.continuous_uq _ _).pow 2) continuous_const))
  · intro y hy
    exact ((NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).norm_sq_lt y
      (axis_coordinates_subset D F hg hp hq hε hchart hlt C K G hy)).le

theorem lower_closed : IsClosed (NativeQRegionFaceTargets.qLowerExitRegion C K) := by
  apply IsCompact.isClosed
  apply compact_image_of_le D F hg hp hq hε hchart hlt C K G
  · exact (isClosed_le (continuous_morseNorm.pow 2) continuous_const).inter
      (isClosed_le (continuous_const.mul (CancelModel.continuous_uq _ _)) continuous_const)
  · exact fun _ hy=>hy.1

theorem nonpositive_closed : IsClosed (qNonpositiveChartRegion C) := by
  apply IsCompact.isClosed
  apply compact_image_of_le D F hg hp hq hε hchart hlt C K G
  · exact (isClosed_le (continuous_morseNorm.pow 2) continuous_const).inter
      (isClosed_le (continuous_const.mul (CancelModel.continuous_uq _ _)) continuous_const)
  · exact fun _ hy=>hy.1

theorem negative_inverse {x : CappedCylinder (U:Set P)} (hx : x∈N) :
    (D.chart q hq).χ.symm x∈qNegativeCoordinateRegion C K hg hε hchart hlt := by
  obtain ⟨y,hy,rfl⟩ := hx
  have H := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).norm_sq_lt y
    (negative_coordinates_subset D F hg hp hq hε hchart hlt C K G hy)
  rwa [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y (((GoodCancelConsts.parameters C K hg hε hchart hlt).norm_lt_rm_of_sq_lt_three_ε hq H).le.trans (D.hrm q hq).2))]

theorem axis_inverse {x : CappedCylinder (U:Set P)} (hx : x∈A) :
    (D.chart q hq).χ.symm x∈qAxisCoordinates C K hg hε hchart hlt := by
  obtain ⟨y,hy,rfl⟩ := hx
  have H := (NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G).norm_sq_lt y
    (axis_coordinates_subset D F hg hp hq hε hchart hlt C K G hy)
  rwa [(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc y (((GoodCancelConsts.parameters C K hg hε hchart hlt).norm_lt_rm_of_sq_lt_three_ε hq H).le.trans (D.hrm q hq).2))]

variable (Φ : Flow ℝ (CappedCylinder (U:Set P)))
  (hcurve : ∀ z, IsMIntegralCurve (fun t=>Φ t z) (GoodCancelConsts.parameters C K hg hε hchart hlt).field)
include hcurve

theorem antitone_pos_on {x : CappedCylinder (U:Set P)} {t₀ t₁ : ℝ}
    (hall : ∀ s∈Icc t₀ t₁, Φ s x∈Bq) :
    AntitoneOn (fun s=>‖posPart (D.chart q hq).hk ((D.chart q hq).χ.symm (Φ s x))‖^2) (Icc t₀ t₁) := by
  have hd := fun s hs => (NativeQPositiveLyapunovTargets.nativeQPositiveLyapunovTarget_proof
    D F hp hq hg hε hchart hlt ⟨C,K⟩).2 Φ hcurve x s (hall s hs)
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t₁)
    (fun s hs=>(hd s hs).1.continuousAt.continuousWithinAt)
    (fun s hs=>(hd s (interior_subset hs)).1.hasDerivWithinAt)
    (fun s hs=>(hd s (interior_subset hs)).2.1)

theorem signed_nonpos_on {x : CappedCylinder (U:Set P)} {t₀ t₁ : ℝ}
    (hall : ∀ s∈Icc t₀ t₁, Φ s x∈Bq)
    (h0 : C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ t₀ x))≤0) :
    ∀ s∈Icc t₀ t₁, C.σ*CancelModel.uq (D.chart q hq).hk C.data.hkq ((D.chart q hq).χ.symm (Φ s x))≤0 := by
  let y := fun s : ℝ=>(D.chart q hq).χ.symm (Φ s x)
  obtain ⟨M,hM⟩ := (isCompact_morseNorm_le (Real.sqrt (3*ε))).exists_bound_of_continuousOn
    (ModelField.continuous_theta (D.chart q hq).hr₀).continuousOn
  apply NativeQPositiveFaceCore.nonpos_of_deriv_le_mul (K:=M)
    (h':=fun s=>C.σ*qAxialRate (GoodCancelConsts.parameters C K hg hε hchart hlt) (y s))
  · intro s hs
    exact ((NativeQChartFlowODERecovery.nativeQChartFlowODETarget_holds D F hp hq hg hε hchart hlt ⟨C,K⟩ Φ hcurve x s (hall s hs)).2.2).const_mul C.σ
  · exact h0
  · intro s hs hu
    apply (NativeQPositiveFaceCore.rate_bounds D F hp hq hg hε hchart hlt C K (y s) hu).1.trans
    apply mul_le_mul_of_nonneg_right _ hu
    have hm := hM (y s) (Real.le_sqrt_of_sq_le (ball_inverse D F hg hp hq hε hchart hlt C K G (hall s hs)).1.le)
    exact (le_abs_self _).trans hm

end Poincare4D.NativeRelativeCriticalSwap.NativeQSideBottom
