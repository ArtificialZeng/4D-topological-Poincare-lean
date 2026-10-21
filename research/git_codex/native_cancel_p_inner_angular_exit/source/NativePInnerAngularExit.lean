import NativePInnerAngularExitTarget
import FlowCompactLyapunov

/-! Actual compact-region and curve verification for the same native S.
The radial-sign premise H is explicit in the conditional core; the frozen
raw target itself has no H. Reference CancelFlow1423--1460,1776--1815. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.PInnerAngularExit
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone GoodCancelConsts NativeFullCancelConstsTargets
open NativePInnerAngularExitTargets NativePChartRadialDefect
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p∈({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))} {ε : ℝ}
  (C : CanonicalBufferCone D F hp hq ε)
  (K : NativeFullCancelConsts C.data C.σ ε)

/-- Every literal inner-angular coordinate lies in the same closed rhoB ball. -/
theorem coordinate_norm_le {ρs : ℝ} (hsB : ρs≤C.data.ρB) {y : Fin 5→ℝ}
    (hy : y∈pInnerAngularCoordinates C K ρs) : morseNorm 5 y≤C.data.ρB := by
  rcases hy with h | h
  · exact h.trans hsB
  · exact h.2.1

/-- The actual coordinate inverse is valid on the entire closed region. -/
theorem coordinate_source {ρs : ℝ} (hsB : ρs≤C.data.ρB) {y : Fin 5→ℝ}
    (hy : y∈pInnerAngularCoordinates C K ρs) : y∈(D.chart p hp).χ.source :=
  (D.chart p hp).hball (mem_ball_of_morseNorm_lt
    ((coordinate_norm_le C K hsB hy).trans_lt (C.data.right.trans (D.rm_lt_R' p hp))))

/-- Real compactness of the literal original p-chart region. The normalized
axial defect is used only on the annulus bounded away from zero. -/
theorem isCompact_region {ρs : ℝ} (hsA : C.data.ρA≤ρs) (hsB : ρs<C.data.ρB) :
    IsCompact (pInnerAngularRegion C K ρs) := by
  have hs0 : 0<ρs := ((D.chart p hp).hr₀.trans C.data.left).trans_le hsA
  have hc : ContinuousOn (CancelModel.axialDefect C.e₁) {y : Fin 5→ℝ | ρs≤morseNorm 5 y} := by
    intro y hy
    have hy0 : y≠0 := by
      rintro rfl
      change ρs≤morseNorm 5 (0 : Fin 5→ℝ) at hy
      rw [morseNorm_zero] at hy
      linarith
    exact (CancelModel.contDiffAt_axialDefect C.e₁ hy0).continuousAt.continuousWithinAt
  have hpre : IsClosed ({y : Fin 5→ℝ | ρs≤morseNorm 5 y} ∩
      (CancelModel.axialDefect C.e₁) ⁻¹' Ici (K.τ^2/4)) :=
    hc.preimage_isClosed_of_isClosed (isClosed_le continuous_const continuous_morseNorm) isClosed_Ici
  have hclosed : IsClosed (pInnerAngularCoordinates C K ρs) := by
    have heq : pInnerAngularCoordinates C K ρs =
        {y : Fin 5→ℝ | morseNorm 5 y≤ρs} ∪
        (({y : Fin 5→ℝ | ρs≤morseNorm 5 y} ∩
          (CancelModel.axialDefect C.e₁) ⁻¹' Ici (K.τ^2/4)) ∩
          {y : Fin 5→ℝ | morseNorm 5 y≤C.data.ρB}) := by
      ext y
      simp only [pInnerAngularCoordinates,mem_ofPred_eq,mem_union,mem_inter_iff,mem_preimage,mem_Ici]
      tauto
    rw [heq]
    exact (isClosed_le continuous_morseNorm continuous_const).union
      (hpre.inter (isClosed_le continuous_morseNorm continuous_const))
  have hcoord : IsCompact (pInnerAngularCoordinates C K ρs) :=
    (isCompact_morseNorm_le C.data.ρB).of_isClosed_subset hclosed
      (fun y hy => coordinate_norm_le C K hsB.le hy)
  exact hcoord.image_of_continuousOn ((D.chart p hp).χ.continuousOn.mono
    (fun y hy => coordinate_source C K hsB.le hy))

/-- The original inverse chart is genuinely continuous on the actual region. -/
theorem continuousOn_inverse {ρs : ℝ} (hsB : ρs≤C.data.ρB) :
    ContinuousOn (D.chart p hp).χ.symm (pInnerAngularRegion C K ρs) := by
  refine (D.chart p hp).χ.symm.continuousOn.mono ?_
  rintro x ⟨y,hy,rfl⟩
  exact (D.chart p hp).χ.map_source (coordinate_source C K hsB hy)

/-- Membership is transferred through the actual chart inverse, not postulated. -/
theorem inverse_mem {ρs : ℝ} (hsB : ρs≤C.data.ρB) {x : CappedCylinder (U:Set P)}
    (hx : x∈pInnerAngularRegion C K ρs) :
    (D.chart p hp).χ.symm x∈pInnerAngularCoordinates C K ρs := by
  obtain ⟨y,hy,rfl⟩ := hx
  rw [(D.chart p hp).χ.left_inv (coordinate_source C K hsB hy)]
  exact hy

/-- The literal canonical closed radius is inside the actual derivative ball. -/
theorem rhoB_sq_lt_three (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2) :
    C.data.ρB^2<3*ε := by
  have hη : 0<bufferEta D hp hq ε := GoodWidthNumeric.bufferEta_pos_of_chart hchart
  have hηle : bufferEta D hp hq ε≤(lowerEps D hp ε-(D.chart p hp).r₀^2/2)/2 := by
    have h := min_le_left (lowerEps D hp ε-(D.chart p hp).r₀^2/2)
      (upperEps D hq ε-(D.chart q hq).r₀^2/2)
    unfold bufferEta
    linarith
  have hB2 : C.data.ρB^2=2*lowerEps D hp ε+bufferEta D hp hq ε/2 := by
    rw [C.rhoB_eq]
    unfold rhoB
    exact Real.sq_sqrt (by unfold lowerEps;positivity)
  rw [hB2]
  unfold lowerEps at hηle ⊢
  linarith [(hchart p hp).1]

/-- Every actual region point is in the actual open p-ball where the same S's
coordinate and radial derivatives were already proved. -/
theorem region_subset_pBall (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    {ρs : ℝ} (hsB : ρs≤C.data.ρB) :
    pInnerAngularRegion C K ρs ⊆ (D.chart p hp).χ '' {y | morseNorm 5 y^2<3*ε} := by
  rintro x ⟨y,hy,rfl⟩
  refine ⟨y,?_,rfl⟩
  have h := pow_le_pow_left₀ (ModelField.morseNorm_nonneg y) (coordinate_norm_le C K hsB hy) 2
  exact h.trans_lt (rhoB_sq_lt_three C hε hchart)

/-- Public stronger output: preserve the SAME selected rhoS and its actual
cutoff/angular controls together with finite exit. The frozen weaker target
remains unchanged and is obtained by projection. -/
def nativePInnerAngularExitWithControlsTarget [_instT2 : T2Space P] : Prop :=
  ∀ {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε)
    (_G : NativeGood C K hg hε hchart hlt)
    (Φ : Flow ℝ (CappedCylinder (U:Set P))),
    let k := GoodCancelConsts.parameters C K hg hε hchart hlt
    (∀ z, IsMIntegralCurve (fun t=>Φ t z) k.field) →
    ∃ ρs : ℝ, C.data.ρA≤ρs ∧ ρs<C.data.ρB ∧
      (∀ y : Fin 5→ℝ, morseNorm 5 y≤ρs →
        9/10≤CancelModel.ψp C.data.ρA C.data.ρB y) ∧
      (∀ y∈pInnerAngularCoordinates C K ρs,
        PAngularControlTargets.pReversalWeight k y≤1/10) ∧
      ∀ x∈pInnerAngularRegion C K ρs,
        ∃ t : ℝ, 0≤t ∧ Φ t x∉pInnerAngularRegion C K ρs

/-- Conditional ONLY on the explicitly named genuine pointwise sign target.
All actual compactness, inverse-chart and same-field curve checks are proved
here. The final raw target contains no H and is not asserted without its real
supplier. -/
theorem nativePInnerAngularExit_with_controls_of_radialSign [T2Space P]
    (H : PRadialSignTargets.nativePRadialSignTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativePInnerAngularExitWithControlsTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ
  obtain ⟨ρs,hAs,hsB,hcut,hsign⟩ := H D F hg hp hq hε hchart hlt C K G
  have hball := region_subset_pBall C K hε hchart hsB.le
  have hinv := continuousOn_inverse C K hsB.le
  have hRc : Continuous (radialDefect C.e₁) :=
    (continuous_morseNorm.pow 2).sub ((CancelModel.continuous_axial C.e₁).mul continuous_morseNorm)
  refine ⟨ρs,hAs,hsB,hcut,?_,?_⟩
  · intro y hy
    exact (hsign y hy).1
  · apply FlowCompactLyapunov.exists_exit_of_lyapunov_pair Φ (isCompact_region C K hAs hsB)
      (L₁:=fun x=>radialDefect C.e₁ ((D.chart p hp).χ.symm x))
      (L₂:=fun x=>CancelModel.axial C.e₁ ((D.chart p hp).χ.symm x))
      (hRc.comp_continuousOn hinv) ((CancelModel.continuous_axial C.e₁).comp_continuousOn hinv)
      (Z:={x | radialDefect C.e₁ ((D.chart p hp).χ.symm x)=0})
    · intro x hx
      have hy := inverse_mem C K hsB.le hx
      obtain ⟨-,hrate,hzero⟩ := hsign ((D.chart p hp).χ.symm x) hy
      have hd := PChartFlowRates.radialDefect_rate k Φ hΦ x 0 (by
        rw [Φ.map_zero_apply]
        exact hball hx) C.e₁
      rw [Φ.map_zero_apply] at hd
      exact ⟨_,hrate,hd,hzero⟩
    · rintro x ⟨hx,hR⟩
      have hy := inverse_mem C K hsB.le hx
      have hc := PChartFlowRates.coordinate_rate k Φ hΦ x 0 (by
        rw [Φ.map_zero_apply]
        exact hball hx)
      rw [Φ.map_zero_apply] at hc
      have hd := (CancelModel.hasFDerivAt_axial C.e₁ ((D.chart p hp).χ.symm (Φ 0 x))).comp_hasDerivAt 0 hc
      have hd' : HasDerivAt (fun t=>CancelModel.axial C.e₁ ((D.chart p hp).χ.symm (Φ t x)))
          (CancelModel.axial C.e₁ (PChartFlowRates.actualPVelocity k ((D.chart p hp).χ.symm x))) 0 := by
        refine hd.congr_deriv ?_
        rw [CancelModel.dotL_apply,CancelModel.axial,CancelModel.dot_comm]
      have hpos := PAxisPositiveVelocity.nativePAxisPositiveVelocityTarget_holds
        D F hg hp hq hε hchart hlt C K G ((D.chart p hp).χ.symm x)
        (coordinate_norm_le C K hsB.le hy) hR
      exact ⟨_,hpos,hd'⟩
/-- Projection to the unchanged original raw target; no witness is reselected. -/
theorem nativePInnerAngularExit_of_radialSign [T2Space P]
    (H : PRadialSignTargets.nativePRadialSignTarget
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)) :
    nativePInnerAngularExitTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hg hp hq ε hε hchart hlt C K G Φ k hΦ
  obtain ⟨ρs,hAs,hsB,-,-,hexit⟩ := nativePInnerAngularExit_with_controls_of_radialSign H
    D F hg hp hq hε hchart hlt C K G Φ hΦ
  exact ⟨ρs,hAs,hsB,hexit⟩

#print axioms nativePInnerAngularExit_with_controls_of_radialSign
#print axioms nativePInnerAngularExit_of_radialSign
end Poincare4D.NativeRelativeCriticalSwap.PInnerAngularExit
