import NativeCancelFlowLaws

/-! Exact actual middle finite-exit target. No Good, compactness, derivative,
flow, uniqueness or desired-exit certificate is a raw input. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowDerivatives
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets NativeFullCancelConstsTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {p q : CappedCylinder (U:Set P)}
  (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (CC : CanonicalFullCancelConsts D F hp hq ε)
local notation "k" => (canonicalFieldParameters D F hp hq hg hε hchart hlt CC)
open NativeCancelFieldAssembly.Parameters NativeMiddleField.Parameters
open DifferentialGeometry.Topology.Morse.CellAttachment CancelModel

/-- Both chart perturbations vanish throughout the actual closed middle band.
The support geometry is DS185, and the only comparison is the literal original
Morse normal form at the two canonical cutoff radii. -/
theorem pushes_zero {x : CappedCylinder (U:Set P)}
    (hlo : (k).middle.lo₂ ≤ g x) (hhi : g x ≤ (k).middle.hi₁) :
    (k).pPush x=0 ∧ (k).qPush x=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,
    ⟨hρA,_,hρAB,_,_,hρBR⟩,⟨huA,_,huAB,_,_,_⟩,
    _,hρBsq,_,huBsq,_,_,hsupp⟩ :=
    NativeCancelSupportTargets.nativeCancelSupportTarget_proof D F hg hp hq
      (k).hkp (k).middle.hkq hε hchart hlt
  obtain ⟨_,_,hKpnorm,hKqnorm,_,_,_,_,_,_,_,_,_⟩ :=
    hsupp (k).middle.δ (k).τ (k).middle.σ (k).e₁ (k).middle.hδ (k).h4δ (k).hτ (k).hτ2 (k).he₁ (k).middle.hσ
  obtain ⟨_,_,_,_,_,_,hPs,hQs,_⟩ :=
    NativeCancelPushTargets.nativeCancelPushTarget_proof D F hg hp hq (k).hkp (k).middle.hkq
      hε hchart hlt (k).middle.δ (k).τ (k).middle.σ (k).e₁ (k).middle.hδ (k).h4δ
      (k).hτ (k).hτ2 (k).he₁ (k).middle.hσ
  have hloeq : (k).middle.lo₂=g p+(k).ε₁+(k).η/4 := by
    change g p+CC.cone.data.γ+bufferEta D hp hq ε/4=_
    rw [CC.cone.gamma_eq]; rfl
  have hhieq : (k).middle.hi₁=g q-(k).ε₂-(k).η/4 := by
    change g q-CC.cone.data.ν-bufferEta D hp hq ε/4=_
    rw [CC.cone.nu_eq]; rfl
  rw [hloeq] at hlo
  rw [hhieq] at hhi
  constructor
  · by_cases hx : x∈(D.chart p hp).χ '' (k).pK
    · obtain ⟨y,hy,rfl⟩ := hx
      have hyR := (hKpnorm y hy).2.2
      change (k).ρB^2=2*(g p+(k).ε₁+(k).η/4-g p) at hρBsq
      have hf : g ((D.chart p hp).χ y)=g p+morseNorm 5 y^2/2 := by
        have hn := CancellationTransit.negPart_eq_zero_of_index_zero' (k).hkp y
        have hs := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk y
        rw [hn,norm_zero,zero_pow (by decide : 2≠0),zero_add] at hs
        rw [(D.chart p hp).hnorm y hyR,morseNormalForm_split,hn,norm_zero,←hs]
        ring
      have hρ : (k).ρB≤morseNorm 5 y := by
        apply (pow_le_pow_iff_left₀ (le_of_lt (show 0<(k).ρB from hρA.trans hρAB))
          (ModelField.morseNorm_nonneg y) two_ne_zero).1
        rw [hf] at hlo
        linarith
      change (D.chart p hp).push (k).pModel ((D.chart p hp).χ y)=0
      rw [MorseNormalChart.push_apply_chart _ ((D.chart p hp).mem_ball_of_le hyR)]
      have hz : (k).pModel y=0 := by
        unfold pModel
        rw [pPerturbationField,ψp_eq_zero (show 0≤(k).ρA from hρA.le) (show (k).ρA<(k).ρB from hρAB) hρ,
          mul_zero,mul_zero,zero_smul]
      rw [hz]
      exact (mfderiv 𝓘(ℝ,Fin 5→ℝ) fiveModel (D.chart p hp).χ y).map_zero
    · exact image_eq_zero_of_notMem_tsupport (fun hs => hx (hPs hs))
  · by_cases hx : x∈(D.chart q hq).χ '' (k).qK
    · obtain ⟨y,hy,rfl⟩ := hx
      have hyR := (hKqnorm y hy).2.2.2
      change (k).uB^2=2*(g q-(g q-(k).ε₂-(k).η/4)) at huBsq
      have hf : g ((D.chart q hq).χ y)=g q+
          (‖posPart (D.chart q hq).hk y‖^2-uq (D.chart q hq).hk (k).middle.hkq y^2)/2 := by
        rw [(D.chart q hq).hnorm y hyR,morseNormalForm_split,
          norm_negPart_sq (D.chart q hq).hk (k).middle.hkq]; ring
      have hu : (k).uB^2≤uq (D.chart q hq).hk (k).middle.hkq y^2 := by
        rw [hf] at hhi
        nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk y‖]
      change (D.chart q hq).push (k).qModel ((D.chart q hq).χ y)=0
      rw [MorseNormalChart.push_apply_chart _ ((D.chart q hq).mem_ball_of_le hyR)]
      have hz : (k).qModel y=0 := by
        unfold qModel
        rw [qPerturbationField,ψq_eq_zero (D.chart q hq).hk (k).middle.hkq
          (show 0≤(k).uA from huA.le) (show (k).uA<(k).uB from huAB) hu,mul_zero,mul_zero,neg_zero,zero_smul]
      rw [hz]
      exact (mfderiv 𝓘(ℝ,Fin 5→ℝ) fiveModel (D.chart q hq).χ y).map_zero
    · exact image_eq_zero_of_notMem_tsupport (fun hs => hx (hQs hs))


open NativeTransverseFieldTargets
open DifferentialGeometry.Analysis.ODE

/-- The old height rate is -1 here by the original regular-flow domain,
including its time-zero avoidance of all old small critical balls. -/
theorem dfV_old {x : CappedCylinder (U:Set P)} (hx : x∈(k).middle.tube) :
    dfV fiveModel g D.V x = -1 := by
  have hr := (k).middle.hreg hx.1
  apply D.dfV_eq_neg_one_of_mem_unitRegion
  refine ⟨⟨hr.1.1.le,hr.1.2.le⟩,?_⟩
  intro r hr hmem
  exact TransverseField.band_not_mem_closedSmallBall F (k).middle.hreg hx.1 r hr
    (D.smallBall_subset_closedSmallBall r hr hmem)

/-- Literal actual height derivative of S in the closed middle band. -/
theorem dfV_field {x : CappedCylinder (U:Set P)} (hx : x∈(k).middle.orientedTube)
    (hlo : (k).middle.lo₂≤g x) (hhi : g x≤(k).middle.hi₁) :
    dfV fiveModel g (k).field x = -1+2*(k).middle.β x := by
  obtain ⟨hp0,hq0⟩ := pushes_zero D F hp hq hg hε hchart hlt CC hlo hhi
  have hψ : (k).middle.ψ x=1 :=
    plateau_eq_one (k).middle.lo₁_lt_lo₂ (k).middle.hi₁_lt_hi₂ hlo hhi
  have hψ' : (k).middle.ψ' x=1 :=
    plateau_eq_one (k).middle.outer_lo_lt (k).middle.outer_hi_lt
      ((k).middle.lo₁_lt_lo₂.le.trans hlo) (hhi.trans (k).middle.hi₁_lt_hi₂.le)
  have hc : (k).middle.c₂∈Ioo ((k).middle.c₁-(k).middle.η) ((k).middle.c₂+(k).middle.η) := by
    constructor <;> linarith [(k).middle.hc,(k).middle.hη]
  have hv := dfV_old D F hp hq hg hε hchart hlt CC hx.1
  have hz := TransverseField.df_Z F hq hg (k).middle.hν (k).middle.hc₂
    (k).middle.hreg (k).middle.hc₂ab hc hx.1
  unfold dfV at hv hz ⊢
  let L : TangentSpace fiveModel x→L[ℝ]ℝ :=
    (NormedSpace.fromTangentSpace (g x)).toContinuousLinearMap.comp (mfderiv fiveModel 𝓘(ℝ,ℝ) g x)
  change L (D.V x)=-1 at hv
  change L (nativeTransverseField F hq (k).middle.c₂ (k).middle.ν x)=0 at hz
  change L (D.V x+(k).pPush x+(k).qPush x+(k).middle.localizedMiddle x) = _
  rw [hp0,hq0,add_zero,add_zero,(k).middle.localizedMiddle_of_mem hx]
  unfold NativeMiddleField.Parameters.middle
  rw [hψ,hψ',mul_one,mul_one]
  simp only [map_add,map_smul,map_neg,hv,hz,smul_eq_mul]
  ring

/-- Literal transverse derivative of the SAME S, using only the existing
native Z and old-flow coordinate identities on the honest regular tube. -/
theorem dζ_field {x : CappedCylinder (U:Set P)} (hx : x∈(k).middle.orientedTube)
    (hlo : (k).middle.lo₂≤g x) (hhi : g x≤(k).middle.hi₁) :
    (NormedSpace.fromTangentSpace ((k).middle.ζ x))
      (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
        (k).middle.ζ x ((k).field x)) =
      -(2*((k).middle.lam*(k).middle.β' x)) • (k).middle.ζ x := by
  obtain ⟨hp0,hq0⟩ := pushes_zero D F hp hq hg hε hchart hlt CC hlo hhi
  have hψ' : (k).middle.ψ' x=1 :=
    plateau_eq_one (k).middle.outer_lo_lt (k).middle.outer_hi_lt
      ((k).middle.lo₁_lt_lo₂.le.trans hlo) (hhi.trans (k).middle.hi₁_lt_hi₂.le)
  have hc : (k).middle.c₂∈Ioo ((k).middle.c₁-(k).middle.η) ((k).middle.c₂+(k).middle.η) := by
    constructor <;> linarith [(k).middle.hc,(k).middle.hη]
  have hv := TransverseField.dζ_V F hq hg (k).middle.hreg (k).middle.hc₂ab hc hx.1
  have hz := TransverseField.dζ_Z F hq hg (k).middle.hν (k).middle.hc₂
    (k).middle.hreg (k).middle.hc₂ab hc hx.1
  change (NormedSpace.fromTangentSpace ((k).middle.ζ x))
    (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
      (k).middle.ζ x (D.V x))=0 at hv
  change (NormedSpace.fromTangentSpace ((k).middle.ζ x))
    (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
      (k).middle.ζ x (nativeTransverseField F hq (k).middle.c₂ (k).middle.ν x))=-(k).middle.ζ x at hz
  change (NormedSpace.fromTangentSpace ((k).middle.ζ x))
    (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
      (k).middle.ζ x (D.V x+(k).pPush x+(k).qPush x+(k).middle.localizedMiddle x)) = _
  rw [hp0,hq0,add_zero,add_zero,(k).middle.localizedMiddle_of_mem hx]
  unfold NativeMiddleField.Parameters.middle
  rw [hψ',mul_one]
  simp only [map_add,map_smul,map_neg,hv,hz,neg_zero,smul_zero,zero_add,smul_neg,neg_smul]

/-- Scalar rates along any actual Flow of this SAME S. No derivative or
successful-orbit premise is added to the raw final producer. -/
theorem rates (Φ : Flow ℝ (CappedCylinder (U:Set P)))
    (hcurve : ∀x,IsMIntegralCurve (fun t=>Φ t x) (k).field)
    {x : CappedCylinder (U:Set P)} (hx : x∈(k).middle.orientedTube)
    (hlo : (k).middle.lo₂≤g x) (hhi : g x≤(k).middle.hi₁) :
    HasDerivAt (fun t=>g (Φ t x)) (-1+2*(k).middle.β x) 0 ∧
    HasDerivAt (fun t=>‖(k).middle.ζ (Φ t x)‖^2)
      (-(4*((k).middle.lam*(k).middle.β' x))*‖(k).middle.ζ x‖^2) 0 := by
  have hzg : MDifferentiableAt fiveModel
      𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) (k).middle.ζ x :=
    TransverseField.mdifferentiableAt_ζ F hq hg hx.1
  have key : ∀y, Φ 0 x=y → MDifferentiableAt fiveModel
      𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k))) (k).middle.ζ y →
      HasDerivAt (fun t=>(k).middle.ζ (Φ t x))
        ((NormedSpace.fromTangentSpace ((k).middle.ζ y))
          (mfderiv fiveModel 𝓘(ℝ,EuclideanSpace ℝ (Fin (5-(D.chart q hq).k)))
            (k).middle.ζ y ((k).field y))) 0 := by
    rintro y rfl hy
    exact TransverseVelocity.hasDerivAt_comp_integralCurve' (hcurve x) hy
  have hz := key x (Φ.map_zero_apply x) hzg
  rw [dζ_field D F hp hq hg hε hchart hlt CC hx hlo hhi] at hz
  have hs := hz.norm_sq
  rw [Φ.map_zero_apply,inner_smul_right,real_inner_self_eq_norm_sq] at hs
  have keyg : ∀y, Φ 0 x=y → MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) g y →
      HasDerivAt (fun t=>g (Φ t x)) (dfV fiveModel g (k).field y) 0 := by
    rintro y rfl hy
    exact TransverseVelocity.hasDerivAt_comp_integralCurve' (hcurve x) hy
  have hg0 := keyg x (Φ.map_zero_apply x) ((hg x).mdifferentiableAt (by simp))
  rw [dfV_field D F hp hq hg hε hchart hlt CC hx hlo hhi] at hg0
  refine ⟨hg0,?_⟩
  convert hs using 1
  ring

end Poincare4D.NativeRelativeCriticalSwap.NativeMiddleNewFlowDerivatives
