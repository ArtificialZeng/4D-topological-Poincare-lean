import NativeQChartFlowODETarget
import NativeQChartFlowBridge

/-! Owner-transfer completion of the unchanged original DS196 three-clause
target. Only the original compiled Target definitions are imported; the
failed DeepSeek main is excluded. Reuse root's actual q bridge and full qZ.
Canonical raw-to-qZ parameter normalization follows the compiled DS190 proof.
-/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODERecovery
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts NativeCancelOutsideTargets NativeTransverseFieldTargets
open NativeQPositiveCoefficientTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {p q : CappedCylinder (U:Set P)}
  {D : GradientLikeStrip fiveModel g a b {p,q}} {F : RelativeGradientFlow D}
  {hp : p ∈ ({p,q}:Finset (CappedCylinder (U:Set P)))}
  {hq : q ∈ ({p,q}:Finset (CappedCylinder (U:Set P)))}

open NativeQChartFlowODETargets CancelBufferCone
variable [T2Space P]
variable (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
  (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
  (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
  (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
  (hlt : g p+2*ε<g q) (C : CanonicalFullCancelConsts D F hp hq ε)
local notation "k" => (canonicalFieldParameters D F hp hq hg hε hchart hlt C)

#check @nativeQChartFlowODETarget

/-- The already proved full raw qZ formula on this SAME canonical k.
All raw regular-domain and reference-level premises are supplied internally. -/
theorem canonical_qChartZ {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε)
    (hmem : (D.chart q hq).χ y∈(k).middle.orientedTube) :
    (k).qChartZ y =
      recombine (D.chart q hq).hk
        ((-NativeQChartZTargets.qTransportKappa F hq (k).middle.c₂ (k).middle.ν ((D.chart q hq).χ y)*
          (‖posPart (D.chart q hq).hk y‖^2/
            (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
              negPart (D.chart q hq).hk y)
        ((-NativeQChartZTargets.qTransportKappa F hq (k).middle.c₂ (k).middle.ν ((D.chart q hq).χ y)*
          (‖negPart (D.chart q hq).hk y‖^2/
            (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2))) •
              posPart (D.chart q hq).hk y) := by
  have hc₂ab : (g q - ((D.chart q hq).r₀^2/2+ε)/2)∈Ioo a b := by
    have h : g q - C.cone.data.ν∈Ioo a b := (k).middle.hc₂ab
    rw [C.cone.nu_eq] at h
    simpa [upperEps] using h
  have hreg : g ⁻¹' Ioo
      (g p + ((D.chart p hp).r₀^2/2+ε)/2 -
        min (((D.chart p hp).r₀^2/2+ε)/2 - (D.chart p hp).r₀^2/2)
          (((D.chart q hq).r₀^2/2+ε)/2 - (D.chart q hq).r₀^2/2)/2)
      (g q - ((D.chart q hq).r₀^2/2+ε)/2 +
        min (((D.chart p hp).r₀^2/2+ε)/2 - (D.chart p hp).r₀^2/2)
          (((D.chart q hq).r₀^2/2+ε)/2 - (D.chart q hq).r₀^2/2)/2)⊆
      F.regularFlowDomain (g q - ((D.chart q hq).r₀^2/2+ε)/2) := by
    have h : g ⁻¹' Ioo (g p+C.cone.data.γ-bufferEta D hp hq ε)
        (g q-C.cone.data.ν+bufferEta D hp hq ε)⊆
        F.regularFlowDomain (g q-C.cone.data.ν) := (k).middle.hreg
    rw [C.cone.gamma_eq, C.cone.nu_eq] at h
    simpa [lowerEps, upperEps, bufferEta] using h
  have hx : (D.chart q hq).χ y∈nativeTransverseTube F hq
      (g p + ((D.chart p hp).r₀^2/2+ε)/2 -
        min (((D.chart p hp).r₀^2/2+ε)/2 - (D.chart p hp).r₀^2/2)
          (((D.chart q hq).r₀^2/2+ε)/2 - (D.chart q hq).r₀^2/2)/2)
      (g q - ((D.chart q hq).r₀^2/2+ε)/2 +
        min (((D.chart p hp).r₀^2/2+ε)/2 - (D.chart p hp).r₀^2/2)
          (((D.chart q hq).r₀^2/2+ε)/2 - (D.chart q hq).r₀^2/2)/2)
      (g q - ((D.chart q hq).r₀^2/2+ε)/2) := by
    have h : (D.chart q hq).χ y∈(k).middle.tube := hmem.1
    change (D.chart q hq).χ y∈nativeTransverseTube F hq
      ((k).middle.c₁-(k).middle.η) ((k).middle.c₂+(k).middle.η) (k).middle.c₂ at h
    rw [show (k).middle.c₁=g p+C.cone.data.γ from rfl,
      show (k).middle.c₂=g q-C.cone.data.ν from rfl,
      show (k).middle.η=bufferEta D hp hq ε from rfl,
      C.cone.gamma_eq, C.cone.nu_eq] at h
    simpa [lowerEps, upperEps, bufferEta] using h
  have hQZall := QChartZFormula.nativeQChartZTarget_proof
    (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (p:=p) (q:=q)
    D F hg hp hq (k).middle.hkq hε hchart hlt hc₂ab hreg y hy hx
  have hQZ := hQZall.2.2
  have hqZ_formula : (k).qChartZ y =
      recombine (D.chart q hq).hk
        ((-NativeQChartZTargets.qTransportKappa F hq (k).middle.c₂ (k).middle.ν ((D.chart q hq).χ y) *
          (‖posPart (D.chart q hq).hk y‖^2/
            (‖negPart (D.chart q hq).hk y‖^2+
              ‖posPart (D.chart q hq).hk y‖^2))) •
              negPart (D.chart q hq).hk y)
        ((-NativeQChartZTargets.qTransportKappa F hq (k).middle.c₂ (k).middle.ν ((D.chart q hq).χ y) *
          (‖negPart (D.chart q hq).hk y‖^2/
            (‖negPart (D.chart q hq).hk y‖^2+
              ‖posPart (D.chart q hq).hk y‖^2))) •
              posPart (D.chart q hq).hk y) := by
    rw [show (k).qChartZ y =
      NativeQChartZTargets.qChartZ F hq (k).middle.c₂ (k).middle.ν y from rfl]
    rw [show (k).middle.c₂=g q - ((D.chart q hq).r₀^2/2+ε)/2 from by
          rw [show (k).middle.c₂=g q-C.cone.data.ν from rfl, C.cone.nu_eq]
          rfl,
        show (k).middle.ν=((D.chart q hq).r₀^2/2+ε)/2 from by
          rw [show (k).middle.ν=C.cone.data.ν from rfl, C.cone.nu_eq]
          rfl]
    exact hQZ
  exact hqZ_formula


/-- Actual pointwise positive-coordinate model identity, on the whole q-ball.
The actual tube/complement split retains the axis and origin. -/
theorem posPart_velocity {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    posPart (D.chart q hq).hk (qCancellationModel (k) y)=
      qPositiveRate (k) y • posPart (D.chart q hq).hk y := by
  by_cases hmem : (D.chart q hq).χ y∈(k).middle.orientedTube
  · have hZ := canonical_qChartZ D F hp hq hg hε hchart hlt C hy hmem
    unfold qCancellationModel
    rw [ite_eq_left hmem,hZ]
    rw [show (k).qModel y=CancelModel.qPerturbationField (D.chart q hq).hk
      (k).middle.hkq (k).middle.δ (k).τ (k).middle.σ (k).mprime (k).uA (k).uB y from rfl]
    simp only [ModelField.posPart_add,ModelField.posPart_modelField,
      CancelModel.posPart_qPerturbationField,ModelField.posPart_smul,
      ModelField.posPart_neg,ModelField.posPart_recombine,neg_neg,smul_smul,add_zero]
    rw [←neg_smul,←add_smul,←add_smul]
    congr 1
    unfold qPositiveRate qPositiveCoefficient
    simp only [ite_eq_left hmem,NativeQChartZTargets.qTransportKappa,
      NativeCancelFieldAssembly.Parameters.rq]
    ring
  · unfold qCancellationModel qPositiveRate
    rw [ite_eq_right hmem,ite_eq_right hmem]
    rw [show (k).qModel y=CancelModel.qPerturbationField (D.chart q hq).hk
      (k).middle.hkq (k).middle.δ (k).τ (k).middle.σ (k).mprime (k).uA (k).uB y from rfl]
    simp only [add_zero,ModelField.posPart_add,ModelField.posPart_modelField,
      CancelModel.posPart_qPerturbationField,neg_smul]

/-- Actual pointwise axial model identity. No sign or nonaxis premise. -/
theorem uq_velocity {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    CancelModel.uq (D.chart q hq).hk (k).middle.hkq (qCancellationModel (k) y)=
      qAxialRate (k) y := by
  by_cases hmem : (D.chart q hq).χ y∈(k).middle.orientedTube
  · have hZ := canonical_qChartZ D F hp hq hg hε hchart hlt C hy hmem
    have hZu : CancelModel.uq (D.chart q hq).hk (k).middle.hkq ((k).qChartZ y)=
        (-NativeQChartZTargets.qTransportKappa F hq (k).middle.c₂ (k).middle.ν ((D.chart q hq).χ y)*
          (‖posPart (D.chart q hq).hk y‖^2/
            (‖negPart (D.chart q hq).hk y‖^2+‖posPart (D.chart q hq).hk y‖^2)))*
              CancelModel.uq (D.chart q hq).hk (k).middle.hkq y := by
      rw [hZ]
      unfold CancelModel.uq
      rw [ModelField.negPart_recombine]
      rfl
    unfold qCancellationModel
    rw [ite_eq_left hmem]
    simp only [CancelModel.uq_add,CancelModel.uq_smul,CancelModel.uq_neg,
      CancelModel.uq_modelField,hZu]
    simp only [qAxialRate,ite_eq_left hmem,NativeQChartZTargets.qTransportKappa]
    ring
  · unfold qCancellationModel qAxialRate
    dsimp only
    rw [ite_eq_right hmem,ite_eq_right hmem]
    simp only [add_zero,CancelModel.uq_add,CancelModel.uq_modelField]


/-- All THREE ORIGINAL DS196 clauses for the fixed actual canonical field.
The pointwise projection identities are derived above, not supplied as ODEs.
The actual axes and origin remain in the original q-ball domain. -/
theorem nativeQChartFlowODETarget_holds :
    nativeQChartFlowODETarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C
  dsimp only
  intro Φ hΦ x s hball
  let Kfield := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  let y : ℝ→Fin 5→ℝ := fun t=>(D.chart q hq).χ.symm (Φ t x)
  have hc : HasDerivAt y (qCancellationModel Kfield (y s)) s :=
    QChartFlowBridge.qChartFlowCoordinateTarget_holds D F hp hq Kfield Φ hΦ x s hball
  obtain ⟨z,hz,hzx⟩ := hball
  have hzb : z∈Metric.ball (0:Fin 5→ℝ) (D.chart q hq).R' :=
    mem_ball_of_morseNorm_lt ((Kfield.norm_lt_rm_of_sq_lt_three_ε hq hz).trans (D.rm_lt_R' q hq))
  have hyz : y s=z := by
    change (D.chart q hq).χ.symm (Φ s x)=z
    rw [←hzx,(D.chart q hq).χ.left_inv ((D.chart q hq).hball hzb)]
  have hy : morseNorm 5 (y s)^2<3*ε := by rw [hyz];exact hz
  have hpos := (ModelField.posPartL (D.chart q hq).hk).hasFDerivAt.comp_hasDerivAt s hc
  change HasDerivAt (fun t=>posPart (D.chart q hq).hk (y t))
    (posPart (D.chart q hq).hk (qCancellationModel Kfield (y s))) s at hpos
  rw [posPart_velocity D F hp hq hg hε hchart hlt C hy] at hpos
  have hn := hpos.norm_sq
  rw [inner_smul_right,real_inner_self_eq_norm_sq] at hn
  have hn' : HasDerivAt (fun t=>‖posPart (D.chart q hq).hk (y t)‖^2)
      (2*qPositiveRate Kfield (y s)*‖posPart (D.chart q hq).hk (y s)‖^2) s := by
    convert! hn using 1
    ring
  let L : (Fin 5→ℝ)→L[ℝ]ℝ := (EuclideanSpace.proj
    (⟨0,by have hk:=Kfield.middle.hkq;omega⟩ : Fin (D.chart q hq).k)) ∘L
      ModelField.negPartL (D.chart q hq).hk
  have hu := L.hasFDerivAt.comp_hasDerivAt s hc
  change HasDerivAt (fun t=>CancelModel.uq (D.chart q hq).hk Kfield.middle.hkq (y t))
    (CancelModel.uq (D.chart q hq).hk Kfield.middle.hkq (qCancellationModel Kfield (y s))) s at hu
  rw [uq_velocity D F hp hq hg hε hchart hlt C hy] at hu
  exact ⟨hc,hn',hu⟩

#print axioms nativeQChartFlowODETarget_holds
end Poincare4D.NativeRelativeCriticalSwap.NativeQChartFlowODERecovery
