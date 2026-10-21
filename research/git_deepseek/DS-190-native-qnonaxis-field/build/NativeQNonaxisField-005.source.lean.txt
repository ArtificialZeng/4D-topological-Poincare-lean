import NativeQNonaxisFieldTarget

/-! DS190: the SAME actual canonical native field is nonzero on the WHOLE
q-ball nonaxis case.  The proof splits the actual oriented middle tube
internally.  Inside the tube it consumes the already proved original DS187
q-chart target and the DS189 actual positive-coefficient target; outside the
tube only the literal old model field and the canonical q perturbation
remain.  No desired qZ formula, coefficient-nonzero or field-nonzero
certificate is an input, and the axis case is not touched here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CanonicalCancelConsts NativeCancelOutsideTargets
open CancelBufferCone NativeCancelFieldAssembly
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The whole nonaxis q-ball: every chart point in the raw `3ε` ball whose
actual positive chart coordinate is nonzero is a zero-free point of the same
actual canonical field.  The two branches are the actual oriented tube and
its complement. -/
theorem nativeQNonaxisFieldTarget_proof [_instT2 : T2Space P] :
    nativeQNonaxisFieldTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) := by
  intro p q D F hp hq hg ε hε hchart hlt C
  dsimp only
  intro y hy hv hzero
  let k := canonicalFieldParameters D F hp hq hg hε hchart hlt C
  change k.field ((D.chart q hq).χ y)=0 at hzero
  have hpb := k.pullback_field_q_of_sq_lt (hq:=hq) hy
  have hpb0 : ModelField.modelField (D.chart q hq).k (D.chart q hq).r₀ y +
      k.qModel y +
      (if (D.chart q hq).χ y∈k.middle.orientedTube then
        (2*(k.middle.β ((D.chart q hq).χ y)*k.middle.ψ ((D.chart q hq).χ y))) •
          (-ModelField.modelField (D.chart q hq).k (D.chart q hq).r₀ y) +
        (2*(k.middle.lam*(k.middle.β' ((D.chart q hq).χ y)*
          k.middle.ψ' ((D.chart q hq).χ y)))) • k.qChartZ y
      else 0)=0 := by
    have hz0 : (mfderiv fiveModel 𝓘(ℝ,Fin 5→ℝ) (D.chart q hq).χ.symm
        ((D.chart q hq).χ y)
        (k.field ((D.chart q hq).χ y)) : Fin 5→ℝ)=0 := by
      rw [hzero, map_zero]
    rw [hz0] at hpb
    exact hpb.symm
  have hc₂ab : (g q - ((D.chart q hq).r₀^2/2+ε)/2)∈Ioo a b := by
    have h : g q - C.cone.data.ν∈Ioo a b := k.middle.hc₂ab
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
        F.regularFlowDomain (g q-C.cone.data.ν) := k.middle.hreg
    rw [C.cone.gamma_eq, C.cone.nu_eq] at h
    simpa [lowerEps, upperEps, bufferEta] using h
  by_cases hmem : (D.chart q hq).χ y∈k.middle.orientedTube
  · -- Inside the actual oriented tube: DS187 qChartZ plus DS189 coefficient.
    rw [if_pos hmem] at hpb0
    have hx : (D.chart q hq).χ y∈nativeTransverseTube F hq
        (g p + ((D.chart p hp).r₀^2/2+ε)/2 -
          min (((D.chart p hp).r₀^2/2+ε)/2 - (D.chart p hp).r₀^2/2)
            (((D.chart q hq).r₀^2/2+ε)/2 - (D.chart q hq).r₀^2/2)/2)
        (g q - ((D.chart q hq).r₀^2/2+ε)/2 +
          min (((D.chart p hp).r₀^2/2+ε)/2 - (D.chart p hp).r₀^2/2)
            (((D.chart q hq).r₀^2/2+ε)/2 - (D.chart q hq).r₀^2/2)/2)
        (g q - ((D.chart q hq).r₀^2/2+ε)/2) := by
      have h : (D.chart q hq).χ y∈k.middle.tube := hmem.1
      change (D.chart q hq).χ y∈nativeTransverseTube F hq
        (k.middle.c₁-k.middle.η) (k.middle.c₂+k.middle.η) k.middle.c₂ at h
      rw [show k.middle.c₁=g p+C.cone.data.γ from rfl,
        show k.middle.c₂=g q-C.cone.data.ν from rfl,
        show k.middle.η=bufferEta D hp hq ε from rfl,
        C.cone.gamma_eq, C.cone.nu_eq] at h
      simpa [lowerEps, upperEps, bufferEta] using h
    have hQZall := QChartZFormula.nativeQChartZTarget_proof
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) (p:=p) (q:=q)
      D F hg hp hq k.middle.hkq hε hchart hlt hc₂ab hreg y hy hx
    have hQZ := hQZall.2.2
    have hqZ_formula : k.qChartZ y =
        recombine (D.chart q hq).hk
          ((-NativeQChartZTargets.qTransportKappa F hq k.middle.c₂ k.middle.ν ((D.chart q hq).χ y) *
            (‖posPart (D.chart q hq).hk y‖^2/
              (‖negPart (D.chart q hq).hk y‖^2+
                ‖posPart (D.chart q hq).hk y‖^2))) •
                negPart (D.chart q hq).hk y)
          ((-NativeQChartZTargets.qTransportKappa F hq k.middle.c₂ k.middle.ν ((D.chart q hq).χ y) *
            (‖negPart (D.chart q hq).hk y‖^2/
              (‖negPart (D.chart q hq).hk y‖^2+
                ‖posPart (D.chart q hq).hk y‖^2))) •
                posPart (D.chart q hq).hk y) := by
      rw [show k.qChartZ y =
        NativeQChartZTargets.qChartZ F hq k.middle.c₂ k.middle.ν y from rfl]
      rw [show k.middle.c₂=g q - ((D.chart q hq).r₀^2/2+ε)/2 from by
            rw [show k.middle.c₂=g q-C.cone.data.ν from rfl, C.cone.nu_eq]
            rfl,
          show k.middle.ν=((D.chart q hq).r₀^2/2+ε)/2 from by
            rw [show k.middle.ν=C.cone.data.ν from rfl, C.cone.nu_eq]
            rfl]
      exact hQZ
    rw [hqZ_formula] at hpb0
    have hproj := congrArg (posPart (D.chart q hq).hk) hpb0
    rw [show k.qModel y=CancelModel.qPerturbationField (D.chart q hq).hk
        k.middle.hkq k.middle.δ k.τ k.middle.σ k.mprime k.uA k.uB y
        from rfl] at hproj
    simp only [ModelField.posPart_add, ModelField.posPart_modelField,
      CancelModel.posPart_qPerturbationField, ModelField.posPart_smul,
      ModelField.posPart_neg, ModelField.posPart_recombine,
      CancelModel.posPart_zero, neg_neg, smul_smul, add_zero] at hproj
    rw [← neg_smul, ← add_smul, ← add_smul] at hproj
    have hcoef : NativeQPositiveCoefficientTargets.qPositiveCoefficient k.middle y •
        posPart (D.chart q hq).hk y=0 := by
      rw [← hproj]
      congr 1
      unfold NativeQPositiveCoefficientTargets.qPositiveCoefficient
      simp only [NativeQChartZTargets.qTransportKappa]
      ring
    have hcoef_ne := NativeQPositiveCoefficientTargets.nativeQPositiveCoefficientTarget_proof
      (P:=P) (U:=U) (g:=g) (a:=a) (b:=b) D F hp hq hg hε hchart hlt C y hy hmem
    rcases smul_eq_zero.1 hcoef with h | h
    · exact hcoef_ne h
    · exact hv h
  · -- Outside the actual oriented tube only model and q perturbation remain.
    rw [if_neg hmem] at hpb0
    have hbase : ModelField.modelField (D.chart q hq).k (D.chart q hq).r₀ y +
        k.qModel y=0 := by simpa using hpb0
    have hproj := congrArg (posPart (D.chart q hq).hk) hbase
    rw [show k.qModel y=CancelModel.qPerturbationField (D.chart q hq).hk
        k.middle.hkq k.middle.δ k.τ k.middle.σ k.mprime k.uA k.uB y
        from rfl] at hproj
    simp only [ModelField.posPart_add, ModelField.posPart_modelField,
      CancelModel.posPart_qPerturbationField, CancelModel.posPart_zero,
      add_zero] at hproj
    rw [neg_eq_zero, smul_eq_zero] at hproj
    rcases hproj with h | h
    · exact (ModelField.theta_pos (D.chart q hq).hr₀ y).ne' h
    · exact hv h

end Poincare4D.NativeRelativeCriticalSwap.NativeQNonaxisFieldTargets
