import MaskedFiniteChartControlCore
import MaskedFiniteChartControlLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedFiniteChartControl
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedTransversality ActualMaskedCapSphereFeet

theorem actual_masked_finite_chart_control : maskedFiniteChartControlTarget :=
  maskedFiniteChartControlTarget_holds

theorem actual_masked_finite_chart_control_as_literal : maskedFiniteChartControlLiteralTarget :=
  maskedFiniteChartControl_contract_iff.mp actual_masked_finite_chart_control

/-- Entire literal closed target: fixed charts before ALL parameters, genuine
source germs, first-sheet inl and continuous written opposing derivatives. -/
theorem actual_masked_finite_chart_control_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ) (_hC : IsCompact C)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (_Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
    (χ : ℂ → ℝ) (eta0 : ℝ) (heta0 : 0<eta0) (_hetarho : eta0<G.rho)
    (_hcap : ContMDiff IPlane JFour ∞ cap)
    (_hg : ContMDiff IPlane JFour ∞ g)
    (_hcapInt : ∀ z∈sourceDisk, JFour.IsInteriorPoint (cap z))
    (_hχ : ContDiff ℝ ∞ χ) (_hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (_hsupport : tsupport χ⊆G.Omega)
    (_hχone : ∀ j : oldMixed cap g C,χ =ᶠ[𝓝 j.val.1] fun _=>1)
    (_hjoint : ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (fun p : ℂ × ℂ=>maskedParallel G χ p.2 p.1)
      (univ ×ˢ ball (0:ℂ) eta0))
    (e : ∀ v : ball (0:ℂ) eta0,
      oldMixed cap g C ≃ MixedPairs (maskedParallel G χ v.val) g sourceDisk C)
    (_he0 : ∀ j : oldMixed cap g C,(e ⟨0,mem_ball_self heta0⟩ j).val=j.val)
    (_he : Continuous (fun p : ball (0:ℂ) eta0 × oldMixed cap g C=>(e p.1 p.2).val))
    (_htrans : ∀ v : ball (0:ℂ) eta0,
      PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ C)),
    ∃ (eta : ℝ) (_heta : 0<eta) (hetaeta0 : eta<eta0),
      let inc : ball (0:ℂ) eta → ball (0:ℂ) eta0 :=
        fun v=>⟨v.val,ball_subset_ball hetaeta0.le v.property⟩
      ∃ charts : oldMixed cap g C → PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞,
        (∀ j : oldMixed cap g C,
          cap j.val.1∈(charts j).source ∧ charts j (cap j.val.1)=0) ∧
        (∀ (v : ball (0:ℂ) eta) (j : oldMixed cap g C),
          maskedParallel G χ v.val (e (inc v) j).val.1∈(charts j).source ∧
          g (e (inc v) j).val.2∈(charts j).source ∧
          (fun z : ℂ=>charts j (maskedParallel G χ v.val z)) =ᶠ[𝓝 (e (inc v) j).val.1]
            (fun z : ℂ=>(z-j.val.1,v.val)) ∧
          fderiv ℝ (fun z : ℂ=>charts j (maskedParallel G χ v.val z))
            (e (inc v) j).val.1=ContinuousLinearMap.inl ℝ ℂ ℂ ∧
          ContDiffAt ℝ ∞ (fun y : ℂ=>charts j (g y)) (e (inc v) j).val.2) ∧
        ∀ j : oldMixed cap g C,
          Continuous (fun v : ball (0:ℂ) eta=>
            fderiv ℝ (fun y : ℂ=>charts j (g y)) (e (inc v) j).val.2) :=
  maskedFiniteChartControl_contract_iff.mp actual_masked_finite_chart_control

end Poincare4D.ActualMaskedFiniteChartControl
#print axioms Poincare4D.ActualMaskedFiniteChartControl.actual_masked_finite_chart_control
#print axioms Poincare4D.ActualMaskedFiniteChartControl.actual_masked_finite_chart_control_as_literal
#print axioms Poincare4D.ActualMaskedFiniteChartControl.actual_masked_finite_chart_control_literal
