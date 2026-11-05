import MaskedCapSphereFeetMain
import SameGMixedHitChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedFiniteChartControl
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedTransversality ActualMaskedCapSphereFeet

/-- Fixed physical charts chosen before ALL continued hits. Genuine old-family
inputs only; all source germs and written derivative continuity are outputs.
The universal parameter includes both negative parameters and all time-scaled
parameters; no source frame, coefficient, determinant or nu is assumed. -/
def maskedFiniteChartControlTarget : Prop :=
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
            fderiv ℝ (fun y : ℂ=>charts j (g y)) (e (inc v) j).val.2)

end Poincare4D.ActualMaskedFiniteChartControl
#print axioms Poincare4D.ActualMaskedFiniteChartControl.maskedFiniteChartControlTarget
