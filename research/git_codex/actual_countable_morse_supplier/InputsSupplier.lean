import ActualCountableTower
import ControlledMorseLevels
import JointHandleSeparation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap

namespace Poincare4D.CountableMorseSupplier
open ProperCobordism ProperJointHandles ControlledMorseLevels
open DifferentialGeometry.Topology.Morse HCAllStrataCriticalValueContract
open DifferentialGeometry.Morse
open NativeComparisonTransport CountableBufferedAttachments

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)

/-- Actual critical values of all three ORIGINAL strata. -/
def badValues : Set ℝ :=
  (g '' {x | IsCriticalPointAt nativeModel g x}) ∪
  (f₀ '' {x | IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x}) ∪
  (f₁ '' {x | IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x})

omit [T2Space P] in
/-- Compact preimages and the original Morse hypotheses give local finiteness
of the SAME three-stratum critical-value set; no regular-value sequence is assumed. -/
theorem badValues_locally_finite
    (hpg : IsProperMap g)
    (hfinite : ∀K : Set (CappedCylinder (U:Set P)), IsCompact K →
      {x | x∈K ∧ IsCriticalPointAt nativeModel g x}.Finite)
    (hf₀ : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f₀) (hp₀ : IsProperMap f₀)
    (hm₀ : ∀x, IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x →
      IsNondegenerateCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hf₁ : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f₁) (hp₁ : IsProperMap f₁)
    (hm₁ : ∀x, IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x →
      IsNondegenerateCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x)
    (a b : ℝ) : (badValues U g f₀ f₁ ∩ Icc a b).Finite := by
  have hG : ((g '' {x | IsCriticalPointAt nativeModel g x}) ∩ Icc a b).Finite := by
    apply ((hfinite _ (hpg.isCompact_preimage isCompact_Icc)).image g).subset
    rintro t ⟨⟨x,hx,hxt⟩,ht⟩
    exact ⟨x,⟨by simpa only [mem_preimage,hxt] using ht,hx⟩,hxt⟩
  have hB : ((f₀ '' {x | IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x}) ∩ Icc a b).Finite := by
    have hfin := finite_criticalPoints_inter_of_isCompact hf₀
      (hp₀.isCompact_preimage (isCompact_Icc (a:=a) (b:=b)))
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hm₀ x)
    apply (hfin.image f₀).subset
    rintro t ⟨⟨x,hx,hxt⟩,ht⟩
    exact ⟨x,⟨by simpa only [mem_preimage,hxt] using ht,hx⟩,hxt⟩
  have hT : ((f₁ '' {x | IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x}) ∩ Icc a b).Finite := by
    have hfin := finite_criticalPoints_inter_of_isCompact hf₁
      (hp₁.isCompact_preimage (isCompact_Icc (a:=a) (b:=b)))
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hm₁ x)
    apply (hfin.image f₁).subset
    rintro t ⟨⟨x,hx,hxt⟩,ht⟩
    exact ⟨x,⟨by simpa only [mem_preimage,hxt] using ht,hx⟩,hxt⟩
  simpa only [badValues,union_inter_distrib_right] using (hG.union hB).union hT

end Poincare4D.CountableMorseSupplier

