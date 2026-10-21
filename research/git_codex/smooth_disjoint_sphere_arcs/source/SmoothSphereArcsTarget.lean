import CleanSphereArcsTarget
import DifferentialGeometry.Analysis.ODE.Flow.CompactSupport
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs

abbrev PlaneDiffeomorph := Diffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) Plane Plane ∞

/-- CP1 actual smooth finite-obstacle point pushing. No successful path,
homeomorphism, isotopy, or diffeomorphism is among the inputs. -/
def smoothPointMoveTarget : Prop :=
  ∀ (F : Set Plane), F.Finite → ∀ p q : Plane, p∉F → q∉F →
    ∃ h : PlaneDiffeomorph, EqOn h id F ∧ h p=q

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- CP2 actual smooth real-line extensions on the original smooth unit sphere,
with injective derivatives and disjoint entire unit-interval traces. -/
def smoothSphereNetworkTarget : Prop :=
  ∀ (Idx : Type) [Fintype Idx] (e : Idx ⊕ Idx → SphereTwo), Injective e →
    ∃ γ : Idx → ℝ → SphereTwo,
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (γ i)) ∧
      (∀ i t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (γ i) t)) ∧
      (∀ i, InjOn (γ i) (Icc 0 1)) ∧
      (∀ i, γ i 0=e (Sum.inl i)) ∧ (∀ i, γ i 1=e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (γ i '' Icc 0 1) (γ j '' Icc 0 1))

end Poincare4D.SmoothDisjointSphereArcs
