import SameGMixedHitTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual SAME-G masked family. Only the original cap smoothness, the actual
compatible plumbing and genuine scalar mask facts are inputs. Global smooth
slices, all-source-disk rank, protected germs and the literal time homotopy
are conclusions, never successful family or immersion premises. -/
def maskedParallelFamilyTarget : Prop :=
  ∀ (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (χ : ℂ → ℝ) (_hχ : ContDiff ℝ ∞ χ)
    (_hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (_hχsupport : tsupport χ⊆G.Omega),
    maskedParallel G χ 0=cap ∧
    ContMDiffOn (IPlane.prod IPlane) JFour ∞
      (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
      (univ ×ˢ ball (0:ℂ) G.rho) ∧
    (∀ (v : ℂ),v∈ball (0:ℂ) G.rho →
      ContMDiff IPlane JFour ∞ (maskedParallel G χ v) ∧
      ∀ z∈sourceDisk,Injective (mfderiv IPlane JFour (maskedParallel G χ v) z)) ∧
    ∀ (V : Set ℂ),IsOpen V → EqOn χ (fun _=>0) V →
      (∀ (v z : ℂ),z∈V → maskedParallel G χ v =ᶠ[𝓝 z] cap) ∧
      ∀ (v : ℂ),v∈ball (0:ℂ) G.rho →
        ∃ H : C(unitInterval × ℂ,X),
          (∀ z : ℂ,H (0,z)=cap z ∧ H (1,z)=maskedParallel G χ v z) ∧
          (∀ (t : unitInterval) (z : ℂ),H (t,z)=maskedParallel G χ ((t:ℝ) • v) z) ∧
          ∀ (t : unitInterval) (z : ℂ),z∈V → H (t,z)=cap z

#print axioms maskedParallelFamilyTarget
end Poincare4D.ActualSameGMixedHitContinuation
