import SameGMixedHitTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualDoublePointNormalForm ActualOriginalMixedTransversality

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual SAME-G local branch, including source exhaustion for ALL small
parameters, cross-parameter physical injectivity and arbitrary caller rooms.
No projection inverse, perturbed branch, rank or framing success is an input. -/
def sameGMixedLocalBranchTarget : Prop :=
  ∀ (cap g : ℂ → X)
    (_hc : ContMDiff IPlane JFour ∞ cap) (_hg : ContMDiff IPlane JFour ∞ g)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (x y : ℂ) (_hx : x∈G.Omega) (_hy : g y=cap x)
    (_hi : JFour.IsInteriorPoint (cap x))
    (_D : DoublePointNormalForm cap g x y (cap x))
    (A0 B0 : Set ℂ) (_hA0 : IsOpen A0) (_hB0 : IsOpen B0)
    (_hx0 : x∈A0) (_hy0 : y∈B0)
    (N0 : Set X) (_hN0 : IsOpen N0) (_hqN0 : cap x∈N0)
    (caller : ℝ) (_hcaller : 0<caller),
    ∃ A B : Set ℂ,IsOpen A ∧ IsOpen B ∧ x∈A ∧ y∈B ∧
      A⊆A0∩G.Omega ∧ B⊆B0 ∧
      ∃ ε : ℝ,0<ε ∧ ε<min caller G.rho ∧
      ∃ a b : ℂ → ℂ,
        ContDiffOn ℝ ∞ a (ball (0:ℂ) ε) ∧
        ContDiffOn ℝ ∞ b (ball (0:ℂ) ε) ∧
        a 0=x ∧ b 0=y ∧
        (∀ v∈ball (0:ℂ) ε,a v∈A ∧ b v∈B ∧ G.H (a v,v)=g (b v)) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,G.H (z,v)∈N0) ∧
        (∀ v∈ball (0:ℂ) ε,∀ z∈A,∀ t∈B,
          G.H (z,v)=g t ↔ z=a v ∧ t=b v) ∧
        (∀ v∈ball (0:ℂ) ε,
          PlaneMixedSurjectiveOn (fun z=>G.H (z,v)) g (A ×ˢ B)) ∧
        (∀ v∈ball (0:ℂ) ε,∀ w∈ball (0:ℂ) ε,∀ z∈A,∀ t∈A,
          G.H (z,v)=G.H (t,w) → z=t ∧ v=w)

#print axioms sameGMixedLocalBranchTarget
end Poincare4D.ActualSameGMixedHitContinuation
