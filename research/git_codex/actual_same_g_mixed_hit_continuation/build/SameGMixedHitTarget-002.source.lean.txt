import OriginalProtectedFieldConsumer
import FiniteMixedPlumbingTarget
import OriginalMixedTransportTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSameGMixedHitContinuation
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualOriginalFiniteMixedPlumbing
open ActualOriginalMixedTransversality

abbrev sourceDisk : Set ℂ := closedBall (0 : ℂ) 1

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

def maskedParallel {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ) (v : ℂ) : ℂ → X := by
  classical
  exact fun z => if χ z = 0 then cap z else G.H (z, χ z • v)

/-- Genuine new parameter-family geometry. Only old zero-parameter geometry
is supplied. No perturbed hit family, successful separation, desired integer,
pairing, compatible Whitney frame or zero obstruction is a premise. -/
def sameGMixedHitContinuationTarget : Prop :=
  ∀ (cap g : ℂ → X)
    (_hc : ContMDiff IPlane JFour ∞ cap) (_hg : ContMDiff IPlane JFour ∞ g)
    (C : Set ℂ) (_hC : IsCompact C)
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (Q : FiniteMixedPlumbingFamily cap g sourceDisk C)
    (_hint : ∀ z ∈ sourceDisk, JFour.IsInteriorPoint (cap z))
    (_hinside : ∀ p : MixedPairs cap g sourceDisk C,
      p.val.1 ∈ interior sourceDisk ∧ p.val.2 ∈ interior C)
    (K : Set ℂ) (_hK : IsCompact K)
    (_hclear : Disjoint K {z | z ∈ sourceDisk ∧ cap z ∈ g '' C})
    (U : Set X) (_hU : IsOpen U) (_hcapU : cap '' sourceDisk ⊆ U)
    (caller : ℝ) (_hcaller : 0 < caller),
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧
      IsCompact (tsupport χ) ∧ tsupport χ ⊆ (interior sourceDisk ∩ G.Omega) \ K ∧
      (∀ p : MixedPairs cap g sourceDisk C, χ =ᶠ[𝓝 p.val.1] fun _ => 1) ∧
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ EqOn χ (fun _ => 0) V ∧
      ∃ ε : ℝ, ∃ hε : 0 < ε, ε < min caller G.rho ∧
      ContMDiffOn (IPlane.prod IPlane) JFour ∞
        (fun p : ℂ × ℂ => maskedParallel G χ p.2 p.1)
        (univ ×ˢ ball (0 : ℂ) ε) ∧
      ∃ e : ∀ v : ball (0 : ℂ) ε,
        MixedPairs cap g sourceDisk C ≃
          MixedPairs (maskedParallel G χ v.val) g sourceDisk C,
        (let v0 : ball (0 : ℂ) ε := ⟨0, mem_ball_self hε⟩
         ∀ p, (e v0 p).val = p.val) ∧
        Continuous (fun p : ball (0 : ℂ) ε × MixedPairs cap g sourceDisk C =>
          (e p.1 p.2).val) ∧
        (∀ (v : ball (0 : ℂ) ε) (p : MixedPairs cap g sourceDisk C),
          χ (e v p).val.1 = 1 ∧
          (e v p).val.1 ∈ interior sourceDisk ∧
          (e v p).val.2 ∈ interior C ∧
          dist (e v p).val.1 p.val.1 < (Q.localData p).plumbing.radius / 2 ∧
          dist (e v p).val.2 p.val.2 < (Q.localData p).plumbing.radius / 2 ∧
          maskedParallel G χ v.val (e v p).val.1 ∈ (Q.localData p).neighborhood) ∧
        (∀ (v w : ball (0 : ℂ) ε) (p q : MixedPairs cap g sourceDisk C),
          maskedParallel G χ v.val (e v p).val.1 =
            maskedParallel G χ w.val (e w q).val.1 → p = q ∧ v = w) ∧
        (∀ v : ball (0 : ℂ) ε,
          ContMDiff IPlane JFour ∞ (maskedParallel G χ v.val) ∧
          (∀ z ∈ sourceDisk, Injective
            (mfderiv IPlane JFour (maskedParallel G χ v.val) z)) ∧
          PlaneMixedSurjectiveOn (maskedParallel G χ v.val) g (sourceDisk ×ˢ C) ∧
          maskedParallel G χ v.val '' sourceDisk ⊆ U ∧
          (∀ z ∈ V, maskedParallel G χ v.val =ᶠ[𝓝 z] cap) ∧
          ∃ H : C(unitInterval × ℂ, X),
            (∀ z, H (0,z) = cap z ∧ H (1,z) = maskedParallel G χ v.val z) ∧
            (∀ t z, H (t,z) = maskedParallel G χ ((t : ℝ) • v.val) z) ∧
            ∀ t z, z ∈ V → H (t,z) = cap z)
end Poincare4D.ActualSameGMixedHitContinuation


#print axioms Poincare4D.ActualSameGMixedHitContinuation.sameGMixedHitContinuationTarget
