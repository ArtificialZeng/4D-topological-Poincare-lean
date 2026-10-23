import NoncompactFiniteRegularClearing
import SmoothRegularConcatenation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Poincare4D.ActualProtectedFiniteFamilyClearing
open Set Filter Metric Topology
open Poincare4D.ManifoldArcRealization.Noncompact
open Poincare4D.ManifoldArcRealization.Noncompact.FiniteFamilyDiskClearing
open Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
open Poincare4D.CleanArcRealization Poincare4D.CoreReembedding
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H' M] {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
variable {I : ModelWithCorners ℝ ℂ H}
variable {ι : Type*} [Fintype ι]

variable [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] 
  [T2Space N] [CompactlyCoherentSpace M]

/-- Full fibers over the protected closed set and original source germs.
This does not assume the requested clearing or its conclusion. -/
def ProtectedAgreement (f g : N → M) (Q : Set M) : Prop :=
  (∀ x y,y∈Q → (g x=y ↔ f x=y)) ∧
    ∀ x,f x∈Q → g=ᶠ[𝓝 x] f

def protectedFiniteRegularClearingTarget : Prop :=
  ∀
    (_hdim : Module.finrank ℝ E=4)
    (_metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    (δ : ι → ℂ → M) (_hδcont : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1))
    (E : ι → Set ℂ) (_hE : ∀ i,(E i).Finite) (_hδ : ∀ i,ContMDiffOn 𝓘(ℝ,ℂ) J ∞ (δ i) (E i)ᶜ)
    (_hδimm : ∀ i z,‖z‖≤1 → z∉E i → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J (δ i) z))
    (_hδunique : ∀ i z,‖z‖≤1 → z∉E i → ∀ w,‖w‖≤1 → δ i w=δ i z → w=z)
    (_hcross : ∀ i j,i≠j → {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}.Finite)
    (q : ι → ℂ) (_hq : ∀ i,‖q i‖=1) (_hqE : ∀ i,q i∉E i)
    (_hqother : ∀ i,δ i (q i)∉otherDisks δ i)
    (Q : Set M) (_hQ : IsClosed Q)
    (_hfiniteQ : ∀ i,{z : ℂ | ‖z‖<1 ∧ δ i z∈Q}.Finite)
    (_hqQ : ∀ i,δ i (q i)∉Q)
    (f : C(N,M))
    (_hinitSmooth : ContMDiff I J ∞ f) (_hinitImm : ∀x,IsDiffImmersionAt I J f x)
    (_hinitProper : IsProperMap f) (_hf : FamilyPosition (I:=I) (J:=J) f δ E q)
    (_havoid : ∀ i z,z∈interiorHits f (δ i) → δ i z∉Q)
    (P : Set N) (_hP : ∀ x∈P,f x∈boundaries δ ∪ Q),
    ∃ g : C(N,M),FamilyPosition (I:=I) (J:=J) g δ E q ∧
      (∀ i,Disjoint (range g) (δ i '' ball (0 : ℂ) 1)) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
      BoundaryAgreement f g δ ∧ ProtectedAgreement f g Q ∧ RegularStep (I:=I) (J:=J) P f g

end Poincare4D.ActualProtectedFiniteFamilyClearing
