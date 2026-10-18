import NoncompactFiniteFamilyDiskClearing
import SmoothRegularConcatenation

/-! Actual general-manifold finite clearing, with its finite sequence of
constructed moves joined to one jointly smooth proper compactly supported
regular homotopy. The empty disk family is covered by the original smooth
immersion/properness input rather than a nonempty-index assumption. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Poincare4D.ManifoldArcRealization.Noncompact.FiniteFamilyDiskClearing
open Set Filter Metric Topology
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

theorem exists_finite_family_regular_clearing
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    (δ : ι → ℂ → M) (hδcont : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1))
    (E : ι → Set ℂ) (hE : ∀ i,(E i).Finite) (hδ : ∀ i,ContMDiffOn 𝓘(ℝ,ℂ) J ∞ (δ i) (E i)ᶜ)
    (hδimm : ∀ i z,‖z‖≤1 → z∉E i → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J (δ i) z))
    (hδunique : ∀ i z,‖z‖≤1 → z∉E i → ∀ w,‖w‖≤1 → δ i w=δ i z → w=z)
    (hcross : ∀ i j,i≠j → {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}.Finite)
    (q : ι → ℂ) (hq : ∀ i,‖q i‖=1) (hqE : ∀ i,q i∉E i)
    (hqother : ∀ i,δ i (q i)∉otherDisks δ i)
    (f : C(N,M))
    (hinitSmooth : ContMDiff I J ∞ f) (hinitImm : ∀x,IsDiffImmersionAt I J f x)
    (hinitProper : IsProperMap f) (hf : FamilyPosition (I:=I) (J:=J) f δ E q)
    (P : Set N) (hP : ∀ x∈P,f x∈boundaries δ) :
    ∃ g : C(N,M),FamilyPosition (I:=I) (J:=J) g δ E q ∧
      (∀ i,Disjoint (range g) (δ i '' ball (0 : ℂ) 1)) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
      BoundaryAgreement f g δ ∧ RegularStep (I:=I) (J:=J) P f g := by
  obtain ⟨g,hg,hclear,hH,hfix,hagree,hchain⟩ := exists_finite_family_clearing
    hdim metric δ hδcont E hE hδ hδimm hδunique hcross q hq hqE hqother f hf P hP
  have hc : Relation.ReflTransGen
      (Poincare4D.CoreReembedding.SmoothRegularConcatenation.Step (I:=I) (J:=J) P) f g := hchain
  have hs := Poincare4D.CoreReembedding.SmoothRegularConcatenation.step_of_finite_chain
    hinitSmooth hinitImm hinitProper hc
  exact ⟨g,hg,hclear,hH,hfix,hagree,hs⟩

end Poincare4D.ManifoldArcRealization.Noncompact.FiniteFamilyDiskClearing
