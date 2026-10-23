import ProtectedFiniteClearingCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
namespace Poincare4D.ActualProtectedFiniteFamilyClearing
open Set Filter Metric Topology
open Poincare4D.ManifoldArcRealization.Noncompact
open Poincare4D.CleanArcRealization Poincare4D.CoreReembedding
open Poincare4D.CoreNormalImmersionAtlas.DifferentialNormalComplement
open scoped ContDiff Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [T2Space M]
  [ChartedSpace H' M] {J : ModelWithCorners ℝ E H'}
variable {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
variable {I : ModelWithCorners ℝ ℂ H}
variable {ι : Type*} [Fintype ι]

open Poincare4D.ManifoldArcRealization.FiniteFamilyDiskClearing
variable [FiniteDimensional ℝ E] [J.Boundaryless] [IsManifold J ∞ M] 
  [T2Space N] [CompactlyCoherentSpace M]

theorem exists_protected_finite_family_clearing
    (hdim : Module.finrank ℝ E=4)
    (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
    (δ : ι → ℂ → M) (hδcont : ∀ i,ContinuousOn (δ i) (closedBall (0 : ℂ) 1))
    (E : ι → Set ℂ) (hE : ∀ i,(E i).Finite) (hδ : ∀ i,ContMDiffOn 𝓘(ℝ,ℂ) J ∞ (δ i) (E i)ᶜ)
    (hδimm : ∀ i z,‖z‖≤1 → z∉E i → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J (δ i) z))
    (hδunique : ∀ i z,‖z‖≤1 → z∉E i → ∀ w,‖w‖≤1 → δ i w=δ i z → w=z)
    (hcross : ∀ i j,i≠j → {z : ℂ | ‖z‖<1 ∧ δ i z∈δ j '' closedBall (0 : ℂ) 1}.Finite)
    (q : ι → ℂ) (hq : ∀ i,‖q i‖=1) (hqE : ∀ i,q i∉E i)
    (hqother : ∀ i,δ i (q i)∉otherDisks δ i)
    (Q : Set M) (hQ : IsClosed Q)
    (hfiniteQ : ∀ i,{z : ℂ | ‖z‖<1 ∧ δ i z∈Q}.Finite)
    (hqQ : ∀ i,δ i (q i)∉Q)
    (f : C(N,M)) (hf : FamilyPosition (I:=I) (J:=J) f δ E q)
    (havoid : ∀ i z,z∈interiorHits f (δ i) → δ i z∉Q)
    (P : Set N) (hP : ∀ x∈P,f x∈boundaries δ ∪ Q) :
    ∃ g : C(N,M),FamilyPosition (I:=I) (J:=J) g δ E q ∧
      (∀ i,Disjoint (range g) (δ i '' ball (0 : ℂ) 1)) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
      BoundaryAgreement f g δ ∧ ProtectedAgreement f g Q ∧ Relation.ReflTransGen (RegularStep (I:=I) (J:=J) P) f g := by
  have hmain : ∀ n : ℕ,∀ f : C(N,M),FamilyPosition (I:=I) (J:=J) f δ E q →
      (allHits f δ).ncard=n → (∀ x∈P,f x∈boundaries δ ∪ Q) →
      (∀ i z,z∈interiorHits f (δ i) → δ i z∉Q) →
      ∃ g : C(N,M),FamilyPosition (I:=I) (J:=J) g δ E q ∧
        (∀ i,Disjoint (range g) (δ i '' ball (0 : ℂ) 1)) ∧
        Nonempty (f.HomotopyRel g P) ∧ (∀ x∈P,g x=f x) ∧
        BoundaryAgreement f g δ ∧ ProtectedAgreement f g Q ∧ Relation.ReflTransGen (RegularStep (I:=I) (J:=J) P) f g := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f hf hn hP havoid
      by_cases hempty : allHits f δ=∅
      · have hc (i : ι) : interiorHits f (δ i)=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro z hz
          have hh : (i,z)∈allHits f δ := hz
          exact (hempty ▸ hh : (i,z)∈(∅ : Set (ι × ℂ)))
        exact ⟨f,hf,(fun i => no_interior_intersections (hc i)),
          ⟨ContinuousMap.HomotopyRel.refl f P⟩,(fun _ _ => rfl),BoundaryAgreement.refl f δ,ProtectedAgreement.refl f Q,Relation.ReflTransGen.refl⟩
      · obtain ⟨g,hg,hless,⟨H⟩,hfix,hagree,hQagree,hstep⟩ := exists_protected_family_step
          hdim metric δ hδcont E hE hδ hδimm hδunique hcross q hq hqE hqother Q hQ hfiniteQ hqQ f hf
          (nonempty_iff_ne_empty.mpr hempty) havoid P hP
        have hless' : (allHits g δ).ncard<n := hn ▸ hless
        have hPg : ∀ x∈P,g x∈boundaries δ ∪ Q := by
          intro x hx
          rw [hfix x hx]
          exact hP x hx
        have havoidG : ∀ i z,z∈interiorHits g (δ i) → δ i z∉Q := by
          intro i z hz hzQ
          obtain ⟨x,hx⟩ := hz.2
          exact havoid i z ⟨hz.1,⟨x,(hQagree.1 x (δ i z) hzQ).mp hx⟩⟩ hzQ
        obtain ⟨k,hk,hkclear,⟨H'⟩,hfix',hagree',hQagree',hchain⟩ :=
          ih (allHits g δ).ncard hless' g hg rfl hPg havoidG
        exact ⟨k,hk,hkclear,⟨H.trans H'⟩,
          (fun x hx => (hfix' x hx).trans (hfix x hx)),hagree.trans hagree',hQagree.trans hQagree',
          (Relation.ReflTransGen.single hstep).trans hchain⟩
  exact hmain (allHits f δ).ncard f hf rfl hP havoid

theorem protectedFiniteRegularClearingTarget_holds :
    protectedFiniteRegularClearingTarget (I:=I) (J:=J) (M:=M) (N:=N) (ι:=ι) := by
  intro hdim metric δ hδcont E hE hδ hδimm hδunique hcross q hq hqE hqother
    Q hQ hfiniteQ hqQ f hinitSmooth hinitImm hinitProper hf havoid P hP
  obtain ⟨g,hg,hclear,hH,hfix,hagree,hQagree,hchain⟩ :=
    exists_protected_finite_family_clearing hdim metric δ hδcont E hE hδ hδimm
      hδunique hcross q hq hqE hqother Q hQ hfiniteQ hqQ f hf havoid P hP
  have hc : Relation.ReflTransGen
      (Poincare4D.CoreReembedding.SmoothRegularConcatenation.Step (I:=I) (J:=J) P) f g := hchain
  have hs := Poincare4D.CoreReembedding.SmoothRegularConcatenation.step_of_finite_chain
    hinitSmooth hinitImm hinitProper hc
  exact ⟨g,hg,hclear,hH,hfix,hagree,hQagree,hs⟩

end Poincare4D.ActualProtectedFiniteFamilyClearing
