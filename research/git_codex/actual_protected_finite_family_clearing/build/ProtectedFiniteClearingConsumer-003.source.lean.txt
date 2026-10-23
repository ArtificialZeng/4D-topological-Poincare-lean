import ProtectedFiniteClearingMain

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

theorem exists_clearing_preserving_moving_range :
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
    (Y : Type*) (moving : Y → M) (_hmoving : range moving ⊆ Q)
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
      BoundaryAgreement f g δ ∧ ProtectedAgreement f g Q ∧ RegularStep (I:=I) (J:=J) P f g ∧
      (∀ y, moving y ∈ range g ↔ moving y ∈ range f) := by
  intro hdim metric δ hδcont E hE hδ hδimm hδunique hcross q hq hqE hqother
    Q hQ Y moving hmoving hfiniteQ hqQ f hinitSmooth hinitImm hinitProper hf havoid P hP
  obtain ⟨g,hg,hclear,hH,hfix,hagree,hQagree,hstep⟩ :=
    protectedFiniteRegularClearingTarget_holds (I:=I) (J:=J) (M:=M) (N:=N) (ι:=ι)
      hdim metric δ hδcont E hE hδ hδimm hδunique hcross q hq hqE hqother
      Q hQ hfiniteQ hqQ f hinitSmooth hinitImm hinitProper hf havoid P hP
  refine ⟨g,hg,hclear,hH,hfix,hagree,hQagree,hstep,?_⟩
  intro y
  have hy : moving y∈Q := hmoving ⟨y,rfl⟩
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(hQagree.1 x (moving y) hy).mp hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨x,(hQagree.1 x (moving y) hy).mpr hx⟩

/- Complete post-clearing ledger transport for the original moving source.
No new intersection can be invented by the common stationary clearing. -/
omit [TopologicalSpace M] [T2Space M] [T2Space N] [CompactlyCoherentSpace M] in
theorem ProtectedAgreement.moving_ledger {Y κ : Type*} {f g : N → M}
    {Q : Set M} (h : ProtectedAgreement f g Q) (moving : Y → M)
    (hmoving : range moving ⊆ Q) (patches : κ → Set Y) (p : Y)
    (hlast : ∀ y, ((∀ i,y∉patches i) ∧ moving y∈range f) ↔ y=p) :
    ∀ y, ((∀ i,y∉patches i) ∧ moving y∈range g) ↔ y=p := by
  intro y
  have hmem : moving y∈range g ↔ moving y∈range f := by
    have hy := hmoving (mem_range_self y)
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,(h.1 x _ hy).mp hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨x,(h.1 x _ hy).mpr hx⟩
  rw [hmem]
  exact hlast y

/- Transport protection back from a genuine work region. Even injectivity
of the ambient map is unnecessary for this fiber/germ conclusion. -/
omit [TopologicalSpace M] [T2Space M] [T2Space N] [CompactlyCoherentSpace M] in
theorem ProtectedAgreement.postcompose {Z : Type*} {f g : N → M}
    (e : M → Z) (Q : Set Z) (h : ProtectedAgreement f g (e ⁻¹' Q)) :
    ProtectedAgreement (e ∘ f) (e ∘ g) Q := by
  refine ⟨?_,?_⟩
  · intro x y hy
    constructor
    · intro he
      have hx : g x∈e ⁻¹' Q := by
        change e (g x)∈Q
        change e (g x)=y at he
        rw [he]
        exact hy
      have hfg : f x=g x := (h.1 x (g x) hx).mp rfl
      exact (congrArg e hfg).trans he
    · intro he
      have hx : f x∈e ⁻¹' Q := by
        change e (f x)∈Q
        change e (f x)=y at he
        rw [he]
        exact hy
      have hgf : g x=f x := (h.1 x (f x) hx).mpr rfl
      exact (congrArg e hgf).trans he
  · intro x hx
    filter_upwards [h.2 x hx] with z hz
    exact congrArg e hz

end Poincare4D.ActualProtectedFiniteFamilyClearing
#print axioms Poincare4D.ActualProtectedFiniteFamilyClearing.exists_clearing_preserving_moving_range
#print axioms Poincare4D.ActualProtectedFiniteFamilyClearing.ProtectedAgreement.moving_ledger
