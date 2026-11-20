import H7SFrame
import Section10Skeleton
import OriginalRealizationTerminal
import ActualProductEndpointUniverse

/-! The existing own-realization terminal needs a solver under its Type-0
puncture quantifiers. The literal bare-product endpoint has a separate,
stronger quantification over eligible U. -/
noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H7S

open OriginalCountableMorseDecomposition ProperCobordism TopChainTerminal
open H1.Handle.H1F H2R5Port
open ActualProductConsumer DifferentialGeometry.Topology

universe u

/-- H7 at the anchored realization in each own-realization context. -/
def OwnAnchoredH7 : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N]
    (_h : N ≃ₕ Sphere4) (p : N) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set N)),
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
    ∀ (hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N)),
    letI : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N) := hc
    ∀ (U : Opens ({p}ᶜ : Set N)) (seed : OriginalRealization U),
      H7TargetR3 (anchoredOriginalRealization seed)

/-- The universal supplier for R13.BLOCKS via H6–H7. Each witness contains
one live H456 action on the realization selected once at this context's entry. -/
def OwnAnchoredH67Leaves : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [ChartedSpace Euclidean4 N]
    (_h : N ≃ₕ Sphere4) (p : N) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set N)),
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
    ∀ (hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N)),
    letI : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N) := hc
    ∀ (U : Opens ({p}ᶜ : Set N)) (seed : OriginalRealization U), AnchoredH67Leaf seed

theorem ownH7_of_anchoredLeaves (h : OwnAnchoredH67Leaves) : OwnAnchoredH7 := by
  intro N _ _ _ hN p c hc U seed
  exact h7Target_of_anchoredLeaf (h N hN p c hc U seed)

theorem blockChartsAt_of_h7 {N : Type} [TopologicalSpace N] [T2Space N] {p : N}
    [ChartedSpace Euclidean4 ({p}ᶜ : Set N)]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N)]
    {U : Opens ({p}ᶜ : Set N)} {seed : OriginalRealization U}
    (h : H7TargetR3 (anchoredOriginalRealization seed)) :
    CompactBlockStage.ActualCompactBlockCharts p U :=
  h

theorem productAt_of_h7 {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (h : H7TargetR3 (anchoredOriginalRealization seed)) :
    H8TargetR3 (anchoredOriginalRealization seed) :=
  Section10Skeleton.H7_to_H8 (anchoredOriginalRealization seed) h

theorem ownBlockCharts_of_ownH7 (h : OwnAnchoredH7) : OwnRealizationBlockCharts := by
  intro N _ _ _ hN p c hc U R
  exact blockChartsAt_of_h7 (seed := R) (h N hN p c hc U R)

theorem ownBlockCharts_of_anchoredLeaves (h : OwnAnchoredH67Leaves) : OwnRealizationBlockCharts :=
  ownBlockCharts_of_ownH7 (ownH7_of_anchoredLeaves h)

theorem ownProduct_of_anchoredLeaves (h : OwnAnchoredH67Leaves) : OwnRealizationProduct :=
  ownProduct_of_blockCharts (ownBlockCharts_of_anchoredLeaves h)

/-- The sufficient own-realization route to the original universe-polymorphic conclusion. -/
theorem poincare_of_anchoredLeaves (h : OwnAnchoredH67Leaves) :
    Section10Skeleton.H9Target.{u} := by
  intro M _ _ _ hm
  exact terminal_of_ownProduct (ownProduct_of_anchoredLeaves h) M hm

/-- The antecedents of the literal bare endpoint, retaining the same models,
boundary equations and order of arguments. -/
def OnBareEndpointInputs {M : Type u} [TopologicalSpace M] (p : M)
    (out : ∀ (_U : Opens ({p}ᶜ : Set M)) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)),
      letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
      IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M) → Prop) : Prop :=
  ∀ (U : Opens ({p}ᶜ : Set M)) (c : ChartedSpace Euclidean4 ({p}ᶜ : Set M)),
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set M) := c
    letI : ChartedSpace Euclidean4 U := Opens.instChartedSpace (s := U)
    letI : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
      (CappedCylinder (U : Set ({p}ᶜ : Set M))) := CappedBoundary.cappedChartedSpace (E := Euclidean4) U
    ∀ (hc : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set M)),
    IsManifold 𝓘(ℝ, Euclidean4) ∞ U →
    IsManifold (𝓘(ℝ, Euclidean4).prod (𝓡∂ 1)) ∞ (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
    SecondCountableTopology (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
    SimplyConnectedSpace (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
    SimplyConnectedAtInfinity (CappedCylinder (U : Set ({p}ᶜ : Set M))) →
    CappedEndEquivalences U →
    ((𝓘(ℝ, Euclidean4).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) =
      range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) →
    Disjoint (range (bottom (U : Set ({p}ᶜ : Set M)))) (range (top (U : Set ({p}ᶜ : Set M)))) →
    ((𝓘(ℝ, Euclidean4).prod (𝓡∂ 1)).boundary (CappedCylinder (U : Set ({p}ᶜ : Set M))) \
      (range (bottom (U : Set ({p}ᶜ : Set M))) ∪ range (top (U : Set ({p}ᶜ : Set M)))) = ∅) →
    Module.finrank ℝ (Euclidean4 × EuclideanSpace ℝ (Fin 1)) = 5 →
    out U c hc

/-- Exactly the product binder of the frozen bare endpoint. -/
def BareProductAt {M : Type u} [TopologicalSpace M] (p : M) : Prop :=
  OnBareEndpointInputs p fun U _ _ =>
    Nonempty (CappedCylinder (U : Set ({p}ᶜ : Set M)) ≃ₜ ({p}ᶜ : Set M) × unitInterval)

/-- One sufficient binding for the bare route in Type 0. It supplies a realization
for each eligible U with its given puncture atlas and manifold evidence. -/
def BareRealizationBindingAt {N : Type} [TopologicalSpace N] [T2Space N] (p : N) : Prop :=
  OnBareEndpointInputs p fun U c hc =>
    letI : ChartedSpace Euclidean4 ({p}ᶜ : Set N) := c
    letI : IsManifold 𝓘(ℝ, Euclidean4) ∞ ({p}ᶜ : Set N) := hc
    Nonempty (OriginalRealization U)

theorem bareProduct_of_ownProduct_and_binding {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace Euclidean4 N] (h : N ≃ₕ Sphere4) (p : N)
    (own : OwnRealizationProduct) (binding : BareRealizationBindingAt p) : BareProductAt p := by
  intro U c hc hu hw second sc sci ends boundary disjoint residual dim
  obtain ⟨R⟩ := binding U c hc hu hw second sc sci ends boundary disjoint residual dim
  exact own N h p c hc U R

theorem poincare_of_namedBareProduct {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euclidean4 M] (h : M ≃ₕ Sphere4) (p : M) (product : BareProductAt p) :
    Nonempty (M ≃ₜ Sphere4) :=
  ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product h p product

end Poincare4D.H7S
