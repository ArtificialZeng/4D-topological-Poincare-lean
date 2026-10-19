import NullStarLikeRel
import RelativeFacts
import FlatPersistence

/-!
# Theorem 8.1: the three-step assembly and the Step 2 glue

Freedman 1982, §8 (pp. 426–431): "The shrinking of `D(α⁻)` will be carried out in three steps. That is `D(α⁻)`
will be divided out in three successive stages and each successive projection will be shown to be ABH"; the
factoring `α = α₃ ∘ α₂ ∘ α₁` with `D(α₁) = Wh` (type I, Step 1, Addendum D), `D(α₂) = {α₁(d_i)}` (the images of the
spanning disks, Step 2: "The disks `d_i` are flat … If we establish that each `α₁(d_i)` is flat, we can apply
Theorem 7.2 … the collection `{d_i}` is null by construction; since `α₁` is proper, `{α₁(d_i)}` is also null"),
`D(α₃) = {Q_i}` (Step 3: star-like equivalent neighbourhoods, Addenda C/E); the composition is ABH by Fact 7.1, and
"we have really proved the analogous relative boundary statement" (p. 431).

This file records the assembly in the toolbox's terms:

* `largeFiberValues_finite_of_nullFamily`: the Step 2 glue — if the nontrivial fibres of the second quotient map are
  the images under the (uniformly continuous, hence proper on the compact handle) first quotient map of a null family
  of sets, they form a null family (`LargeFiberValues` finite for every `δ`).
* `nearHomeomorphismRel_comp₃`: Fact 7.1 three times, with the fixed set carried along.
* `theorem81_assembly`: **the formal shape of Theorem 8.1 (relative boundary form)** — from (1) Step 1 relative to
  the attaching region `A` (produced by `shrinksInside_rel_of_standardWhiteheadStages` and
  `nearHomeomorphismRel_of_definingSequence` once the §6 charts are supplied), (2) Step 2's data (flat 2-cell fibres
  avoiding `α₁ '' A`, null — flatness from `NearHomeomorphismRel.image_flatTwoCell`, nullity from the glue), and
  (3) Step 3's data (star-like fibres avoiding `α₂ '' (α₁ '' A)`, null), conclude that `α₃ ∘ α₂ ∘ α₁` is approximable
  by homeomorphisms agreeing with it on `A`.

Everything geometric is a hypothesis here; this file is the bookkeeping that shows exactly which inputs the §6 design
must deliver. The type III element (`D' × D'`, p. 426) is handled by `nearHomeomorphismRel_of_single_flatFourCell`
as a further factor in the same way.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking

open Set Metric Topology Function

section Glue

variable {X X₁ X₂ : Type*} [MetricSpace X] [MetricSpace X₁] [MetricSpace X₂]

/-- A family of sets is *null* when for every `δ > 0` only finitely many members have two points at distance `≥ δ`. -/
def NullFamily {ι : Type*} (d : ι → Set X) : Prop :=
  ∀ δ : ℝ, 0 < δ → {i | ∃ x ∈ d i, ∃ x' ∈ d i, δ ≤ dist x x'}.Finite

omit [MetricSpace X₂] in
/-- **Step 2 glue** ("since `α₁` is proper, `{α₁(d_i)}` is also null"). If `f` is uniformly continuous, the family
`d` is null, every `f '' d i` is a fibre of `π`, and every nontrivial fibre of `π` is some `f '' d i`, then the fibres
of `π` form a null family. -/
theorem largeFiberValues_finite_of_nullFamily {ι : Type*} {d : ι → Set X} (hd : NullFamily d) {f : X → X₁}
    (hf : UniformContinuous f) {π : X₁ → X₂} (hfib : ∀ i, ∃ y, π ⁻¹' {y} = f '' d i)
    (hnt : ∀ y, (π ⁻¹' {y}).Nontrivial → ∃ i, π ⁻¹' {y} = f '' d i) {δ : ℝ} (hδ : 0 < δ) :
    (LargeFiberValues π δ).Finite := by
  obtain ⟨δ', hδ', hδ'f⟩ := Metric.uniformContinuous_iff.1 hf δ hδ
  have hI := hd δ' hδ'
  -- each `f '' d i` lies in a single fibre, so its `π`-image is at most a singleton
  have hsing : ∀ i, (π '' (f '' d i)).Subsingleton := by
    intro i
    obtain ⟨y, hy⟩ := hfib i
    rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
    rw [← hy] at hu hu'
    exact hu.trans hu'.symm
  refine (hI.biUnion fun i _ => (hsing i).finite).subset ?_
  rintro y ⟨u, u', hu, hu', hd⟩
  have hnt' : (π ⁻¹' {y}).Nontrivial :=
    ⟨u, hu, u', hu', fun h => by rw [h, dist_self] at hd; exact absurd hd (not_le.2 hδ)⟩
  obtain ⟨i, hi⟩ := hnt y hnt'
  have hu1 : u ∈ f '' d i := hi ▸ hu
  have hu2 : u' ∈ f '' d i := hi ▸ hu'
  obtain ⟨x, hx, rfl⟩ := hu1
  obtain ⟨x', hx', rfl⟩ := hu2
  refine mem_iUnion₂.2 ⟨i, ⟨x, hx, x', hx', ?_⟩, ⟨f x, ⟨x, hx, rfl⟩, hu⟩⟩
  by_contra hlt
  push Not at hlt
  exact absurd hd (not_le.2 (hδ'f hlt))

end Glue

section Assembly

variable {X X₁ X₂ Y : Type*} [MetricSpace X] [MetricSpace X₁] [MetricSpace X₂] [MetricSpace Y]

/-- Fact 7.1 three times, carrying the fixed set along. -/
theorem nearHomeomorphismRel_comp₃ [CompactSpace X₁] [CompactSpace X₂] {α₁ : X → X₁} {α₂ : X₁ → X₂}
    {α₃ : X₂ → Y} {A : Set X} (h₁ : NearHomeomorphismRel α₁ A) (h₂ : NearHomeomorphismRel α₂ (α₁ '' A))
    (h₃ : NearHomeomorphismRel α₃ (α₂ '' (α₁ '' A))) : NearHomeomorphismRel (α₃ ∘ α₂ ∘ α₁) A := by
  have h₂₁ : NearHomeomorphismRel (α₂ ∘ α₁) A := h₂.comp h₁
  have h₃' : NearHomeomorphismRel α₃ ((α₂ ∘ α₁) '' A) := by rwa [image_comp]
  exact h₃'.comp h₂₁

/-- **The formal shape of Theorem 8.1 (relative boundary form).** `X` is the handle (compact), `A ⊆ X` the
attaching region, `α₁ : X → X₁` divides out the type I elements, `α₂ : X₁ → X₂` the (images of the) spanning
disks, `α₃ : X₂ → Y` the `Q_i`. Hypotheses: (1) Step 1 relative to `A` (the output of the relative standard-stages
theorem through `nearHomeomorphismRel_of_definingSequence`); (2) `α₂` continuous and surjective with countably
null nontrivial fibres that are flat 2-cells disjoint from `α₁ '' A` (flatness: `NearHomeomorphismRel.image_flatTwoCell`
applied to Step 1 relative to each disk; nullity: `largeFiberValues_finite_of_nullFamily`); (3) `α₃` continuous and
surjective with countably null nontrivial fibres having star-like charts and disjoint from `α₂ '' (α₁ '' A)`.
Conclusion: `α₃ ∘ α₂ ∘ α₁` is approximable by homeomorphisms agreeing with it on `A`. -/
theorem theorem81_assembly [CompactSpace X] [CompactSpace X₁] [CompactSpace X₂] [CompactSpace Y]
    {α₁ : X → X₁} {α₂ : X₁ → X₂} {α₃ : X₂ → Y} {A : Set X} (hα₁ : Continuous α₁)
    (h₁ : NearHomeomorphismRel α₁ A)
    (hα₂ : Continuous α₂) (hα₂s : Surjective α₂)
    (hnull₂ : ∀ δ : ℝ, 0 < δ → (LargeFiberValues α₂ δ).Finite)
    (hflat₂ : ∀ y, (α₂ ⁻¹' {y}).Nontrivial → IsFlatTwoCell (α₂ ⁻¹' {y}))
    (hdisj₂ : ∀ y, (α₂ ⁻¹' {y}).Nontrivial → Disjoint (α₂ ⁻¹' {y}) (α₁ '' A))
    (hα₃ : Continuous α₃) (hα₃s : Surjective α₃)
    (hnull₃ : ∀ δ : ℝ, 0 < δ → (LargeFiberValues α₃ δ).Finite)
    (hstar₃ : ∀ y, (α₃ ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (α₃ ⁻¹' {y})))
    (hdisj₃ : ∀ y, (α₃ ⁻¹' {y}).Nontrivial → Disjoint (α₃ ⁻¹' {y}) (α₂ '' (α₁ '' A)))
    (hA : IsClosed A) :
    NearHomeomorphismRel (α₃ ∘ α₂ ∘ α₁) A := by
  have hA₁ : IsClosed (α₁ '' A) := (hA.isCompact.image hα₁).isClosed
  have hA₂ : IsClosed (α₂ '' (α₁ '' A)) := (hA₁.isCompact.image hα₂).isClosed
  have h₂ : NearHomeomorphismRel α₂ (α₁ '' A) :=
    nearHomeomorphismRel_of_countableNull_of_flatTwoCells α₂ hα₂ hα₂s hnull₂ hflat₂ hA₁ hdisj₂
  have h₃ : NearHomeomorphismRel α₃ (α₂ '' (α₁ '' A)) :=
    nearHomeomorphismRel_of_countableNull_of_starLike α₃ hα₃ hα₃s hnull₃ hstar₃ hA₂ hdisj₃
  exact nearHomeomorphismRel_comp₃ h₁ h₂ h₃

/-- The absolute conclusion (`A = ∅`): the composite is a near-homeomorphism. -/
theorem theorem81_assembly_nearHomeomorphism [CompactSpace X] [CompactSpace X₁] [CompactSpace X₂]
    [CompactSpace Y] {α₁ : X → X₁} {α₂ : X₁ → X₂} {α₃ : X₂ → Y} (hα₁ : Continuous α₁)
    (h₁ : NearHomeomorphismRel α₁ ∅)
    (hα₂ : Continuous α₂) (hα₂s : Surjective α₂)
    (hnull₂ : ∀ δ : ℝ, 0 < δ → (LargeFiberValues α₂ δ).Finite)
    (hflat₂ : ∀ y, (α₂ ⁻¹' {y}).Nontrivial → IsFlatTwoCell (α₂ ⁻¹' {y}))
    (hα₃ : Continuous α₃) (hα₃s : Surjective α₃)
    (hnull₃ : ∀ δ : ℝ, 0 < δ → (LargeFiberValues α₃ δ).Finite)
    (hstar₃ : ∀ y, (α₃ ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (α₃ ⁻¹' {y}))) :
    NearHomeomorphism (α₃ ∘ α₂ ∘ α₁) := by
  have h := theorem81_assembly hα₁ h₁ hα₂ hα₂s hnull₂ hflat₂ (fun y _ => by simp) hα₃ hα₃s hnull₃ hstar₃
    (fun y _ => by simp) isClosed_empty
  intro ε hε
  obtain ⟨e, he, -⟩ := h ε hε
  exact ⟨e, he⟩

end Assembly

end Poincare4D.BingShrinking

end
