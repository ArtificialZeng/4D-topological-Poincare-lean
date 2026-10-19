# CL-003-ASSEMBLY81 — Theorem 8.1: the three-step assembly and the Step 2 glue

- Owner: Claude (Desktop session, `agent/claude`). Children of **CL-003-RELSTAR-3**, **CL-003-RELFACTS**, **CL-003-FLATPERSIST** (all MERGED). D8 lane: the bookkeeping of Theorem 8.1 in the toolbox's terms — the "Theorem 8.1 assembly" of `docs/PROOF_DAG.md` §7, with every geometric input an explicit hypothesis.
- Dependencies: `CL-003-RELSTAR-3` (`NullStarLikeRel`: `nearHomeomorphismRel_of_countableNull_of_flatTwoCells`, `…_of_starLike`), `CL-003-RELFACTS` (`RelativeFacts`: `NearHomeomorphismRel.comp`), `CL-003-FLATPERSIST` (`FlatPersistence`), through them `RelativeBing`, `NullShrinking`, `BingShrinking` (canonical `LargeFiberValues`, `NearHomeomorphism`). Mathlib: `Metric.uniformContinuous_iff`, `Set.Finite.biUnion`, `Set.Subsingleton.finite`, `Set.image_comp`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-ASSEMBLY81/`, `coord/tasks/CL-003-ASSEMBLY81.md` (+ `coord/handoffs/CL-003-ASSEMBLY81-*.md`, outside the candidate diff).
- Source: Freedman 1982 §8, pp. 426–431: the factoring `α = α₃ ∘ α₂ ∘ α₁` ("`D(α⁻)` will be divided out in three successive stages and each successive projection will be shown to be ABH"), Step 2 (p. 427: "the collection `{d_i}` is null by construction; since `α₁` is proper, `{α₁(d_i)}` is also null"), Fact 7.1 (p. 421, composition), and p. 431 ("we have really proved the analogous relative boundary statement").

## Exact Lean content (namespace `Poincare4D.BingShrinking`, file `Theorem81Assembly.lean`)

```lean
def NullFamily {ι : Type*} (d : ι → Set X) : Prop := ∀ δ : ℝ, 0 < δ → {i | ∃ x ∈ d i, ∃ x' ∈ d i, δ ≤ dist x x'}.Finite

theorem largeFiberValues_finite_of_nullFamily {ι : Type*} {d : ι → Set X} (hd : NullFamily d) {f : X → X₁}
    (hf : UniformContinuous f) {π : X₁ → X₂} (hfib : ∀ i, ∃ y, π ⁻¹' {y} = f '' d i)
    (hnt : ∀ y, (π ⁻¹' {y}).Nontrivial → ∃ i, π ⁻¹' {y} = f '' d i) {δ : ℝ} (hδ : 0 < δ) :
    (LargeFiberValues π δ).Finite

theorem nearHomeomorphismRel_comp₃ [CompactSpace X₁] [CompactSpace X₂] {α₁ : X → X₁} {α₂ : X₁ → X₂} {α₃ : X₂ → Y}
    {A : Set X} (h₁ : NearHomeomorphismRel α₁ A) (h₂ : NearHomeomorphismRel α₂ (α₁ '' A))
    (h₃ : NearHomeomorphismRel α₃ (α₂ '' (α₁ '' A))) : NearHomeomorphismRel (α₃ ∘ α₂ ∘ α₁) A

theorem theorem81_assembly [CompactSpace X] [CompactSpace X₁] [CompactSpace X₂] [CompactSpace Y]
    {α₁ : X → X₁} {α₂ : X₁ → X₂} {α₃ : X₂ → Y} {A : Set X} (hα₁ : Continuous α₁)
    (h₁ : NearHomeomorphismRel α₁ A)
    (hα₂ : Continuous α₂) (hα₂s : Surjective α₂) (hnull₂ : ∀ δ, 0 < δ → (LargeFiberValues α₂ δ).Finite)
    (hflat₂ : ∀ y, (α₂ ⁻¹' {y}).Nontrivial → IsFlatTwoCell (α₂ ⁻¹' {y}))
    (hdisj₂ : ∀ y, (α₂ ⁻¹' {y}).Nontrivial → Disjoint (α₂ ⁻¹' {y}) (α₁ '' A))
    (hα₃ : Continuous α₃) (hα₃s : Surjective α₃) (hnull₃ : ∀ δ, 0 < δ → (LargeFiberValues α₃ δ).Finite)
    (hstar₃ : ∀ y, (α₃ ⁻¹' {y}).Nontrivial → Nonempty (StarLikeChart (α₃ ⁻¹' {y})))
    (hdisj₃ : ∀ y, (α₃ ⁻¹' {y}).Nontrivial → Disjoint (α₃ ⁻¹' {y}) (α₂ '' (α₁ '' A))) (hA : IsClosed A) :
    NearHomeomorphismRel (α₃ ∘ α₂ ∘ α₁) A

theorem theorem81_assembly_nearHomeomorphism … : NearHomeomorphism (α₃ ∘ α₂ ∘ α₁)     -- the case A = ∅
```

## Faithfulness notes

- `theorem81_assembly` is Freedman's three-step factoring with each step's ABH-ness supplied by the toolbox: Step 2 by `nearHomeomorphismRel_of_countableNull_of_flatTwoCells` (Theorem 7.2 for a null family of flat 2-cells avoiding the relative set), Step 3 by `nearHomeomorphismRel_of_countableNull_of_starLike` (Theorem 7.2 for star-like equivalent elements), the composition by Fact 7.1 (`NearHomeomorphismRel.comp`) with the relative set carried along (`A ↦ α₁ '' A ↦ α₂ '' (α₁ '' A)`); closedness of the images from compactness. Step 1 enters as a hypothesis (`NearHomeomorphismRel α₁ A`), to be produced by `shrinksInside_rel_of_standardWhiteheadStages` + `nearHomeomorphismRel_of_definingSequence` once the §6 chart data exist.
- The Step 2 glue formalises the one-line "since `α₁` is proper, `{α₁(d_i)}` is also null": uniform continuity of `α₁` (automatic on the compact handle) turns a null family of disks into a null family of images; the fibres of `α₂` are exactly these images (nontrivial fibres) or points, so `LargeFiberValues α₂ δ` is finite. Flatness of the images is `NearHomeomorphismRel.image_flatTwoCell` (CL-003-FLATPERSIST) given Step 1 relative to each disk (Lemma 8.1).
- Not proved here: any of the geometric inputs — Step 1 for the design (D6), Lemma 8.1's relative control for the design's disks (RELSTAGES supplies the model side), the star-like neighbourhoods of the `Q_i` (Step 3, Addenda C/E — Andrews–Rubin, open). The type III element (`D' × D'`) is a further factor via `nearHomeomorphismRel_of_single_flatFourCell`.

## Nonvacuity and consumers

- Identity maps on a compact metric space satisfy all hypotheses (no nontrivial fibres). Consumer: the Theorem 8.1 statement for the §6 design once D6 is available; through `nearHomeomorphismRel_of_comp_eq` (Fact 7.2) the ABH-ness of the individual steps can also be recovered from that of composites.

## Completion criteria

`tools/lean_check.py --task CL-003-ASSEMBLY81` over the import closure (the 14 RELSTAR modules, `RelativeFacts`, `FlatPersistence`, `Theorem81Assembly`); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
