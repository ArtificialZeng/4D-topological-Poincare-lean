import OriginalPunctureWholeHoles
import ParametricManifoldEmbedding
import FlatSourceOpenTransport
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# DS-022: the same original closed holes, open complement and source transfer

The original compact metric `E4`-charted manifold `M`, its puncture
`P = {p}ᶜ`, and the original partial charts `c i` are fixed throughout.  The
only carriers used below are the original radius-one holes
`c i '' closedBall 0 1` inside the original radius-two carriers.  No chart,
center, hole or metric is rescaled or reselected here.

The root producer `OriginalPunctureWholeHoles` supplies the actual whole-hole
push-off `Ψ` avoiding that same union.  `ParametricManifoldEmbedding` turns
its joint continuity and slice embeddings into a total-regular family on the
original puncture.  The endpoint then factors through the open complement of
the closed hole union, and open-embedding precomposition transports regular
families from that complement back to the original puncture.

This file does not construct the partial Freedman front filler; the consumer
below keeps such a family an explicit input, as required.
-/

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Metric Topology
open scoped ContinuousMap

namespace DSOriginalPerforatedSource

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The same original closed unit holes have an open complement `U`, the
original whole-hole push-off yields a total-regular source family `ψ` with
initial identity, and its endpoint is an open embedding of the original
puncture into `U`. -/
theorem exists_original_perforated_source
    {M ι : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]
    (p : M) [ContractibleSpace ({p}ᶜ : Set M)]
    (c : ι → OpenPartialHomeomorph E4 ({p}ᶜ : Set M))
    (hc : ∀ i, Metric.closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' Metric.closedBall (0 : E4) 2)
      (c j '' Metric.closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' Metric.closedBall (0 : E4) 2)) :
    ∃ (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
      (ψ : LashofHandleContract.RegularFamily unitInterval
        ({p}ᶜ : Set M) ({p}ᶜ : Set M))
      (j : C(({p}ᶜ : Set M), U)),
      (U : Set ({p}ᶜ : Set M)) =
        (⋃ i, c i '' Metric.closedBall (0 : E4) 1)ᶜ ∧
      (∀ x, ψ.eval (0, x) = x) ∧
      (∀ t, Topology.IsOpenEmbedding (fun x => ψ.eval (t, x))) ∧
      Topology.IsOpenEmbedding j ∧
      (∀ x, (j x : ({p}ᶜ : Set M)) = ψ.eval (1, x)) := by
  -- The puncture inherits its actual open-subtype charted space; its metric
  -- and topology are the original subtype ones.
  let U0 : TopologicalSpace.Opens M := ⟨{p}ᶜ, isClosed_singleton.isOpen_compl⟩
  letI : ChartedSpace E4 ({p}ᶜ : Set M) :=
    inferInstanceAs (ChartedSpace E4 U0)
  -- The SAME original holes: radius-one sub-balls of the given radius-two
  -- carriers, with the charts and points untouched.
  let B : Set ({p}ᶜ : Set M) :=
    ⋃ i, c i '' Metric.closedBall (0 : E4) 1
  have hBclosed : IsClosed B := by
    apply LocallyFinite.isClosed_iUnion
    · exact LocallyFinite.subset hLF (fun i => image_mono
        (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)))
    · intro i
      have hsub : Metric.closedBall (0 : E4) 1 ⊆ (c i).source :=
        fun x hx => hc i (closedBall_subset_closedBall (by norm_num) hx)
      exact ((isCompact_closedBall (0 : E4) 1).image_of_continuousOn
        ((c i).continuousOn.mono hsub)).isClosed
  let U : TopologicalSpace.Opens ({p}ᶜ : Set M) :=
    ⟨Bᶜ, hBclosed.isOpen_compl⟩
  -- The root whole-hole push-off is produced from exactly the original data.
  obtain ⟨Ψ, hΨ0, hΨemb, hΨmiss⟩ :=
    OriginalPunctureWholeHoles.exists_original_puncture_whole_holes_pushoff
      p c hc hsep hLF
  -- Joint continuity plus slice embeddings give total regularity on `P`.
  obtain ⟨ψ, -, hψ0, hψemb, hψmiss⟩ :=
    ParametricManifoldEmbedding.regular_omission_of_slice_embeddings (E := E4)
      Ψ hΨ0 hΨemb B hΨmiss
  have hcont1 : Continuous (fun x : ({p}ᶜ : Set M) => ψ.eval (1, x)) :=
    ψ.eval.continuous.comp (continuous_const.prodMk continuous_id)
  have hmem1 : ∀ x : ({p}ᶜ : Set M), ψ.eval (1, x) ∈ (U : Set ({p}ᶜ : Set M)) := by
    intro x
    have hx : ψ.eval (1, x) ∉ B := by
      intro hmem
      exact Set.disjoint_left.mp hψmiss (mem_range_self x) hmem
    simpa [U] using hx
  let jfun : ({p}ᶜ : Set M) → U := fun x => ⟨ψ.eval (1, x), hmem1 x⟩
  have hjcont : Continuous jfun := Continuous.subtype_mk hcont1 hmem1
  have hjemb : Topology.IsOpenEmbedding jfun := by
    apply Topology.IsOpenEmbedding.of_comp jfun
      U.isOpen.isOpenEmbedding_subtypeVal
    simpa [Function.comp_def, jfun] using hψemb 1
  let j : C(({p}ᶜ : Set M), U) := ⟨jfun, hjcont⟩
  refine ⟨U, ψ, j, ?_, hψ0, hψemb, ?_, ?_⟩
  · rfl
  · simpa [j] using hjemb
  · intro x
    rfl

/-! ## Actual partial-family precomposition

This is an alias of the existing `LashofSourceTransport.precomposeOpen`,
specialized to the open complement `U` and endpoint `j` produced above.
Codex receipt recovery replaced the duplicated implementation by this alias;
the original DS-022 geometric proof is unchanged. -/

section Precompose

variable {P U : Type*} [TopologicalSpace P] [TopologicalSpace U]

/-- Precomposition of a regular family on an open source by an actual open
embedding of the original source.  The evaluation formula is definitional. -/
abbrev precomposeOpen {A Q : Type*} [TopologicalSpace A] [TopologicalSpace Q]
    (j : C(P, U)) (hj : Topology.IsOpenEmbedding j)
    (F : LashofHandleContract.RegularFamily A U Q) :
    LashofHandleContract.RegularFamily A P Q :=
  LashofSourceTransport.precomposeOpen F j hj

@[simp] theorem precomposeOpen_eval {A Q : Type*} [TopologicalSpace A]
    [TopologicalSpace Q] (j : C(P, U)) (hj : Topology.IsOpenEmbedding j)
    (F : LashofHandleContract.RegularFamily A U Q) (a : A) (x : P) :
    (precomposeOpen j hj F).eval (a, x) = F.eval (a, j x) := rfl

end Precompose

/-- An actual local homeomorphism on the open complement transports to an
actual local homeomorphism on the original puncture, by composing with the
endpoint open embedding. -/
theorem exists_localHomeomorph_of_openEmbedding
    {P U E : Type*} [TopologicalSpace P] [TopologicalSpace U] [TopologicalSpace E]
    (j : C(P, U)) (hj : Topology.IsOpenEmbedding j)
    (f : U → E) (hf : IsLocalHomeomorph f) :
    ∃ g : P → E, IsLocalHomeomorph g :=
  ⟨f ∘ j, hf.comp hj.isLocalHomeomorph⟩

/-- Direct existence form for the DS-022 geometry: the same endpoint open
embedding turns every actual local homeomorphism of the original open
complement into one on the original puncture. -/
theorem exists_localHomeomorph_of_original
    {M ι : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E4 M]
    (p : M) [ContractibleSpace ({p}ᶜ : Set M)]
    (c : ι → OpenPartialHomeomorph E4 ({p}ᶜ : Set M))
    (hc : ∀ i, Metric.closedBall (0 : E4) 2 ⊆ (c i).source)
    (hsep : Pairwise (fun i j => Disjoint
      (c i '' Metric.closedBall (0 : E4) 2)
      (c j '' Metric.closedBall (0 : E4) 2)))
    (hLF : LocallyFinite (fun i => c i '' Metric.closedBall (0 : E4) 2)) :
    ∃ (U : TopologicalSpace.Opens ({p}ᶜ : Set M))
      (j : C(({p}ᶜ : Set M), U)),
      Topology.IsOpenEmbedding j ∧
      (∀ (f : U → E4), IsLocalHomeomorph f →
        ∃ g : ({p}ᶜ : Set M) → E4, IsLocalHomeomorph g) := by
  obtain ⟨U, -, j, -, -, -, hj, -⟩ :=
    exists_original_perforated_source p c hc hsep hLF
  exact ⟨U, j, hj, fun f hf => exists_localHomeomorph_of_openEmbedding j hj f hf⟩

end DSOriginalPerforatedSource
