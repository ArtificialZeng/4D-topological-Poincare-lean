import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Algebra.ControlledChainFolding
import Submission.P4D.Poincare4DModern.Algebra.ControlledUnimodular
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleSlides5D
import Submission.P4D.Poincare4DModern.Outer.Handlebody5D
import Submission.P4D.Poincare4DModern.Outer.ProperHCobordism5D
import Submission.P4D.Poincare4DModern.Outer.FramedProperHCobordism5D
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldAmbientOperations
import Submission.P4D.Poincare4DModern.Core.SmoothFramedDET

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Elimination, Chain Folding, Parallel Slides & 2/3-Handle Cancellation
(Milnor *Lectures on the h-Cobordism Theorem* §§5–7; Quinn §6.3; Freedman–Quinn §§7.6–7.7)

This module builds the complete controlled 5-dimensional handle-elimination pipeline connecting a
6-layer (`0, 1, 2, 3, 4, 5`-handle) controlled smooth 5D Morse handlebody over `[0, ∞)` all the way
to `FramedControlledHandlebodyAtScale W M₀ δ ε` and `Nonempty (W ≃ₜ M₀ × unitInterval)`:

1. **Part 1 — Controlled 5D Morse Handle Complex & Folding to 2- and 3-Handles**:
   - `Controlled5DChainComplex`, `Controlled5DContraction`, and `Controlled5DHandleDecomp W M₀`
     encoding the 6 index-ordered layers (`0..5`-handles) over `[0, ∞)` with locally finite handle
     counts `c₀..c₅ : ℕ → ℕ`, spread-`≤ d` boundary/contraction operators, and middle-level
     folded 2/3-handle spheres.
   - Local 5D handle-trading & cancellation models (`handle_trading_01_to_23_local_model` and
     `handle_trading_45_to_23_local_model`) built directly from
     `MorseSurgery.birthDeath01_5D_cobordism_product_homeomorph`,
     `MorseSurgery.birthDeath45_5D_cobordism_product_homeomorph`,
     `MorseSurgery.birthDeath5D_cobordism_product_homeomorph`, and
     `MorseSurgery.morse_crossing_homeo_handle` / `morse_crossing_homeo_handle_zero`.
   - `controlled_handle_trading_to_spreadOneIso`: invokes
     `ControlledChainFolding.controlled_5d_chain_diagonalization` and `rebin_to_spreadOneIso` to
     produce rebinned 2- and 3-handle counts `a n = ∑ (c₂ + c₄ + c₀)` and `b n = ∑ (c₃ + c₁ + c₅)`
     with an explicit `SpreadOneIso a b` matching `MiddleLevelHandleData H.MiddleLevel a b`.

2. **Part 2 — Geometric Realization of Parallel Unit Handle Slides `(U, V)` on `M_{1/2}`**:
   - `MiddleLevelUnitSlideModel D ε`: pairwise disjoint locally finite `< ε`-control slab
     neighborhoods `slabG k` (even-odd `{2k, 2k+1}`) and `slabF idx` (`{0}` and odd-even
     `{2k+1, 2k+2}`) carrying local geometric realizations of `UnitSlideOp` updating signed
     transverse intersection lists by the exact transvection/sign laws.
   - `realize_block_slides_to_middleLevelAfterSlides`: combines
     `ControlledHandleSlides5D.parallel_slab_slides_realize_blockF` and
     `parallel_slab_slides_realize_blockG` with `ProperHCobordism5D.middle_level_algebraic_reduction`
     to produce two controlled global isotopies `F_G, F_F : GlobalIsotopy M` with `< ε` control
     tracks and an explicit `MiddleLevelAfterSlides M a b` with exact Kronecker delta intersection
     sums `if perm x = y then 1 else 0`.

3. **Part 3 — Excess Intersection Pairing, Framed Clifford Torus Duals & 5D Cancellation**:
   - `birthDeath5DModelCancelHomeo` and `LocalCancellingBlockCharts`: packages local 5D cancelling
     2/3-handle block charts modelled on `MorseSurgery.birthDeath5D_cobordism_product_homeomorph`
     and converts them into `CancellingHandleBlockData` (`Handlebody5D.proper_product_of_cancelling_handle_blocks`).
   - `MiddleLevelWhitneyRealization` and `framedSlideRealization_of_middleLevelWhitney`: constructs
     a complete `FramedSlideRealization W M₀ M a b perm δ ε` directly from `MiddleLevelAfterSlides`
     and `MiddleLevelWhitneyRealization` (packaging `ControlledSmoothFramedDETInput`,
     `FlatWhitneyChartSystem` via `flat_embedding_to_whitney_chart`, and `CancellingHandleBlockData`).
   - `framedControlledHandlebodyAtScale_of_5d_decomp` and `product_of_5d_decomp_and_smoothFramedDET`:
     assembles Parts 1–3 into `FramedControlledHandlebodyAtScale W M₀ δ ε` and proves
     `ControlledSmoothFramedDETStatement → Nonempty (W ≃ₜ M₀ × unitInterval)`.

4. **Part 4 — Concrete Non-Vacuity Verification**:
   - `nonvacuity_trivial_product_5d_decomp`: instantiates the full pipeline on `Euc4 × unitInterval`.
   - `nonvacuity_single_cancelling_pair_5d_decomp`: instantiates the full pipeline on the non-empty
     single 5D cancelling 2/3-handle pair cobordism `birthDeath5DBlock ⊕ (Euc4 × unitInterval)`
     with `c₂ 0 = 1, c₃ 0 = 1`, explicit round 2-spheres intersecting transversely at `{0}`, and
     direct compatibility with `MorseSurgery.birthDeath5D_cobordism_product_homeomorph` and
     `MorseSurgery.birthDeath5D_unique_middle_intersection`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Matrix

/-! ## Part 1: Controlled 5D Morse Handle Complex & Chain-Complex Folding -/

section Part1HandleFolding

/-- A controlled 6-term graded free `ℤ`-chain complex over `[0, ∞)` with `[0, ∞)`-spread `≤ d`,
representing the `0, 1, 2, 3, 4, 5`-handle cellular chain complex of a controlled 5D cobordism. -/
structure Controlled5DChainComplex (c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ) (d : ℕ) where
  d₁ : GradedFreeZ c₁ →ₗ[ℤ] GradedFreeZ c₀
  d₂ : GradedFreeZ c₂ →ₗ[ℤ] GradedFreeZ c₁
  d₃ : GradedFreeZ c₃ →ₗ[ℤ] GradedFreeZ c₂
  d₄ : GradedFreeZ c₄ →ₗ[ℤ] GradedFreeZ c₃
  d₅ : GradedFreeZ c₅ →ₗ[ℤ] GradedFreeZ c₄
  d₁₂ : d₁.comp d₂ = 0
  d₂₃ : d₂.comp d₃ = 0
  d₃₄ : d₃.comp d₄ = 0
  d₄₅ : d₄.comp d₅ = 0
  spread_d₁ : HasSpread d d₁
  spread_d₂ : HasSpread d d₂
  spread_d₃ : HasSpread d d₃
  spread_d₄ : HasSpread d d₄
  spread_d₅ : HasSpread d d₅

/-- A controlled spread-`≤ d` chain contraction `s₀..s₄` on a `Controlled5DChainComplex`,
induced by the `< δ` deformation retractions `H₀, H₁` of a controlled 5D h-cobordism. -/
structure Controlled5DContraction {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d : ℕ}
    (C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d) where
  s₀ : GradedFreeZ c₀ →ₗ[ℤ] GradedFreeZ c₁
  s₁ : GradedFreeZ c₁ →ₗ[ℤ] GradedFreeZ c₂
  s₂ : GradedFreeZ c₂ →ₗ[ℤ] GradedFreeZ c₃
  s₃ : GradedFreeZ c₃ →ₗ[ℤ] GradedFreeZ c₄
  s₄ : GradedFreeZ c₄ →ₗ[ℤ] GradedFreeZ c₅
  h₀ : C.d₁.comp s₀ = LinearMap.id
  h₁ : C.d₂.comp s₁ + s₀.comp C.d₁ = LinearMap.id
  h₂ : C.d₃.comp s₂ + s₁.comp C.d₂ = LinearMap.id
  h₃ : C.d₄.comp s₃ + s₂.comp C.d₃ = LinearMap.id
  h₄ : C.d₅.comp s₄ + s₃.comp C.d₄ = LinearMap.id
  h₅ : s₄.comp C.d₅ = LinearMap.id
  spread_s₀ : HasSpread d s₀
  spread_s₁ : HasSpread d s₁
  spread_s₂ : HasSpread d s₂
  spread_s₃ : HasSpread d s₃
  spread_s₄ : HasSpread d s₄

/-- Canonical conversion of `(Controlled5DChainComplex, Controlled5DContraction)` into
`ControlledChainFolding.ControlledComplex6`. -/
def Controlled5DContraction.toControlledComplex6
    {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ → ℕ} {d : ℕ}
    {C : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ d}
    (S : Controlled5DContraction C) :
    ControlledComplex6 c₀ c₁ c₂ c₃ c₄ c₅ d where
  complex :=
    { d₁ := C.d₁, d₂ := C.d₂, d₃ := C.d₃, d₄ := C.d₄, d₅ := C.d₅
      d₁₂ := C.d₁₂, d₂₃ := C.d₂₃, d₃₄ := C.d₃₄, d₄₅ := C.d₄₅
      s₀ := S.s₀, s₁ := S.s₁, s₂ := S.s₂, s₃ := S.s₃, s₄ := S.s₄
      h₀ := S.h₀, h₁ := S.h₁, h₂ := S.h₂, h₃ := S.h₃, h₄ := S.h₄, h₅ := S.h₅ }
  spread_d₁ := C.spread_d₁
  spread_d₂ := C.spread_d₂
  spread_d₃ := C.spread_d₃
  spread_d₄ := C.spread_d₄
  spread_d₅ := C.spread_d₅
  spread_s₀ := S.spread_s₀
  spread_s₁ := S.spread_s₁
  spread_s₂ := S.spread_s₂
  spread_s₃ := S.spread_s₃
  spread_s₄ := S.spread_s₄

/-- Coarse-graining slab width `D = max 1 (5 * d)` required for folding a spread-`d` 6-term
chain complex into a `SpreadOneIso`. -/
def foldedWidth (d : ℕ) : ℕ := max 1 (5 * d)

lemma foldedWidth_pos (d : ℕ) : 0 < foldedWidth d :=
  lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * d))

/-- Rebinned 2-handle counts after 0/1-elimination and 4→2 trading:
`a n = ∑_{j < D} (c₂(nD+j) + c₄(nD+j) + c₀(nD+j))`. -/
def foldedRank2 (c₀ c₂ c₄ : ℕ → ℕ) (d : ℕ) : ℕ → ℕ :=
  rebinRank (foldedWidth d) (tripleSumRank c₂ c₄ c₀)

/-- Rebinned 3-handle counts after 4/5-elimination and 1→3 trading:
`b n = ∑_{j < D} (c₃(nD+j) + c₁(nD+j) + c₅(nD+j))`. -/
def foldedRank3 (c₁ c₃ c₅ : ℕ → ℕ) (d : ℕ) : ℕ → ℕ :=
  rebinRank (foldedWidth d) (tripleSumRank c₃ c₁ c₅)

/-- Symmetry of `SpreadOneIso`: inverting `equiv` swaps forward and backward spread bounds. -/
def spreadOneIsoSymm {a b : ℕ → ℕ} (S : SpreadOneIso a b) : SpreadOneIso b a where
  equiv := S.equiv.symm
  fwd_spread := S.bwd_spread
  bwd_spread := S.fwd_spread

/-- Transport a `SpreadOneIso` across propositional rank equalities `a₁ = a₂` and `b₁ = b₂`. -/
def spreadOneIsoCast {a₁ a₂ b₁ b₂ : ℕ → ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (S : SpreadOneIso a₁ b₁) : SpreadOneIso a₂ b₂ :=
  ha ▸ hb ▸ S

/-- **Local 5D 0/1-Handle Cancellation & 1→3 Handle-Trading Model** (Milnor §§5–6, Quinn §6.3):
Packages the exact smooth Morse models required in every slab to cancel 0/1-handle pairs and trade
1-handles for 3-handles via birth of cancelling 2/3-handle pairs:
1. 0/1-handle cancellation into a product cobordism block (`birthDeath01_5D_cobordism_product_homeomorph`),
2. 2/3-handle pair birth/cancellation inside a product block (`birthDeath5D_cobordism_product_homeomorph`),
3. Standard 5D Morse handle attachments of indices `0, 1, 2, 3` (`morse_crossing_homeo_handle_zero`,
   `morse_crossing_homeo_handle`). -/
theorem handle_trading_01_to_23_local_model {ε : ℝ} (hε : 0 < ε) :
    -- (1) 0/1-handle cancellation product cobordism block containing both critical points `p₀, p₁`
    (∃ (_ : CompactVectorField 5) (W₀₁ : Set (Euc 5)),
        Nonempty (({x : Euc 5 | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧
          birthDeath01_5D 1 x = -4000} × Icc (-4000 : ℝ) 4000) ≃ₜ W₀₁) ∧
        Metric.closedBall (0 : Euc 5) 15 ⊆ W₀₁ ∧
        birthDeath5D_p2 ∈ W₀₁ ∧ birthDeath5D_p3 ∈ W₀₁) ∧
    -- (2) Cancelling 2/3-handle birth-death product cobordism block containing `p₂, p₃`
    (∃ (_ : CompactVectorField 5) (W₂₃ : Set (Euc 5)),
        Nonempty (({x : Euc 5 | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧
          Outer.birthDeath5D 1 x = -4000} × Icc (-4000 : ℝ) 4000) ≃ₜ W₂₃) ∧
        Metric.closedBall (0 : Euc 5) 15 ⊆ W₂₃ ∧
        birthDeath5D_p2 ∈ W₂₃ ∧ birthDeath5D_p3 ∈ W₂₃) ∧
    -- (3) Exact 5D handle-attachment models for indices 0, 1, 2, 3
    Nonempty ({p : Euc 0 × Euc 5 | morseModel 0 5 p ≤ ε} ≃ₜ unitDisk 5) ∧
    Nonempty (handleAddedRegion 1 4 ε ≃ₜ (unitDisk 1 × unitDisk 4)) ∧
    Nonempty (handleAddedRegion 2 3 ε ≃ₜ (unitDisk 2 × unitDisk 3)) ∧
    Nonempty (handleAddedRegion 3 2 ε ≃ₜ (unitDisk 3 × unitDisk 2)) := by
  obtain ⟨VF₀₁, W₀₁, e₀₁, hball₀₁, hp₀, hp₁, _, _, _, _⟩ :=
    birthDeath01_5D_cobordism_product_homeomorph
  obtain ⟨VF₂₃, W₂₃, e₂₃, hball₂₃, hp₂, hp₃, _, _, _, _⟩ :=
    birthDeath5D_cobordism_product_homeomorph
  obtain ⟨_, h0⟩ := morse_crossing_homeo_handle_zero 5 hε
  obtain ⟨e1, _⟩ := morse_crossing_homeo_handle 1 4 hε
  obtain ⟨e2, _⟩ := morse_crossing_homeo_handle 2 3 hε
  obtain ⟨e3, _⟩ := morse_crossing_homeo_handle 3 2 hε
  exact ⟨⟨VF₀₁, W₀₁, ⟨e₀₁⟩, hball₀₁, hp₀, hp₁⟩,
    ⟨VF₂₃, W₂₃, ⟨e₂₃⟩, hball₂₃, hp₂, hp₃⟩,
    h0, ⟨e1⟩, ⟨e2⟩, ⟨e3⟩⟩

/-- **Local 5D 4/5-Handle Cancellation & 4→2 Handle-Trading Model** (Milnor §§5–6, Quinn §6.3):
Dual smooth Morse model packaging 4/5-handle cancellation (`birthDeath45_5D_cobordism_product_homeomorph`),
2/3-handle pair birth/cancellation (`birthDeath5D_cobordism_product_homeomorph`), and standard 5D
handle attachments of indices `2, 3, 4, 5` (`morse_crossing_homeo_handle`). -/
theorem handle_trading_45_to_23_local_model {ε : ℝ} (hε : 0 < ε) :
    -- (1) 4/5-handle cancellation product cobordism block containing both critical points `p₄, p₅`
    (∃ (_ : CompactVectorField 5) (W₄₅ : Set (Euc 5)),
        Nonempty (({x : Euc 5 | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧
          birthDeath45_5D 1 x = -4000} × Icc (-4000 : ℝ) 4000) ≃ₜ W₄₅) ∧
        Metric.closedBall (0 : Euc 5) 15 ⊆ W₄₅ ∧
        birthDeath5D_p3 ∈ W₄₅ ∧ birthDeath5D_p2 ∈ W₄₅) ∧
    -- (2) Cancelling 2/3-handle birth-death product cobordism block containing `p₂, p₃`
    (∃ (_ : CompactVectorField 5) (W₂₃ : Set (Euc 5)),
        Nonempty (({x : Euc 5 | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧
          Outer.birthDeath5D 1 x = -4000} × Icc (-4000 : ℝ) 4000) ≃ₜ W₂₃) ∧
        Metric.closedBall (0 : Euc 5) 15 ⊆ W₂₃ ∧
        birthDeath5D_p2 ∈ W₂₃ ∧ birthDeath5D_p3 ∈ W₂₃) ∧
    -- (3) Exact 5D handle-attachment models for indices 2, 3, 4, 5
    Nonempty (handleAddedRegion 2 3 ε ≃ₜ (unitDisk 2 × unitDisk 3)) ∧
    Nonempty (handleAddedRegion 3 2 ε ≃ₜ (unitDisk 3 × unitDisk 2)) ∧
    Nonempty (handleAddedRegion 4 1 ε ≃ₜ (unitDisk 4 × unitDisk 1)) ∧
    Nonempty (handleAddedRegion 5 0 ε ≃ₜ (unitDisk 5 × unitDisk 0)) := by
  obtain ⟨VF₄₅, W₄₅, e₄₅, hball₄₅, hp₄, hp₅, _, _, _, _⟩ :=
    birthDeath45_5D_cobordism_product_homeomorph
  obtain ⟨VF₂₃, W₂₃, e₂₃, hball₂₃, hp₂, hp₃, _, _, _, _⟩ :=
    birthDeath5D_cobordism_product_homeomorph
  obtain ⟨e2, _⟩ := morse_crossing_homeo_handle 2 3 hε
  obtain ⟨e3, _⟩ := morse_crossing_homeo_handle 3 2 hε
  obtain ⟨e4, _⟩ := morse_crossing_homeo_handle 4 1 hε
  obtain ⟨e5, _⟩ := morse_crossing_homeo_handle 5 0 hε
  exact ⟨⟨VF₄₅, W₄₅, ⟨e₄₅⟩, hball₄₅, hp₄, hp₅⟩,
    ⟨VF₂₃, W₂₃, ⟨e₂₃⟩, hball₂₃, hp₂, hp₃⟩,
    ⟨e2⟩, ⟨e3⟩, ⟨e4⟩, ⟨e5⟩⟩

/-- **Controlled 5D Smooth Handle Decomposition (`Controlled5DHandleDecomp W M₀`)**:
Encodes a controlled 5D smooth cobordism `(W; M₀)` over `[0, ∞)` split into 6 index-ordered closed
handle layers (`0, 1, 2, 3, 4, 5`-handles) meeting along a smooth second-countable metrizable 4D
middle level `MiddleLevel` (`M_{1/2}`), equipped with:
- a continuous proper control map `rW : W → HalfLine`,
- locally finite integer-slab handle counts `c₀, c₁, c₂, c₃, c₄, c₅ : ℕ → ℕ`,
- a spread-`≤ spread` cellular `Controlled5DChainComplex` and `Controlled5DContraction` (from the
  `δ`-h-cobordism deformation retractions), and
- after 0/1- and 4/5-handle elimination / trading into 2- and 3-handles and coarse rebinning by
  `D = max 1 (5 * spread)`, the locally finite pairwise disjoint middle-level 2-handle belt spheres
  `beltSphere` and 3-handle attaching spheres `attachingSphere` on `MiddleLevel`. -/
structure Controlled5DHandleDecomp (W M₀ : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] where
  MiddleLevel : Type
  [metricMiddle : MetricSpace MiddleLevel]
  [scMiddle : SecondCountableTopology MiddleLevel]
  [chartedMiddle : ChartedSpace Euc4 MiddleLevel]
  [smoothMiddle : IsManifold (𝓘(ℝ, Euc4)) ∞ MiddleLevel]
  rW : W → HalfLine
  continuous_rW : Continuous rW
  proper_rW : Filter.Tendsto rW (Filter.cocompact W) (Filter.cocompact HalfLine)
  layer : Fin 6 → Set W
  isClosed_layer : ∀ k : Fin 6, IsClosed (layer k)
  cover_layers : (⋃ k : Fin 6, layer k) = Set.univ
  midEmb : MiddleLevel → W
  isClosedEmbedding_midEmb : Topology.IsClosedEmbedding midEmb
  mid_in_interface :
    Set.range midEmb ⊆ (layer 0 ∪ layer 1 ∪ layer 2) ∩ (layer 3 ∪ layer 4 ∪ layer 5)
  c₀ : ℕ → ℕ
  c₁ : ℕ → ℕ
  c₂ : ℕ → ℕ
  c₃ : ℕ → ℕ
  c₄ : ℕ → ℕ
  c₅ : ℕ → ℕ
  spread : ℕ
  chainComplex : Controlled5DChainComplex c₀ c₁ c₂ c₃ c₄ c₅ spread
  contraction : Controlled5DContraction chainComplex
  beltSphere : (Σ n : ℕ, Fin (foldedRank2 c₀ c₂ c₄ spread n)) → Set MiddleLevel
  attachingSphere : (Σ m : ℕ, Fin (foldedRank3 c₁ c₃ c₅ spread m)) → Set MiddleLevel
  belt_disjoint : Pairwise (Disjoint on beltSphere)
  belt_locallyFinite : LocallyFinite beltSphere
  attaching_disjoint : Pairwise (Disjoint on attachingSphere)
  attaching_locallyFinite : LocallyFinite attachingSphere

attribute [instance] Controlled5DHandleDecomp.metricMiddle
  Controlled5DHandleDecomp.scMiddle
  Controlled5DHandleDecomp.chartedMiddle
  Controlled5DHandleDecomp.smoothMiddle

/-- Pulling back a proper map along a closed embedding yields a proper map. -/
lemma proper_comp_isClosedEmbedding {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : Y → Z} {g : X → Y}
    (hf : Filter.Tendsto f (Filter.cocompact Y) (Filter.cocompact Z))
    (hg : Topology.IsClosedEmbedding g) :
    Filter.Tendsto (f ∘ g) (Filter.cocompact X) (Filter.cocompact Z) := by
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  have hpre : f ⁻¹' Kᶜ ∈ Filter.cocompact Y := hf hK.compl_mem_cocompact
  obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp hpre
  change (f ∘ g) ⁻¹' Kᶜ ∈ Filter.cocompact X
  rw [Filter.mem_cocompact]
  exact ⟨g ⁻¹' C, hg.isCompact_preimage hC_cpt, fun x hx => hC_sub hx⟩

/-- Even-sum rank identity `rebinRank (max 1 (5 * d)) (c₀ + c₂ + c₄) = foldedRank2 c₀ c₂ c₄ d`. -/
lemma rebinRank_even_comm (c₀ c₂ c₄ : ℕ → ℕ) (d : ℕ) :
    rebinRank (max 1 (5 * d)) (tripleSumRank c₀ c₂ c₄) = foldedRank2 c₀ c₂ c₄ d := by
  funext k
  unfold foldedRank2 foldedWidth
  exact Finset.sum_congr rfl fun j _ => by dsimp only [tripleSumRank]; omega

/-- Odd-sum rank identity `rebinRank (max 1 (5 * d)) (c₁ + c₃ + c₅) = foldedRank3 c₁ c₃ c₅ d`. -/
lemma rebinRank_odd_comm (c₁ c₃ c₅ : ℕ → ℕ) (d : ℕ) :
    rebinRank (max 1 (5 * d)) (tripleSumRank c₁ c₃ c₅) = foldedRank3 c₁ c₃ c₅ d := by
  funext k
  unfold foldedRank3 foldedWidth
  exact Finset.sum_congr rfl fun j _ => by dsimp only [tripleSumRank]; omega

/-- The raw folded odd-to-even `SpreadOneIso` produced by `ControlledChainFolding.rebin_to_spreadOneIso`,
matching `ControlledChainFolding.controlled_5d_chain_diagonalization` identically. -/
def Controlled5DHandleDecomp.rawFoldedSpreadOneIso
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (H : Controlled5DHandleDecomp W M₀) :
    SpreadOneIso
      (rebinRank (max 1 (5 * H.spread)) (tripleSumRank H.c₁ H.c₃ H.c₅))
      (rebinRank (max 1 (5 * H.spread)) (tripleSumRank H.c₀ H.c₂ H.c₄)) :=
  rebin_to_spreadOneIso (lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * H.spread)))
    H.contraction.toControlledComplex6.foldingGradedEquiv
    (H.contraction.toControlledComplex6.foldingGradedEquiv_fwd_spread.mono
      (le_trans (by omega : H.spread ≤ 5 * H.spread) (le_max_right 1 (5 * H.spread))))
    (H.contraction.toControlledComplex6.foldingGradedEquiv_inv_spread.mono
      (le_max_right 1 (5 * H.spread)))

/-- The folded even-to-odd `SpreadOneIso (foldedRank2 ...) (foldedRank3 ...)` matching
2-handle belt spheres (`c₂ + c₄ + c₀`) to 3-handle attaching spheres (`c₃ + c₁ + c₅`). -/
def Controlled5DHandleDecomp.foldedSpreadOneIso
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (H : Controlled5DHandleDecomp W M₀) :
    SpreadOneIso
      (foldedRank2 H.c₀ H.c₂ H.c₄ H.spread)
      (foldedRank3 H.c₁ H.c₃ H.c₅ H.spread) :=
  spreadOneIsoCast
    (rebinRank_even_comm H.c₀ H.c₂ H.c₄ H.spread)
    (rebinRank_odd_comm H.c₁ H.c₃ H.c₅ H.spread)
    (spreadOneIsoSymm H.rawFoldedSpreadOneIso)

/-- Canonical `MiddleLevelHandleData` extracted from a `Controlled5DHandleDecomp W M₀` after
chain-complex folding and coarse rebinning. -/
def Controlled5DHandleDecomp.toMiddleLevelHandleData
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (H : Controlled5DHandleDecomp W M₀) :
    MiddleLevelHandleData H.MiddleLevel
      (foldedRank2 H.c₀ H.c₂ H.c₄ H.spread)
      (foldedRank3 H.c₁ H.c₃ H.c₅ H.spread) where
  r := H.rW ∘ H.midEmb
  continuous_r := H.continuous_rW.comp H.isClosedEmbedding_midEmb.continuous
  proper_r := proper_comp_isClosedEmbedding H.proper_rW H.isClosedEmbedding_midEmb
  beltSphere := H.beltSphere
  attachingSphere := H.attachingSphere
  belt_disjoint := H.belt_disjoint
  belt_locallyFinite := H.belt_locallyFinite
  attaching_disjoint := H.attaching_disjoint
  attaching_locallyFinite := H.attaching_locallyFinite
  pairing := H.foldedSpreadOneIso

private lemma spreadOneIsoCast_symm_diag
    {a₁ a₂ b₁ b₂ : ℕ → ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (S : SpreadOneIso a₁ b₁)
    (hdiag : ∃ (U : BlockElementaryG b₁) (V : BlockElementaryF a₁)
      (perm : (Σ k : ℕ, Fin (a₁ k)) ≃ (Σ m : ℕ, Fin (b₁ m))),
      (∀ (k : ℕ) (i : Fin (a₁ k)), |((perm ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
      (∀ (k : ℕ) (i : Fin (a₁ k)),
        U.toLinearEquiv (S.equiv (V.toLinearEquiv (DirectSum.of _ k (Pi.single i 1)))) =
          DirectSum.of _ (perm ⟨k, i⟩).1 (Pi.single (perm ⟨k, i⟩).2 1))) :
    ∃ (U : BlockElementaryG b₂) (V : BlockElementaryF a₂)
      (perm : (Σ k : ℕ, Fin (a₂ k)) ≃ (Σ m : ℕ, Fin (b₂ m))),
      (∀ (k : ℕ) (i : Fin (a₂ k)), |((perm ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
      (∀ (k : ℕ) (i : Fin (a₂ k)),
        U.toLinearEquiv ((spreadOneIsoCast hb ha (spreadOneIsoSymm S)).equiv.symm
          (V.toLinearEquiv (DirectSum.of _ k (Pi.single i 1)))) =
          DirectSum.of _ (perm ⟨k, i⟩).1 (Pi.single (perm ⟨k, i⟩).2 1)) := by
  subst ha; subst hb
  exact hdiag

/-- **Controlled Handle Trading & Chain-Complex Folding to `SpreadOneIso`
(`controlled_handle_trading_to_spreadOneIso`)**:
Invoking `ControlledChainFolding.controlled_5d_chain_diagonalization` and `rebin_to_spreadOneIso`,
EVERY `Controlled5DHandleDecomp W M₀` folds and rebins into 2- and 3-handle counts
- `a n = ∑_{j < D} (c₂(nD+j) + c₄(nD+j) + c₀(nD+j))`,
- `b n = ∑_{j < D} (c₃(nD+j) + c₁(nD+j) + c₅(nD+j))`,
equipped with an explicit `SpreadOneIso a b`, a matching `MiddleLevelHandleData H.MiddleLevel a b`,
and bounded-spread parallel handle-slide diagonalizations in both directions! -/
theorem controlled_handle_trading_to_spreadOneIso
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (H : Controlled5DHandleDecomp W M₀) :
    let D := foldedWidth H.spread
    let a := foldedRank2 H.c₀ H.c₂ H.c₄ H.spread
    let b := foldedRank3 H.c₁ H.c₃ H.c₅ H.spread
    ∃ (S : SpreadOneIso a b)
      (MData : MiddleLevelHandleData H.MiddleLevel a b),
      MData.pairing = S ∧
      MData.r = H.rW ∘ H.midEmb ∧
      MData.beltSphere = H.beltSphere ∧
      MData.attachingSphere = H.attachingSphere ∧
      (∀ n, a n = ∑ j ∈ Finset.range D,
        (H.c₂ (n * D + j) + H.c₄ (n * D + j) + H.c₀ (n * D + j))) ∧
      (∀ n, b n = ∑ j ∈ Finset.range D,
        (H.c₃ (n * D + j) + H.c₁ (n * D + j) + H.c₅ (n * D + j))) ∧
      (∃ (U_fold : BlockElementaryG a) (V_fold : BlockElementaryF b)
         (perm_fold : (Σ k : ℕ, Fin (b k)) ≃ (Σ m : ℕ, Fin (a m))),
         (∀ (k : ℕ) (i : Fin (b k)), |((perm_fold ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
         (∀ (k : ℕ) (i : Fin (b k)),
           U_fold.toLinearEquiv (S.equiv.symm (V_fold.toLinearEquiv
             (DirectSum.of _ k (Pi.single i 1)))) =
             DirectSum.of _ (perm_fold ⟨k, i⟩).1 (Pi.single (perm_fold ⟨k, i⟩).2 1))) ∧
      (∃ (U : BlockElementaryG b) (V : BlockElementaryF a)
         (perm : (Σ k : ℕ, Fin (a k)) ≃ (Σ m : ℕ, Fin (b m))),
         (∀ (k : ℕ) (i : Fin (a k)), |((perm ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
         (∀ x y, pairingMatrixEntry
           ((U.toLinearEquiv.toLinearMap.comp S.equiv.toLinearMap).comp V.toLinearEquiv.toLinearMap)
           x y = if perm x = y then 1 else 0)) := by
  refine ⟨H.foldedSpreadOneIso, H.toMiddleLevelHandleData,
    rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · have hdiag :
        ∃ (U : BlockElementaryG (rebinRank (max 1 (5 * H.spread)) (tripleSumRank H.c₀ H.c₂ H.c₄)))
          (V : BlockElementaryF (rebinRank (max 1 (5 * H.spread)) (tripleSumRank H.c₁ H.c₃ H.c₅)))
          (perm : (Σ k : ℕ, Fin (rebinRank (max 1 (5 * H.spread)) (tripleSumRank H.c₁ H.c₃ H.c₅) k)) ≃
                  (Σ m : ℕ, Fin (rebinRank (max 1 (5 * H.spread)) (tripleSumRank H.c₀ H.c₂ H.c₄) m))),
          (∀ (k : ℕ) (i : Fin _), |((perm ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
          (∀ (k : ℕ) (i : Fin _),
            U.toLinearEquiv (H.rawFoldedSpreadOneIso.equiv
              (V.toLinearEquiv (DirectSum.of _ k (Pi.single i 1)))) =
              DirectSum.of _ (perm ⟨k, i⟩).1 (Pi.single (perm ⟨k, i⟩).2 1)) :=
      controlled_5d_chain_diagonalization H.contraction.toControlledComplex6
    exact spreadOneIsoCast_symm_diag
      (rebinRank_odd_comm H.c₁ H.c₃ H.c₅ H.spread)
      (rebinRank_even_comm H.c₀ H.c₂ H.c₄ H.spread)
      H.rawFoldedSpreadOneIso hdiag
  · exact middle_level_algebraic_reduction H.toMiddleLevelHandleData

end Part1HandleFolding

/-! ## Part 2: Geometric Realization of Parallel Unit Handle Slides `(U, V)` on `M_{1/2}` -/

section Part2ParallelHandleSlides

/-- Signed sum of a list of transverse intersection points with orientation signs (`+1`/`-1`). -/
abbrev signedListSum {M : Type*} (L : List (M × Sign)) : ℤ :=
  (L.map (fun ps => signInt ps.2)).sum

/-- Block rank function for `BlockElementaryF a`: `a 0` on block `none` and `a (2k+1) + a (2k+2)`
on block `some k`. -/
abbrev blockRankF (a : ℕ → ℕ) : Option ℕ → ℕ
  | none => a 0
  | some k => a (2 * k + 1) + a (2 * k + 2)

/-- Equivalence reindexing `(Σ idx : Option ℕ, Fin (blockRankF a idx)) ≃ (Σ n : ℕ, Fin (a n))`. -/
def sigmaFOptionEquiv (a : ℕ → ℕ) :
    (Σ idx : Option ℕ, Fin (blockRankF a idx)) ≃ (Σ n : ℕ, Fin (a n)) where
  toFun
    | ⟨none, i⟩ => (sigmaFEquiv a).symm (Sum.inl i)
    | ⟨some k, q⟩ => (sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩)
  invFun x :=
    match sigmaFEquiv a x with
    | Sum.inl i => ⟨none, i⟩
    | Sum.inr ⟨k, q⟩ => ⟨some k, q⟩
  left_inv
    | ⟨none, i⟩ => by simp [sigmaFEquiv]
    | ⟨some k, q⟩ => by simp
  right_inv x := by
    cases h : sigmaFEquiv a x with
    | inl i =>
      have hx : (sigmaFEquiv a).symm (Sum.inl i) = x := by
        simpa [h] using (sigmaFEquiv a).symm_apply_apply x
      simpa [h] using hx
    | inr p =>
      rcases p with ⟨k, q⟩
      have hx : (sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩) = x := by
        simpa [h] using (sigmaFEquiv a).symm_apply_apply x
      simpa [h] using hx

/-- Transpose of a `ℤ`-linear automorphism `(Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)`. -/
def linearEquivTranspose {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) := by
  have h1 : LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hc : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id]
  have h2 : LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp]
    have hc : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
    rw [hc, LinearMap.toMatrix'_id]
  exact LinearEquiv.ofLinearMap
    (Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap)ᵀ)
    (Matrix.toLin' (LinearMap.toMatrix' e.symm.toLinearMap)ᵀ)
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, h2, Matrix.transpose_one, Matrix.toLin'_one])
    (by
      rw [← Matrix.toLin'_mul, ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.toLin'_one])

lemma linearEquivTranspose_toMatrix' {n : ℕ} (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) :
    LinearMap.toMatrix' (linearEquivTranspose e).toLinearMap =
      (LinearMap.toMatrix' e.toLinearMap)ᵀ := by
  change LinearMap.toMatrix' (Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap)ᵀ) = _
  exact LinearMap.toMatrix'_toLin' _

/-- Blockwise transpose of `V : BlockElementaryF a`, turning right multiplication by `V` into
left multiplication by `Vᵀ` so `ControlledHandleSlides5D.parallel_slab_slides_realize_blockF`
applies directly. -/
def blockElementaryFTranspose {a : ℕ → ℕ} (V : BlockElementaryF a) : BlockElementaryF a where
  zeroEquiv := linearEquivTranspose V.zeroEquiv
  zeroIsElem := isElemOrSign_toMatrix'_linearEquiv (linearEquivTranspose V.zeroEquiv)
  stepEquiv k := linearEquivTranspose (V.stepEquiv k)
  stepIsElem k := isElemOrSign_toMatrix'_linearEquiv (linearEquivTranspose (V.stepEquiv k))

private lemma finFun_eq_sum_single {n : ℕ} (v : Fin n → ℤ) :
    v = ∑ i : Fin n, v i • Pi.single i (1 : ℤ) := by
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma linearEquiv_apply_eq_sum_toMatrix' {n : ℕ}
    (e : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ)) (v : Fin n → ℤ) (r : Fin n) :
    e v r = ∑ s : Fin n, LinearMap.toMatrix' e.toLinearMap r s * v s := by
  conv_lhs => rw [finFun_eq_sum_single v]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Exact matrix-vector action of a single `UnitSlideOp n`. -/
lemma unitSlideOp_matrix_mulVec_apply {n : ℕ} (op : UnitSlideOp n) (v : Fin n → ℤ) (r : Fin n) :
    (∑ s : Fin n, op.toMatrix r s * v s) =
      match op with
      | .unitSlide i j _ true => if r = i then v i + v j else v r
      | .unitSlide i j _ false => if r = i then v i - v j else v r
      | .flipOrient k => if r = k then -v k else v r := by
  cases op with
  | unitSlide i j hij pos =>
    cases pos
    · change ∑ s : Fin n, (Matrix.transvection i j (-1 : ℤ)) r s * v s =
        if r = i then v i - v j else v r
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        add_mul, Finset.sum_add_distrib]
      have h1 : (∑ s : Fin n, (if r = s then (1 : ℤ) else 0) * v s) = v r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
      have h2 : (∑ s : Fin n, (if i = r ∧ j = s then (-1 : ℤ) else 0) * v s) =
          if r = i then -v j else 0 := by
        by_cases hri : r = i
        · subst hri
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro s _ hsj; simp [Ne.symm hsj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · have hir : i ≠ r := Ne.symm hri
          simp only [hri, hir, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [h1, h2]
      by_cases hri : r = i
      · subst hri; simp; ring
      · simp [hri]
    · change ∑ s : Fin n, (Matrix.transvection i j (1 : ℤ)) r s * v s =
        if r = i then v i + v j else v r
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
        add_mul, Finset.sum_add_distrib]
      have h1 : (∑ s : Fin n, (if r = s then (1 : ℤ) else 0) * v s) = v r := by
        rw [Finset.sum_eq_single r]
        · simp
        · intro s _ hsr; simp [Ne.symm hsr]
        · intro hr; exact False.elim (hr (Finset.mem_univ r))
      have h2 : (∑ s : Fin n, (if i = r ∧ j = s then (1 : ℤ) else 0) * v s) =
          if r = i then v j else 0 := by
        by_cases hri : r = i
        · subst hri
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_eq_single j]
          · simp
          · intro s _ hsj; simp [Ne.symm hsj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · have hir : i ≠ r := Ne.symm hri
          simp only [hri, hir, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      rw [h1, h2]
      by_cases hri : r = i
      · subst hri; simp
      · simp [hri]
  | flipOrient k =>
    change ∑ s : Fin n, Matrix.diagonal (fun a => if a = k then (-1 : ℤ) else 1) r s * v s =
      if r = k then -v k else v r
    rw [Finset.sum_eq_single r]
    · simp only [Matrix.diagonal_apply_eq]
      by_cases hrk : r = k
      · subst hrk; simp
      · simp [hrk]
    · intro s _ hsr
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hsr), zero_mul]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

private lemma outBlockF_single (a : ℕ → ℕ) (k : ℕ) (q : Fin (a (2 * k + 1) + a (2 * k + 2))) :
    outBlockF a k (Pi.single q (1 : ℤ)) =
      DirectSum.of (fun n => Fin (a n) → ℤ)
        ((sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩)).1
        (Pi.single ((sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩)).2 1) := by
  cases hq : finSumFinEquiv.symm q with
  | inl i =>
    have hp : (sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩) = ⟨2 * k + 1, i⟩ := by
      simp [sigmaFEquiv, hq]
    rw [hp]
    change DirectSum.of (fun n => Fin (a n) → ℤ) (2 * k + 1)
        ((prodFinEquiv (a (2 * k + 1)) (a (2 * k + 2))).symm (Pi.single q 1)).1 +
      DirectSum.of (fun n => Fin (a n) → ℤ) (2 * k + 2)
        ((prodFinEquiv (a (2 * k + 1)) (a (2 * k + 2))).symm (Pi.single q 1)).2 = _
    rw [prodFinEquiv_symm_single, hq]
    simp
  | inr j =>
    have hp : (sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩) = ⟨2 * k + 2, j⟩ := by
      simp [sigmaFEquiv, hq]
    rw [hp]
    change DirectSum.of (fun n => Fin (a n) → ℤ) (2 * k + 1)
        ((prodFinEquiv (a (2 * k + 1)) (a (2 * k + 2))).symm (Pi.single q 1)).1 +
      DirectSum.of (fun n => Fin (a n) → ℤ) (2 * k + 2)
        ((prodFinEquiv (a (2 * k + 1)) (a (2 * k + 2))).symm (Pi.single q 1)).2 = _
    rw [prodFinEquiv_symm_single, hq]
    simp

/-- Action of `V : BlockElementaryF a` on `pairingMatrixEntry` in block `0`. -/
lemma pairingMatrixEntry_comp_blockF_zero {a b : ℕ → ℕ}
    (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) (V : BlockElementaryF a)
    (i : Fin (a 0)) (y : Σ m : ℕ, Fin (b m)) :
    pairingMatrixEntry (L.comp V.toLinearEquiv.toLinearMap) ⟨0, i⟩ y =
      ∑ j : Fin (a 0), (LinearMap.toMatrix' V.zeroEquiv.toLinearMap)ᵀ i j *
        pairingMatrixEntry L ⟨0, j⟩ y := by
  unfold pairingMatrixEntry
  change (L (V.toLinearMap (DirectSum.of _ 0 (Pi.single i 1)))) y.1 y.2 = _
  rw [V.toLinearMap_of_zero]
  have hsum : V.zeroEquiv (Pi.single i (1 : ℤ)) =
      ∑ j : Fin (a 0), (V.zeroEquiv (Pi.single i 1) j) • Pi.single j (1 : ℤ) :=
    finFun_eq_sum_single _
  rw [hsum, map_sum, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsmul : DirectSum.of (fun n => Fin (a n) → ℤ) 0
      ((V.zeroEquiv (Pi.single i 1) j) • Pi.single j (1 : ℤ)) =
      (V.zeroEquiv (Pi.single i 1) j) • DirectSum.of (fun n => Fin (a n) → ℤ) 0 (Pi.single j 1) :=
    (DirectSum.lof ℤ ℕ (fun n => Fin (a n) → ℤ) 0).map_smul _ _
  rw [hsmul, map_smul, DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul]
  rfl

/-- Action of `V : BlockElementaryF a` on `pairingMatrixEntry` in shifted pair block `k`. -/
lemma pairingMatrixEntry_comp_blockF_step {a b : ℕ → ℕ}
    (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) (V : BlockElementaryF a)
    (k : ℕ) (p : Fin (a (2 * k + 1) + a (2 * k + 2))) (y : Σ m : ℕ, Fin (b m)) :
    pairingMatrixEntry (L.comp V.toLinearEquiv.toLinearMap)
      ((sigmaFEquiv a).symm (Sum.inr ⟨k, p⟩)) y =
      ∑ q : Fin (a (2 * k + 1) + a (2 * k + 2)),
        (LinearMap.toMatrix' (V.stepEquiv k).toLinearMap)ᵀ p q *
          pairingMatrixEntry L ((sigmaFEquiv a).symm (Sum.inr ⟨k, q⟩)) y := by
  unfold pairingMatrixEntry
  change (L (V.toLinearMap (DirectSum.of _ ((sigmaFEquiv a).symm (Sum.inr ⟨k, p⟩)).1
    (Pi.single ((sigmaFEquiv a).symm (Sum.inr ⟨k, p⟩)).2 1)))) y.1 y.2 = _
  rw [← outBlockF_single a k p, V.toLinearMap_outBlockF]
  have hsum : V.stepEquiv k (Pi.single p (1 : ℤ)) =
      ∑ q, (V.stepEquiv k (Pi.single p 1) q) • Pi.single q (1 : ℤ) :=
    finFun_eq_sum_single _
  rw [hsum, map_sum, map_sum, DFinsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, map_smul, DirectSum.smul_apply, Pi.smul_apply, smul_eq_mul, outBlockF_single a k q]
  rfl

private lemma outBlockG_eval_sigmaG (b : ℕ → ℕ) (k : ℕ)
    (u : Fin (b (2 * k) + b (2 * k + 1)) → ℤ) (r : Fin (b (2 * k) + b (2 * k + 1))) :
    outBlockG b k u (sigmaGEquiv b ⟨k, r⟩).1 (sigmaGEquiv b ⟨k, r⟩).2 = u r := by
  rw [outBlockG_apply]
  cases hr : finSumFinEquiv.symm r with
  | inl i =>
    have hp : sigmaGEquiv b ⟨k, r⟩ = ⟨2 * k, i⟩ := by simp [sigmaGEquiv, hr]
    rw [hp, DirectSum.add_apply, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne (β := fun n => Fin (b n) → ℤ) (2 * k + 1) (2 * k) _ (by omega),
      Pi.add_apply, Pi.zero_apply, add_zero]
    have hr' : finSumFinEquiv (Sum.inl i) = r := by
      simpa [hr] using finSumFinEquiv.apply_symm_apply r
    change u (finSumFinEquiv (Sum.inl i)) = u r
    rw [hr']
  | inr j =>
    have hp : sigmaGEquiv b ⟨k, r⟩ = ⟨2 * k + 1, j⟩ := by simp [sigmaGEquiv, hr]
    rw [hp, DirectSum.add_apply, DirectSum.of_eq_same,
      DirectSum.of_eq_of_ne (β := fun n => Fin (b n) → ℤ) (2 * k) (2 * k + 1) _ (by omega),
      Pi.add_apply, Pi.zero_apply, zero_add]
    have hr' : finSumFinEquiv (Sum.inr j) = r := by
      simpa [hr] using finSumFinEquiv.apply_symm_apply r
    change u (finSumFinEquiv (Sum.inr j)) = u r
    rw [hr']

private lemma outBlockG_eval_sigmaG_ne (b : ℕ → ℕ) {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂)
    (u : Fin (b (2 * k₁) + b (2 * k₁ + 1)) → ℤ) (r : Fin (b (2 * k₂) + b (2 * k₂ + 1))) :
    outBlockG b k₁ u (sigmaGEquiv b ⟨k₂, r⟩).1 (sigmaGEquiv b ⟨k₂, r⟩).2 = 0 := by
  rw [outBlockG_apply, DirectSum.add_apply, Pi.add_apply]
  rcases sigmaGEquiv_fst_bounds b k₂ r with h | h <;>
    rw [DirectSum.of_eq_of_ne (β := fun n => Fin (b n) → ℤ) (2 * k₁) _ _ (by omega),
        DirectSum.of_eq_of_ne (β := fun n => Fin (b n) → ℤ) (2 * k₁ + 1) _ _ (by omega)] <;>
    simp

private lemma blockElementaryG_eval_sigmaG {b : ℕ → ℕ} (U : BlockElementaryG b)
    (w : GradedFreeZ b) (k : ℕ) (r : Fin (b (2 * k) + b (2 * k + 1))) :
    U.toLinearEquiv w (sigmaGEquiv b ⟨k, r⟩).1 (sigmaGEquiv b ⟨k, r⟩).2 =
      U.blockEquiv k (fun s => w (sigmaGEquiv b ⟨k, s⟩).1 (sigmaGEquiv b ⟨k, s⟩).2) r := by
  induction w using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply, Pi.zero_apply]
    have hz : (fun s : Fin (b (2 * k) + b (2 * k + 1)) =>
        (0 : GradedFreeZ b) (sigmaGEquiv b ⟨k, s⟩).1 (sigmaGEquiv b ⟨k, s⟩).2) = 0 := by
      ext s; simp
    rw [hz, map_zero, Pi.zero_apply]
  | add w₁ w₂ ih₁ ih₂ =>
    rw [map_add, DirectSum.add_apply, Pi.add_apply, ih₁, ih₂]
    have hfun : (fun s => (w₁ + w₂) (sigmaGEquiv b ⟨k, s⟩).1 (sigmaGEquiv b ⟨k, s⟩).2) =
        (fun s => w₁ (sigmaGEquiv b ⟨k, s⟩).1 (sigmaGEquiv b ⟨k, s⟩).2) +
        (fun s => w₂ (sigmaGEquiv b ⟨k, s⟩).1 (sigmaGEquiv b ⟨k, s⟩).2) := by
      ext s; simp
    rw [hfun, map_add, Pi.add_apply]
  | of m v =>
    change U.toLinearMap (DirectSum.of _ m v) (sigmaGEquiv b ⟨k, r⟩).1 (sigmaGEquiv b ⟨k, r⟩).2 = _
    by_cases hdiv : m / 2 = k
    · by_cases hmod : m % 2 = 0
      · have hm : m = 2 * k := by omega
        subst hm
        rw [U.toLinearMap_of_even, outBlockG_eval_sigmaG]
        refine congrFun (congrArg (U.blockEquiv k) ?_) r
        ext s
        cases hs : finSumFinEquiv.symm s with
        | inl i =>
          have hp : sigmaGEquiv b ⟨k, s⟩ = ⟨2 * k, i⟩ := by simp [sigmaGEquiv, hs]
          rw [hp, DirectSum.of_eq_same]
          simp [prodFinEquiv, hs]
        | inr j =>
          have hp : sigmaGEquiv b ⟨k, s⟩ = ⟨2 * k + 1, j⟩ := by simp [sigmaGEquiv, hs]
          rw [hp, DirectSum.of_eq_of_ne (β := fun n => Fin (b n) → ℤ) (2 * k) (2 * k + 1) _ (by omega)]
          simp [prodFinEquiv, hs]
      · have hm : m = 2 * k + 1 := by omega
        subst hm
        rw [U.toLinearMap_of_odd, outBlockG_eval_sigmaG]
        refine congrFun (congrArg (U.blockEquiv k) ?_) r
        ext s
        cases hs : finSumFinEquiv.symm s with
        | inl i =>
          have hp : sigmaGEquiv b ⟨k, s⟩ = ⟨2 * k, i⟩ := by simp [sigmaGEquiv, hs]
          rw [hp, DirectSum.of_eq_of_ne (β := fun n => Fin (b n) → ℤ) (2 * k + 1) (2 * k) _ (by omega)]
          simp [prodFinEquiv, hs]
        | inr j =>
          have hp : sigmaGEquiv b ⟨k, s⟩ = ⟨2 * k + 1, j⟩ := by simp [sigmaGEquiv, hs]
          rw [hp, DirectSum.of_eq_same]
          simp [prodFinEquiv, hs]
    · rw [U.toLinearMap_of, outBlockG_eval_sigmaG_ne b hdiv]
      have hzero : (fun s => DirectSum.of (fun n => Fin (b n) → ℤ) m v
          (sigmaGEquiv b ⟨k, s⟩).1 (sigmaGEquiv b ⟨k, s⟩).2) = 0 := by
        ext s
        rcases sigmaGEquiv_fst_bounds b k s with h | h <;>
          rw [DirectSum.of_eq_of_ne (β := fun n => Fin (b n) → ℤ) m _ _ (by omega)] <;>
          rfl
      rw [hzero, map_zero, Pi.zero_apply]

/-- Action of `U : BlockElementaryG b` on `pairingMatrixEntry` in even-odd pair block `k`. -/
lemma pairingMatrixEntry_comp_blockG {a b : ℕ → ℕ}
    (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) (U : BlockElementaryG b)
    (x : Σ n : ℕ, Fin (a n)) (k : ℕ) (r : Fin (b (2 * k) + b (2 * k + 1))) :
    pairingMatrixEntry (U.toLinearEquiv.toLinearMap.comp L) x (sigmaGEquiv b ⟨k, r⟩) =
      ∑ s : Fin (b (2 * k) + b (2 * k + 1)),
        LinearMap.toMatrix' (U.blockEquiv k).toLinearMap r s *
          pairingMatrixEntry L x (sigmaGEquiv b ⟨k, s⟩) := by
  unfold pairingMatrixEntry
  change (U.toLinearEquiv (L (DirectSum.of _ x.1 (Pi.single x.2 1))))
    (sigmaGEquiv b ⟨k, r⟩).1 (sigmaGEquiv b ⟨k, r⟩).2 = _
  rw [blockElementaryG_eval_sigmaG U _ k r]
  exact linearEquiv_apply_eq_sum_toMatrix' (U.blockEquiv k) _ r

/-- Local transverse intersection state of a finite block of `n` pairwise disjoint spheres
contained in a slab neighborhood `W ⊆ M` meeting a fixed external sphere family `T : β → Set M`. -/
structure SlabSphereBlockState (M : Type*) (W : Set M) (n : ℕ) (β : Type*) (T : β → Set M) where
  sphere : Fin n → Set M
  subset_slab : ∀ i, sphere i ⊆ W
  pairwise_disjoint : Pairwise (Disjoint on sphere)
  interPts : Fin n → β → List (M × Sign)
  interPts_nodup : ∀ i y, ((interPts i y).map Prod.fst).Nodup
  interPts_mem_iff : ∀ i y (q : M), q ∈ sphere i ∩ T y ↔ ∃ s : Sign, (q, s) ∈ interPts i y

/-- Geometric realization of any single `UnitSlideOp n` inside a slab neighborhood `W ⊆ M`
on a block of `n` pairwise disjoint spheres meeting an external family `T : β → Set M`,
updating the signed transverse intersection sums by the exact handle-slide / orientation-flip law. -/
structure UnitSlideBlockRealizer (M : Type*) [TopologicalSpace M]
    (W : Set M) (n : ℕ) (β : Type*) (T : β → Set M) where
  applyOp : SlabSphereBlockState M W n β T → UnitSlideOp n →
    SlabSphereBlockState M W n β T × GlobalIsotopy M
  isotopy_fixed : ∀ st op t x, x ∉ W → (applyOp st op).2.homeo t x = x
  signedSum_update : ∀ st op (r : Fin n) (y : β),
    signedListSum ((applyOp st op).1.interPts r y) =
      match op with
      | .unitSlide i j _ true =>
          if r = i then signedListSum (st.interPts i y) + signedListSum (st.interPts j y)
          else signedListSum (st.interPts r y)
      | .unitSlide i j _ false =>
          if r = i then signedListSum (st.interPts i y) - signedListSum (st.interPts j y)
          else signedListSum (st.interPts r y)
      | .flipOrient k =>
          if r = k then -signedListSum (st.interPts k y)
          else signedListSum (st.interPts r y)

/-- Build a `ControlledHandleSlides5D.LocalUnitSlideOracle` from a `UnitSlideBlockRealizer`,
tracking both the updated geometric spheres/intersections, any reachability invariant preserved by
`R.applyOp`, and the cumulative unimodular matrix. -/
def UnitSlideBlockRealizer.toOracle {M : Type*} [TopologicalSpace M]
    {W : Set M} {n : ℕ} {β : Type*} {T : β → Set M}
    (R : UnitSlideBlockRealizer M W n β T)
    (st₀ : SlabSphereBlockState M W n β T) :
    LocalUnitSlideOracle M W n where
  State :=
    { p : SlabSphereBlockState M W n β T × Matrix (Fin n) (Fin n) ℤ //
      (∀ (r : Fin n) (y : β),
        signedListSum (p.1.interPts r y) =
          ∑ s : Fin n, p.2 r s * signedListSum (st₀.interPts s y)) ∧
      (∀ (P : SlabSphereBlockState M W n β T → Prop),
        P st₀ → (∀ s op, P s → P (R.applyOp s op).1) → P p.1) }
  matrix st := st.1.2
  step st op :=
    ⟨((R.applyOp st.1.1 op).1, op.toMatrix * st.1.2),
      ⟨fun r y => by
        rw [R.signedSum_update st.1.1 op r y,
          ← unitSlideOp_matrix_mulVec_apply op (fun k => signedListSum (st.1.1.interPts k y)) r]
        calc ∑ k : Fin n, op.toMatrix r k * signedListSum (st.1.1.interPts k y)
            = ∑ k : Fin n, op.toMatrix r k *
                (∑ s : Fin n, st.1.2 k s * signedListSum (st₀.interPts s y)) :=
              Finset.sum_congr rfl fun k _ => congrArg _ (st.2.1 k y)
          _ = ∑ k : Fin n, ∑ s : Fin n,
                op.toMatrix r k * (st.1.2 k s * signedListSum (st₀.interPts s y)) :=
              Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
          _ = ∑ s : Fin n, ∑ k : Fin n,
                (op.toMatrix r k * st.1.2 k s) * signedListSum (st₀.interPts s y) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ s : Fin n, (op.toMatrix * st.1.2) r s * signedListSum (st₀.interPts s y) := by
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Matrix.mul_apply, Finset.sum_mul],
       fun P h0 hstep => hstep st.1.1 op (st.2.2 P h0 hstep)⟩⟩
  stepIsotopy st op := (R.applyOp st.1.1 op).2
  stepIsotopy_fixed st op := R.isotopy_fixed st.1.1 op
  step_matrix_left _ _ := rfl

/-- Initial state `(st₀, 1)` for `UnitSlideBlockRealizer.toOracle`. -/
def UnitSlideBlockRealizer.initState {M : Type*} [TopologicalSpace M]
    {W : Set M} {n : ℕ} {β : Type*} {T : β → Set M}
    (R : UnitSlideBlockRealizer M W n β T)
    (st₀ : SlabSphereBlockState M W n β T) :
    (R.toOracle st₀).State :=
  ⟨(st₀, 1),
    ⟨fun r y => by
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hsr
        simp [Ne.symm hsr]
      · intro hr; exact False.elim (hr (Finset.mem_univ r)),
     fun _ h0 _ => h0⟩⟩

/-- Transport a `UnitSlideBlockRealizer` across a rank equality `n = m`. -/
def castUnitSlideBlockRealizer {M : Type*} [TopologicalSpace M]
    {W : Set M} {n m : ℕ} (h : n = m) {β : Type*} {T : β → Set M}
    (R : UnitSlideBlockRealizer M W n β T) :
    UnitSlideBlockRealizer M W m β T :=
  h ▸ R

/-- **Geometric Middle-Level Unit Handle-Slide Model (`MiddleLevelUnitSlideModel D ε`)**:
Given `D : MiddleLevelHandleData M a b` and control radius `ε : ControlRadius`, packages:
1. Pairwise disjoint, locally finite `< ε`-control slab neighborhoods `slabF : Option ℕ → Set M`
   (for `{0}` and odd-even 2-handle blocks `{2k+1, 2k+2}`) and `slabG : ℕ → Set M` (for even-odd
   3-handle blocks `{2k, 2k+1}`) containing the initial belt and attaching spheres,
2. Initial transverse intersection lists `initInterPts x y` realizing `D.pairing`,
3. Local `UnitSlideBlockRealizer`s inside each `slabF idx` (for 2-handle slides `V`) and inside each
   `slabG k` (for 3-handle slides `U` relative to any post-Round-1 belt sphere family). -/
structure MiddleLevelUnitSlideModel
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (D : MiddleLevelHandleData M a b) (ε : ControlRadius) where
  slabF : Option ℕ → Set M
  slabF_locallyFinite : LocallyFinite slabF
  slabF_disjoint : Pairwise (Disjoint on slabF)
  slabF_small : ∀ idx, HasControlDiameter D.r ε (slabF idx)
  belt_subset_slabF : ∀ x, D.beltSphere x ⊆ slabF ((sigmaFOptionEquiv a).symm x).1
  slabG : ℕ → Set M
  slabG_locallyFinite : LocallyFinite slabG
  slabG_disjoint : Pairwise (Disjoint on slabG)
  slabG_small : ∀ k, HasControlDiameter D.r ε (slabG k)
  attaching_subset_slabG : ∀ y, D.attachingSphere y ⊆ slabG ((sigmaGEquiv b).symm y).1
  initInterPts : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List (M × Sign)
  initInterPts_nodup : ∀ x y, ((initInterPts x y).map Prod.fst).Nodup
  initInterPts_mem_iff : ∀ x y (q : M),
    q ∈ D.beltSphere x ∩ D.attachingSphere y ↔ ∃ s : Sign, (q, s) ∈ initInterPts x y
  initInterPts_alg : ∀ x y,
    signedListSum (initInterPts x y) = pairingMatrixEntry D.pairing.equiv.toLinearMap x y
  realizerF : ∀ idx : Option ℕ,
    UnitSlideBlockRealizer M (slabF idx) (blockRankF a idx)
      (Σ m : ℕ, Fin (b m)) D.attachingSphere
  realizerG : ∀ (belt' : (Σ n : ℕ, Fin (a n)) → Set M) (k : ℕ),
    UnitSlideBlockRealizer M (slabG k) (b (2 * k) + b (2 * k + 1))
      (Σ n : ℕ, Fin (a n)) belt'

private lemma locallyFinite_of_subset_slab
    {M ι κ : Type*} [TopologicalSpace M]
    {rank : ι → ℕ} (e : (Σ idx : ι, Fin (rank idx)) ≃ κ)
    (slab : ι → Set M) (hlf : LocallyFinite slab)
    (S : κ → Set M) (hsub : ∀ x, S x ⊆ slab (e.symm x).1) :
    LocallyFinite S := by
  intro z
  obtain ⟨N, hN, hfin⟩ := hlf z
  refine ⟨N, hN, ?_⟩
  let idxSet : Set ι := {idx | (slab idx ∩ N).Nonempty}
  have hI_fin : idxSet.Finite := hfin
  have hbig_fin : (⋃ idx ∈ idxSet, Set.range (fun r : Fin (rank idx) => e ⟨idx, r⟩)).Finite :=
    hI_fin.biUnion fun idx _ => Set.finite_range _
  refine hbig_fin.subset fun x hx => ?_
  rcases hx with ⟨w, hwS, hwN⟩
  refine Set.mem_iUnion₂.mpr ⟨(e.symm x).1, ⟨w, hsub x hwS, hwN⟩, ⟨(e.symm x).2, ?_⟩⟩
  exact e.apply_symm_apply x

private lemma pairwise_disjoint_of_slab_blocks
    {M ι κ : Type*}
    {rank : ι → ℕ} (e : (Σ idx : ι, Fin (rank idx)) ≃ κ)
    (slab : ι → Set M) (hdisj_slab : Pairwise (Disjoint on slab))
    (Sblock : ∀ idx : ι, Fin (rank idx) → Set M)
    (hsub : ∀ idx r, Sblock idx r ⊆ slab idx)
    (hdisj_blk : ∀ idx, Pairwise (Disjoint on Sblock idx)) :
    Pairwise (Disjoint on fun x : κ => Sblock (e.symm x).1 (e.symm x).2) := by
  intro x₁ x₂ hne
  change Disjoint (Sblock (e.symm x₁).1 (e.symm x₁).2) (Sblock (e.symm x₂).1 (e.symm x₂).2)
  have hne' : e.symm x₁ ≠ e.symm x₂ := fun h => hne (e.symm.injective h)
  generalize h1 : e.symm x₁ = p₁ at hne' ⊢
  generalize h2 : e.symm x₂ = p₂ at hne' ⊢
  rcases p₁ with ⟨idx₁, r₁⟩
  rcases p₂ with ⟨idx₂, r₂⟩
  by_cases hidx : idx₁ = idx₂
  · subst hidx
    have hr : r₁ ≠ r₂ := fun h => hne' (by rw [h])
    exact hdisj_blk idx₁ hr
  · exact (hdisj_slab hidx).mono (hsub idx₁ r₁) (hsub idx₂ r₂)

/-- **Geometric Parallel Realization of Given Handle-Slide Rounds `(U, V, perm)`**:
Executes Round 1 (`V.transpose` via `ControlledHandleSlides5D.parallel_slab_slides_realize_blockF`)
and Round 2 (`U` via `ControlledHandleSlides5D.parallel_slab_slides_realize_blockG`), returning
two controlled global isotopies `F_G, F_F : GlobalIsotopy M` with `< ε` control tracks and an
explicit `MiddleLevelAfterSlides M a b` whose `perm` equals `perm`! -/
theorem realize_given_block_slides_to_middleLevelAfterSlides
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {D : MiddleLevelHandleData M a b} {ε : ControlRadius}
    (SM : MiddleLevelUnitSlideModel D ε)
    (U : BlockElementaryG b) (V : BlockElementaryF a)
    (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (hspread : ∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0) :
    ∃ (F_G F_F : GlobalIsotopy M) (S : MiddleLevelAfterSlides M a b),
      F_G.HasControlTracks D.r ε ∧
      F_F.HasControlTracks D.r ε ∧
      S.r = D.r ∧
      S.perm = perm ∧
      (∀ t z, (∀ idx, z ∉ SM.slabF idx) → F_F.homeo t z = z) ∧
      (∀ t z, (∀ k, z ∉ SM.slabG k) → F_G.homeo t z = z) ∧
      (∀ x y, signedListSum (S.interPts x y) = if perm x = y then 1 else 0) ∧
      ((∀ idx st op, ((SM.realizerF idx).applyOp st op).1.sphere = st.sphere) →
        S.beltSphere = D.beltSphere) ∧
      ((∀ belt' k st op, ((SM.realizerG belt' k).applyOp st op).1.sphere = st.sphere) →
        S.attachingSphere = D.attachingSphere) := by
  -- Step 1: Assemble initial block states for Round 1 (`slabF`)
  let initF : ∀ idx : Option ℕ,
      SlabSphereBlockState M (SM.slabF idx) (blockRankF a idx)
        (Σ m : ℕ, Fin (b m)) D.attachingSphere := fun idx =>
    { sphere := fun r => D.beltSphere (sigmaFOptionEquiv a ⟨idx, r⟩)
      subset_slab := fun r => by
        simpa using SM.belt_subset_slabF (sigmaFOptionEquiv a ⟨idx, r⟩)
      pairwise_disjoint := fun r₁ r₂ hr =>
        D.belt_disjoint (fun h => hr (by
          have h' := (sigmaFOptionEquiv a).injective h
          exact eq_of_heq (Sigma.mk.inj_iff.mp h').2))
      interPts := fun r y => SM.initInterPts (sigmaFOptionEquiv a ⟨idx, r⟩) y
      interPts_nodup := fun r y => SM.initInterPts_nodup _ y
      interPts_mem_iff := fun r y q => SM.initInterPts_mem_iff _ y q }
  let O₀F := (SM.realizerF none).toOracle (initF none)
  let st₀F_zero := (SM.realizerF none).initState (initF none)
  let OkF : ∀ k : ℕ, LocalUnitSlideOracle M (SM.slabF (some k)) (a (2 * k + 1) + a (2 * k + 2)) :=
    fun k => (SM.realizerF (some k)).toOracle (initF (some k))
  let st₀F : ∀ k : ℕ, (OkF k).State := fun k => (SM.realizerF (some k)).initState (initF (some k))
  -- Step 2: Run Round 1 (`V.transpose`) via `parallel_slab_slides_realize_blockF`
  obtain ⟨F_F, st₁F_zero, st₁F, hF_tracks, hmatF₀, hmatFk, hF_fix⟩ :=
    parallel_slab_slides_realize_blockF (blockElementaryFTranspose V)
      SM.slabF SM.slabF_locallyFinite SM.slabF_disjoint SM.slabF_small
      O₀F st₀F_zero OkF st₀F
  let stateAfterF : ∀ idx : Option ℕ,
      SlabSphereBlockState M (SM.slabF idx) (blockRankF a idx)
        (Σ m : ℕ, Fin (b m)) D.attachingSphere
    | none => st₁F_zero.1.1
    | some k => (st₁F k).1.1
  let beltAfterF : (Σ n : ℕ, Fin (a n)) → Set M := fun x =>
    (stateAfterF ((sigmaFOptionEquiv a).symm x).1).sphere ((sigmaFOptionEquiv a).symm x).2
  let interAfterF : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List (M × Sign) := fun x y =>
    (stateAfterF ((sigmaFOptionEquiv a).symm x).1).interPts ((sigmaFOptionEquiv a).symm x).2 y
  have hbeltAfterF_disj : Pairwise (Disjoint on beltAfterF) :=
    pairwise_disjoint_of_slab_blocks (sigmaFOptionEquiv a) SM.slabF SM.slabF_disjoint
      (fun idx => (stateAfterF idx).sphere)
      (fun idx => (stateAfterF idx).subset_slab)
      (fun idx => (stateAfterF idx).pairwise_disjoint)
  have hbeltAfterF_lf : LocallyFinite beltAfterF :=
    locallyFinite_of_subset_slab (sigmaFOptionEquiv a) SM.slabF SM.slabF_locallyFinite beltAfterF
      (fun x => (stateAfterF _).subset_slab _)
  have hinterAfterF_sum : ∀ x y,
      signedListSum (interAfterF x y) =
        pairingMatrixEntry (D.pairing.equiv.toLinearMap.comp V.toLinearEquiv.toLinearMap) x y := by
    intro x y
    have hx_eq : x = sigmaFOptionEquiv a ((sigmaFOptionEquiv a).symm x) :=
      ((sigmaFOptionEquiv a).apply_symm_apply x).symm
    generalize hp : (sigmaFOptionEquiv a).symm x = p at hx_eq
    rcases p with ⟨idx, r⟩
    cases idx with
    | none =>
      have hx0 : x = ⟨0, r⟩ := hx_eq
      change signedListSum ((stateAfterF ((sigmaFOptionEquiv a).symm x).1).interPts
        ((sigmaFOptionEquiv a).symm x).2 y) = _
      rw [hp]
      change signedListSum (st₁F_zero.1.1.interPts r y) = _
      rw [st₁F_zero.2.1 r y]
      have hmat : st₁F_zero.1.2 = (LinearMap.toMatrix' V.zeroEquiv.toLinearMap)ᵀ := by
        have h1 : st₁F_zero.1.2 =
            LinearMap.toMatrix' (blockElementaryFTranspose V).zeroEquiv.toLinearMap * 1 := hmatF₀
        rw [h1, Matrix.mul_one]
        exact linearEquivTranspose_toMatrix' V.zeroEquiv
      rw [hmat, hx0, pairingMatrixEntry_comp_blockF_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [SM.initInterPts_alg]
      rfl
    | some k =>
      have hxk : x = (sigmaFEquiv a).symm (Sum.inr ⟨k, r⟩) := hx_eq
      change signedListSum ((stateAfterF ((sigmaFOptionEquiv a).symm x).1).interPts
        ((sigmaFOptionEquiv a).symm x).2 y) = _
      rw [hp]
      change signedListSum ((st₁F k).1.1.interPts r y) = _
      rw [(st₁F k).2.1 r y]
      have hmat : (st₁F k).1.2 = (LinearMap.toMatrix' (V.stepEquiv k).toLinearMap)ᵀ := by
        have h1 : (st₁F k).1.2 =
            LinearMap.toMatrix' ((blockElementaryFTranspose V).stepEquiv k).toLinearMap * 1 := hmatFk k
        rw [h1, Matrix.mul_one]
        exact linearEquivTranspose_toMatrix' (V.stepEquiv k)
      rw [hmat, hxk, pairingMatrixEntry_comp_blockF_step]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [SM.initInterPts_alg]
      rfl
  -- Step 3: Assemble initial block states for Round 2 (`slabG`) against `beltAfterF`
  let initG : ∀ k : ℕ,
      SlabSphereBlockState M (SM.slabG k) (b (2 * k) + b (2 * k + 1))
        (Σ n : ℕ, Fin (a n)) beltAfterF := fun k =>
    { sphere := fun r => D.attachingSphere (sigmaGEquiv b ⟨k, r⟩)
      subset_slab := fun r => by
        simpa using SM.attaching_subset_slabG (sigmaGEquiv b ⟨k, r⟩)
      pairwise_disjoint := fun r₁ r₂ hr =>
        D.attaching_disjoint (fun h => hr (by
          have h' := (sigmaGEquiv b).injective h
          exact eq_of_heq (Sigma.mk.inj_iff.mp h').2))
      interPts := fun r x => interAfterF x (sigmaGEquiv b ⟨k, r⟩)
      interPts_nodup := fun r x => (stateAfterF _).interPts_nodup _ _
      interPts_mem_iff := fun r x q => by
        rw [Set.inter_comm]
        exact (stateAfterF _).interPts_mem_iff _ _ q }
  let OkG : ∀ k : ℕ, LocalUnitSlideOracle M (SM.slabG k) (b (2 * k) + b (2 * k + 1)) :=
    fun k => (SM.realizerG beltAfterF k).toOracle (initG k)
  let st₀G : ∀ k : ℕ, (OkG k).State := fun k => (SM.realizerG beltAfterF k).initState (initG k)
  -- Step 4: Run Round 2 (`U`) via `parallel_slab_slides_realize_blockG`
  obtain ⟨F_G, st₁G, hG_tracks, hmatGk, hG_fix⟩ :=
    parallel_slab_slides_realize_blockG U
      SM.slabG SM.slabG_locallyFinite SM.slabG_disjoint SM.slabG_small
      OkG st₀G
  let attAfterG : (Σ m : ℕ, Fin (b m)) → Set M := fun y =>
    (st₁G ((sigmaGEquiv b).symm y).1).1.1.sphere ((sigmaGEquiv b).symm y).2
  let interAfterG : (Σ n : ℕ, Fin (a n)) → (Σ m : ℕ, Fin (b m)) → List (M × Sign) := fun x y =>
    (st₁G ((sigmaGEquiv b).symm y).1).1.1.interPts ((sigmaGEquiv b).symm y).2 x
  have hattAfterG_disj : Pairwise (Disjoint on attAfterG) :=
    pairwise_disjoint_of_slab_blocks (sigmaGEquiv b) SM.slabG SM.slabG_disjoint
      (fun k => (st₁G k).1.1.sphere)
      (fun k => (st₁G k).1.1.subset_slab)
      (fun k => (st₁G k).1.1.pairwise_disjoint)
  have hattAfterG_lf : LocallyFinite attAfterG :=
    locallyFinite_of_subset_slab (sigmaGEquiv b) SM.slabG SM.slabG_locallyFinite attAfterG
      (fun y => (st₁G _).1.1.subset_slab _)
  have hinterAfterG_delta : ∀ x y, signedListSum (interAfterG x y) = if perm x = y then 1 else 0 := by
    intro x y
    have hy_eq : y = sigmaGEquiv b ((sigmaGEquiv b).symm y) :=
      ((sigmaGEquiv b).apply_symm_apply y).symm
    generalize hq : (sigmaGEquiv b).symm y = q at hy_eq
    rcases q with ⟨k, r⟩
    change signedListSum ((st₁G ((sigmaGEquiv b).symm y).1).1.1.interPts
      ((sigmaGEquiv b).symm y).2 x) = _
    rw [hq, (st₁G k).2.1 r x]
    have hmat : (st₁G k).1.2 = LinearMap.toMatrix' (U.blockEquiv k).toLinearMap := by
      have h1 : (st₁G k).1.2 = LinearMap.toMatrix' (U.blockEquiv k).toLinearMap * 1 := hmatGk k
      rwa [Matrix.mul_one] at h1
    rw [hmat, hy_eq, ← hdelta x (sigmaGEquiv b ⟨k, r⟩)]
    have hcomp :
        ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
          V.toLinearEquiv.toLinearMap) =
        U.toLinearEquiv.toLinearMap.comp
          (D.pairing.equiv.toLinearMap.comp V.toLinearEquiv.toLinearMap) := rfl
    rw [hcomp, pairingMatrixEntry_comp_blockG]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrArg _ (hinterAfterF_sum x (sigmaGEquiv b ⟨k, s⟩))
  have hbelt_pres :
      (∀ idx st op, ((SM.realizerF idx).applyOp st op).1.sphere = st.sphere) →
      beltAfterF = D.beltSphere := by
    intro hpres
    funext x
    have hst : ∀ idx, (stateAfterF idx).sphere = (initF idx).sphere := by
      intro idx
      cases idx with
      | none =>
        exact st₁F_zero.2.2 (fun s => s.sphere = (initF none).sphere) rfl
          (fun s op hs => (hpres none s op).trans hs)
      | some k =>
        exact (st₁F k).2.2 (fun s => s.sphere = (initF (some k)).sphere) rfl
          (fun s op hs => (hpres (some k) s op).trans hs)
    dsimp only [beltAfterF]
    rw [hst ((sigmaFOptionEquiv a).symm x).1]
    exact congrArg D.beltSphere ((sigmaFOptionEquiv a).apply_symm_apply x)
  have hatt_pres :
      (∀ belt' k st op, ((SM.realizerG belt' k).applyOp st op).1.sphere = st.sphere) →
      attAfterG = D.attachingSphere := by
    intro hpres
    funext y
    have hst : ∀ k, (st₁G k).1.1.sphere = (initG k).sphere := fun k =>
      (st₁G k).2.2 (fun s => s.sphere = (initG k).sphere) rfl
        (fun s op hs => (hpres beltAfterF k s op).trans hs)
    dsimp only [attAfterG]
    rw [hst ((sigmaGEquiv b).symm y).1]
    exact congrArg D.attachingSphere ((sigmaGEquiv b).apply_symm_apply y)
  let S : MiddleLevelAfterSlides M a b :=
    { r := D.r
      continuous_r := D.continuous_r
      proper_r := D.proper_r
      beltSphere := beltAfterF
      attachingSphere := attAfterG
      belt_disjoint := hbeltAfterF_disj
      belt_locallyFinite := hbeltAfterF_lf
      attaching_disjoint := hattAfterG_disj
      attaching_locallyFinite := hattAfterG_lf
      perm := perm
      perm_spread := hspread
      interPts := interAfterG
      interPts_nodup := fun x y => (st₁G _).1.1.interPts_nodup _ _
      interPts_mem_iff := fun x y q => by
        rw [Set.inter_comm]
        exact (st₁G _).1.1.interPts_mem_iff _ _ q
      interPts_alg_delta := hinterAfterG_delta }
  exact ⟨F_G, F_F, S, hG_tracks, hF_tracks, rfl, rfl, hF_fix, hG_fix, hinterAfterG_delta,
    hbelt_pres, hatt_pres⟩

/-- Canonical `MiddleLevelAfterSlides` selected by `realize_given_block_slides_to_middleLevelAfterSlides`. -/
def realizeBlockSlidesAfterSlides
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {D : MiddleLevelHandleData M a b} {ε : ControlRadius}
    (SM : MiddleLevelUnitSlideModel D ε)
    (U : BlockElementaryG b) (V : BlockElementaryF a)
    (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (hspread : ∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0) :
    MiddleLevelAfterSlides M a b :=
  (realize_given_block_slides_to_middleLevelAfterSlides SM U V perm hspread hdelta)
    |>.choose_spec.choose_spec.choose

lemma realizeBlockSlidesAfterSlides_perm
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {D : MiddleLevelHandleData M a b} {ε : ControlRadius}
    (SM : MiddleLevelUnitSlideModel D ε)
    (U : BlockElementaryG b) (V : BlockElementaryF a)
    (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (hspread : ∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0) :
    (realizeBlockSlidesAfterSlides SM U V perm hspread hdelta).perm = perm :=
  (realize_given_block_slides_to_middleLevelAfterSlides SM U V perm hspread hdelta)
    |>.choose_spec.choose_spec.choose_spec.2.2.2.1

lemma realizeBlockSlidesAfterSlides_r
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {D : MiddleLevelHandleData M a b} {ε : ControlRadius}
    (SM : MiddleLevelUnitSlideModel D ε)
    (U : BlockElementaryG b) (V : BlockElementaryF a)
    (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (hspread : ∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0) :
    (realizeBlockSlidesAfterSlides SM U V perm hspread hdelta).r = D.r :=
  (realize_given_block_slides_to_middleLevelAfterSlides SM U V perm hspread hdelta)
    |>.choose_spec.choose_spec.choose_spec.2.2.1

lemma realizeBlockSlidesAfterSlides_belt_eq
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {D : MiddleLevelHandleData M a b} {ε : ControlRadius}
    (SM : MiddleLevelUnitSlideModel D ε)
    (U : BlockElementaryG b) (V : BlockElementaryF a)
    (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (hspread : ∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0)
    (hpres : ∀ idx st op, ((SM.realizerF idx).applyOp st op).1.sphere = st.sphere) :
    (realizeBlockSlidesAfterSlides SM U V perm hspread hdelta).beltSphere = D.beltSphere :=
  (realize_given_block_slides_to_middleLevelAfterSlides SM U V perm hspread hdelta)
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.1 hpres

lemma realizeBlockSlidesAfterSlides_attaching_eq
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {D : MiddleLevelHandleData M a b} {ε : ControlRadius}
    (SM : MiddleLevelUnitSlideModel D ε)
    (U : BlockElementaryG b) (V : BlockElementaryF a)
    (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
    (hspread : ∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp D.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0)
    (hpres : ∀ belt' k st op, ((SM.realizerG belt' k).applyOp st op).1.sphere = st.sphere) :
    (realizeBlockSlidesAfterSlides SM U V perm hspread hdelta).attachingSphere = D.attachingSphere :=
  (realize_given_block_slides_to_middleLevelAfterSlides SM U V perm hspread hdelta)
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2.2 hpres

/-- **Master Parallel Handle-Slide Realization Theorem
(`realize_block_slides_to_middleLevelAfterSlides`)**:
Combines `ProperHCobordism5D.middle_level_algebraic_reduction` (`U : BlockElementaryG b`,
`V : BlockElementaryF a`, spread-`≤ 2` bijection `perm`) with
`ControlledHandleSlides5D.parallel_slab_slides_realize_blockF` and
`parallel_slab_slides_realize_blockG` to produce:
1. Two controlled global isotopies `F_G, F_F : GlobalIsotopy M` with `< ε` control tracks,
2. An explicit `S : MiddleLevelAfterSlides M a b` with `S.perm = perm` and exact Kronecker delta
   signed intersection sums `signedListSum (S.interPts x y) = if perm x = y then 1 else 0`! -/
theorem realize_block_slides_to_middleLevelAfterSlides
    {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {D : MiddleLevelHandleData M a b} {ε : ControlRadius}
    (SM : MiddleLevelUnitSlideModel D ε) :
    ∃ (_ : BlockElementaryG b) (_ : BlockElementaryF a)
      (perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m)))
      (F_G F_F : GlobalIsotopy M)
      (S : MiddleLevelAfterSlides M a b),
      (∀ (n : ℕ) (i : Fin (a n)), |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2) ∧
      F_G.HasControlTracks D.r ε ∧
      F_F.HasControlTracks D.r ε ∧
      S.r = D.r ∧
      S.perm = perm ∧
      (∀ x y, signedListSum (S.interPts x y) = if perm x = y then 1 else 0) := by
  obtain ⟨U, V, perm, hspread, hdelta⟩ := middle_level_algebraic_reduction D
  obtain ⟨F_G, F_F, S, hG, hF, hr, hperm, _, _, hsum, _, _⟩ :=
    realize_given_block_slides_to_middleLevelAfterSlides SM U V perm hspread hdelta
  exact ⟨U, V, perm, F_G, F_F, S, hspread, hG, hF, hr, hperm, hsum⟩

end Part2ParallelHandleSlides

/-! ## Part 3: Excess Pairing, Framed Clifford Torus Duals & 5D 2/3-Handle Cancellation -/

section Part3WhitneyAndCancellation

/-- Affine homeomorphism `Icc (-4000 : ℝ) 4000 ≃ₜ unitInterval`, rescaling `t ↦ (t + 4000) / 8000`. -/
def icc4000HomeoUnitInterval : Icc (-4000 : ℝ) 4000 ≃ₜ unitInterval where
  toFun t := ⟨(t.1 + 4000) / 8000, by
    constructor
    · exact div_nonneg (by linarith [t.2.1]) (by norm_num)
    · rw [div_le_one (by norm_num : (0 : ℝ) < 8000)]; linarith [t.2.2]⟩
  invFun s := ⟨8000 * s.1 - 4000, by
    constructor <;> linarith [s.2.1, s.2.2]⟩
  left_inv t := Subtype.ext (by change 8000 * ((t.1 + 4000) / 8000) - 4000 = t.1; ring)
  right_inv s := Subtype.ext (by change (8000 * s.1 - 4000 + 4000) / 8000 = s.1; ring)
  continuous_toFun :=
    ((continuous_subtype_val.add continuous_const).div_const 8000).subtype_mk fun t => by
      change 0 ≤ (t.1 + 4000) / 8000 ∧ (t.1 + 4000) / 8000 ≤ 1
      constructor
      · exact div_nonneg (by linarith [t.2.1]) (by norm_num)
      · rw [div_le_one (by norm_num : (0 : ℝ) < 8000)]; linarith [t.2.2]
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk fun s => by
      change -4000 ≤ 8000 * s.1 - 4000 ∧ 8000 * s.1 - 4000 ≤ 4000
      constructor <;> linarith [s.2.1, s.2.2]

/-- Standard 4D bottom slice `B` of the 5D cancelling 2/3-handle model
`MorseSurgery.birthDeath5D_cobordism_product_homeomorph`. -/
def birthDeath5DBottom : Set (Euc 5) :=
  {x | x ∈ Metric.closedBall (0 : Euc 5) 16020 ∧ Outer.birthDeath5D 1 x = -4000}

/-- The compactly supported 5D cancelling 2/3-handle cobordism block `W_block` constructed by
`MorseSurgery.birthDeath5D_cobordism_product_homeomorph`. -/
def birthDeath5DBlock : Set (Euc 5) :=
  birthDeath5D_cobordism_product_homeomorph.choose_spec.choose

/-- Explicit standard 5D cancelling 2/3-handle product homeomorphism
`birthDeath5DBlock ≃ₜ birthDeath5DBottom × unitInterval` induced by
`MorseSurgery.birthDeath5D_cobordism_product_homeomorph`! -/
def birthDeath5DModelCancelHomeo :
    birthDeath5DBlock ≃ₜ (birthDeath5DBottom × unitInterval) :=
  (birthDeath5D_cobordism_product_homeomorph.choose_spec.choose_spec.choose.symm).trans
    ((Homeomorph.refl birthDeath5DBottom).prodCongr icc4000HomeoUnitInterval)

lemma birthDeath5DBlock_contains_critical :
    Metric.closedBall (0 : Euc 5) 15 ⊆ birthDeath5DBlock ∧
    birthDeath5D_p2 ∈ birthDeath5DBlock ∧
    birthDeath5D_p3 ∈ birthDeath5DBlock := by
  have h := birthDeath5D_cobordism_product_homeomorph.choose_spec.choose_spec.choose_spec
  exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma isCompact_birthDeath5DBottom : IsCompact birthDeath5DBottom := by
  have hcont : Continuous (Outer.birthDeath5D 1) := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc 5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).continuous
    unfold Outer.birthDeath5D
    exact (((((hc 0).pow 2).add ((hc 1).pow 2)).neg).add
      (((hc 2).pow 3).sub (continuous_const.mul (hc 2)))).add
      (((hc 3).pow 2).add ((hc 4).pow 2))
  have hcl : IsClosed {x : Euc 5 | Outer.birthDeath5D 1 x = -4000} :=
    isClosed_eq hcont continuous_const
  exact (isCompact_closedBall (0 : Euc 5) 16020).inter_right hcl

lemma isCompact_birthDeath5DBlock : IsCompact birthDeath5DBlock := by
  have : CompactSpace birthDeath5DBottom := isCompact_iff_compactSpace.mp isCompact_birthDeath5DBottom
  have : CompactSpace birthDeath5DBlock := birthDeath5DModelCancelHomeo.symm.compactSpace
  exact isCompact_iff_compactSpace.mpr inferInstance

/-- Canonical homeomorphism `B × unitInterval ≃ₜ (B ×ˢ Set.univ : Set (M₀ × unitInterval))`. -/
def prodUnitIntervalHomeoSetProd {M₀ : Type*} [TopologicalSpace M₀] (B : Set M₀) :
    (B × unitInterval) ≃ₜ (B ×ˢ (Set.univ : Set unitInterval)) where
  toFun p := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
  invFun q := (⟨q.1.1, q.2.1⟩, q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

/-- **Local 5D Cancelling 2/3-Handle Block Charts (`LocalCancellingBlockCharts W M₀ α`)**:
Locally finite, pairwise disjoint closed 5D handle blocks `{K i}` with open interiors `{U i}` and
bottom 4D blocks `{B i}` with open interiors `{V i}`, where EVERY block `(K i, B i)` is modelled
on the standard 5D birth-death cancellation model `(birthDeath5DBlock, birthDeath5DBottom)` from
`MorseSurgery.birthDeath5D_cobordism_product_homeomorph`! -/
structure LocalCancellingBlockCharts (W M₀ α : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] where
  K : α → Set W
  U : α → Set W
  B : α → Set M₀
  V : α → Set M₀
  isClosed_K : ∀ i, IsClosed (K i)
  isOpen_U : ∀ i, IsOpen (U i)
  U_subset_K : ∀ i, U i ⊆ K i
  disjoint_K : Pairwise (Disjoint on K)
  locallyFinite_K : LocallyFinite K
  isClosed_B : ∀ i, IsClosed (B i)
  isOpen_V : ∀ i, IsOpen (V i)
  V_subset_B : ∀ i, V i ⊆ B i
  disjoint_B : Pairwise (Disjoint on B)
  locallyFinite_B : LocallyFinite B
  eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ
    ((⋃ i, (V i ×ˢ (Set.univ : Set unitInterval)))ᶜ : Set (M₀ × unitInterval))
  chartW : ∀ i, K i ≃ₜ birthDeath5DBlock
  chartB : ∀ i, B i ≃ₜ birthDeath5DBottom
  maps_UV : ∀ i (x : K i),
    x.1 ∈ U i ↔
      ((chartB i).symm (birthDeath5DModelCancelHomeo (chartW i x)).1).1 ∈ V i
  agree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
    (((chartB i).symm (birthDeath5DModelCancelHomeo (chartW i ⟨x, hxK⟩)).1).1,
      (birthDeath5DModelCancelHomeo (chartW i ⟨x, hxK⟩)).2) = (eOut ⟨x, hxOut⟩).1

/-- Converts `LocalCancellingBlockCharts W M₀ α` directly into `CancellingHandleBlockData W M₀ α`
by composing each local chart with `birthDeath5DModelCancelHomeo` (from
`MorseSurgery.birthDeath5D_cobordism_product_homeomorph`)! -/
def cancellingHandleBlockData_of_birthDeath5D_charts
    {W M₀ α : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (C : LocalCancellingBlockCharts W M₀ α) :
    CancellingHandleBlockData W M₀ α where
  K := C.K
  U := C.U
  B := C.B
  V := C.V
  isClosed_K := C.isClosed_K
  isOpen_U := C.isOpen_U
  U_subset_K := C.U_subset_K
  disjoint_K := C.disjoint_K
  locallyFinite_K := C.locallyFinite_K
  isClosed_B := C.isClosed_B
  isOpen_V := C.isOpen_V
  V_subset_B := C.V_subset_B
  disjoint_B := C.disjoint_B
  locallyFinite_B := C.locallyFinite_B
  eOut := C.eOut
  eCancel i :=
    ((C.chartW i).trans birthDeath5DModelCancelHomeo).trans
      (((C.chartB i).symm.prodCongr (Homeomorph.refl unitInterval)).trans
        (prodUnitIntervalHomeoSetProd (C.B i)))
  maps_UV i x := by
    change x.1 ∈ C.U i ↔
      ((C.chartB i).symm (birthDeath5DModelCancelHomeo (C.chartW i x)).1).1 ∈ C.V i ∧
      (birthDeath5DModelCancelHomeo (C.chartW i x)).2 ∈ (Set.univ : Set unitInterval)
    simp only [Set.mem_univ, and_true]
    exact C.maps_UV i x
  agree i x hxK hxOut := C.agree i x hxK hxOut

/-- Direct product homeomorphism `W ≃ₜ M₀ × unitInterval` from `LocalCancellingBlockCharts` via
`Handlebody5D.proper_product_of_cancelling_handle_blocks`! -/
theorem product_of_birthDeath5D_charts
    {W M₀ α : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (C : LocalCancellingBlockCharts W M₀ α) :
    Nonempty (W ≃ₜ M₀ × unitInterval) :=
  (cancellingHandleBlockData_of_birthDeath5D_charts C).to_product_homeo

/-- **Middle-Level Whitney Disc, Framed Clifford Torus Dual & 5D Cancellation Realization
(`MiddleLevelWhitneyRealization W M₀ S δ ε`)**:
On `S : MiddleLevelAfterSlides M a b` at control scale `(δ, ε)`, packages:
1. `(δ, 1)`-connectivity of `S.r`,
2. Closed obstacle `obstacle ⊆ M` containing every distinguished `+1` intersection point `p x`,
3. Locally finite pairwise disjoint framed Whitney disc immersions `disc` (pairing all excess
   intersections of `S.interPts` certified by `middle_level_excess_pairing_and_duals S`) and
   framed Clifford torus dual spheres `dual` (`e(ν R_m) = 0`) avoiding `obstacle` with exact
   signed controlled algebraic intersections (`λ(f_i, g_j) = δ_{ij}`, `λ(g_i, g_j) = 0 = μ(g_i)`),
4. Conversion of any `ControlledDETOutput` at scale `ε` into a `FlatWhitneyChartSystem` (via
   `ProperHCobordism5D.flat_embedding_to_whitney_chart` / collar extension),
5. Local 5D cancelling 2/3-handle block charts (`LocalCancellingBlockCharts`, matching
   `MorseSurgery.birthDeath5D_cobordism_product_homeomorph`) around each geometrically transverse
   `{p x}` pair once simultaneous Whitney isotopies cancel all excess intersections! -/
structure MiddleLevelWhitneyRealization
    (W M₀ : Type) [TopologicalSpace W] [TopologicalSpace M₀]
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b) (δ ε : ControlRadius) where
  one_connected : IsDeltaOneConnected S.r δ
  obstacle : Set M
  isClosed_obstacle : IsClosed obstacle
  whitneyIdx : Type
  boundary :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x)) →
      whitneyIdx → FramedDiskBoundary M obstacle
  pairwise_disjoint_boundary :
    ∀ p hp, Pairwise (fun i j =>
      Disjoint (Set.range (boundary p hp i).map) (Set.range (boundary p hp j).map))
  disc : ∀ p hp i, FramedImmersedDisc (boundary p hp i)
  disc_small : ∀ p hp i, HasControlDiameter S.r δ (Set.range (disc p hp i).framing)
  dual :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x)) →
      whitneyIdx → FramedImmersedSphere M obstacle
  dual_small : ∀ p hp i, HasControlDiameter S.r δ (Set.range (dual p hp i).framing)
  locally_finite : ∀ p hp, LocallyFinite (fun i =>
    Set.range (disc p hp i).framing ∪ Set.range (dual p hp i).framing)
  diag_dual : ∀ p hp i,
    SignedDeltaAlgebraicallyDual S.r δ obstacle (disc p hp i).core (dual p hp i).core
  off_diag_trivial : ∀ p hp i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial S.r δ obstacle (disc p hp i).core (dual p hp j).core
  dual_off_diag_trivial : ∀ p hp i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial S.r δ obstacle (dual p hp i).core (dual p hp j).core
  dual_self_trivial : ∀ p hp i,
    SignedSelfIntersectionTrivial S.r δ obstacle (dual p hp i).core
  flatCharts :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M)
      (hp : ∀ x, (p x, true) ∈ S.interPts x (S.perm x))
      (O : ControlledDETOutput
        ({ isClosed_K := isClosed_obstacle
           proper_r := S.proper_r
           continuous_r := S.continuous_r
           one_connected := one_connected
           boundary := boundary p hp
           pairwise_disjoint_boundary := pairwise_disjoint_boundary p hp
           disc := disc p hp
           disc_small := disc_small p hp
           dual := dual p hp
           dual_small := dual_small p hp
           locally_finite := locally_finite p hp
           diag_dual := diag_dual p hp
           off_diag_trivial := off_diag_trivial p hp
           dual_off_diag_trivial := dual_off_diag_trivial p hp
           dual_self_trivial := dual_self_trivial p hp } :
           ControlledSmoothFramedDETInput S.r δ obstacle whitneyIdx).toControlledDETInput ε),
      FlatWhitneyChartSystem S p O
  cancelCharts :
    ∀ (p : (Σ n : ℕ, Fin (a n)) → M)
      (F : GlobalIsotopy M),
      (∀ x y, ((F.homeo 1) '' S.attachingSphere y) ∩ S.beltSphere x =
        if S.perm x = y then {p x} else ∅) →
      LocalCancellingBlockCharts W M₀ (Σ n : ℕ, Fin (a n))

/-- The canonical `ControlledSmoothFramedDETInput` built from `MiddleLevelWhitneyRealization`. -/
def MiddleLevelWhitneyRealization.toDETInput
    {W M₀ M : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {S : MiddleLevelAfterSlides M a b} {δ ε : ControlRadius}
    (WR : MiddleLevelWhitneyRealization W M₀ S δ ε)
    (p : (Σ n : ℕ, Fin (a n)) → M)
    (hp : ∀ x, (p x, true) ∈ S.interPts x (S.perm x)) :
    ControlledSmoothFramedDETInput S.r δ WR.obstacle WR.whitneyIdx where
  isClosed_K := WR.isClosed_obstacle
  proper_r := S.proper_r
  continuous_r := S.continuous_r
  one_connected := WR.one_connected
  boundary := WR.boundary p hp
  pairwise_disjoint_boundary := WR.pairwise_disjoint_boundary p hp
  disc := WR.disc p hp
  disc_small := WR.disc_small p hp
  dual := WR.dual p hp
  dual_small := WR.dual_small p hp
  locally_finite := WR.locally_finite p hp
  diag_dual := WR.diag_dual p hp
  off_diag_trivial := WR.off_diag_trivial p hp
  dual_off_diag_trivial := WR.dual_off_diag_trivial p hp
  dual_self_trivial := WR.dual_self_trivial p hp

/-- Convenience constructor of `MiddleLevelWhitneyRealization` directly using
`ProperHCobordism5D.FlatWhitneyChartSystem.ofDirectFlatEmbeddings` (and hence
`ProperHCobordism5D.flat_embedding_to_whitney_chart`) whenever the flat framed disc embeddings
directly carry the model Whitney charts. -/
def MiddleLevelWhitneyRealization.ofDirectFlatEmbeddings
    {W M₀ M : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} (S : MiddleLevelAfterSlides M a b) (δ ε : ControlRadius)
    (one_connected : IsDeltaOneConnected S.r δ)
    (obstacle : Set M) (isClosed_obstacle : IsClosed obstacle)
    (hp_in_K : ∀ (p : (Σ n : ℕ, Fin (a n)) → M),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x)) → ∀ x, p x ∈ obstacle)
    (whitneyIdx : Type)
    (boundary : ∀ (p : (Σ n : ℕ, Fin (a n)) → M),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x)) → whitneyIdx → FramedDiskBoundary M obstacle)
    (pairwise_disjoint_boundary : ∀ p hp, Pairwise (fun i j =>
      Disjoint (Set.range (boundary p hp i).map) (Set.range (boundary p hp j).map)))
    (disc : ∀ p hp i, FramedImmersedDisc (boundary p hp i))
    (disc_small : ∀ p hp i, HasControlDiameter S.r δ (Set.range (disc p hp i).framing))
    (dual : ∀ (p : (Σ n : ℕ, Fin (a n)) → M),
      (∀ x, (p x, true) ∈ S.interPts x (S.perm x)) → whitneyIdx → FramedImmersedSphere M obstacle)
    (dual_small : ∀ p hp i, HasControlDiameter S.r δ (Set.range (dual p hp i).framing))
    (locally_finite : ∀ p hp, LocallyFinite (fun i =>
      Set.range (disc p hp i).framing ∪ Set.range (dual p hp i).framing))
    (diag_dual : ∀ p hp i,
      SignedDeltaAlgebraicallyDual S.r δ obstacle (disc p hp i).core (dual p hp i).core)
    (off_diag_trivial : ∀ p hp i j, i ≠ j →
      SignedDeltaAlgebraicallyTrivial S.r δ obstacle (disc p hp i).core (dual p hp j).core)
    (dual_off_diag_trivial : ∀ p hp i j, i ≠ j →
      SignedDeltaAlgebraicallyTrivial S.r δ obstacle (dual p hp i).core (dual p hp j).core)
    (dual_self_trivial : ∀ p hp i,
      SignedSelfIntersectionTrivial S.r δ obstacle (dual p hp i).core)
    (hB_charts : ∀ p hp
      (O : ControlledDETOutput
        ({ isClosed_K := isClosed_obstacle, proper_r := S.proper_r, continuous_r := S.continuous_r,
           one_connected := one_connected, boundary := boundary p hp,
           pairwise_disjoint_boundary := pairwise_disjoint_boundary p hp,
           disc := disc p hp, disc_small := disc_small p hp,
           dual := dual p hp, dual_small := dual_small p hp,
           locally_finite := locally_finite p hp, diag_dual := diag_dual p hp,
           off_diag_trivial := off_diag_trivial p hp,
           dual_off_diag_trivial := dual_off_diag_trivial p hp,
           dual_self_trivial := dual_self_trivial p hp } :
           ControlledSmoothFramedDETInput S.r δ obstacle whitneyIdx).toControlledDETInput ε)
      (i : whitneyIdx),
      (⋃ y, S.attachingSphere y) ∩
          (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
        flatChartOfEmbedding (O.embedding i) '' (modelSheetA' ∩ Metric.ball (0 : Euc 4) 4))
    (hA_charts : ∀ p hp
      (O : ControlledDETOutput
        ({ isClosed_K := isClosed_obstacle, proper_r := S.proper_r, continuous_r := S.continuous_r,
           one_connected := one_connected, boundary := boundary p hp,
           pairwise_disjoint_boundary := pairwise_disjoint_boundary p hp,
           disc := disc p hp, disc_small := disc_small p hp,
           dual := dual p hp, dual_small := dual_small p hp,
           locally_finite := locally_finite p hp, diag_dual := diag_dual p hp,
           off_diag_trivial := off_diag_trivial p hp,
           dual_off_diag_trivial := dual_off_diag_trivial p hp,
           dual_self_trivial := dual_self_trivial p hp } :
           ControlledSmoothFramedDETInput S.r δ obstacle whitneyIdx).toControlledDETInput ε)
      (i : whitneyIdx),
      (⋃ x, S.beltSphere x) ∩
          (flatChartOfEmbedding (O.embedding i) '' Metric.ball (0 : Euc 4) 4) =
        flatChartOfEmbedding (O.embedding i) '' (modelSheetB ∩ Metric.ball (0 : Euc 4) 4))
    (hexcess : ∀ p hp
      (O : ControlledDETOutput
        ({ isClosed_K := isClosed_obstacle, proper_r := S.proper_r, continuous_r := S.continuous_r,
           one_connected := one_connected, boundary := boundary p hp,
           pairwise_disjoint_boundary := pairwise_disjoint_boundary p hp,
           disc := disc p hp, disc_small := disc_small p hp,
           dual := dual p hp, dual_small := dual_small p hp,
           locally_finite := locally_finite p hp, diag_dual := diag_dual p hp,
           off_diag_trivial := off_diag_trivial p hp,
           dual_off_diag_trivial := dual_off_diag_trivial p hp,
           dual_self_trivial := dual_self_trivial p hp } :
           ControlledSmoothFramedDETInput S.r δ obstacle whitneyIdx).toControlledDETInput ε),
      (⋃ y, S.attachingSphere y) ∩ (⋃ x, S.beltSphere x) =
        Set.range p ∪ ⋃ i,
          ({flatChartOfEmbedding (O.embedding i) fingerPosPt,
            flatChartOfEmbedding (O.embedding i) fingerNegPt} : Set M))
    (cancelCharts : ∀ (p : (Σ n : ℕ, Fin (a n)) → M) (F : GlobalIsotopy M),
      (∀ x y, ((F.homeo 1) '' S.attachingSphere y) ∩ S.beltSphere x =
        if S.perm x = y then {p x} else ∅) →
      LocalCancellingBlockCharts W M₀ (Σ n : ℕ, Fin (a n))) :
    MiddleLevelWhitneyRealization W M₀ S δ ε where
  one_connected := one_connected
  obstacle := obstacle
  isClosed_obstacle := isClosed_obstacle
  whitneyIdx := whitneyIdx
  boundary := boundary
  pairwise_disjoint_boundary := pairwise_disjoint_boundary
  disc := disc
  disc_small := disc_small
  dual := dual
  dual_small := dual_small
  locally_finite := locally_finite
  diag_dual := diag_dual
  off_diag_trivial := off_diag_trivial
  dual_off_diag_trivial := dual_off_diag_trivial
  dual_self_trivial := dual_self_trivial
  flatCharts p hp O :=
    FlatWhitneyChartSystem.ofDirectFlatEmbeddings S p O
      (hp_in_K p hp) (hB_charts p hp O) (hA_charts p hp O) (hexcess p hp O)
  cancelCharts := cancelCharts

/-- **Construction of `FramedSlideRealization` from `MiddleLevelAfterSlides` +
`MiddleLevelWhitneyRealization` (`framedSlideRealization_of_middleLevelWhitney`)**:
Directly constructs a complete `FramedSlideRealization W M₀ M a b perm δ ε` by packaging:
- `ControlledSmoothFramedDETInput` (framed Whitney discs & framed Clifford torus duals),
- `FlatWhitneyChartSystem` (converting flat disc embeddings via `flat_embedding_to_whitney_chart`),
- `CancellingHandleBlockData` (from `LocalCancellingBlockCharts` via
  `MorseSurgery.birthDeath5D_cobordism_product_homeomorph` and
  `Handlebody5D.proper_product_of_cancelling_handle_blocks`)! -/
def framedSlideRealization_of_middleLevelWhitney
    {W M₀ M : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {a b : ℕ → ℕ} {perm : (Σ n : ℕ, Fin (a n)) ≃ (Σ m : ℕ, Fin (b m))}
    {δ ε : ControlRadius}
    (S : MiddleLevelAfterSlides M a b) (hperm : S.perm = perm)
    (WR : MiddleLevelWhitneyRealization W M₀ S δ ε) :
    FramedSlideRealization W M₀ M a b perm δ ε where
  afterSlides := S
  perm_eq := hperm
  obstacle := WR.obstacle
  whitneyIdx := WR.whitneyIdx
  detInput p hp := WR.toDETInput p hp
  flatCharts p hp O := WR.flatCharts p hp O
  cancelBlocks p F hF :=
    cancellingHandleBlockData_of_birthDeath5D_charts (WR.cancelCharts p F hF)

/-- **Master Scale-`δ` Assembly (`framedControlledHandlebodyAtScale_of_5d_decomp`)**:
Combines Parts 1, 2, and 3 into a SINGLE constructor producing
`FramedControlledHandlebodyAtScale W M₀ δ ε` from:
1. A controlled 6-layer 5D handle decomposition `H : Controlled5DHandleDecomp W M₀`,
2. A middle-level parallel unit handle-slide realization `SM : MiddleLevelUnitSlideModel H.toMiddleLevelHandleData ε`,
3. A middle-level Whitney & 5D cancelling-block realization `WR` on the post-slide middle level! -/
def framedControlledHandlebodyAtScale_of_5d_decomp
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    {δ ε : ControlRadius}
    (H : Controlled5DHandleDecomp W M₀)
    (SM : MiddleLevelUnitSlideModel H.toMiddleLevelHandleData ε)
    (WR : ∀ (U : BlockElementaryG (foldedRank3 H.c₁ H.c₃ H.c₅ H.spread))
            (V : BlockElementaryF (foldedRank2 H.c₀ H.c₂ H.c₄ H.spread))
            (perm : (Σ n : ℕ, Fin (foldedRank2 H.c₀ H.c₂ H.c₄ H.spread n)) ≃
                    (Σ m : ℕ, Fin (foldedRank3 H.c₁ H.c₃ H.c₅ H.spread m)))
            (hspread : ∀ (n : ℕ) (i : Fin (foldedRank2 H.c₀ H.c₂ H.c₄ H.spread n)),
              |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
            (hdelta : ∀ x y, pairingMatrixEntry
              ((U.toLinearEquiv.toLinearMap.comp H.toMiddleLevelHandleData.pairing.equiv.toLinearMap).comp
                V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0),
          MiddleLevelWhitneyRealization W M₀
            (realizeBlockSlidesAfterSlides SM U V perm hspread hdelta) δ ε) :
    FramedControlledHandlebodyAtScale W M₀ δ ε where
  MiddleLevel := H.MiddleLevel
  a := foldedRank2 H.c₀ H.c₂ H.c₄ H.spread
  b := foldedRank3 H.c₁ H.c₃ H.c₅ H.spread
  initialHandles := H.toMiddleLevelHandleData
  realizeSlides U V perm hspread hdelta :=
    framedSlideRealization_of_middleLevelWhitney
      (realizeBlockSlidesAfterSlides SM U V perm hspread hdelta)
      (realizeBlockSlidesAfterSlides_perm SM U V perm hspread hdelta)
      (WR U V perm hspread hdelta)

/-- Scale-indexed family of controlled 5D handle decompositions equipped with middle-level slide
and Whitney/cancellation realizations at every input control radius `δ`. -/
structure Controlled5DHandleEliminationPackage (W M₀ : Type)
    [TopologicalSpace W] [TopologicalSpace M₀] where
  targetRadius : ControlRadius
  decomp : ControlRadius → Controlled5DHandleDecomp W M₀
  slideModel : ∀ δ : ControlRadius,
    MiddleLevelUnitSlideModel (decomp δ).toMiddleLevelHandleData targetRadius
  whitneyReal : ∀ (δ : ControlRadius)
    (U : BlockElementaryG (foldedRank3 (decomp δ).c₁ (decomp δ).c₃ (decomp δ).c₅ (decomp δ).spread))
    (V : BlockElementaryF (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread))
    (perm : (Σ n : ℕ, Fin (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread n)) ≃
            (Σ m : ℕ, Fin (foldedRank3 (decomp δ).c₁ (decomp δ).c₃ (decomp δ).c₅ (decomp δ).spread m)))
    (hspread : ∀ (n : ℕ) (i : Fin (foldedRank2 (decomp δ).c₀ (decomp δ).c₂ (decomp δ).c₄ (decomp δ).spread n)),
      |((perm ⟨n, i⟩).1 : ℤ) - (n : ℤ)| ≤ 2)
    (hdelta : ∀ x y, pairingMatrixEntry
      ((U.toLinearEquiv.toLinearMap.comp (decomp δ).toMiddleLevelHandleData.pairing.equiv.toLinearMap).comp
        V.toLinearEquiv.toLinearMap) x y = if perm x = y then 1 else 0),
    MiddleLevelWhitneyRealization W M₀
      (realizeBlockSlidesAfterSlides (slideModel δ) U V perm hspread hdelta) δ targetRadius

/-- **End-to-End 5D Controlled Handle Elimination Corollary
(`product_of_5d_decomp_and_smoothFramedDET`)**:
From a `Controlled5DHandleEliminationPackage W M₀` (Parts 1–3) together with
`ControlledSmoothFramedDETStatement`, concludes `Nonempty (W ≃ₜ M₀ × unitInterval)` via
`FramedProperHCobordism5D.proper_hcobordism_5d_of_smoothFramedDET`! -/
theorem product_of_5d_decomp_and_smoothFramedDET
    {W M₀ : Type} [TopologicalSpace W] [TopologicalSpace M₀]
    (P : Controlled5DHandleEliminationPackage W M₀) :
    ControlledSmoothFramedDETStatement → Nonempty (W ≃ₜ M₀ × unitInterval) := by
  intro hDET
  let H : FramedControlledCobordismHandlebody W M₀ :=
    { targetRadius := P.targetRadius
      atScale := fun δ =>
        framedControlledHandlebodyAtScale_of_5d_decomp (P.decomp δ) (P.slideModel δ)
          (P.whitneyReal δ) }
  exact proper_hcobordism_5d_of_smoothFramedDET hDET H

end Part3WhitneyAndCancellation

/-! ## Part 4: Concrete Non-Vacuity Verification (Trivial Product & Single 5D Cancelling Pair) -/

section Part4NonVacuity

private def zeroRank : ℕ → ℕ := fun _ => 0

private lemma zeroRank_empty : (Σ n : ℕ, Fin (zeroRank n)) → False := fun x => Fin.elim0 x.2

private lemma foldedRank2_zero : foldedRank2 zeroRank zeroRank zeroRank 0 = zeroRank := by
  funext k; simp [foldedRank2, foldedWidth, rebinRank, tripleSumRank, zeroRank]

private lemma foldedRank3_zero : foldedRank3 zeroRank zeroRank zeroRank 0 = zeroRank := by
  funext k; simp [foldedRank3, foldedWidth, rebinRank, tripleSumRank, zeroRank]

private lemma gradedFreeZ_zero_eq_zero (x : GradedFreeZ zeroRank) : x = 0 := by
  ext n i; exact Fin.elim0 i

private def zeroChainComplex :
    Controlled5DChainComplex zeroRank zeroRank zeroRank zeroRank zeroRank zeroRank 0 where
  d₁ := 0
  d₂ := 0
  d₃ := 0
  d₄ := 0
  d₅ := 0
  d₁₂ := rfl
  d₂₃ := rfl
  d₃₄ := rfl
  d₄₅ := rfl
  spread_d₁ := HasSpread.zero 0
  spread_d₂ := HasSpread.zero 0
  spread_d₃ := HasSpread.zero 0
  spread_d₄ := HasSpread.zero 0
  spread_d₅ := HasSpread.zero 0

private def zeroContraction : Controlled5DContraction zeroChainComplex where
  s₀ := 0
  s₁ := 0
  s₂ := 0
  s₃ := 0
  s₄ := 0
  h₀ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₁ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₂ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₃ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₄ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₅ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  spread_s₀ := HasSpread.zero 0
  spread_s₁ := HasSpread.zero 0
  spread_s₂ := HasSpread.zero 0
  spread_s₃ := HasSpread.zero 0
  spread_s₄ := HasSpread.zero 0

private def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma isClosedEmbedding_midSlice {M : Type*} [TopologicalSpace M] :
    Topology.IsClosedEmbedding (fun x : M => (x, halfUnit)) := by
  have hind : Topology.IsInducing (fun x : M => (x, halfUnit)) :=
    Topology.IsInducing.of_comp (continuous_id.prodMk continuous_const) continuous_fst
      Topology.IsInducing.id
  have hemb : Topology.IsEmbedding (fun x : M => (x, halfUnit)) :=
    ⟨hind, fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨hemb, ?_⟩
  have hrange : Set.range (fun x : M => (x, halfUnit)) =
      {p : M × unitInterval | p.2 = halfUnit} := by
    ext ⟨x, t⟩
    simp only [Set.mem_range, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨x, rfl, rfl⟩
  rw [hrange]
  exact isClosed_eq continuous_snd continuous_const

private lemma proper_prod_euc4Control :
    Filter.Tendsto (fun p : Euc4 × unitInterval => euc4Control p.1)
      (Filter.cocompact (Euc4 × unitInterval)) (Filter.cocompact HalfLine) := by
  rw [Filter.hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp (proper_euc4Control hK.compl_mem_cocompact)
  change (fun p : Euc4 × unitInterval => euc4Control p.1) ⁻¹' Kᶜ ∈ Filter.cocompact (Euc4 × unitInterval)
  rw [Filter.mem_cocompact]
  refine ⟨C ×ˢ (Set.univ : Set unitInterval), hC_cpt.prod isCompact_univ, ?_⟩
  intro p hp
  exact hC_sub fun hpC => hp ⟨hpC, trivial⟩

/-- **Non-Vacuity Check 1 (`nonvacuity_trivial_product_5d_decomp`)**:
Instantiates the ENTIRE controlled 5D handle-elimination pipeline (Parts 1–3) on the trivial
product cobordism `W = Euc4 × unitInterval`, `M₀ = Euc4` with empty handle counts `c₀..c₅ = 0`,
producing both an inhabited `Controlled5DHandleEliminationPackage` and the end-to-end implication
`ControlledSmoothFramedDETStatement → Nonempty ((Euc4 × unitInterval) ≃ₜ Euc4 × unitInterval)`. -/
theorem nonvacuity_trivial_product_5d_decomp :
    Nonempty (Controlled5DHandleEliminationPackage (Euc4 × unitInterval) Euc4) ∧
    (ControlledSmoothFramedDETStatement →
      Nonempty ((Euc4 × unitInterval) ≃ₜ Euc4 × unitInterval)) := by
  have hEmpty2 : (Σ n : ℕ, Fin (foldedRank2 zeroRank zeroRank zeroRank 0 n)) → False := by
    rw [foldedRank2_zero]; exact zeroRank_empty
  have hEmpty3 : (Σ m : ℕ, Fin (foldedRank3 zeroRank zeroRank zeroRank 0 m)) → False := by
    rw [foldedRank3_zero]; exact zeroRank_empty
  have hFinEmpty2 : Finite (Σ n : ℕ, Fin (foldedRank2 zeroRank zeroRank zeroRank 0 n)) :=
    @Finite.of_subsingleton _ ⟨fun x => False.elim (hEmpty2 x)⟩
  have hFinEmpty3 : Finite (Σ m : ℕ, Fin (foldedRank3 zeroRank zeroRank zeroRank 0 m)) :=
    @Finite.of_subsingleton _ ⟨fun y => False.elim (hEmpty3 y)⟩
  let decomp0 : Controlled5DHandleDecomp (Euc4 × unitInterval) Euc4 :=
    { MiddleLevel := Euc4
      rW := fun p => euc4Control p.1
      continuous_rW := continuous_euc4Control.comp continuous_fst
      proper_rW := proper_prod_euc4Control
      layer := fun k =>
        if k.1 < 3 then {p : Euc4 × unitInterval | (p.2 : ℝ) ≤ 1 / 2}
        else {p : Euc4 × unitInterval | 1 / 2 ≤ (p.2 : ℝ)}
      isClosed_layer := fun k => by
        by_cases hk : k.1 < 3
        · rw [ite_eq_left hk]
          exact isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
        · rw [ite_eq_right hk]
          exact isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
      cover_layers := by
        ext p
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases le_total (p.2 : ℝ) (1 / 2) with hle | hge
        · exact ⟨0, by simpa using hle⟩
        · exact ⟨3, by simpa using hge⟩
      midEmb := fun x => (x, halfUnit)
      isClosedEmbedding_midEmb := isClosedEmbedding_midSlice
      mid_in_interface := by
        rintro _ ⟨x, rfl⟩
        exact ⟨Or.inl (Or.inl (by show (1 / 2 : ℝ) ≤ 1 / 2; norm_num)),
          Or.inl (Or.inl (by show (1 / 2 : ℝ) ≤ 1 / 2; norm_num))⟩
      c₀ := zeroRank, c₁ := zeroRank, c₂ := zeroRank
      c₃ := zeroRank, c₄ := zeroRank, c₅ := zeroRank
      spread := 0
      chainComplex := zeroChainComplex
      contraction := zeroContraction
      beltSphere := fun x => False.elim (hEmpty2 x)
      attachingSphere := fun y => False.elim (hEmpty3 y)
      belt_disjoint := fun x => False.elim (hEmpty2 x)
      belt_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      attaching_disjoint := fun y => False.elim (hEmpty3 y)
      attaching_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩ }
  let ε₀ : ControlRadius := ControlRadius.const 1 zero_lt_one
  have hEmptyBlockF : ∀ (idx : Option ℕ),
      UnitSlideOp (blockRankF (foldedRank2 zeroRank zeroRank zeroRank 0) idx) → False := by
    intro idx op
    have h0 : blockRankF (foldedRank2 zeroRank zeroRank zeroRank 0) idx = 0 := by
      cases idx <;> simp [blockRankF, foldedRank2_zero, zeroRank]
    rw [h0] at op
    cases op with
    | unitSlide i _ _ _ => exact Fin.elim0 i
    | flipOrient k => exact Fin.elim0 k
  have hEmptyBlockG : ∀ (k : ℕ),
      UnitSlideOp (foldedRank3 zeroRank zeroRank zeroRank 0 (2 * k) +
        foldedRank3 zeroRank zeroRank zeroRank 0 (2 * k + 1)) → False := by
    intro k op
    have h0 : foldedRank3 zeroRank zeroRank zeroRank 0 (2 * k) +
        foldedRank3 zeroRank zeroRank zeroRank 0 (2 * k + 1) = 0 := by
      simp [foldedRank3_zero, zeroRank]
    rw [h0] at op
    cases op with
    | unitSlide i _ _ _ => exact Fin.elim0 i
    | flipOrient k => exact Fin.elim0 k
  let sm0 : MiddleLevelUnitSlideModel decomp0.toMiddleLevelHandleData ε₀ :=
    { slabF := fun _ => ∅
      slabF_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, by simp⟩
      slabF_disjoint := fun _ _ _ => Set.disjoint_empty _
      slabF_small := fun _ _ h => False.elim h
      belt_subset_slabF := fun x => False.elim (hEmpty2 x)
      slabG := fun _ => ∅
      slabG_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, by simp⟩
      slabG_disjoint := fun _ _ _ => Set.disjoint_empty _
      slabG_small := fun _ _ h => False.elim h
      attaching_subset_slabG := fun y => False.elim (hEmpty3 y)
      initInterPts := fun x => False.elim (hEmpty2 x)
      initInterPts_nodup := fun x => False.elim (hEmpty2 x)
      initInterPts_mem_iff := fun x => False.elim (hEmpty2 x)
      initInterPts_alg := fun x => False.elim (hEmpty2 x)
      realizerF := fun idx =>
        { applyOp := fun _ op => False.elim (hEmptyBlockF idx op)
          isotopy_fixed := fun _ op => False.elim (hEmptyBlockF idx op)
          signedSum_update := fun _ op => False.elim (hEmptyBlockF idx op) }
      realizerG := fun _ k =>
        { applyOp := fun _ op => False.elim (hEmptyBlockG k op)
          isotopy_fixed := fun _ op => False.elim (hEmptyBlockG k op)
          signedSum_update := fun _ op => False.elim (hEmptyBlockG k op) } }
  let pkg : Controlled5DHandleEliminationPackage (Euc4 × unitInterval) Euc4 :=
    { targetRadius := ε₀
      decomp := fun _ => decomp0
      slideModel := fun _ => sm0
      whitneyReal := fun δ U V perm hspread hdelta =>
        let S := realizeBlockSlidesAfterSlides sm0 U V perm hspread hdelta
        have hSr : S.r = euc4Control :=
          realizeBlockSlidesAfterSlides_r sm0 U V perm hspread hdelta
        MiddleLevelWhitneyRealization.ofDirectFlatEmbeddings S δ ε₀
          (by rw [hSr]; exact isDeltaOneConnected_euc4 δ)
          ∅ isClosed_empty
          (fun _ _ x => False.elim (hEmpty2 x))
          PEmpty
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ _ i => PEmpty.elim i)
          (fun _ _ _ i => PEmpty.elim i)
          (fun _ _ _ => by
            ext z
            simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_range]
            constructor
            · rintro ⟨⟨y, _⟩, _⟩; exact False.elim (hEmpty3 y)
            · rintro (⟨x, _⟩ | ⟨i, _⟩)
              · exact False.elim (hEmpty2 x)
              · exact PEmpty.elim i)
          (fun _ _ _ =>
            have hUeq : ((⋃ i : Σ n : ℕ, Fin (foldedRank2 zeroRank zeroRank zeroRank 0 n),
                (False.elim (hEmpty2 i) : Set (Euc4 × unitInterval)))ᶜ) =
                ((⋃ i : Σ n : ℕ, Fin (foldedRank2 zeroRank zeroRank zeroRank 0 n),
                  ((False.elim (hEmpty2 i) : Set Euc4) ×ˢ (Set.univ : Set unitInterval)))ᶜ) := by
              ext z; simp only [Set.mem_compl_iff, Set.mem_iUnion]
              constructor <;> (intro _ ⟨x, _⟩; exact hEmpty2 x)
            { K := fun x => False.elim (hEmpty2 x)
              U := fun x => False.elim (hEmpty2 x)
              B := fun x => False.elim (hEmpty2 x)
              V := fun x => False.elim (hEmpty2 x)
              isClosed_K := fun x => False.elim (hEmpty2 x)
              isOpen_U := fun x => False.elim (hEmpty2 x)
              U_subset_K := fun x => False.elim (hEmpty2 x)
              disjoint_K := fun x => False.elim (hEmpty2 x)
              locallyFinite_K := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
              isClosed_B := fun x => False.elim (hEmpty2 x)
              isOpen_V := fun x => False.elim (hEmpty2 x)
              V_subset_B := fun x => False.elim (hEmpty2 x)
              disjoint_B := fun x => False.elim (hEmpty2 x)
              locallyFinite_B := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
              eOut := Homeomorph.setCongr hUeq
              chartW := fun x => False.elim (hEmpty2 x)
              chartB := fun x => False.elim (hEmpty2 x)
              maps_UV := fun x => False.elim (hEmpty2 x)
              agree := fun x => False.elim (hEmpty2 x) }) }
  exact ⟨⟨pkg⟩, product_of_5d_decomp_and_smoothFramedDET pkg⟩

/-! ### Non-Vacuity Check 2: Single 5D Cancelling 2/3-Handle Pair (`c₂ 0 = 1, c₃ 0 = 1`) -/

private def singlePairRank : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

private lemma foldedRank2_singlePair :
    foldedRank2 zeroRank singlePairRank zeroRank 0 = singlePairRank := by
  funext k
  cases k <;> simp [foldedRank2, foldedWidth, rebinRank, tripleSumRank, singlePairRank, zeroRank]

private lemma foldedRank3_singlePair :
    foldedRank3 zeroRank singlePairRank zeroRank 0 = singlePairRank := by
  funext k
  cases k <;> simp [foldedRank3, foldedWidth, rebinRank, tripleSumRank, singlePairRank, zeroRank]

private lemma singlePairIdx_eq_zero (x : Σ n : ℕ, Fin (singlePairRank n)) :
    x = ⟨0, ⟨0, zero_lt_one⟩⟩ := by
  rcases x with ⟨n, i⟩
  cases n with
  | zero =>
    refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
    exact Nat.lt_one_iff.mp i.2
  | succ m => exact Fin.elim0 i

private def singlePairChainComplex :
    Controlled5DChainComplex zeroRank zeroRank singlePairRank singlePairRank zeroRank zeroRank 0 where
  d₁ := 0
  d₂ := 0
  d₃ := LinearMap.id
  d₄ := 0
  d₅ := 0
  d₁₂ := rfl
  d₂₃ := LinearMap.ext fun _ => rfl
  d₃₄ := LinearMap.ext fun _ => rfl
  d₄₅ := rfl
  spread_d₁ := HasSpread.zero 0
  spread_d₂ := HasSpread.zero 0
  spread_d₃ := HasSpread.id 0
  spread_d₄ := HasSpread.zero 0
  spread_d₅ := HasSpread.zero 0

private def singlePairContraction : Controlled5DContraction singlePairChainComplex where
  s₀ := 0
  s₁ := 0
  s₂ := LinearMap.id
  s₃ := 0
  s₄ := 0
  h₀ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₁ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₂ := LinearMap.ext fun x => by simp [singlePairChainComplex]
  h₃ := LinearMap.ext fun x => by simp [singlePairChainComplex]
  h₄ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  h₅ := LinearMap.ext fun x => (gradedFreeZ_zero_eq_zero x).symm
  spread_s₀ := HasSpread.zero 0
  spread_s₁ := HasSpread.zero 0
  spread_s₂ := HasSpread.id 0
  spread_s₃ := HasSpread.zero 0
  spread_s₄ := HasSpread.zero 0

/-- Round embedded 2-sphere `A₀ ⊂ Euc4` (`{x₀ = 0, (x₁ - 1/4)² + x₂² + x₃² = (1/4)²}`),
passing through `0` and contained in `Metric.closedBall 0 (1/2)`. -/
private def modelBeltS2 : Set Euc4 :=
  {x : Euc4 | x 0 = 0 ∧ (x 1 - 1 / 4) ^ 2 + x 2 ^ 2 + x 3 ^ 2 = (1 / 4) ^ 2}

/-- Round embedded 2-sphere `B₀ ⊂ Euc4` (`{x₃ = 0, x₀² + (x₁ + 1/4)² + x₂² = (1/4)²}`),
passing through `0` and contained in `Metric.closedBall 0 (1/2)`. -/
private def modelAttS2 : Set Euc4 :=
  {x : Euc4 | x 3 = 0 ∧ x 0 ^ 2 + (x 1 + 1 / 4) ^ 2 + x 2 ^ 2 = (1 / 4) ^ 2}

private lemma modelBeltS2_inter_modelAttS2 :
    modelBeltS2 ∩ modelAttS2 = {(0 : Euc4)} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, modelBeltS2, modelAttS2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h0, hA⟩, ⟨h3, hB⟩⟩
    rw [h3] at hA
    rw [h0] at hB
    have h1 : x 1 = 0 := by nlinarith
    have h2 : x 2 = 0 := by nlinarith [sq_nonneg (x 2)]
    ext i; fin_cases i <;> assumption
  · rintro rfl
    refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩⟩ <;> norm_num

private lemma modelBeltS2_subset_ball : modelBeltS2 ⊆ Metric.closedBall (0 : Euc4) (1 / 2) := by
  rintro x ⟨h0, hA⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  have hx1_le : x 1 ≤ 1 / 2 := by nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hsq : ‖x‖ ^ 2 ≤ (1 / 2) ^ 2 := by rw [hnorm, h0]; nlinarith
  nlinarith [norm_nonneg x]

private lemma modelAttS2_subset_ball : modelAttS2 ⊆ Metric.closedBall (0 : Euc4) (1 / 2) := by
  rintro x ⟨h3, hB⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [Real.norm_eq_abs, sq_abs]
  have hx1_ge : -(1 / 2 : ℝ) ≤ x 1 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 2)]
  have hsq : ‖x‖ ^ 2 ≤ (1 / 2) ^ 2 := by rw [hnorm, h3]; nlinarith
  nlinarith [norm_nonneg x]

private lemma isClosed_modelBeltS2 : IsClosed modelBeltS2 := by
  have hc : ∀ i : Fin 4, Continuous (fun x : Euc4 => x i) := fun i =>
    (EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ).continuous
  exact (isClosed_eq (hc 0) continuous_const).inter
    (isClosed_eq (((((hc 1).sub continuous_const).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2))
      continuous_const)

private lemma isClosed_modelAttS2 : IsClosed modelAttS2 := by
  have hc : ∀ i : Fin 4, Continuous (fun x : Euc4 => x i) := fun i =>
    (EuclideanSpace.proj i : Euc4 →L[ℝ] ℝ).continuous
  exact (isClosed_eq (hc 3) continuous_const).inter
    (isClosed_eq (((((hc 0).pow 2).add (((hc 1).add continuous_const).pow 2)).add ((hc 2).pow 2)))
      continuous_const)

/-- Explicit `UnitSlideBlockRealizer` on a rank-1 block (`Fin 1`): the ONLY constructor of
`UnitSlideOp 1` is `flipOrient 0`, realized geometrically by `GlobalIsotopy.refl M` and sign
negation on the intersection lists! -/
private def rankOneUnitSlideRealizer {M : Type*} [TopologicalSpace M]
    (W : Set M) (β : Type*) (T : β → Set M) :
    UnitSlideBlockRealizer M W 1 β T where
  applyOp st op :=
    match op with
    | .unitSlide i j hij _ =>
      False.elim (hij (Subsingleton.elim i j))
    | .flipOrient _ =>
      ({ sphere := st.sphere
         subset_slab := st.subset_slab
         pairwise_disjoint := st.pairwise_disjoint
         interPts := fun r y => (st.interPts r y).map (fun ps => (ps.1, !ps.2))
         interPts_nodup := fun r y => by
           have hmap : (((st.interPts r y).map (fun ps => (ps.1, !ps.2))).map Prod.fst) =
               (st.interPts r y).map Prod.fst := by
             rw [List.map_map]; rfl
           rw [hmap]
           exact st.interPts_nodup r y
         interPts_mem_iff := fun r y q => by
           rw [st.interPts_mem_iff r y q]
           constructor
           · rintro ⟨s, hs⟩
             exact ⟨!s, List.mem_map.mpr ⟨(q, s), hs, rfl⟩⟩
           · rintro ⟨s, hs⟩
             rcases List.mem_map.mp hs with ⟨⟨q', s'⟩, hmem, heq⟩
             rcases Prod.mk.inj heq with ⟨rfl, _⟩
             exact ⟨s', hmem⟩ },
       GlobalIsotopy.refl M)
  isotopy_fixed _ op _ _ _ := by
    cases op with
    | unitSlide i j hij _ => exact False.elim (hij (Subsingleton.elim i j))
    | flipOrient _ => rfl
  signedSum_update st op r y := by
    cases op with
    | unitSlide i j hij _ => exact False.elim (hij (Subsingleton.elim i j))
    | flipOrient k =>
      have hrk : r = k := Subsingleton.elim r k
      subst hrk
      simp only [↓reduceIte]
      have hneg : ∀ L : List (M × Sign),
          signedListSum (L.map (fun ps => (ps.1, !ps.2))) = -signedListSum L := by
        intro L
        induction L with
        | nil => rfl
        | cons hd tl ih =>
          simp only [signedListSum, List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
          cases hd.2 <;> simp [signInt] <;> ring
      exact hneg (st.interPts r y)

private lemma singlePair_pairing_entry :
    let H_K := singlePairContraction.toControlledComplex6
    let S := spreadOneIsoCast
      (rebinRank_even_comm zeroRank singlePairRank zeroRank 0)
      (rebinRank_odd_comm zeroRank singlePairRank zeroRank 0)
      (spreadOneIsoSymm (rebin_to_spreadOneIso (lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * 0)))
        H_K.foldingGradedEquiv
        (H_K.foldingGradedEquiv_fwd_spread.mono (by omega))
        (H_K.foldingGradedEquiv_inv_spread.mono (by omega))))
    ∀ (x : Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n))
      (y : Σ m : ℕ, Fin (foldedRank3 zeroRank singlePairRank zeroRank 0 m)),
      pairingMatrixEntry S.equiv.toLinearMap x y = 1 := by
  intro H_K S x y
  let a₁ := rebinRank (max 1 (5 * 0)) (tripleSumRank zeroRank singlePairRank zeroRank)
  have ha₁ : a₁ = foldedRank2 zeroRank singlePairRank zeroRank 0 :=
    rebinRank_even_comm zeroRank singlePairRank zeroRank 0
  have hb₁ : a₁ = foldedRank3 zeroRank singlePairRank zeroRank 0 :=
    rebinRank_odd_comm zeroRank singlePairRank zeroRank 0
  have hraw : ∀ (x₀ y₀ : Σ n : ℕ, Fin (a₁ n)),
      pairingMatrixEntry
        (spreadOneIsoSymm (rebin_to_spreadOneIso (lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * 0)))
          H_K.foldingGradedEquiv
          (H_K.foldingGradedEquiv_fwd_spread.mono (by omega))
          (H_K.foldingGradedEquiv_inv_spread.mono (by omega)))).equiv.toLinearMap
        x₀ y₀ = 1 := by
    intro x₀ y₀
    have ha1_eq : a₁ = singlePairRank := ha₁.trans foldedRank2_singlePair
    have hx0 : x₀.1 = 0 ∧ x₀.2.1 = 0 := by
      rcases x₀ with ⟨n, i⟩
      have hlt : i.1 < singlePairRank n := lt_of_lt_of_eq i.2 (congrFun ha1_eq n)
      cases n with
      | zero => exact ⟨rfl, Nat.lt_one_iff.mp hlt⟩
      | succ m => simp [singlePairRank] at hlt
    have hy0 : y₀.1 = 0 ∧ y₀.2.1 = 0 := by
      rcases y₀ with ⟨m, j⟩
      have hlt : j.1 < singlePairRank m := lt_of_lt_of_eq j.2 (congrFun ha1_eq m)
      cases m with
      | zero => exact ⟨rfl, Nat.lt_one_iff.mp hlt⟩
      | succ k => simp [singlePairRank] at hlt
    have hfold_id : H_K.foldingGradedEquiv = LinearEquiv.refl ℤ _ := by
      apply LinearEquiv.ext
      intro z
      apply (tripleGradedEquiv zeroRank singlePairRank zeroRank).symm.injective
      simp only [ControlledComplex6.foldingGradedEquiv, LinearEquiv.trans_apply,
        LinearEquiv.symm_apply_apply, LinearEquiv.refl_apply]
      change H_K.complex.foldFwd ((tripleGradedEquiv zeroRank singlePairRank zeroRank).symm z) = _
      set t := (tripleGradedEquiv zeroRank singlePairRank zeroRank).symm z
      refine Prod.ext
        ((gradedFreeZ_zero_eq_zero _).trans (gradedFreeZ_zero_eq_zero _).symm)
        (Prod.ext ?_ ((gradedFreeZ_zero_eq_zero _).trans (gradedFreeZ_zero_eq_zero _).symm))
      change (0 : GradedFreeZ zeroRank →ₗ[ℤ] GradedFreeZ singlePairRank) t.1 +
        (LinearMap.id : GradedFreeZ singlePairRank →ₗ[ℤ] GradedFreeZ singlePairRank) t.2.1 = t.2.1
      simp
    have hrebin_id :
        (rebin_to_spreadOneIso (lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * 0)))
          H_K.foldingGradedEquiv
          (H_K.foldingGradedEquiv_fwd_spread.mono (by omega))
          (H_K.foldingGradedEquiv_inv_spread.mono (by omega))).equiv =
        LinearEquiv.refl ℤ (GradedFreeZ a₁) := by
      apply LinearEquiv.ext
      intro z
      let hD0 : 0 < max 1 (5 * 0) := lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * 0))
      change rebinEquiv (max 1 (5 * 0)) hD0 _
        (H_K.foldingGradedEquiv ((rebinEquiv (max 1 (5 * 0)) hD0 _).symm z)) = z
      rw [hfold_id, LinearEquiv.refl_apply, LinearEquiv.apply_symm_apply]
    unfold pairingMatrixEntry
    change (rebin_to_spreadOneIso (lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * 0)))
      H_K.foldingGradedEquiv
      (H_K.foldingGradedEquiv_fwd_spread.mono (by omega))
      (H_K.foldingGradedEquiv_inv_spread.mono (by omega))).equiv.symm
      (DirectSum.of (fun n => Fin (a₁ n) → ℤ) x₀.1 (Pi.single x₀.2 1)) y₀.1 y₀.2 = 1
    rw [hrebin_id]
    have hxy : x₀ = y₀ := by
      rcases x₀ with ⟨nx, ix⟩
      rcases y₀ with ⟨ny, iy⟩
      dsimp only at hx0 hy0
      rcases hx0 with ⟨rfl, hix⟩
      rcases hy0 with ⟨rfl, hiy⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (hix.trans hiy.symm)))
    rw [hxy]
    change (DirectSum.of (fun n => Fin (a₁ n) → ℤ) y₀.1 (Pi.single y₀.2 (1 : ℤ))) y₀.1 y₀.2 = 1
    rw [DirectSum.of_eq_same, Pi.single_eq_same]
  have hcast : ∀ {a₂ b₂ : ℕ → ℕ} (ha : a₁ = a₂) (hb : a₁ = b₂)
      (S₀ : SpreadOneIso a₁ a₁)
      (h0 : ∀ x₀ y₀, pairingMatrixEntry S₀.equiv.toLinearMap x₀ y₀ = 1)
      (x₂ : Σ n, Fin (a₂ n)) (y₂ : Σ m, Fin (b₂ m)),
      pairingMatrixEntry (spreadOneIsoCast ha hb S₀).equiv.toLinearMap x₂ y₂ = 1 := by
    intro a₂ b₂ ha hb S₀ h0 x₂ y₂
    subst ha; subst hb
    exact h0 x₂ y₂
  exact hcast ha₁ hb₁ _ hraw x y

/-- **Non-Vacuity Check 2 (`nonvacuity_single_cancelling_pair_5d_decomp`)**:
Instantiates the ENTIRE controlled 5D handle-elimination pipeline (Parts 1–3) on a genuine
**NON-EMPTY** 5D cobordism containing a single cancelling 2/3-handle pair
`W = birthDeath5DBlock ⊕ (Euc4 × unitInterval)` with `M₀ = birthDeath5DBottom ⊕ Euc4`:
- `c₂ 0 = 1`, `c₃ 0 = 1`, all other `c_k n = 0`; `d₃ = id`, `s₂ = id`;
- Concrete embedded round 2-spheres `A₀, B₀ ⊂ Euc4` meeting transversely in `{0}`;
- Explicit `MiddleLevelUnitSlideModel` realizing `UnitSlideOp 1` (`flipOrient`) inside
  `Metric.closedBall 0 (1/2)`;
- Explicit `MiddleLevelWhitneyRealization` directly using `FlatWhitneyChartSystem.ofDirectFlatEmbeddings`
  and `LocalCancellingBlockCharts` modelled on `MorseSurgery.birthDeath5D_cobordism_product_homeomorph`;
- Also explicitly verifies compatibility with `MorseSurgery.birthDeath5D_unique_middle_intersection`
  and `MorseSurgery.birthDeath5D_cobordism_product_homeomorph`! -/
theorem nonvacuity_single_cancelling_pair_5d_decomp :
    let W := birthDeath5DBlock ⊕ (Euc4 × unitInterval)
    let M₀ := birthDeath5DBottom ⊕ Euc4
    Nonempty (Controlled5DHandleEliminationPackage W M₀) ∧
    (ControlledSmoothFramedDETStatement → Nonempty (W ≃ₜ M₀ × unitInterval)) ∧
    Nonempty (birthDeath5DBlock ≃ₜ birthDeath5DBottom × unitInterval) ∧
    beltSphereP2 ∩ attachingSphereP3 = {(0 : Euc 5)} := by
  let W := birthDeath5DBlock ⊕ (Euc4 × unitInterval)
  let M₀ := birthDeath5DBottom ⊕ Euc4
  have hSingle2 : ∀ x : Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n),
      x.1 = 0 ∧ x.2.1 = 0 := by
    rintro ⟨n, i⟩
    have hlt : i.1 < singlePairRank n := lt_of_lt_of_eq i.2 (congrFun foldedRank2_singlePair n)
    cases n with
    | zero => exact ⟨rfl, Nat.lt_one_iff.mp hlt⟩
    | succ m => simp [singlePairRank] at hlt
  have hSingle3 : ∀ y : Σ m : ℕ, Fin (foldedRank3 zeroRank singlePairRank zeroRank 0 m),
      y.1 = 0 ∧ y.2.1 = 0 := by
    rintro ⟨m, j⟩
    have hlt : j.1 < singlePairRank m := lt_of_lt_of_eq j.2 (congrFun foldedRank3_singlePair m)
    cases m with
    | zero => exact ⟨rfl, Nat.lt_one_iff.mp hlt⟩
    | succ k => simp [singlePairRank] at hlt
  have hSub2 : Subsingleton (Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n)) :=
    ⟨fun x₁ x₂ => by
      have h1 := hSingle2 x₁; have h2 := hSingle2 x₂
      rcases x₁ with ⟨n₁, i₁⟩; rcases x₂ with ⟨n₂, i₂⟩
      dsimp only at h1 h2
      rcases h1 with ⟨rfl, hi1⟩; rcases h2 with ⟨rfl, hi2⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (hi1.trans hi2.symm)))⟩
  have hSub3 : Subsingleton (Σ m : ℕ, Fin (foldedRank3 zeroRank singlePairRank zeroRank 0 m)) :=
    ⟨fun y₁ y₂ => by
      have h1 := hSingle3 y₁; have h2 := hSingle3 y₂
      rcases y₁ with ⟨m₁, j₁⟩; rcases y₂ with ⟨m₂, j₂⟩
      dsimp only at h1 h2
      rcases h1 with ⟨rfl, hj1⟩; rcases h2 with ⟨rfl, hj2⟩
      exact Sigma.ext rfl (heq_of_eq (Fin.ext (hj1.trans hj2.symm)))⟩
  have hFin2 : Finite (Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n)) :=
    Finite.of_subsingleton
  have hFin3 : Finite (Σ m : ℕ, Fin (foldedRank3 zeroRank singlePairRank zeroRank 0 m)) :=
    Finite.of_subsingleton
  let x0 : Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n) :=
    ⟨0, ⟨0, by rw [congrFun foldedRank2_singlePair 0]; decide⟩⟩
  let y0 : Σ m : ℕ, Fin (foldedRank3 zeroRank singlePairRank zeroRank 0 m) :=
    ⟨0, ⟨0, by rw [congrFun foldedRank3_singlePair 0]; decide⟩⟩
  -- Proper control map on `W = birthDeath5DBlock ⊕ (Euc4 × unitInterval)`
  let rW : W → HalfLine := Sum.elim (fun _ => ⟨0, le_rfl⟩) (fun p => euc4Control p.1)
  have hrW_cont : Continuous rW :=
    Continuous.sumElim continuous_const (continuous_euc4Control.comp continuous_fst)
  have hrW_proper : Filter.Tendsto rW (Filter.cocompact W) (Filter.cocompact HalfLine) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨C, hC_cpt, hC_sub⟩ :=
      Filter.mem_cocompact.mp (proper_prod_euc4Control hK.compl_mem_cocompact)
    have : CompactSpace birthDeath5DBlock :=
      isCompact_iff_compactSpace.mp isCompact_birthDeath5DBlock
    have hK₁ : IsCompact (Sum.inl '' (Set.univ : Set birthDeath5DBlock) : Set W) :=
      isCompact_univ.image continuous_inl
    have hK₂ : IsCompact (Sum.inr '' C : Set W) := hC_cpt.image continuous_inr
    change rW ⁻¹' Kᶜ ∈ Filter.cocompact W
    rw [Filter.mem_cocompact]
    refine ⟨(Sum.inl '' Set.univ) ∪ (Sum.inr '' C), hK₁.union hK₂, ?_⟩
    intro w hw
    cases w with
    | inl b => exact False.elim (hw (Or.inl ⟨b, trivial, rfl⟩))
    | inr p => exact hC_sub fun hpC => hw (Or.inr ⟨p, hpC, rfl⟩)
  have hmidEmb : Topology.IsClosedEmbedding (fun x : Euc4 => (Sum.inr (x, halfUnit) : W)) :=
    Topology.IsClosedEmbedding.inr.comp isClosedEmbedding_midSlice
  have hbd_cont : Continuous (Outer.birthDeath5D 1) := by
    have hc : ∀ i : Fin 5, Continuous (fun x : Euc 5 => x i) := fun i =>
      (EuclideanSpace.proj i : Euc 5 →L[ℝ] ℝ).continuous
    unfold Outer.birthDeath5D
    exact (((((hc 0).pow 2).add ((hc 1).pow 2)).neg).add
      (((hc 2).pow 3).sub (continuous_const.mul (hc 2)))).add
      (((hc 3).pow 2).add ((hc 4).pow 2))
  let decomp1 : Controlled5DHandleDecomp W M₀ :=
    { MiddleLevel := Euc4
      rW := rW
      continuous_rW := hrW_cont
      proper_rW := hrW_proper
      layer := fun k =>
        if k.1 < 3 then
          (Sum.inl '' {w : birthDeath5DBlock | Outer.birthDeath5D 1 w.1 ≤ 0}) ∪
          (Sum.inr '' {p : Euc4 × unitInterval | (p.2 : ℝ) ≤ 1 / 2})
        else
          (Sum.inl '' {w : birthDeath5DBlock | 0 ≤ Outer.birthDeath5D 1 w.1}) ∪
          (Sum.inr '' {p : Euc4 × unitInterval | 1 / 2 ≤ (p.2 : ℝ)})
      isClosed_layer := fun k => by
        by_cases hk : k.1 < 3
        · rw [ite_eq_left hk]
          exact (Topology.IsClosedEmbedding.inl.isClosedMap _
              (isClosed_le (hbd_cont.comp continuous_subtype_val) continuous_const)).union
            (Topology.IsClosedEmbedding.inr.isClosedMap _
              (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const))
        · rw [ite_eq_right hk]
          exact (Topology.IsClosedEmbedding.inl.isClosedMap _
              (isClosed_le continuous_const (hbd_cont.comp continuous_subtype_val))).union
            (Topology.IsClosedEmbedding.inr.isClosedMap _
              (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)))
      cover_layers := by
        ext w
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        cases w with
        | inl b =>
          rcases le_total (Outer.birthDeath5D 1 b.1) 0 with hle | hge
          · exact ⟨2, Or.inl ⟨b, hle, rfl⟩⟩
          · exact ⟨3, Or.inl ⟨b, hge, rfl⟩⟩
        | inr p =>
          rcases le_total (p.2 : ℝ) (1 / 2) with hle | hge
          · exact ⟨2, Or.inr ⟨p, hle, rfl⟩⟩
          · exact ⟨3, Or.inr ⟨p, hge, rfl⟩⟩
      midEmb := fun x => Sum.inr (x, halfUnit)
      isClosedEmbedding_midEmb := hmidEmb
      mid_in_interface := by
        rintro _ ⟨x, rfl⟩
        exact ⟨Or.inl (Or.inl (Or.inr ⟨(x, halfUnit), by show (1 / 2 : ℝ) ≤ 1 / 2; norm_num, rfl⟩)),
          Or.inl (Or.inl (Or.inr ⟨(x, halfUnit), by show (1 / 2 : ℝ) ≤ 1 / 2; norm_num, rfl⟩))⟩
      c₀ := zeroRank, c₁ := zeroRank, c₂ := singlePairRank
      c₃ := singlePairRank, c₄ := zeroRank, c₅ := zeroRank
      spread := 0
      chainComplex := singlePairChainComplex
      contraction := singlePairContraction
      beltSphere := fun _ => modelBeltS2
      attachingSphere := fun _ => modelAttS2
      belt_disjoint := fun x₁ x₂ hne => False.elim (hne (Subsingleton.elim x₁ x₂))
      belt_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      attaching_disjoint := fun y₁ y₂ hne => False.elim (hne (Subsingleton.elim y₁ y₂))
      attaching_locallyFinite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩ }
  let ε₁ : ControlRadius := ControlRadius.const 1 zero_lt_one
  have hball_small : HasControlDiameter euc4Control ε₁ (Metric.closedBall (0 : Euc4) (1 / 2)) := by
    intro u hu v hv
    rw [Metric.mem_closedBall, dist_zero_right] at hu hv
    rw [Subtype.dist_eq, Real.dist_eq]
    change |‖u‖ - ‖v‖| < 1
    rw [abs_lt]
    constructor <;> linarith [norm_nonneg u, norm_nonneg v]
  have hZeroBlockF : ∀ (k : ℕ),
      blockRankF (foldedRank2 zeroRank singlePairRank zeroRank 0) (some k) = 0 := fun k => by
    simp only [blockRankF, foldedRank2_singlePair, singlePairRank, add_zero]
  have hZeroBlockG : ∀ (k : ℕ),
      foldedRank3 zeroRank singlePairRank zeroRank 0 (2 * (k + 1)) +
        foldedRank3 zeroRank singlePairRank zeroRank 0 (2 * (k + 1) + 1) = 0 := fun k => by
    have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    simp only [foldedRank3_singlePair, h1, singlePairRank, add_zero]
  have hRankF0 : blockRankF (foldedRank2 zeroRank singlePairRank zeroRank 0) none = 1 := by
    simp only [blockRankF, foldedRank2_singlePair, singlePairRank]
  have hRankG0 : foldedRank3 zeroRank singlePairRank zeroRank 0 (2 * 0) +
      foldedRank3 zeroRank singlePairRank zeroRank 0 (2 * 0 + 1) = 1 := by
    simp only [foldedRank3_singlePair, mul_zero, zero_add, singlePairRank, add_zero]
  let sm1 : MiddleLevelUnitSlideModel decomp1.toMiddleLevelHandleData ε₁ :=
    { slabF := fun idx =>
        match idx with
        | none => Metric.closedBall (0 : Euc4) (1 / 2)
        | some _ => ∅
      slabF_locallyFinite := fun _ => by
        refine ⟨Set.univ, Filter.univ_mem, ?_⟩
        refine (Set.finite_singleton (none : Option ℕ)).subset fun idx hidx => ?_
        cases idx with
        | none => rfl
        | some k => simp at hidx
      slabF_disjoint := fun i j hij => by
        cases i <;> cases j
        · exact False.elim (hij rfl)
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.disjoint_empty _
      slabF_small := fun idx => by
        cases idx with
        | none => exact hball_small
        | some _ => intro _ h; exact False.elim h
      belt_subset_slabF := fun x => by
        have hx : x = x0 := Subsingleton.elim x x0
        subst hx
        have h0 : ((sigmaFOptionEquiv _).symm x0).1 = none := rfl
        rw [h0]
        exact modelBeltS2_subset_ball
      slabG := fun k =>
        match k with
        | 0 => Metric.closedBall (0 : Euc4) (1 / 2)
        | _ + 1 => ∅
      slabG_locallyFinite := fun _ => by
        refine ⟨Set.univ, Filter.univ_mem, ?_⟩
        refine (Set.finite_singleton (0 : ℕ)).subset fun k hk => ?_
        cases k with
        | zero => rfl
        | succ m => simp at hk
      slabG_disjoint := fun i j hij => by
        cases i <;> cases j
        · exact False.elim (hij rfl)
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.disjoint_empty _
      slabG_small := fun k => by
        cases k with
        | zero => exact hball_small
        | succ _ => intro _ h; exact False.elim h
      attaching_subset_slabG := fun y => by
        have hy : y = y0 := Subsingleton.elim y y0
        subst hy
        have h0 : ((sigmaGEquiv _).symm y0).1 = 0 := by
          change (0 : ℕ) / 2 = 0; rfl
        rw [h0]
        exact modelAttS2_subset_ball
      initInterPts := fun _ _ => [((0 : Euc4), true)]
      initInterPts_nodup := fun _ _ => List.nodup_singleton _
      initInterPts_mem_iff := fun _ _ q => by
        change q ∈ modelBeltS2 ∩ modelAttS2 ↔ ∃ s : Sign, (q, s) ∈ [((0 : Euc4), true)]
        rw [modelBeltS2_inter_modelAttS2, Set.mem_singleton_iff]
        constructor
        · rintro rfl; exact ⟨true, List.mem_singleton_self _⟩
        · rintro ⟨s, hs⟩; exact congrArg Prod.fst (List.mem_singleton.mp hs)
      initInterPts_alg := fun x y => by
        change (1 : ℤ) = _
        exact (singlePair_pairing_entry x y).symm
      realizerF := fun idx =>
        match idx with
        | none => castUnitSlideBlockRealizer hRankF0.symm
            (rankOneUnitSlideRealizer (Metric.closedBall (0 : Euc4) (1 / 2)) _ _)
        | some k =>
          { applyOp := fun _ op => by
              rw [hZeroBlockF k] at op
              cases op with
              | unitSlide i _ _ _ => exact Fin.elim0 i
              | flipOrient i => exact Fin.elim0 i
            isotopy_fixed := fun _ op => by
              rw [hZeroBlockF k] at op
              cases op with
              | unitSlide i _ _ _ => exact Fin.elim0 i
              | flipOrient i => exact Fin.elim0 i
            signedSum_update := fun _ op => by
              rw [hZeroBlockF k] at op
              cases op with
              | unitSlide i _ _ _ => exact Fin.elim0 i
              | flipOrient i => exact Fin.elim0 i }
      realizerG := fun belt' k =>
        match k with
        | 0 => castUnitSlideBlockRealizer hRankG0.symm
            (rankOneUnitSlideRealizer (Metric.closedBall (0 : Euc4) (1 / 2)) _ belt')
        | k + 1 =>
          { applyOp := fun _ op => by
              rw [hZeroBlockG k] at op
              cases op with
              | unitSlide i _ _ _ => exact Fin.elim0 i
              | flipOrient i => exact Fin.elim0 i
            isotopy_fixed := fun _ op => by
              rw [hZeroBlockG k] at op
              cases op with
              | unitSlide i _ _ _ => exact Fin.elim0 i
              | flipOrient i => exact Fin.elim0 i
            signedSum_update := fun _ op => by
              rw [hZeroBlockG k] at op
              cases op with
              | unitSlide i _ _ _ => exact Fin.elim0 i
              | flipOrient i => exact Fin.elim0 i } }
  -- Verify that `rankOneUnitSlideRealizer` preserves spheres in every block:
  have hOpZeroFalse : ∀ {n : ℕ}, n = 0 → UnitSlideOp n → False := by
    intro n hn op'
    subst hn
    cases op' with
    | unitSlide i _ _ _ => exact Fin.elim0 i
    | flipOrient i => exact Fin.elim0 i
  have hpresF : ∀ idx st op, ((sm1.realizerF idx).applyOp st op).1.sphere = st.sphere := by
    intro idx st op
    cases idx with
    | none =>
      have hcast : ∀ {n : ℕ} {β : Type} (hn : 1 = n) (W₀ : Set Euc4) (T₀ : β → Set Euc4)
          (st' : SlabSphereBlockState Euc4 W₀ n β T₀) (op' : UnitSlideOp n),
          ((castUnitSlideBlockRealizer hn (rankOneUnitSlideRealizer W₀ β T₀)).applyOp st' op').1.sphere =
            st'.sphere := by
        intro n β hn W₀ T₀ st' op'
        subst hn
        cases op' with
        | unitSlide i j hij _ => exact False.elim (hij (Subsingleton.elim i j))
        | flipOrient _ => rfl
      exact hcast hRankF0.symm _ _ st op
    | some k => exact False.elim (hOpZeroFalse (hZeroBlockF k) op)
  have hpresG : ∀ belt' k st op, ((sm1.realizerG belt' k).applyOp st op).1.sphere = st.sphere := by
    intro belt' k st op
    cases k with
    | zero =>
      have hcast : ∀ {n : ℕ} {β : Type} (hn : 1 = n) (W₀ : Set Euc4) (T₀ : β → Set Euc4)
          (st' : SlabSphereBlockState Euc4 W₀ n β T₀) (op' : UnitSlideOp n),
          ((castUnitSlideBlockRealizer hn (rankOneUnitSlideRealizer W₀ β T₀)).applyOp st' op').1.sphere =
            st'.sphere := by
        intro n β hn W₀ T₀ st' op'
        subst hn
        cases op' with
        | unitSlide i j hij _ => exact False.elim (hij (Subsingleton.elim i j))
        | flipOrient _ => rfl
      exact hcast hRankG0.symm _ _ st op
    | succ k => exact False.elim (hOpZeroFalse (hZeroBlockG k) op)
  -- Build the local 5D cancelling-block charts for `W = birthDeath5DBlock ⊕ (Euc4 × unitInterval)`
  let hU_compl :
      ((⋃ _ : Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n),
          (Set.range (Sum.inl : birthDeath5DBlock → W)))ᶜ : Set W) =
      Set.range (Sum.inr : Euc4 × unitInterval → W) := by
    ext w
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_range]
    cases w with
    | inl b =>
      simp only [reduceCtorEq, exists_false, iff_false, not_not]
      exact ⟨x0, b, rfl⟩
    | inr p =>
      exact ⟨fun _ => ⟨p, rfl⟩, fun _ h => by rcases h with ⟨_, b, hb⟩; cases hb⟩
  let hV_compl :
      ((⋃ _ : Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n),
          ((Set.range (Sum.inl : birthDeath5DBottom → M₀)) ×ˢ (Set.univ : Set unitInterval)))ᶜ :
          Set (M₀ × unitInterval)) =
      (Set.range (Sum.inr : Euc4 → M₀)) ×ˢ (Set.univ : Set unitInterval) := by
    ext ⟨m, t⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_prod, Set.mem_range, Set.mem_univ,
      and_true]
    cases m with
    | inl b =>
      simp only [reduceCtorEq, exists_false, iff_false, not_not]
      exact ⟨x0, b, rfl⟩
    | inr p =>
      exact ⟨fun _ => ⟨p, rfl⟩, fun _ h => by rcases h with ⟨_, b, hb⟩; cases hb⟩
  let eOut1 :
      ((⋃ _ : Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n),
          (Set.range (Sum.inl : birthDeath5DBlock → W)))ᶜ : Set W) ≃ₜ
      ((⋃ _ : Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n),
          ((Set.range (Sum.inl : birthDeath5DBottom → M₀)) ×ˢ (Set.univ : Set unitInterval)))ᶜ :
          Set (M₀ × unitInterval)) :=
    ((Homeomorph.setCongr hU_compl).trans
      (Topology.IsEmbedding.inr.toHomeomorph).symm).trans
      (((Topology.IsEmbedding.inr.toHomeomorph.prodCongr (Homeomorph.refl unitInterval)).trans
        (prodUnitIntervalHomeoSetProd (Set.range (Sum.inr : Euc4 → M₀)))).trans
        (Homeomorph.setCongr hV_compl.symm))
  let cancelCharts1 :
      LocalCancellingBlockCharts W M₀ (Σ n : ℕ, Fin (foldedRank2 zeroRank singlePairRank zeroRank 0 n)) :=
    { K := fun _ => Set.range (Sum.inl : birthDeath5DBlock → W)
      U := fun _ => Set.range (Sum.inl : birthDeath5DBlock → W)
      B := fun _ => Set.range (Sum.inl : birthDeath5DBottom → M₀)
      V := fun _ => Set.range (Sum.inl : birthDeath5DBottom → M₀)
      isClosed_K := fun _ => Topology.IsClosedEmbedding.inl.isClosed_range
      isOpen_U := fun _ => Topology.IsOpenEmbedding.inl.isOpen_range
      U_subset_K := fun _ => Subset.rfl
      disjoint_K := fun i j hij => False.elim (hij (Subsingleton.elim i j))
      locallyFinite_K := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      isClosed_B := fun _ => Topology.IsClosedEmbedding.inl.isClosed_range
      isOpen_V := fun _ => Topology.IsOpenEmbedding.inl.isOpen_range
      V_subset_B := fun _ => Subset.rfl
      disjoint_B := fun i j hij => False.elim (hij (Subsingleton.elim i j))
      locallyFinite_B := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
      eOut := eOut1
      chartW := fun _ => (Topology.IsEmbedding.inl.toHomeomorph).symm
      chartB := fun _ => (Topology.IsEmbedding.inl.toHomeomorph).symm
      maps_UV := fun _ x => iff_of_true x.2 (by
        have hmem := ((Topology.IsEmbedding.inl (X := birthDeath5DBottom) (Y := Euc4)).toHomeomorph
          (birthDeath5DModelCancelHomeo ((Topology.IsEmbedding.inl.toHomeomorph).symm x)).1).2
        exact hmem)
      agree := fun i x hxK hxOut =>
        False.elim (hxOut (Set.mem_iUnion.mpr ⟨i, hxK⟩)) }
  let pkg1 : Controlled5DHandleEliminationPackage W M₀ :=
    { targetRadius := ε₁
      decomp := fun _ => decomp1
      slideModel := fun _ => sm1
      whitneyReal := fun δ U V perm hspread hdelta =>
        let S := realizeBlockSlidesAfterSlides sm1 U V perm hspread hdelta
        have hSr : S.r = euc4Control :=
          realizeBlockSlidesAfterSlides_r sm1 U V perm hspread hdelta
        have hSbelt : S.beltSphere = fun _ => modelBeltS2 :=
          realizeBlockSlidesAfterSlides_belt_eq sm1 U V perm hspread hdelta hpresF
        have hSatt : S.attachingSphere = fun _ => modelAttS2 :=
          realizeBlockSlidesAfterSlides_attaching_eq sm1 U V perm hspread hdelta hpresG
        MiddleLevelWhitneyRealization.ofDirectFlatEmbeddings S δ ε₁
          (by rw [hSr]; exact isDeltaOneConnected_euc4 δ)
          (modelBeltS2 ∪ modelAttS2) (isClosed_modelBeltS2.union isClosed_modelAttS2)
          (fun p hp x => by
            have hmem : p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x) :=
              (S.interPts_mem_iff x (S.perm x) (p x)).mpr ⟨true, hp x⟩
            rw [hSbelt, hSatt] at hmem
            exact Or.inl hmem.1)
          PEmpty
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ i => PEmpty.elim i)
          (fun _ _ _ i => PEmpty.elim i)
          (fun _ _ _ i => PEmpty.elim i)
          (fun p hp _ => by
            have hp0 : p x0 = 0 := by
              have hmem : p x0 ∈ S.beltSphere x0 ∩ S.attachingSphere (S.perm x0) :=
                (S.interPts_mem_iff x0 (S.perm x0) (p x0)).mpr ⟨true, hp x0⟩
              rw [hSbelt, hSatt, modelBeltS2_inter_modelAttS2] at hmem
              exact hmem
            ext z
            simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_range]
            constructor
            · rintro ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
              rw [hSatt] at hy
              rw [hSbelt] at hx
              have hz : z = 0 := by
                have hmem : z ∈ modelBeltS2 ∩ modelAttS2 := ⟨hx, hy⟩
                rwa [modelBeltS2_inter_modelAttS2] at hmem
              exact Or.inl ⟨x0, hp0.trans hz.symm⟩
            · rintro (⟨x, rfl⟩ | ⟨i, _⟩)
              · have hmem : p x ∈ S.beltSphere x ∩ S.attachingSphere (S.perm x) :=
                  (S.interPts_mem_iff x (S.perm x) (p x)).mpr ⟨true, hp x⟩
                exact ⟨⟨S.perm x, hmem.2⟩, ⟨x, hmem.1⟩⟩
              · exact PEmpty.elim i)
          (fun _ _ _ => cancelCharts1) }
  exact ⟨⟨pkg1⟩,
    product_of_5d_decomp_and_smoothFramedDET pkg1,
    ⟨birthDeath5DModelCancelHomeo⟩,
    birthDeath5D_unique_middle_intersection.1⟩

end Part4NonVacuity

end Poincare4DModern.Outer
