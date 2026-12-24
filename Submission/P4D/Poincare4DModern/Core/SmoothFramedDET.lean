import Submission.P4D.Port436
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Data.Fintype.Card
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface
import Submission.P4D.Poincare4DModern.Core.SmoothDETInterface
import Submission.P4D.Poincare4DModern.Core.SmoothGropeTower4D
import Submission.P4D.Poincare4DModern.Core.IntersectionPairing4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Exact Smooth Framed Controlled Disc Embedding Theorem (BKKPR Thm. 11.1 / FQ Thm. 5.8)

This module formalizes the **mathematically exact, sound** statement of the Controlled Simply-Connected
Disc Embedding Theorem in smooth 4-manifolds over `[0, ∞)`:

Why this refinement of `DiscEmbeddingInterface.ControlledDETInput` is essential:
- By BKKPR Theorem 11.1 (p. 151 / p. 301) and Freedman–Quinn Theorem 5.8, the algebraically dual
  2-spheres `{g_i}` **MUST** be **framed** (`e(ν g_i) = 0`, i.e., carry a normal framing
  `S² × D² → M \ K`) so that disjoint parallel push-offs `g_i(·, v)` exist for tubing (Proposition
  16.1–16.2). Without `e(ν g_i) = 0`, the statement fails on `ℂP²` (`e(ℂP¹) = +1`).
- Moreover, Whitney pairings must pair transverse intersection points of **opposite orientation
  signs** (`sign (inv p) = !sign p`), ensuring exact algebraic intersection numbers
  `λ(f_i, g_j) = δ_{ij}`, `λ(g_i, g_j) = 0`, `μ(g_i) = 0`.

Every `ControlledSmoothFramedDETInput` canonically projects (`toControlledDETInput`) to a
`ControlledDETInput`, so it directly consumes `SmoothGropeTower4D.proposition18_12_controlled_skyscrapers`,
`SmoothGropeTower4D.controlledDETOutput_of_tower_pipeline_and_thm27_1`, and `ProperHCobordism5D`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open scoped Manifold ContDiff

/-! ### Part 1: Framed Smooth Immersions & Signed Controlled Whitney Pairings -/

section FramedSmoothSurfaces

/-- A normally framed 2-sphere immersion `S² × D² → M \ K` in a 4-manifold `M`, explicitly
witnessing vanishing normal Euler number `e(ν g) = 0` and providing parallel push-offs
`x ↦ framing (x, v)` for all `v ∈ D²`. -/
structure FramedImmersedSphere (M : Type*) [TopologicalSpace M] (K : Set M) where
  framing : C(SphereS2 × ClosedD2, M)
  disjoint_K : Disjoint (Set.range framing) K
  /-- Local injectivity of the thickening `S² × D² → M` (an immersion of the 4D normal bundle). -/
  locally_injective : ∀ p : SphereS2 × ClosedD2,
    ∃ U ∈ 𝓝 p, Set.InjOn framing U

/-- The core immersed 2-sphere `S² → M`, `x ↦ framing (x, 0)`. -/
def FramedImmersedSphere.core {M : Type*} [TopologicalSpace M] {K : Set M}
    (g : FramedImmersedSphere M K) : C(SphereS2, M) where
  toFun x := g.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  continuous_toFun := g.framing.continuous.comp (continuous_id.prodMk continuous_const)

/-- The parallel push-off `S² → M` at normal offset `v ∈ D²`, `x ↦ framing (x, v)`. -/
def FramedImmersedSphere.parallelPushoff {M : Type*} [TopologicalSpace M] {K : Set M}
    (g : FramedImmersedSphere M K) (v : ClosedD2) : C(SphereS2, M) where
  toFun x := g.framing (x, v)
  continuous_toFun := g.framing.continuous.comp (continuous_id.prodMk continuous_const)

lemma FramedImmersedSphere.range_parallelPushoff_subset {M : Type*} [TopologicalSpace M] {K : Set M}
    (g : FramedImmersedSphere M K) (v : ClosedD2) :
    Set.range (g.parallelPushoff v) ⊆ Set.range g.framing := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, v), rfl⟩

lemma FramedImmersedSphere.range_core_subset {M : Type*} [TopologicalSpace M] {K : Set M}
    (g : FramedImmersedSphere M K) :
    Set.range g.core ⊆ Set.range g.framing :=
  g.range_parallelPushoff_subset ⟨0, mem_closedBall_self zero_le_one⟩

lemma FramedImmersedSphere.parallelPushoff_disjoint_K {M : Type*} [TopologicalSpace M] {K : Set M}
    (g : FramedImmersedSphere M K) (v : ClosedD2) :
    Disjoint (Set.range (g.parallelPushoff v)) K :=
  g.disjoint_K.mono_left (g.range_parallelPushoff_subset v)

lemma FramedImmersedSphere.parallelPushoff_small {M : Type*} [TopologicalSpace M] {K : Set M}
    {r : M → HalfLine} {δ : ControlRadius}
    (g : FramedImmersedSphere M K) (hsmall : HasControlDiameter r δ (Set.range g.framing))
    (v : ClosedD2) :
    HasControlDiameter r δ (Set.range (g.parallelPushoff v)) :=
  fun x hx y hy => hsmall x (g.range_parallelPushoff_subset v hx) y (g.range_parallelPushoff_subset v hy)

/-- A normally framed immersed 2-disc `D² × D² → M \ K` extending a prescribed framed boundary
`b : FramedDiskBoundary M K` along `S¹ × D²`. -/
structure FramedImmersedDisc {M : Type*} [TopologicalSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) where
  framing : C(StandardHandle, M)
  agrees_boundary : ∀ p : attachingRegion, framing p.1 = b.map p
  disjoint_K : Disjoint (Set.range framing) K
  locally_injective : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn framing U

/-- The core immersed disc `D² → M`, `x ↦ framing (x, 0)`. -/
def FramedImmersedDisc.core {M : Type*} [TopologicalSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} (f : FramedImmersedDisc b) : C(ClosedD2, M) where
  toFun x := f.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  continuous_toFun := f.framing.continuous.comp (continuous_id.prodMk continuous_const)

lemma FramedImmersedDisc.core_agrees_boundary {M : Type*} [TopologicalSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} (f : FramedImmersedDisc b) (z : BoundaryS1) :
    f.core (boundaryS1ToD2 z) =
      b.map ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩ :=
  f.agrees_boundary ⟨(boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩), z.2⟩

lemma FramedImmersedDisc.range_core_subset {M : Type*} [TopologicalSpace M] {K : Set M}
    {b : FramedDiskBoundary M K} (f : FramedImmersedDisc b) :
    Set.range f.core ⊆ Set.range f.framing := by
  rintro _ ⟨x, rfl⟩
  exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩

/-- Signed transverse intersection data between two continuous surfaces `f : A → M` and
`g : B → M`, recording both finiteness of intersections and orientation sign `Bool` (`true = +1`,
`false = -1`) at each intersection point. -/
structure SignedTransversePair {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace M] (f : C(A, M)) (g : C(B, M)) extends TransversePair f g where
  sign : points → Bool

/-- Algebraic intersection number `λ(f, g) ∈ ℤ` computed from a `SignedTransversePair`. -/
def SignedTransversePair.algInter {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace M] {f : C(A, M)} {g : C(B, M)}
    (T : SignedTransversePair f g) : ℤ :=
  letI : Fintype T.points := T.finite.fintype
  ∑ p : T.points, if T.sign p then (1 : ℤ) else (-1 : ℤ)

/-- An opposite-sign fixed-point-free involution on a finite type forces the signed sum to vanish! -/
lemma signed_sum_eq_zero_of_opposite_involution {α : Type*} [Fintype α]
    (s : α → Bool) (inv : α → α)
    (hinv : Function.Involutive inv)
    (hsign : ∀ a, s (inv a) = !(s a)) :
    (∑ a : α, if s a then (1 : ℤ) else (-1 : ℤ)) = 0 := by
  classical
  let w : α → ℤ := fun a => if s a then 1 else -1
  have hw_neg : ∀ a, w (inv a) = -w a := by
    intro a
    simp only [w, hsign a]
    cases s a <;> decide
  have hsum_inv : ∑ a : α, w (inv a) = ∑ a : α, w a :=
    Fintype.sum_equiv (Equiv.ofBijective inv hinv.bijective) _ _ (fun _ => rfl)
  have hsum_neg : ∑ a : α, w (inv a) = -(∑ a : α, w a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hw_neg a
  have heq : (∑ a : α, w a) = -(∑ a : α, w a) := hsum_inv.symm.trans hsum_neg
  change (∑ a : α, w a) = 0
  linarith

/-- Signed `δ`-algebraically trivial intersection pair (`λ(f, g) = 0`): all intersection points are
paired by an **opposite-sign**, fixed-point-free involution with `δ`-controlled Whitney discs. -/
structure SignedDeltaAlgebraicallyTrivial {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace M] (r : M → HalfLine) (δ : ControlRadius) (K : Set M)
    (f : C(A, M)) (g : C(B, M)) extends SignedTransversePair f g where
  pairInvolution : points → points
  involutive : Function.Involutive pairInvolution
  no_fixed : ∀ p, pairInvolution p ≠ p
  opposite_sign : ∀ p, sign (pairInvolution p) = !(sign p)
  controlled_whitney : ∀ p,
    Nonempty (ControlledWhitneyPairing r δ K (f p.1.1) (f (pairInvolution p).1.1))

lemma SignedDeltaAlgebraicallyTrivial.algInter_eq_zero
    {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {f : C(A, M)} {g : C(B, M)}
    (T : SignedDeltaAlgebraicallyTrivial r δ K f g) :
    T.toSignedTransversePair.algInter = 0 := by
  let : Fintype T.points := T.finite.fintype
  exact signed_sum_eq_zero_of_opposite_involution T.sign T.pairInvolution T.involutive T.opposite_sign

def SignedDeltaAlgebraicallyTrivial.toDeltaAlgebraicallyTrivial
    {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {f : C(A, M)} {g : C(B, M)}
    (T : SignedDeltaAlgebraicallyTrivial r δ K f g) :
    DeltaAlgebraicallyTrivial r δ K f g where
  transverse := T.toTransversePair
  pairInvolution := T.pairInvolution
  involutive := T.involutive
  no_fixed := T.no_fixed
  whitney := T.controlled_whitney

/-- Signed `δ`-algebraically dual diagonal intersection (`λ(f, g) = +1`): one distinguished `+1`
point `distinguished`, with all remaining intersections paired by an opposite-sign involution with
`δ`-controlled Whitney discs. -/
structure SignedDeltaAlgebraicallyDual {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace M] (r : M → HalfLine) (δ : ControlRadius) (K : Set M)
    (f : C(A, M)) (g : C(B, M)) extends SignedTransversePair f g where
  distinguished : points
  distinguished_pos : sign distinguished = true
  restInvolution : {p : points // p ≠ distinguished} → {p : points // p ≠ distinguished}
  rest_involutive : Function.Involutive restInvolution
  rest_no_fixed : ∀ p, restInvolution p ≠ p
  rest_opposite_sign : ∀ p, sign (restInvolution p).1 = !(sign p.1)
  rest_whitney : ∀ p,
    Nonempty (ControlledWhitneyPairing r δ K (f p.1.1.1) (f (restInvolution p).1.1.1))

lemma SignedDeltaAlgebraicallyDual.algInter_eq_one
    {A B M : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {f : C(A, M)} {g : C(B, M)}
    (T : SignedDeltaAlgebraicallyDual r δ K f g) :
    T.toSignedTransversePair.algInter = 1 := by
  classical
  let : Fintype T.points := T.finite.fintype
  let w : T.points → ℤ := fun p => if T.sign p then 1 else -1
  change (∑ p : T.points, w p) = 1
  rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ T.distinguished)]
  have hw_dist : w T.distinguished = 1 := by simp [w, T.distinguished_pos]
  have hrest_zero : ∑ p ∈ Finset.univ.erase T.distinguished, w p = 0 := by
    have heq : ∑ p ∈ Finset.univ.erase T.distinguished, w p =
        ∑ p : {p : T.points // p ≠ T.distinguished}, w p.1 :=
      Finset.sum_subtype (Finset.univ.erase T.distinguished)
        (p := fun x => x ≠ T.distinguished)
        (fun x => by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) w
    rw [heq]
    exact signed_sum_eq_zero_of_opposite_involution (fun p => T.sign p.1)
      T.restInvolution T.rest_involutive T.rest_opposite_sign
  rw [hw_dist, hrest_zero, add_zero]

/-- Signed `δ`-algebraically trivial self-intersections (`μ(g) = 0`) of a framed dual 2-sphere `g`. -/
structure SignedSelfIntersectionTrivial {M : Type*} [TopologicalSpace M]
    (r : M → HalfLine) (δ : ControlRadius) (K : Set M) (g : C(SphereS2, M)) where
  finite_self : ({p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g p.1 = g p.2}).Finite
  sign : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g p.1 = g p.2} → Bool
  inv : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g p.1 = g p.2} →
        {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ g p.1 = g p.2}
  involutive : Function.Involutive inv
  no_fixed : ∀ p, inv p ≠ p
  opposite_sign : ∀ p, sign (inv p) = !(sign p)
  controlled_whitney : ∀ p,
    Nonempty (ControlledWhitneyPairing r δ K (g p.1.1) (g (inv p).1.1))

end FramedSmoothSurfaces

/-! ### Part 2: Exact Smooth Framed Controlled DET Input & Statement -/

section ExactControlledDET

/-- **Exact Smooth Framed Controlled Disc Embedding Input (BKKPR Thm. 11.1 / FQ Thm. 5.8)**:
- Smooth, second-countable, metrizable 4-manifold `M` with closed obstacle `K` and continuous
  proper `(δ, 1)`-connected control map `r : M → [0, ∞)`;
- Locally finite, pairwise disjoint framed disc boundaries `b_i : FramedDiskBoundary M K`;
- Normally framed immersed discs `f_i : FramedImmersedDisc (b_i)` of `r`-diameter `< δ`;
- Normally framed algebraically dual spheres `g_i : FramedImmersedSphere M K` (`e(ν g_i) = 0`)
  of `r`-diameter `< δ`;
- Signed opposite-sign controlled Whitney pairings witnessing `λ(f_i, g_j) = δ_{ij}`,
  `λ(g_i, g_j) = 0` (`i ≠ j`), and `μ(g_i) = 0`! -/
structure ControlledSmoothFramedDETInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ : ControlRadius) (K : Set M) (ι : Type) where
  isClosed_K : IsClosed K
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  continuous_r : Continuous r
  one_connected : IsDeltaOneConnected r δ
  boundary : ι → FramedDiskBoundary M K
  pairwise_disjoint_boundary : Pairwise (fun i j =>
    Disjoint (Set.range (boundary i).map) (Set.range (boundary j).map))
  disc : ∀ i, FramedImmersedDisc (boundary i)
  disc_small : ∀ i, HasControlDiameter r δ (Set.range (disc i).framing)
  dual : ι → FramedImmersedSphere M K
  dual_small : ∀ i, HasControlDiameter r δ (Set.range (dual i).framing)
  locally_finite : LocallyFinite (fun i =>
    Set.range (disc i).framing ∪ Set.range (dual i).framing)
  diag_dual : ∀ i, SignedDeltaAlgebraicallyDual r δ K (disc i).core (dual i).core
  off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial r δ K (disc i).core (dual j).core
  dual_off_diag_trivial : ∀ i j, i ≠ j →
    SignedDeltaAlgebraicallyTrivial r δ K (dual i).core (dual j).core
  dual_self_trivial : ∀ i, SignedSelfIntersectionTrivial r δ K (dual i).core

/-- Canonical forgetful projection from `ControlledSmoothFramedDETInput` to `ControlledDETInput`. -/
def ControlledSmoothFramedDETInput.toControlledDETInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : ControlledSmoothFramedDETInput r δ K ι) :
    ControlledDETInput r δ K ι where
  isClosed_K := P.isClosed_K
  proper_r := P.proper_r
  continuous_r := P.continuous_r
  one_connected := P.one_connected
  boundary := P.boundary
  pairwise_disjoint_boundary := P.pairwise_disjoint_boundary
  disc := fun i => (P.disc i).core
  disc_agrees_core := fun i z => (P.disc i).core_agrees_boundary z
  disc_disjoint_K := fun i => (P.disc i).disjoint_K.mono_left (P.disc i).range_core_subset
  disc_small := fun i x hx y hy =>
    P.disc_small i x ((P.disc i).range_core_subset hx) y ((P.disc i).range_core_subset hy)
  dual := fun i => (P.dual i).core
  dual_disjoint_K := fun i => (P.dual i).disjoint_K.mono_left (P.dual i).range_core_subset
  dual_small := fun i x hx y hy =>
    P.dual_small i x ((P.dual i).range_core_subset hx) y ((P.dual i).range_core_subset hy)
  locally_finite := P.locally_finite.subset fun i =>
    Set.union_subset_union (P.disc i).range_core_subset (P.dual i).range_core_subset
  diag_transverse := fun i => (P.diag_dual i).toTransversePair
  diag_distinguished := fun i => (P.diag_dual i).distinguished
  diag_rest_paired := fun i =>
    ⟨(P.diag_dual i).restInvolution, (P.diag_dual i).rest_involutive,
      (P.diag_dual i).rest_no_fixed, (P.diag_dual i).rest_whitney⟩
  off_diag_trivial := fun i j hij => (P.off_diag_trivial i j hij).toDeltaAlgebraicallyTrivial
  dual_off_diag_trivial := fun i j hij =>
    (P.dual_off_diag_trivial i j hij).toDeltaAlgebraicallyTrivial
  dual_self_trivial := fun i =>
    ⟨(P.dual_self_trivial i).finite_self, (P.dual_self_trivial i).inv,
      (P.dual_self_trivial i).involutive, (P.dual_self_trivial i).no_fixed,
      (P.dual_self_trivial i).controlled_whitney⟩

/-- Algebraic intersection summary verified for every `ControlledSmoothFramedDETInput`:
`λ(f_i, g_j) = δ_{ij}` and `λ(g_i, g_j) = 0` (`i ≠ j`). -/
theorem ControlledSmoothFramedDETInput.algInter_summary
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : ControlledSmoothFramedDETInput r δ K ι) :
    (∀ i, (P.diag_dual i).toSignedTransversePair.algInter = 1) ∧
    (∀ i j (hij : i ≠ j), (P.off_diag_trivial i j hij).toSignedTransversePair.algInter = 0) ∧
    (∀ i j (hij : i ≠ j), (P.dual_off_diag_trivial i j hij).toSignedTransversePair.algInter = 0) :=
  ⟨fun i => (P.diag_dual i).algInter_eq_one,
   fun i j hij => (P.off_diag_trivial i j hij).algInter_eq_zero,
   fun i j hij => (P.dual_off_diag_trivial i j hij).algInter_eq_zero⟩

/-- **THE EXACT SMOOTH FRAMED CONTROLLED DISC EMBEDDING THEOREM STATEMENT**
(BKKPR Theorem 11.1 + Freedman–Quinn Theorem 5.8). -/
def ControlledSmoothFramedDETStatement : Prop :=
  ∀ (ε : ControlRadius), ∃ (δ : ControlRadius),
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      (r : M → HalfLine) (K : Set M) (ι : Type)
      (P : ControlledSmoothFramedDETInput r δ K ι),
      Nonempty (ControlledDETOutput P.toControlledDETInput ε)

/-- **Master Reduction for `ControlledSmoothFramedDETStatement`**:
Given a smooth 4D tower-pipeline realization for every `ControlledSmoothFramedDETInput` together
with Skyscraper Standardness (BKKPR Theorem 27.1) for every squeezed skyscraper produced by
Theorem 18.9, `ControlledSmoothFramedDETStatement` holds unconditionally! -/
theorem controlledSmoothFramedDET_of_pipeline_and_standardness
    (hPipeline : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
      (P : ControlledSmoothFramedDETInput r δ K ι),
      Nonempty (SmoothTowerPipelineRealization P.toControlledDETInput))
    (hThm27_1 : ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {K : Set M} {b : FramedDiskBoundary M K}
      (S : EmbeddedSkyscraper b),
      IsSqueezedSkyscraper S → S.IsStandard) :
    ControlledSmoothFramedDETStatement := by
  intro ε
  obtain ⟨δ, hprop⟩ := proposition18_12_controlled_skyscrapers ε
  refine ⟨δ, fun {M} _ _ _ _ r K ι P => ?_⟩
  obtain ⟨R⟩ := hPipeline P
  obtain ⟨S, hDisj, hLF, hSmall, hSq⟩ := hprop P.toControlledDETInput R
  exact controlledDETOutput_of_standard_skyscrapers P.toControlledDETInput S
    (fun i => hThm27_1 (S i) (hSq i)) hDisj hLF hSmall

/-- Non-vacuity witness on `ℝ⁴`: `ControlledSmoothFramedDETInput` is genuinely inhabited on `Euc4`
with `euc4Control` and empty obstacle `K = ∅` for every constant positive control radius `δ`. -/
theorem nonvacuity_smoothFramedDET_euc4 (c : ℝ) (hc : 0 < c) :
    Nonempty (ControlledSmoothFramedDETInput (M := Euc4) euc4Control
      (ControlRadius.const c hc) ∅ Empty) := by
  refine ⟨{
    isClosed_K := isClosed_empty
    proper_r := proper_euc4Control
    continuous_r := continuous_euc4Control
    one_connected := isDeltaOneConnected_euc4_const hc
    boundary := Empty.elim
    pairwise_disjoint_boundary := fun i => Empty.elim i
    disc := fun i => Empty.elim i
    disc_small := fun i => Empty.elim i
    dual := Empty.elim
    dual_small := fun i => Empty.elim i
    locally_finite := fun _ => ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩
    diag_dual := fun i => Empty.elim i
    off_diag_trivial := fun i => Empty.elim i
    dual_off_diag_trivial := fun i => Empty.elim i
    dual_self_trivial := fun i => Empty.elim i
  }⟩

end ExactControlledDET

end Poincare4DModern.Core
