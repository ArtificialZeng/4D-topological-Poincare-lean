import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.SmoothCInfDET
import Submission.P4D.Poincare4DModern.Core.Prop16GeometricSurgery
import Submission.P4D.Poincare4DModern.Core.Prop16ToDisjointGropes4D
import Submission.P4D.Poincare4DModern.Core.CapSeparationAndHeightRaising4D
import Submission.P4D.Poincare4DModern.Core.Smooth4DSurgeryMoves
import Submission.P4D.Poincare4DModern.Outer.ControlledHandleSlides5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 16 Geometric Casson Pipeline & Controlled Simultaneous 4D Whitney Move
(Behrens–Kalmár–Kim–Powell–Ray 2021, Chapters 15, 16, 18.4; Freedman–Quinn §§5.7–5.8)

This module formalizes three interlocking components of the 4-dimensional Controlled Disc Embedding
Theorem (BKKPR Chapters 16 & 18.4):

1. **Part 1 — Controlled Simultaneous 4D Whitney Move Along Pairwise Disjoint Flat Embedded
   Whitney Discs (`controlledDETOutput_of_immersed_discs_and_disjoint_whitney_charts`,
   `controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs`)**:
   - Lifts the genuine 4D Whitney move `DiffTop.fingerIsotopy.inv` (`DiffTop.model_whitney_move_4d`)
     to compactly supported `FlatWhitneyMoveChart M K` charts (and directly from flat framed
     embeddings via `Outer.flatChartOfEmbedding`), separating thickened 4D normal sheets
     `thickModelSheetA'` and `thickModelSheetB`.
   - **`simultaneous_disjoint_whitney_homeo`**: pastes any locally finite, pairwise disjoint family
     of flat Whitney move homeomorphisms into ONE global self-homeomorphism `H : M ≃ₜ M` (and
     global `Outer.GlobalIsotopy M`) via `Outer.paste_locallyFinite_homeomorphs` /
     `Outer.paste_locallyFinite_isotopies`, fixing `(⋃ k, (C k).openSupport)ᶜ` and `K` pointwise.
   - **`controlledDETOutput_of_immersed_discs_and_disjoint_whitney_charts`**: given
     `ImmersedDiscWhitneyData P (chainControlRadius ε 3 _)` with Whitney charts of diameter
     `< chainControlRadius ε 3 _`, executes the Whitney move on every moving branch (handling BOTH
     self-intersections and mutual intersections simultaneously!) to produce a complete,
     unconditional `Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε)`.
   - **`controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs`**: specializes
     directly to pairwise disjoint, locally finite `FlatFramedDiskEmbedding` Whitney neighborhoods.

2. **Part 2 — Controlled Multi-Chart Sphere-Factory Contraction & Tubing Algebra
   (BKKPR Prop. 16.1–16.2 Core Steps)**:
   - **`controlled_geometric_casson_tubing_bound`**: for ANY target control radius `η` with
     `δ := chainControlRadius η 5 _`, unconditionally tubes EVERY `f_i ∩ f_j` intersection and
     self-intersection into parallel push-offs of `g_j` (via `Prop16GeometricSurgery.finite_meeting_discs`
     and `Smooth4DSurgeryMoves.manifold_parallel_tubing_into_framed_dual`), producing compact tubed
     configurations `TubedF i ⊆ M \ K` containing `Set.range (P.boundary i).map` with
     `HasControlDiameter r η (TubedF i)`, `IsSmooth2DTrace (CoreTraceF i)`, and global
     `LocallyFinite TubedF` — plus `controlled_geometric_casson_tubing_bound_subscale` at target
     `chainControlRadius ε 2 _`.
   - **`controlled_clifford_sphere_factory_tubing`**: for any finite collection of transverse
     intersections `(T a : SmoothTransverseChart r δ K (A a) (B a) (p a))` with
     `δ := chainControlRadius ε 4 _`, constructs Clifford tori `Σ_a`, normal `CInfFramedDisc` caps
     `capA_a, capB_a` (`KirbyGropeModel4D.resolve_crossing_with_clifford_caps`), parallel symmetric
     contractions `S_a` (`Smooth4DSurgeryMoves.manifold_symmetric_contraction`), and parallel smooth
     connecting tubes, proving that tubing into `S_a` stays strictly within `HasControlDiameter r ε`,
     preserves `Disjoint K`, and preserves `IsSmooth2DTrace`.

3. **Part 3 — Controlled BKKPR Prop. 16.2 Local Isolation on Whitney-Disc Systems
   (`exists_disjoint_controlled_whitney_nbhds`, `disjoint_flat_whitney_discs_of_isolated_skyscrapers`)**:
   - **`isClosed_obstacle_union_disc_cores`**: proves `IsClosed (K ∪ ⋃ i, Set.range (F' i).core)`
     from `IsClosed K`, `LocallyFinite`, and compactness of `ClosedD2`.
   - **`exists_disjoint_controlled_whitney_nbhds`**: isolates any locally finite, pairwise disjoint
     family of compact height-2 Whitney capped grope configurations `G_W k ⊆ M \ K_W`
     (`HasControlDiameter r (chainControlRadius ε 3 _)`) into pairwise disjoint, locally finite,
     `ε`-controlled compact 4D neighborhoods `N_W k ⊆ M \ K_W` with `G_W k ⊆ interior (N_W k)`.
   - **`disjoint_flat_whitney_discs_of_isolated_skyscrapers`**: converts single-neighborhood
     `GeneralKirbySkyscraper (b_W k)` constructions inside each `N_W k` into pairwise disjoint,
     locally finite, `ε`-controlled `FlatFramedDiskEmbedding (b_W k)`s avoiding
     `K_W = K ∪ ⋃ i, Set.range (F' i).core`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Controlled Simultaneous 4D Whitney Move Along Disjoint Flat Whitney Discs -/

section SimultaneousWhitneyMove4D

/-! ### 1.1 Thickened 4D Whitney Model Sheets in `ℝ⁴` -/

/-- Open 4D normal thickening of `DiffTop.modelSheetA = {x | x 2 = 0 ∧ x 3 = 0}` in `ℝ⁴`. -/
def thickModelSheetA : Set (Euc 4) :=
  {x : Euc 4 | |x 2| < 1 / 4}

/-- Open 4D normal thickening of `DiffTop.modelSheetB = {x | x 0 = 0 ∧ x 2 = 1}` in `ℝ⁴`. -/
def thickModelSheetB : Set (Euc 4) :=
  {x : Euc 4 | |x 2 - 1| < 1 / 4}

/-- Finger-pushed 4D normal thickening of `DiffTop.modelSheetA' = fingerIsotopy.homeo 1 '' modelSheetA`. -/
def thickModelSheetA' : Set (Euc 4) :=
  DiffTop.fingerIsotopy.homeo 1 '' thickModelSheetA

lemma modelSheetA_subset_thick : DiffTop.modelSheetA ⊆ thickModelSheetA := by
  intro x hx
  show |x 2| < 1 / 4
  rw [hx.1, abs_zero]
  norm_num

lemma modelSheetB_subset_thick : DiffTop.modelSheetB ⊆ thickModelSheetB := by
  intro x hx
  show |x 2 - 1| < 1 / 4
  rw [hx.2, sub_self, abs_zero]
  norm_num

lemma modelSheetA'_subset_thick : DiffTop.modelSheetA' ⊆ thickModelSheetA' :=
  Set.image_mono modelSheetA_subset_thick

/-- The thickened model sheets `thickModelSheetA` and `thickModelSheetB` are completely disjoint
in `ℝ⁴`. -/
lemma disjoint_thickModelSheetA_B : Disjoint thickModelSheetA thickModelSheetB := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have h1 : |x 2| < 1 / 4 := hxA
  have h2 : |x 2 - 1| < 1 / 4 := hxB
  rw [abs_lt] at h1 h2
  linarith

/-- The 4D Whitney move `fingerIsotopy.inv.homeo 1` pulls `thickModelSheetA'` back to
`thickModelSheetA`, separating it completely from `thickModelSheetB`! -/
lemma fingerInv_image_thickModelSheetA' :
    DiffTop.fingerIsotopy.inv.homeo 1 '' thickModelSheetA' = thickModelSheetA := by
  ext y
  simp only [thickModelSheetA', AmbientIsotopy.inv, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨DiffTop.fingerIsotopy.homeo 1 y, ⟨y, hy, rfl⟩,
      (DiffTop.fingerIsotopy.homeo 1).symm_apply_apply y⟩

/-! ### 1.2 Flat 4D Whitney Move Charts & Parallel Homeomorphism Pasting -/

/-- A flat 4D Whitney move chart in `M \ K`: an open topological embedding `chart : Euc 4 ↪ M`
whose closed 4-ball `carrier := chart '' Metric.closedBall 0 4` avoids the obstacle `K`.
Automatically carries the lifted 4D Whitney move isotopy `whitneyIsotopy` and time-1
homeomorphism `whitneyHomeo : M ≃ₜ M` from `DiffTop.model_whitney_move_4d` (`fingerIsotopy.inv`). -/
structure FlatWhitneyMoveChart (M : Type) [MetricSpace M] (K : Set M) where
  chart : Euc 4 → M
  isOpenEmbedding : Topology.IsOpenEmbedding chart
  disjoint_K : Disjoint (chart '' Metric.closedBall (0 : Euc 4) 4) K

namespace FlatWhitneyMoveChart

variable {M : Type} [MetricSpace M] {K : Set M}

/-- Compact 4D carrier `chart '' Metric.closedBall 0 4 ⊆ M \ K` of a flat Whitney move chart. -/
def carrier (C : FlatWhitneyMoveChart M K) : Set M :=
  C.chart '' Metric.closedBall (0 : Euc 4) 4

/-- Open support `chart '' Metric.ball 0 4 ⊆ carrier` inside which the Whitney move acts. -/
def openSupport (C : FlatWhitneyMoveChart M K) : Set M :=
  C.chart '' Metric.ball (0 : Euc 4) 4

/-- Exact compact support `chart '' K₀ ⊆ openSupport` of the lifted Whitney isotopy. -/
def compactSupport (C : FlatWhitneyMoveChart M K) : Set M :=
  C.chart '' DiffTop.fingerIsotopy.inv.exists_compact_support.choose

lemma isCompact_carrier (C : FlatWhitneyMoveChart M K) : IsCompact C.carrier :=
  (isCompact_closedBall (0 : Euc 4) 4).image C.isOpenEmbedding.continuous

lemma isOpen_openSupport (C : FlatWhitneyMoveChart M K) : IsOpen C.openSupport :=
  C.isOpenEmbedding.isOpenMap _ Metric.isOpen_ball

lemma openSupport_subset_carrier (C : FlatWhitneyMoveChart M K) : C.openSupport ⊆ C.carrier :=
  Set.image_mono Metric.ball_subset_closedBall

lemma disjoint_openSupport_K (C : FlatWhitneyMoveChart M K) : Disjoint C.openSupport K :=
  C.disjoint_K.mono_left C.openSupport_subset_carrier

lemma isCompact_compactSupport (C : FlatWhitneyMoveChart M K) : IsCompact C.compactSupport :=
  DiffTop.fingerIsotopy.inv.exists_compact_support.choose_spec.2.1.image
    C.isOpenEmbedding.continuous

lemma compactSupport_subset_openSupport (C : FlatWhitneyMoveChart M K) :
    C.compactSupport ⊆ C.openSupport :=
  Set.image_mono DiffTop.fingerIsotopy.inv.exists_compact_support.choose_spec.1

/-- The global ambient 4D Whitney move isotopy lifted across `C.chart`. -/
def whitneyIsotopy (C : FlatWhitneyMoveChart M K) : Outer.GlobalIsotopy M :=
  Outer.extendIsotopyOfOpenEmbedding C.isOpenEmbedding DiffTop.fingerIsotopy.inv

/-- The time-1 global self-homeomorphism `M ≃ₜ M` performing the 4D Whitney move in `C`. -/
def whitneyHomeo (C : FlatWhitneyMoveChart M K) : M ≃ₜ M :=
  C.whitneyIsotopy.homeo 1

lemma whitneyIsotopy_apply_chart (C : FlatWhitneyMoveChart M K) (t : unitInterval) (x : Euc 4) :
    C.whitneyIsotopy.homeo t (C.chart x) = C.chart (DiffTop.fingerIsotopy.inv.homeo t.1 x) :=
  Outer.extendIsotopyOfOpenEmbedding_apply_chart C.isOpenEmbedding DiffTop.fingerIsotopy.inv t x

lemma whitneyHomeo_apply_chart (C : FlatWhitneyMoveChart M K) (x : Euc 4) :
    C.whitneyHomeo (C.chart x) = C.chart (DiffTop.fingerIsotopy.inv.homeo 1 x) :=
  C.whitneyIsotopy_apply_chart 1 x

lemma whitneyIsotopy_apply_outside_openSupport (C : FlatWhitneyMoveChart M K)
    (t : unitInterval) {y : M} (hy : y ∉ C.openSupport) :
    C.whitneyIsotopy.homeo t y = y :=
  Outer.extendIsotopyOfOpenEmbedding_apply_outside C.isOpenEmbedding DiffTop.fingerIsotopy.inv t hy

lemma whitneyHomeo_apply_outside_openSupport (C : FlatWhitneyMoveChart M K)
    {y : M} (hy : y ∉ C.openSupport) :
    C.whitneyHomeo y = y :=
  C.whitneyIsotopy_apply_outside_openSupport 1 hy

lemma whitneyHomeo_apply_outside_compactSupport (C : FlatWhitneyMoveChart M K)
    {y : M} (hy : y ∉ C.compactSupport) :
    C.whitneyHomeo y = y := by
  by_cases hrange : y ∈ Set.range C.chart
  · rcases hrange with ⟨x, rfl⟩
    rw [C.whitneyHomeo_apply_chart x]
    have hx : x ∉ DiffTop.fingerIsotopy.inv.exists_compact_support.choose :=
      fun hxK => hy ⟨x, hxK, rfl⟩
    rw [DiffTop.fingerIsotopy.inv.exists_compact_support.choose_spec.2.2 1 x hx]
  · exact C.whitneyHomeo_apply_outside_openSupport fun ⟨x, _, hxy⟩ => hrange ⟨x, hxy⟩

lemma whitneyHomeo_maps_openSupport (C : FlatWhitneyMoveChart M K) (y : M) :
    C.whitneyHomeo y ∈ C.openSupport ↔ y ∈ C.openSupport :=
  Outer.homeo_maps_support (fun _ hy => C.whitneyHomeo_apply_outside_openSupport hy)

lemma whitneyHomeo_image_thickModelSheetA' (C : FlatWhitneyMoveChart M K) :
    C.whitneyHomeo '' (C.chart '' thickModelSheetA') = C.chart '' thickModelSheetA := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, hxA', rfl⟩, rfl⟩
    rw [C.whitneyHomeo_apply_chart]
    refine ⟨DiffTop.fingerIsotopy.inv.homeo 1 x, ?_, rfl⟩
    rw [← fingerInv_image_thickModelSheetA']
    exact ⟨x, hxA', rfl⟩
  · rintro ⟨z, hzA, rfl⟩
    have hz' : z ∈ DiffTop.fingerIsotopy.inv.homeo 1 '' thickModelSheetA' := by
      rwa [fingerInv_image_thickModelSheetA']
    rcases hz' with ⟨x, hxA', hxz⟩
    exact ⟨C.chart x, ⟨x, hxA', rfl⟩, by rw [C.whitneyHomeo_apply_chart, hxz]⟩

/-- After executing `C.whitneyHomeo`, the moved thickened sheet `A'` is completely disjoint from the
stationary thickened sheet `B`! -/
lemma whitneyHomeo_thickSheetA'_disjoint_B (C : FlatWhitneyMoveChart M K) :
    Disjoint (C.whitneyHomeo '' (C.chart '' thickModelSheetA')) (C.chart '' thickModelSheetB) := by
  rw [C.whitneyHomeo_image_thickModelSheetA']
  exact Set.disjoint_image_of_injective C.isOpenEmbedding.injective
    disjoint_thickModelSheetA_B

/-- Direct construction of a `FlatWhitneyMoveChart M K` from a `FlatFramedDiskEmbedding b`
(avoiding an obstacle `K' ⊇ K`), via `Outer.flatChartOfEmbedding`! -/
def ofFlatEmbedding {K' : Set M} (hKK' : K ⊆ K') {b : FramedDiskBoundary M K'}
    (E : FlatFramedDiskEmbedding b) : FlatWhitneyMoveChart M K where
  chart := Outer.flatChartOfEmbedding E
  isOpenEmbedding := (Outer.flat_embedding_to_whitney_chart E).1
  disjoint_K := by
    have hsub : Outer.flatChartOfEmbedding E '' Metric.closedBall (0 : Euc 4) 4 ⊆
        Set.range (Outer.flatChartOfEmbedding E) :=
      Set.image_subset_range _ _
    exact ((Outer.flat_embedding_to_whitney_chart E).2.2.2.2.mono hsub hKK')

lemma ofFlatEmbedding_carrier_subset {K' : Set M} (hKK' : K ⊆ K')
    {b : FramedDiskBoundary M K'} (E : FlatFramedDiskEmbedding b) :
    (ofFlatEmbedding hKK' E).carrier ⊆ Set.range E.map := by
  have h1 : (ofFlatEmbedding hKK' E).carrier ⊆ Set.range (Outer.flatChartOfEmbedding E) :=
    Set.image_subset_range _ _
  have h2 := (Outer.flat_embedding_to_whitney_chart E).2.1
  have h3 := (Outer.flat_embedding_to_whitney_chart E).2.2.2.1
  exact h1.trans (h2.symm ▸ h3)

end FlatWhitneyMoveChart

/-- **Simultaneous Locally Finite Disjoint Whitney Isotopy**:
Pastes any locally finite, pairwise disjoint family of `FlatWhitneyMoveChart M K` isotopies into
ONE global ambient isotopy `Outer.GlobalIsotopy M` via `Outer.paste_locallyFinite_isotopies`. -/
def simultaneous_disjoint_whitney_isotopy
    {M κ : Type} [MetricSpace M] {K : Set M}
    (C : κ → FlatWhitneyMoveChart M K)
    (hlf : LocallyFinite (fun k => (C k).openSupport))
    (hdisj : Pairwise (Disjoint on fun k => (C k).openSupport)) :
    Outer.GlobalIsotopy M :=
  Outer.paste_locallyFinite_isotopies
    (fun k => (C k).openSupport)
    (fun k => (C k).whitneyIsotopy)
    hlf hdisj
    (fun k t _ hy => (C k).whitneyIsotopy_apply_outside_openSupport t hy)

/-- **Simultaneous Locally Finite Disjoint Whitney Homeomorphism (`simultaneous_disjoint_whitney_homeo`)**:
Pastes the locally finite, pairwise disjoint family of flat Whitney move homeomorphisms
`(C k).whitneyHomeo` supported in open `(C k).openSupport` into ONE global self-homeomorphism
`H : M ≃ₜ M` (via `Outer.paste_locallyFinite_homeomorphs`), fixing `(⋃ k, (C k).openSupport)ᶜ`
and `K` pointwise, acting as `(C k).whitneyHomeo` on `(C k).openSupport`, and satisfying
`HasControlTracks r ε_W` whenever every `(C k).carrier` has `HasControlDiameter r ε_W`! -/
theorem simultaneous_disjoint_whitney_homeo
    {M κ : Type} [MetricSpace M] {K : Set M}
    (C : κ → FlatWhitneyMoveChart M K)
    (hlf : LocallyFinite (fun k => (C k).openSupport))
    (hdisj : Pairwise (Disjoint on fun k => (C k).openSupport)) :
    ∃ (F : Outer.GlobalIsotopy M) (H : M ≃ₜ M),
      H = F.homeo 1 ∧
      (∀ k {y : M}, y ∈ (C k).openSupport → H y = (C k).whitneyHomeo y) ∧
      (∀ {y : M}, y ∉ (⋃ k, (C k).openSupport) → H y = y) ∧
      (∀ {y : M}, y ∈ K → H y = y) ∧
      (∀ (r : M → HalfLine) (ε_W : ControlRadius),
        (∀ k, HasControlDiameter r ε_W (C k).carrier) → F.HasControlTracks r ε_W) := by
  let F : Outer.GlobalIsotopy M := simultaneous_disjoint_whitney_isotopy C hlf hdisj
  let H : M ≃ₜ M := Outer.paste_locallyFinite_homeomorphs
    (U := fun k => (C k).openSupport) (h := fun k => (C k).whitneyHomeo)
    hlf hdisj (fun k _ hy => (C k).whitneyHomeo_apply_outside_openSupport hy)
  have hHF : H = F.homeo 1 := by
    ext y
    rfl
  refine ⟨F, H, hHF, ?_, ?_, ?_, ?_⟩
  · intro k y hy
    exact Outer.paste_locallyFinite_homeomorphs_apply_of_mem hlf hdisj
      (fun j _ hj => (C j).whitneyHomeo_apply_outside_openSupport hj) hy
  · intro y hy
    refine Outer.paste_locallyFinite_homeomorphs_apply_of_not_mem hlf hdisj
      (fun j _ hj => (C j).whitneyHomeo_apply_outside_openSupport hj) ?_
    intro k hk
    exact hy (mem_iUnion.mpr ⟨k, hk⟩)
  · intro y hyK
    refine Outer.paste_locallyFinite_homeomorphs_apply_of_not_mem hlf hdisj
      (fun j _ hj => (C j).whitneyHomeo_apply_outside_openSupport hj) ?_
    intro k hk
    exact Set.disjoint_left.mp (C k).disjoint_openSupport_K hk hyK
  · intro r ε_W hsmall
    exact DiffTop.hasControlTracks_paste_locallyFinite
      (fun k => (C k).openSupport) (fun k => (C k).whitneyIsotopy)
      hlf hdisj (fun k t _ hy => (C k).whitneyIsotopy_apply_outside_openSupport t hy)
      (fun k => (hsmall k).mono (C k).openSupport_subset_carrier)

/-! ### 1.3 Simultaneous Controlled 4D Whitney Move Producing `ControlledDETOutput` -/

/-- **Immersed Disc & Disjoint Flat Whitney Move Data (`ImmersedDiscWhitneyData P ε_F`)**
(BKKPR §18.4):
Packages modified smooth framed immersed discs `disc' : ∀ i, CInfFramedDisc (P.boundary i)` of
control diameter `< ε_F` together with a locally finite, pairwise disjoint family of flat 4D
Whitney move charts `charts : κ → FlatWhitneyMoveChart M K` pairing all remaining self-intersections
and mutual intersections of `disc'` inside `M \ (K ∪ ⋃ i, Set.range (P.boundary i).map)`! -/
structure ImmersedDiscWhitneyData
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι) (ε_F : ControlRadius) where
  /-- Modified smooth framed immersed discs extending `P.boundary i`. -/
  disc' : ∀ i, CInfFramedDisc (P.boundary i)
  /-- Each modified framed disc has `r`-control diameter `< ε_F`. -/
  disc'_small : ∀ i, HasControlDiameter r ε_F (Set.range (disc' i).framing)
  /-- The modified framed discs are globally locally finite. -/
  disc'_lf : LocallyFinite (fun i => Set.range (disc' i).framing)
  /-- Smooth 4D immersions map open subsets of `handleInterior` to open subsets of `M`. -/
  framing_open_on_interior : ∀ (i : ι) (U : Set StandardHandle),
    U ⊆ handleInterior → IsOpen U → IsOpen ((disc' i).framing '' U)
  /-- Whitney-pair index type. -/
  κ : Type
  /-- Control radius of the Whitney charts. -/
  chartRadius : ControlRadius
  /-- Pairwise disjoint, locally finite flat 4D Whitney move charts in `M \ K`. -/
  charts : κ → FlatWhitneyMoveChart M K
  charts_small : ∀ k, HasControlDiameter r chartRadius (charts k).carrier
  charts_lf : LocallyFinite (fun k => (charts k).openSupport)
  charts_disj : Pairwise (Disjoint on fun k => (charts k).openSupport)
  charts_avoid_boundary : ∀ k i, Disjoint (charts k).openSupport (Set.range (P.boundary i).map)
  /-- Which disc carries the moving sheet inside chart `charts k`. -/
  movingDisc : κ → ι
  /-- Open preimage patch of the moving sheet inside `StandardHandle`. -/
  movingPatch : κ → Set StandardHandle
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  movingPatch_mapsTo : ∀ k, (disc' (movingDisc k)).framing '' movingPatch k ⊆ (charts k).openSupport
  /-- The moving patch is clopen inside the open preimage `(disc' (movingDisc k)).framing ⁻¹' openSupport`. -/
  movingPatch_frontier_outside : ∀ k (p : StandardHandle),
    p ∈ closure (movingPatch k) \ movingPatch k →
    (disc' (movingDisc k)).framing p ∉ (charts k).openSupport
  /-- Outside all Whitney chart supports, the framings are already embedded and pairwise disjoint. -/
  outside_embedded : ∀ i₁ i₂ (p₁ p₂ : StandardHandle),
    (disc' i₁).framing p₁ ∉ (⋃ k, (charts k).openSupport) →
    (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂
  /-- Inside each chart `charts k`, the moving branch is embedded inside `thickModelSheetA'`. -/
  moving_injOn : ∀ k, Set.InjOn (disc' (movingDisc k)).framing (movingPatch k)
  moving_in_modelA' : ∀ k,
    (disc' (movingDisc k)).framing '' movingPatch k ⊆ (charts k).chart '' thickModelSheetA'
  /-- Inside each chart `charts k`, all stationary preimage points lie injectively in `thickModelSheetB`. -/
  stationary_in_modelB : ∀ k i (p : StandardHandle),
    (disc' i).framing p ∈ (charts k).openSupport →
    ¬ (movingDisc k = i ∧ p ∈ movingPatch k) →
    (disc' i).framing p ∈ (charts k).chart '' thickModelSheetB
  stationary_inj : ∀ k i₁ i₂ (p₁ p₂ : StandardHandle),
    (disc' i₁).framing p₁ ∈ (charts k).openSupport →
    ¬ (movingDisc k = i₁ ∧ p₁ ∈ movingPatch k) →
    ¬ (movingDisc k = i₂ ∧ p₂ ∈ movingPatch k) →
    (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂

private lemma isOpen_handleInterior : IsOpen handleInterior :=
  (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
    (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd))

private lemma compactSpace_standardHandle : CompactSpace StandardHandle := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  infer_instance

/-- **Controlled Simultaneous 4D Whitney Move Theorem
(`controlledDETOutput_of_immersed_discs_and_disjoint_whitney_charts`)**:
Given `ε : ControlRadius` and `D : ImmersedDiscWhitneyData P (chainControlRadius ε 3 _)` whose
Whitney move charts have control diameter `< chainControlRadius ε 3 _`, simultaneously performs all
disjoint 4D Whitney moves along `D.charts` via `simultaneous_disjoint_whitney_homeo` on every moving
branch (eliminating ALL self-intersections and mutual intersections!) to construct an unconditional
**`ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε`**! -/
theorem controlledDETOutput_of_immersed_discs_and_disjoint_whitney_charts
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (D : ImmersedDiscWhitneyData P (chainControlRadius ε 3 (by omega)))
    (hW_small : ∀ k : D.κ,
      HasControlDiameter r (chainControlRadius ε 3 (by omega)) (D.charts k).carrier) :
    Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) := by
  classical
  let δ₃ : ControlRadius := chainControlRadius ε 3 (by omega)
  obtain ⟨_, H, _, hH_mem, hH_out, _, _⟩ :=
    simultaneous_disjoint_whitney_homeo D.charts D.charts_lf D.charts_disj
  -- Define the moved framing `movedMap i : StandardHandle → M` by applying `H` on every moving patch.
  let isMoving : ι → StandardHandle → Prop := fun i p =>
    ∃ k : D.κ, D.movingDisc k = i ∧ p ∈ D.movingPatch k
  let movedMap : ι → StandardHandle → M := fun i p =>
    if isMoving i p then H ((D.disc' i).framing p) else (D.disc' i).framing p
  -- Helper: if `p ∈ D.movingPatch k` with `D.movingDisc k = i`, then `movedMap i p = (D.charts k).whitneyHomeo ((D.disc' i).framing p) ∈ openSupport`.
  have hmoved_of_moving : ∀ {i : ι} {p : StandardHandle} {k : D.κ},
      D.movingDisc k = i → p ∈ D.movingPatch k →
      movedMap i p = (D.charts k).whitneyHomeo ((D.disc' i).framing p) ∧
      movedMap i p ∈ (D.charts k).openSupport := by
    intro i p k hki hpk
    have hm : isMoving i p := ⟨k, hki, hpk⟩
    have hfp : (D.disc' i).framing p ∈ (D.charts k).openSupport := by
      subst hki; exact D.movingPatch_mapsTo k ⟨p, hpk, rfl⟩
    have heq : movedMap i p = (D.charts k).whitneyHomeo ((D.disc' i).framing p) := by
      dsimp only [movedMap]
      rw [ite_eq_left hm]
      exact hH_mem k hfp
    exact ⟨heq, heq ▸ ((D.charts k).whitneyHomeo_maps_openSupport _).mpr hfp⟩
  -- Key local-constancy lemma: outside all moving patches of disc `i`, `movedMap i` agrees identically
  -- with `(D.disc' i).framing` on an OPEN neighborhood of `p₀`!
  have hlocal_eq_unmoved : ∀ (i : ι) (p₀ : StandardHandle), ¬ isMoving i p₀ →
      ∃ W : Set StandardHandle, IsOpen W ∧ p₀ ∈ W ∧
        ∀ p ∈ W, movedMap i p = (D.disc' i).framing p := by
    intro i p₀ hp₀
    obtain ⟨V, hVnhds, hVfin⟩ := D.charts_lf ((D.disc' i).framing p₀)
    obtain ⟨V₀, hV₀V, hV₀open, hy₀V₀⟩ := _root_.mem_nhds_iff.mp hVnhds
    let S : Finset D.κ := hVfin.toFinset
    let W₀ : Set StandardHandle := (D.disc' i).framing ⁻¹' V₀
    have hW₀_open : IsOpen W₀ := hV₀open.preimage (D.disc' i).framing.continuous
    have hp₀_W₀ : p₀ ∈ W₀ := hy₀V₀
    let Wk : D.κ → Set StandardHandle := fun k =>
      if hki : D.movingDisc k = i then
        if p₀ ∈ closure (D.movingPatch k) then
          (D.disc' i).framing ⁻¹' ((D.charts k).compactSupport)ᶜ
        else
          (closure (D.movingPatch k))ᶜ
      else Set.univ
    have hWk_open : ∀ k, IsOpen (Wk k) := by
      intro k
      dsimp only [Wk]
      split_ifs
      · exact ((D.charts k).isCompact_compactSupport.isClosed.isOpen_compl).preimage
          (D.disc' i).framing.continuous
      · exact isClosed_closure.isOpen_compl
      · exact isOpen_univ
    have hp₀_Wk : ∀ k, p₀ ∈ Wk k := by
      intro k
      dsimp only [Wk]
      by_cases hki : D.movingDisc k = i
      · rw [dite_eq_left hki]
        by_cases hcl : p₀ ∈ closure (D.movingPatch k)
        · rw [ite_eq_left hcl]
          have hnot_patch : p₀ ∉ D.movingPatch k := fun h => hp₀ ⟨k, hki, h⟩
          have hnot_open : (D.disc' i).framing p₀ ∉ (D.charts k).openSupport := by
            subst hki
            exact D.movingPatch_frontier_outside k p₀ ⟨hcl, hnot_patch⟩
          exact fun hmem => hnot_open ((D.charts k).compactSupport_subset_openSupport hmem)
        · rw [ite_eq_right hcl]
          exact hcl
      · rw [dite_eq_right hki]
        trivial
    let W : Set StandardHandle := W₀ ∩ ⋂ k ∈ S, Wk k
    have hW_open : IsOpen W :=
      hW₀_open.inter (isOpen_biInter_finset fun k _ => hWk_open k)
    have hp₀_W : p₀ ∈ W := ⟨hp₀_W₀, mem_iInter₂.mpr fun k _ => hp₀_Wk k⟩
    refine ⟨W, hW_open, hp₀_W, fun p hpW => ?_⟩
    by_cases hmp : isMoving i p
    · rcases hmp with ⟨k, hki, hpk⟩
      have hfp_open : (D.disc' i).framing p ∈ (D.charts k).openSupport := by
        subst hki; exact D.movingPatch_mapsTo k ⟨p, hpk, rfl⟩
      have hfp_V : (D.disc' i).framing p ∈ V := hV₀V hpW.1
      have hkS : k ∈ S := hVfin.mem_toFinset.mpr ⟨(D.disc' i).framing p, hfp_open, hfp_V⟩
      have hpWk : p ∈ Wk k := mem_iInter₂.mp hpW.2 k hkS
      dsimp only [Wk] at hpWk
      rw [dite_eq_left hki] at hpWk
      by_cases hcl : p₀ ∈ closure (D.movingPatch k)
      · rw [ite_eq_left hcl] at hpWk
        rw [(hmoved_of_moving hki hpk).1]
        exact (D.charts k).whitneyHomeo_apply_outside_compactSupport hpWk
      · rw [ite_eq_right hcl] at hpWk
        exact False.elim (hpWk (subset_closure hpk))
    · dsimp only [movedMap]
      rw [ite_eq_right hmp]
  -- 1. Continuity of `movedMap i`
  have hcont : ∀ i, Continuous (movedMap i) := by
    intro i
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hmp : isMoving i p₀
    · rcases hmp with ⟨k, hki, hpk⟩
      have hev : movedMap i =ᶠ[𝓝 p₀] (fun p => H ((D.disc' i).framing p)) := by
        refine Filter.eventually_of_mem ((D.movingPatch_open k).mem_nhds hpk) fun p hp => ?_
        dsimp only [movedMap]
        exact ite_eq_left ⟨k, hki, hp⟩
      exact (H.continuous.comp (D.disc' i).framing.continuous).continuousAt.congr hev.symm
    · obtain ⟨W, hW_open, hp₀W, hWeq⟩ := hlocal_eq_unmoved i p₀ hmp
      have hev : movedMap i =ᶠ[𝓝 p₀] (D.disc' i).framing :=
        Filter.eventually_of_mem (hW_open.mem_nhds hp₀W) hWeq
      exact (D.disc' i).framing.continuous.continuousAt.congr hev.symm
  -- 2. Openness of `movedMap i '' handleInterior`
  have hopen_int : ∀ i, IsOpen (movedMap i '' handleInterior) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p₀, hp₀_int, rfl⟩
    by_cases hmp : isMoving i p₀
    · rcases hmp with ⟨k, hki, hpk⟩
      let W : Set StandardHandle := handleInterior ∩ D.movingPatch k
      have hW_open : IsOpen W := isOpen_handleInterior.inter (D.movingPatch_open k)
      have himg_eq : movedMap i '' W = H '' ((D.disc' i).framing '' W) := by
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨p, hpW, rfl⟩
          refine ⟨(D.disc' i).framing p, ⟨p, hpW, rfl⟩, ?_⟩
          dsimp only [movedMap]
          exact (ite_eq_left ⟨k, hki, hpW.2⟩).symm
        · rintro ⟨_, ⟨p, hpW, rfl⟩, rfl⟩
          refine ⟨p, hpW, ?_⟩
          dsimp only [movedMap]
          exact ite_eq_left ⟨k, hki, hpW.2⟩
      have hopen_img : IsOpen (movedMap i '' W) := by
        rw [himg_eq]
        exact H.isOpenMap _ (D.framing_open_on_interior i W inter_subset_left hW_open)
      exact Filter.mem_of_superset (hopen_img.mem_nhds ⟨p₀, ⟨hp₀_int, hpk⟩, rfl⟩)
        (Set.image_mono inter_subset_left)
    · obtain ⟨W₀, hW₀_open, hp₀_W₀, hWeq⟩ := hlocal_eq_unmoved i p₀ hmp
      let W : Set StandardHandle := handleInterior ∩ W₀
      have hW_open : IsOpen W := isOpen_handleInterior.inter hW₀_open
      have himg_eq : movedMap i '' W = (D.disc' i).framing '' W := by
        ext y
        simp only [Set.mem_image]
        constructor
        · rintro ⟨p, hpW, rfl⟩
          exact ⟨p, hpW, (hWeq p hpW.2).symm⟩
        · rintro ⟨p, hpW, rfl⟩
          exact ⟨p, hpW, hWeq p hpW.2⟩
      have hopen_img : IsOpen (movedMap i '' W) := by
        rw [himg_eq]
        exact D.framing_open_on_interior i W inter_subset_left hW_open
      exact Filter.mem_of_superset (hopen_img.mem_nhds ⟨p₀, ⟨hp₀_int, hp₀_W₀⟩, rfl⟩)
        (Set.image_mono inter_subset_left)
  -- 3. Global joint injectivity across ALL `(i, p)` (proving BOTH injectivity of each `movedMap i`
  --    AND pairwise disjointness of `Set.range (movedMap i)` for `i ≠ j`!).
  have hglobal_inj : ∀ i₁ i₂ (p₁ p₂ : StandardHandle),
      movedMap i₁ p₁ = movedMap i₂ p₂ → i₁ = i₂ ∧ p₁ = p₂ := by
    intro i₁ i₂ p₁ p₂ hEq
    set y : M := movedMap i₁ p₁
    by_cases hyU : y ∈ ⋃ k, (D.charts k).openSupport
    · rcases mem_iUnion.mp hyU with ⟨k, hyk⟩
      -- Classify `(i₁, p₁)` and `(i₂, p₂)` inside chart `k`: moving in `k` vs stationary in `k`!
      have hclass : ∀ (i : ι) (p : StandardHandle), movedMap i p = y →
          (D.movingDisc k = i ∧ p ∈ D.movingPatch k ∧
            y = (D.charts k).whitneyHomeo ((D.disc' i).framing p) ∧
            y ∈ (D.charts k).whitneyHomeo '' ((D.charts k).chart '' thickModelSheetA')) ∨
          (¬ (D.movingDisc k = i ∧ p ∈ D.movingPatch k) ∧
            y = (D.disc' i).framing p ∧
            y ∈ (D.charts k).chart '' thickModelSheetB) := by
        intro i p hpy
        by_cases hm : isMoving i p
        · rcases hm with ⟨k', hk'i, hpk'⟩
          obtain ⟨hval, hmemk'⟩ := hmoved_of_moving hk'i hpk'
          have hk'k : k' = k := by
            by_contra hne
            exact Set.disjoint_left.mp (D.charts_disj hne) (hpy ▸ hmemk') hyk
          subst hk'k
          left
          refine ⟨hk'i, hpk', hpy.symm.trans hval, ?_⟩
          rw [hpy.symm.trans hval]
          refine ⟨(D.disc' i).framing p, ?_, rfl⟩
          subst hk'i
          exact D.moving_in_modelA' k' ⟨p, hpk', rfl⟩
        · right
          have hval : movedMap i p = (D.disc' i).framing p := by
            dsimp only [movedMap]; exact ite_eq_right hm
          have hfp_eq : (D.disc' i).framing p = y := hval.symm.trans hpy
          have hnot_k : ¬ (D.movingDisc k = i ∧ p ∈ D.movingPatch k) :=
            fun h => hm ⟨k, h.1, h.2⟩
          exact ⟨hnot_k, hfp_eq.symm, hfp_eq ▸ D.stationary_in_modelB k i p (hfp_eq.symm ▸ hyk) hnot_k⟩
      rcases hclass i₁ p₁ rfl with ⟨hki₁, hp₁k, hy₁, hyA₁⟩ | ⟨hns₁, hy₁, hyB₁⟩ <;>
      rcases hclass i₂ p₂ hEq.symm with ⟨hki₂, hp₂k, hy₂, hyA₂⟩ | ⟨hns₂, hy₂, hyB₂⟩
      · -- Both moving in chart `k`!
        have hi : i₁ = i₂ := hki₁.symm.trans hki₂
        subst hi
        have hfp : (D.disc' i₁).framing p₁ = (D.disc' i₁).framing p₂ :=
          (D.charts k).whitneyHomeo.injective (hy₁.symm.trans hy₂)
        have hp : p₁ = p₂ := by
          subst hki₁
          exact D.moving_injOn k hp₁k hp₂k hfp
        exact ⟨rfl, hp⟩
      · -- One moving, one stationary in chart `k`: impossible by `whitneyHomeo_thickSheetA'_disjoint_B`!
        exact False.elim (Set.disjoint_left.mp (D.charts k).whitneyHomeo_thickSheetA'_disjoint_B hyA₁ hyB₂)
      · -- Symmetric contradiction!
        exact False.elim (Set.disjoint_left.mp (D.charts k).whitneyHomeo_thickSheetA'_disjoint_B hyA₂ hyB₁)
      · -- Both stationary in chart `k`!
        exact D.stationary_inj k i₁ i₂ p₁ p₂ (hy₁ ▸ hyk) hns₁ hns₂ (hy₁.symm.trans hy₂)
    · -- Outside `⋃ k, openSupport`: neither point can be moving!
      have hnm₁ : ¬ isMoving i₁ p₁ := by
        rintro ⟨k, hki, hpk⟩
        exact hyU (mem_iUnion.mpr ⟨k, (hmoved_of_moving hki hpk).2⟩)
      have hnm₂ : ¬ isMoving i₂ p₂ := by
        rintro ⟨k, hki, hpk⟩
        exact hyU (mem_iUnion.mpr ⟨k, hEq.symm ▸ (hmoved_of_moving hki hpk).2⟩)
      have h1 : movedMap i₁ p₁ = (D.disc' i₁).framing p₁ := by
        dsimp only [movedMap]; exact ite_eq_right hnm₁
      have h2 : movedMap i₂ p₂ = (D.disc' i₂).framing p₂ := by
        dsimp only [movedMap]; exact ite_eq_right hnm₂
      exact D.outside_embedded i₁ i₂ p₁ p₂ (h1 ▸ hyU) (h1.symm.trans (hEq.trans h2))
  -- 4. Boundary agreement & obstacle avoidance
  have hagrees : ∀ i (p : attachingRegion), movedMap i p.1 = (P.boundary i).map p := by
    intro i p
    have hnot : ¬ isMoving i p.1 := by
      rintro ⟨k, hki, hpk⟩
      have hmem : (D.disc' i).framing p.1 ∈ (D.charts k).openSupport := by
        subst hki; exact D.movingPatch_mapsTo k ⟨p.1, hpk, rfl⟩
      rw [(D.disc' i).agrees_boundary p] at hmem
      exact Set.disjoint_left.mp (D.charts_avoid_boundary k i) hmem ⟨p, rfl⟩
    dsimp only [movedMap]
    rw [ite_eq_right hnot]
    exact (D.disc' i).agrees_boundary p
  have hdisjK : ∀ i, Disjoint (Set.range (movedMap i)) K := by
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hyK
    by_cases hmp : isMoving i p
    · rcases hmp with ⟨k, hki, hpk⟩
      exact Set.disjoint_left.mp (D.charts k).disjoint_openSupport_K
        (hmoved_of_moving hki hpk).2 hyK
    · dsimp only [movedMap] at hyK
      rw [ite_eq_right hmp] at hyK
      exact Set.disjoint_left.mp (D.disc' i).disjoint_K ⟨p, rfl⟩ hyK
  -- 5. Assemble each `FlatFramedDiskEmbedding (P.boundary i)`
  have : CompactSpace StandardHandle := compactSpace_standardHandle
  let emb : ∀ i, FlatFramedDiskEmbedding (P.boundary i) := fun i =>
    { map := movedMap i
      isEmbedding := ((hcont i).isClosedEmbedding fun p₁ p₂ h =>
        (hglobal_inj i i p₁ p₂ h).2).isEmbedding
      isOpen_interior := hopen_int i
      agrees_boundary := hagrees i
      disjoint_obstacle := hdisjK i }
  -- 6. Bidirectional `< δ₃` hop from every `z ∈ Set.range (emb i).map` to `Set.range (D.disc' i).framing`!
  have hhop : ∀ (i : ι) (z : M), z ∈ Set.range (emb i).map →
      ∃ a ∈ Set.range (D.disc' i).framing,
        dist (r z) (r a) < δ₃ (r z) ∧ dist (r a) (r z) < δ₃ (r a) := by
    rintro i _ ⟨p, rfl⟩
    by_cases hmp : isMoving i p
    · rcases hmp with ⟨k, hki, hpk⟩
      have hfp : (D.disc' i).framing p ∈ (D.charts k).carrier :=
        (D.charts k).openSupport_subset_carrier (by subst hki; exact D.movingPatch_mapsTo k ⟨p, hpk, rfl⟩)
      have hmp_car : movedMap i p ∈ (D.charts k).carrier :=
        (D.charts k).openSupport_subset_carrier (hmoved_of_moving hki hpk).2
      exact ⟨(D.disc' i).framing p, ⟨p, rfl⟩,
        hW_small k _ hmp_car _ hfp, hW_small k _ hfp _ hmp_car⟩
    · have heq : movedMap i p = (D.disc' i).framing p := by
        dsimp only [movedMap]; exact ite_eq_right hmp
      refine ⟨(D.disc' i).framing p, ⟨p, rfl⟩, ?_, ?_⟩
      · change dist (r (movedMap i p)) (r ((D.disc' i).framing p)) < δ₃ (r (movedMap i p))
        rw [heq, dist_self]; exact δ₃.pos _
      · change dist (r ((D.disc' i).framing p)) (r (movedMap i p)) < δ₃ (r ((D.disc' i).framing p))
        rw [heq, dist_self]; exact δ₃.pos _
  -- 7. Control diameter `< ε` and global `LocallyFinite`!
  have hsmall : ∀ i, HasControlDiameter r ε (Set.range (emb i).map) := by
    intro i
    refine hasControlDiameter_of_chain (N := 3) (by omega) fun x hx y hy => ?_
    obtain ⟨ax, hax, hxa, _⟩ := hhop i x hx
    obtain ⟨ay, hay, _, hay'⟩ := hhop i y hy
    refine ⟨![x, ax, ay, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact hxa
    · exact D.disc'_small i ax hax ay hay
    · exact hay'
  have hlf : LocallyFinite (fun i => Set.range (emb i).map) := by
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r D.disc'_lf ?_
    intro R
    obtain ⟨M₀, _, hM₀⟩ := exists_bound_controlRadius_on_Iic δ₃ R
    refine ⟨R + M₀, fun i x hx hxR => ?_⟩
    obtain ⟨a, ha, hxa, _⟩ := hhop i x hx
    have hδx : δ₃ (r x) ≤ M₀ := hM₀ (r x) hxR
    have hra : (r a).1 ≤ R + M₀ := by
      have habs : |(r x).1 - (r a).1| < δ₃ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxa
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, ha, hra⟩
  refine ⟨{
    embedding := emb
    pairwise_disjoint := fun i j hij => by
      change Disjoint (Set.range (emb i).map) (Set.range (emb j).map)
      rw [Set.disjoint_left]
      rintro _ ⟨p, rfl⟩ ⟨q, hEq⟩
      exact hij (hglobal_inj j i q p hEq).1.symm
    locally_finite := hlf
    small := hsmall }⟩

/-- **Controlled Simultaneous 4D Whitney Move Along Pairwise Disjoint Flat Embedded Whitney Discs
(`controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs`)**:
Direct flat-embedding specialization of `controlledDETOutput_of_immersed_discs_and_disjoint_whitney_charts`:
given modified smooth framed immersed discs `disc' i` (`< chainControlRadius ε 3 _`) and a locally
finite, pairwise disjoint family of flat framed Whitney neighborhood embeddings
`W : ∀ k : κ, FlatFramedDiskEmbedding (b_W k)` (`< chainControlRadius ε 3 _`) whose converted flat
charts `Outer.flatChartOfEmbedding (W k)` pair all remaining self- and mutual intersections of
`disc'`, produces an unconditional **`ControlledDETOutput P ε`**! -/
theorem controlledDETOutput_of_immersed_discs_and_disjoint_flat_whitney_discs
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι κ : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (disc' : ∀ i, CInfFramedDisc (P.boundary i))
    (hdisc'_small : ∀ i, HasControlDiameter r (chainControlRadius ε 3 (by omega))
      (Set.range (disc' i).framing))
    (hdisc'_lf : LocallyFinite (fun i => Set.range (disc' i).framing))
    (hopen : ∀ (i : ι) (U : Set StandardHandle),
      U ⊆ handleInterior → IsOpen U → IsOpen ((disc' i).framing '' U))
    (b_W : κ → FramedDiskBoundary M K)
    (W : ∀ k : κ, FlatFramedDiskEmbedding (b_W k))
    (hW_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (W k₁).map) (Set.range (W k₂).map)))
    (hW_lf : LocallyFinite (fun k => Set.range (W k).map))
    (hW_small : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (Set.range (W k).map))
    (hW_avoid_bdy : ∀ k i, Disjoint (Set.range (W k).map) (Set.range (P.boundary i).map))
    (movingDisc : κ → ι)
    (movingPatch : κ → Set StandardHandle)
    (hmp_open : ∀ k, IsOpen (movingPatch k))
    (hmp_maps : ∀ k, (disc' (movingDisc k)).framing '' movingPatch k ⊆
      Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4)
    (hmp_fr : ∀ k (p : StandardHandle),
      p ∈ closure (movingPatch k) \ movingPatch k →
      (disc' (movingDisc k)).framing p ∉ Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4)
    (hout_emb : ∀ i₁ i₂ (p₁ p₂ : StandardHandle),
      (disc' i₁).framing p₁ ∉ (⋃ k, Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4) →
      (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂)
    (hmov_inj : ∀ k, Set.InjOn (disc' (movingDisc k)).framing (movingPatch k))
    (hmov_A' : ∀ k, (disc' (movingDisc k)).framing '' movingPatch k ⊆
      Outer.flatChartOfEmbedding (W k) '' thickModelSheetA')
    (hstat_B : ∀ k i (p : StandardHandle),
      (disc' i).framing p ∈ Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4 →
      ¬ (movingDisc k = i ∧ p ∈ movingPatch k) →
      (disc' i).framing p ∈ Outer.flatChartOfEmbedding (W k) '' thickModelSheetB)
    (hstat_inj : ∀ k i₁ i₂ (p₁ p₂ : StandardHandle),
      (disc' i₁).framing p₁ ∈ Outer.flatChartOfEmbedding (W k) '' Metric.ball (0 : Euc 4) 4 →
      ¬ (movingDisc k = i₁ ∧ p₁ ∈ movingPatch k) →
      ¬ (movingDisc k = i₂ ∧ p₂ ∈ movingPatch k) →
      (disc' i₁).framing p₁ = (disc' i₂).framing p₂ → i₁ = i₂ ∧ p₁ = p₂) :
    Nonempty (ControlledDETOutput P.toControlledSmoothFramedDETInput.toControlledDETInput ε) := by
  let charts : κ → FlatWhitneyMoveChart M K := fun k =>
    FlatWhitneyMoveChart.ofFlatEmbedding Subset.rfl (W k)
  have hsub_W : ∀ k, (charts k).carrier ⊆ Set.range (W k).map := fun k =>
    FlatWhitneyMoveChart.ofFlatEmbedding_carrier_subset Subset.rfl (W k)
  have hsub_open : ∀ k, (charts k).openSupport ⊆ Set.range (W k).map := fun k =>
    (charts k).openSupport_subset_carrier.trans (hsub_W k)
  let D : ImmersedDiscWhitneyData P (chainControlRadius ε 3 (by omega)) :=
    { disc' := disc'
      disc'_small := hdisc'_small
      disc'_lf := hdisc'_lf
      framing_open_on_interior := hopen
      κ := κ
      chartRadius := chainControlRadius ε 3 (by omega)
      charts := charts
      charts_small := fun k => (hW_small k).mono (hsub_W k)
      charts_lf := hW_lf.subset hsub_open
      charts_disj := fun k₁ k₂ hne => (hW_pw hne).mono (hsub_open k₁) (hsub_open k₂)
      charts_avoid_boundary := fun k i => (hW_avoid_bdy k i).mono_left (hsub_open k)
      movingDisc := movingDisc
      movingPatch := movingPatch
      movingPatch_open := hmp_open
      movingPatch_mapsTo := hmp_maps
      movingPatch_frontier_outside := hmp_fr
      outside_embedded := hout_emb
      moving_injOn := hmov_inj
      moving_in_modelA' := hmov_A'
      stationary_in_modelB := hstat_B
      stationary_inj := hstat_inj }
  exact controlledDETOutput_of_immersed_discs_and_disjoint_whitney_charts P D D.charts_small

end SimultaneousWhitneyMove4D

/-! ## Part 2 — Controlled Multi-Chart Sphere-Factory Contraction & Tubing Algebra (BKKPR Prop. 16.1–16.2) -/

section GeometricCassonAndSphereFactory

/-! ### 2.1 Smooth 2D Trace Helpers for Chart-Lifted Contractions & Parallel Tubes -/

/-- Any `C^∞` map `g : Euc 2 → Euc 4` mapping `A ⊆ Euc 2` into `Metric.closedBall 0 R` inside a
smooth chart `C : SmoothChart4D M K` (`0 < R`, `R * C.scale < C.radius`) automatically produces an
`IsSmooth2DTrace` subset `(C.scaledEmbed ∘ g) '' A` of `M`! -/
lemma isSmooth2DTrace_scaledEmbed_comp
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K)
    {R : ℝ} (hR_pos : 0 < R) (hR_lt : R * C.scale < C.radius)
    {g : Euc 2 → Euc 4} (hg : ContDiff ℝ ∞ g)
    {A : Set (Euc 2)} (hA : ∀ p ∈ A, g p ∈ Metric.closedBall (0 : Euc 4) R) :
    IsSmooth2DTrace ((C.scaledEmbed ∘ g) '' A) := by
  have hR_lt_div : R < C.radius / C.scale := (lt_div_iff₀ C.scale_pos).mpr hR_lt
  let rOut : ℝ := (R + C.radius / C.scale) / 2
  have hR_lt_out : R < rOut := by dsimp [rOut]; linarith
  have hout_lt : rOut < C.radius / C.scale := by dsimp [rOut]; linarith
  let bump : ContDiffBump (0 : Euc 4) :=
    { rIn := R
      rOut := rOut
      rIn_pos := hR_pos
      rIn_lt_rOut := hR_lt_out }
  let β : Euc 4 → Euc 4 := fun x => bump x • x
  have hβ_cd : ContDiff ℝ ∞ β := bump.contDiff.smul contDiff_id
  have hβ_eq : ∀ x ∈ Metric.closedBall (0 : Euc 4) R, β x = x := fun x hx => by
    have hb1 : bump x = 1 := bump.one_of_mem_closedBall hx
    simp [β, hb1]
  have hβ_closed : ∀ x : Euc 4,
      C.scaledAffine (β x) ∈ Metric.closedBall C.center C.radius := by
    intro x
    rw [Metric.mem_closedBall, SmoothChart4D.scaledAffine, dist_eq_norm, add_sub_cancel_left,
      norm_smul, Real.norm_eq_abs, abs_of_pos C.scale_pos]
    have hβ_le : ‖β x‖ ≤ rOut := by
      by_cases hx : ‖x‖ < rOut
      · dsimp [β]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg bump.nonneg]
        nlinarith [bump.le_one (x := x), norm_nonneg x]
      · have hb0 : bump x = 0 :=
          bump.zero_of_le_dist (by rw [dist_zero_right]; exact not_lt.mp hx)
        simp [β, hb0]
        linarith
    have hmul := (lt_div_iff₀ C.scale_pos).mp hout_lt
    nlinarith [C.scale_pos]
  have hAff_cd : ContDiff ℝ ∞ C.scaledAffine :=
    contDiff_const.add (contDiff_const_smul C.scale)
  have hmax : C.e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    C.e_mem_atlas
  let F : Euc 2 → M := fun p => C.e.symm (C.scaledAffine (β (g p)))
  have hF_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc 4)) ∞ F := by
    intro p
    have hsymm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm
        (C.scaledAffine (β (g p))) :=
      (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
        (C.e.open_target.mem_nhds (C.closedBall_subset_target (hβ_closed (g p))))
    exact hsymm.comp p ((hAff_cd.comp (hβ_cd.comp hg)).contMDiff.contMDiffAt)
  have hEq : (C.scaledEmbed ∘ g) '' A = F '' A := by
    ext y
    simp only [Set.mem_image, Function.comp_apply, F, SmoothChart4D.scaledEmbed]
    constructor
    · rintro ⟨p, hpA, rfl⟩
      exact ⟨p, hpA, by rw [hβ_eq (g p) (hA p hpA)]⟩
    · rintro ⟨p, hpA, rfl⟩
      exact ⟨p, hpA, by rw [hβ_eq (g p) (hA p hpA)]⟩
  rw [hEq]
  exact isSmooth2DTrace_of_contMDiff_euc2 hF_sm A

private lemma euc4_norm_sq_local (x : Euc4) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euc2_norm_sq_local (p : Euc2) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma mem_closedBall_euc4_of_sq_le_local {x : Euc4} {R : ℝ} (hR : 0 ≤ R)
    (hsq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ R ^ 2) :
    x ∈ Metric.closedBall (0 : Euc4) R := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖x‖ ^ 2 ≤ R ^ 2 := by rw [euc4_norm_sq_local]; exact hsq
  nlinarith [norm_nonneg x]

private lemma contractionDiscEmb_mem_closedBall4 {p : Euc2}
    (hp : p ∈ Metric.closedBall (0 : Euc2) 1) :
    DiffTop.contractionDiscEmb p ∈ Metric.closedBall (0 : Euc4) 4 := by
  have hp_norm : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_local]; nlinarith [norm_nonneg p]
  have h1 : DiffTop.contractionDiscEmb p 0 ^ 2 + DiffTop.contractionDiscEmb p 1 ^ 2 ≤ 1 := by
    rw [DiffTop.contractionDiscEmb_norm_sq_fst, div_le_one (DiffTop.contractionD_pos _)]
    linarith [DiffTop.contractionD_identity (p 0) (p 1)]
  have h2 : DiffTop.contractionDiscEmb p 2 ^ 2 + DiffTop.contractionDiscEmb p 3 ^ 2 ≤ 1 := by
    rw [DiffTop.contractionDiscEmb_norm_sq_snd, div_le_one (DiffTop.contractionD_pos _)]
    linarith [DiffTop.contractionD_identity (p 1) (p 0)]
  exact mem_closedBall_euc4_of_sq_le_local (by norm_num) (by linarith)

private lemma contrGamma_le_one_local (v : ℝ) : DiffTop.contrGamma v ≤ 1 := by
  unfold DiffTop.contrGamma
  by_cases hp : |v - 1 / 2| < 2 * DiffTop.contrDelta
  · have hn : 2 * DiffTop.contrDelta ≤ |v + 1 / 2| := by
      rw [abs_lt] at hp; rw [le_abs]; left
      norm_num [DiffTop.contrDelta] at hp ⊢; linarith
    rw [DiffTop.contrGammaNeg_eq_zero_of_abs_ge hn, add_zero]
    exact DiffTop.kinkGamma_le_one _
  · push Not at hp
    rw [DiffTop.contrGammaPos_eq_zero_of_abs_ge hp, zero_add]
    exact DiffTop.kinkGamma_le_one _

private lemma abs_contractionH_le_local {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |DiffTop.contractionH s| ≤ 3 / 2 := by
  unfold DiffTop.contractionH
  have hD : (1 / 2 : ℝ) ≤ DiffTop.contractionD s := DiffTop.contractionD_ge_half s
  have hsq : (1 / 2 : ℝ) < Real.sqrt (DiffTop.contractionD s) := by
    have hnn := Real.sqrt_nonneg (DiffTop.contractionD s)
    have hq := Real.sq_sqrt (by linarith : 0 ≤ DiffTop.contractionD s)
    nlinarith
  have hsq_pos : 0 < Real.sqrt (DiffTop.contractionD s) := by linarith
  rw [abs_div, abs_of_pos hsq_pos, div_le_iff₀ hsq_pos]
  have habs : |s - 1 / 4| ≤ 3 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma contractionDiscImm_mem_closedBall4 {p : Euc2}
    (hp : p ∈ Metric.closedBall (0 : Euc2) 1) :
    DiffTop.contractionDiscImm p ∈ Metric.closedBall (0 : Euc4) 4 := by
  have hp_norm : ‖p‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_local]; nlinarith [norm_nonneg p]
  have hu1 : |p 0| ≤ 1 := by
    have h : p 0 ^ 2 ≤ 1 := by linarith [sq_nonneg (p 1)]
    rw [← sq_abs] at h; nlinarith [abs_nonneg (p 0)]
  have hv1 : |p 1| ≤ 1 := by
    have h : p 1 ^ 2 ≤ 1 := by linarith [sq_nonneg (p 0)]
    rw [← sq_abs] at h; nlinarith [abs_nonneg (p 1)]
  have hG_gt : ∀ t : ℝ, (1 / 2 : ℝ) < DiffTop.contractionG t := fun t => by
    have hD := DiffTop.contractionD_ge_half (t ^ 2)
    have hsq := DiffTop.contractionG_sq t
    have hpos := DiffTop.contractionG_pos t
    nlinarith
  have hx0 : |DiffTop.contractionDiscImm p 0| ≤ 2 := by
    change |p 0 / DiffTop.contractionG (p 1) *
        (1 - 2 * DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1))| ≤ 2
    rw [abs_mul, abs_div, abs_of_pos (DiffTop.contractionG_pos _)]
    have hα0 := DiffTop.kinkAlpha_nonneg (p 0 / DiffTop.contrDelta)
    have hα1 := DiffTop.kinkAlpha_le_one (p 0 / DiffTop.contrDelta)
    have hΓ0 : 0 ≤ DiffTop.contrGamma (p 1) :=
      add_nonneg (DiffTop.kinkGamma_nonneg _) (DiffTop.kinkGamma_nonneg _)
    have hΓ1 := contrGamma_le_one_local (p 1)
    have hfac : |1 - 2 * DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1)| ≤ 1 :=
      abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hdiv : |p 0| / DiffTop.contractionG (p 1) ≤ 2 := by
      rw [div_le_iff₀ (DiffTop.contractionG_pos _)]; linarith [hG_gt (p 1)]
    nlinarith [abs_nonneg (1 - 2 * DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) *
      DiffTop.contrGamma (p 1))]
  have hx1 : |DiffTop.contractionDiscImm p 1| ≤ 3 / 2 := by
    change |DiffTop.contractionH (p 1 ^ 2)| ≤ 3 / 2
    exact abs_contractionH_le_local (sq_nonneg _) (by nlinarith [sq_nonneg (p 0)])
  have hsFlat_bounds : 0 ≤ DiffTop.sFlat (p 0) (p 1) ∧ DiffTop.sFlat (p 0) (p 1) ≤ 1 := by
    unfold DiffTop.sFlat
    have hβ0 := DiffTop.flatBeta_nonneg (p 0)
    have hβ1 := DiffTop.flatBeta_le_one (p 0)
    have hΓ0 := DiffTop.flatGamma_nonneg (p 1)
    have hΓ1 := DiffTop.flatGamma_le_one (p 1)
    have h1 : 0 ≤ 1 - DiffTop.flatBeta (p 0) * DiffTop.flatGamma (p 1) := by nlinarith
    have h2 : 1 - DiffTop.flatBeta (p 0) * DiffTop.flatGamma (p 1) ≤ 1 := by nlinarith
    exact ⟨mul_nonneg (sq_nonneg _) h1, by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]⟩
  have hterm_pos : |(p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
      DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1)| ≤ 3 / 10 := by
    by_cases hv : 2 * DiffTop.contrDelta ≤ |p 1 - 1 / 2|
    · rw [DiffTop.contrGammaPos_eq_zero_of_abs_ge hv, mul_zero, abs_zero]; norm_num
    · push Not at hv
      by_cases hu : 7 ≤ (p 0 / DiffTop.contrDelta) ^ 2
      · rw [DiffTop.kinkEta_eq_zero_of_sq_ge hu, mul_zero, zero_mul, abs_zero]; norm_num
      · push Not at hu
        have hu3 : |p 0 / DiffTop.contrDelta| ≤ 3 := by
          rw [← sq_abs] at hu; nlinarith [abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hη0 := DiffTop.kinkEta_nonneg (p 0 / DiffTop.contrDelta)
        have hη1 := DiffTop.kinkEta_le_one (p 0 / DiffTop.contrDelta)
        have hγ0 : 0 ≤ DiffTop.contrGammaPos (p 1) := DiffTop.kinkGamma_nonneg _
        have hγ1 : DiffTop.contrGammaPos (p 1) ≤ 1 := DiffTop.kinkGamma_le_one _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hγ0]
        have hprod1 : |p 1 - 1 / 2| * |p 0 / DiffTop.contrDelta| ≤ 3 / 10 := by
          norm_num [DiffTop.contrDelta] at hv
          nlinarith [abs_nonneg (p 1 - 1 / 2), abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hprod2 : DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1) ≤ 1 := by
          nlinarith
        nlinarith [mul_nonneg (abs_nonneg (p 1 - 1 / 2)) (abs_nonneg (p 0 / DiffTop.contrDelta))]
  have hterm_neg : |(p 1 + 1 / 2) * (p 0 / DiffTop.contrDelta) *
      DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1)| ≤ 3 / 10 := by
    by_cases hv : 2 * DiffTop.contrDelta ≤ |p 1 + 1 / 2|
    · rw [DiffTop.contrGammaNeg_eq_zero_of_abs_ge hv, mul_zero, abs_zero]; norm_num
    · push Not at hv
      by_cases hu : 7 ≤ (p 0 / DiffTop.contrDelta) ^ 2
      · rw [DiffTop.kinkEta_eq_zero_of_sq_ge hu, mul_zero, zero_mul, abs_zero]; norm_num
      · push Not at hu
        have hu3 : |p 0 / DiffTop.contrDelta| ≤ 3 := by
          rw [← sq_abs] at hu; nlinarith [abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hη0 := DiffTop.kinkEta_nonneg (p 0 / DiffTop.contrDelta)
        have hη1 := DiffTop.kinkEta_le_one (p 0 / DiffTop.contrDelta)
        have hγ0 : 0 ≤ DiffTop.contrGammaNeg (p 1) := DiffTop.kinkGamma_nonneg _
        have hγ1 : DiffTop.contrGammaNeg (p 1) ≤ 1 := DiffTop.kinkGamma_le_one _
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hγ0]
        have hprod1 : |p 1 + 1 / 2| * |p 0 / DiffTop.contrDelta| ≤ 3 / 10 := by
          norm_num [DiffTop.contrDelta] at hv
          nlinarith [abs_nonneg (p 1 + 1 / 2), abs_nonneg (p 0 / DiffTop.contrDelta)]
        have hprod2 : DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1) ≤ 1 := by
          nlinarith
        nlinarith [mul_nonneg (abs_nonneg (p 1 + 1 / 2)) (abs_nonneg (p 0 / DiffTop.contrDelta))]
  have hx2 : |DiffTop.contractionDiscImm p 2| ≤ 21 / 10 := by
    change |DiffTop.contractionH (DiffTop.sFlat (p 0) (p 1)) +
        (p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
          DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1) +
        (p 1 + 1 / 2) * (p 0 / DiffTop.contrDelta) *
          DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1)| ≤ 21 / 10
    have hH := abs_contractionH_le_local hsFlat_bounds.1 hsFlat_bounds.2
    have ht1 := abs_add_le
      (DiffTop.contractionH (DiffTop.sFlat (p 0) (p 1)) +
        (p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
          DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1))
      ((p 1 + 1 / 2) * (p 0 / DiffTop.contrDelta) *
        DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaNeg (p 1))
    have ht2 := abs_add_le
      (DiffTop.contractionH (DiffTop.sFlat (p 0) (p 1)))
      ((p 1 - 1 / 2) * (p 0 / DiffTop.contrDelta) *
        DiffTop.kinkEta (p 0 / DiffTop.contrDelta) * DiffTop.contrGammaPos (p 1))
    linarith
  have hx3 : |DiffTop.contractionDiscImm p 3| ≤ 41 / 20 := by
    change |p 1 / DiffTop.gFlat (p 0) (p 1) +
        (1 / 20 : ℝ) * (1 - (p 0 / DiffTop.contrDelta) ^ 2) *
          DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1)| ≤ 41 / 20
    have hgF_gt : (1 / 2 : ℝ) < DiffTop.gFlat (p 0) (p 1) := by
      unfold DiffTop.gFlat
      have hD := DiffTop.contractionD_ge_half (DiffTop.sFlat (p 0) (p 1))
      have hnn := Real.sqrt_nonneg (DiffTop.contractionD (DiffTop.sFlat (p 0) (p 1)))
      have hq := Real.sq_sqrt (by linarith : 0 ≤ DiffTop.contractionD (DiffTop.sFlat (p 0) (p 1)))
      nlinarith
    have hgF_pos : 0 < DiffTop.gFlat (p 0) (p 1) := by linarith
    have hdiv : |p 1 / DiffTop.gFlat (p 0) (p 1)| ≤ 2 := by
      rw [abs_div, abs_of_pos hgF_pos, div_le_iff₀ hgF_pos]; linarith
    have hbump : |(1 / 20 : ℝ) * (1 - (p 0 / DiffTop.contrDelta) ^ 2) *
        DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1)| ≤ 1 / 20 := by
      by_cases hu : 2 ≤ (p 0 / DiffTop.contrDelta) ^ 2
      · rw [DiffTop.kinkAlpha_eq_zero_of_sq_ge hu, mul_zero, zero_mul, abs_zero]; norm_num
      · push Not at hu
        have h1u : |1 - (p 0 / DiffTop.contrDelta) ^ 2| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg (p 0 / DiffTop.contrDelta)]⟩
        have hα0 := DiffTop.kinkAlpha_nonneg (p 0 / DiffTop.contrDelta)
        have hα1 := DiffTop.kinkAlpha_le_one (p 0 / DiffTop.contrDelta)
        have hΓ0 : 0 ≤ DiffTop.contrGamma (p 1) :=
          add_nonneg (DiffTop.kinkGamma_nonneg _) (DiffTop.kinkGamma_nonneg _)
        have hΓ1 := contrGamma_le_one_local (p 1)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20),
          abs_of_nonneg hα0, abs_of_nonneg hΓ0]
        have hprod1 : (1 / 20 : ℝ) * |1 - (p 0 / DiffTop.contrDelta) ^ 2| ≤ 1 / 20 := by linarith
        have hprod2 : DiffTop.kinkAlpha (p 0 / DiffTop.contrDelta) * DiffTop.contrGamma (p 1) ≤ 1 := by
          nlinarith
        nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)
          (abs_nonneg (1 - (p 0 / DiffTop.contrDelta) ^ 2))]
    exact (abs_add_le _ _).trans (by linarith)
  have hsq_le : ∀ a b : ℝ, |a| ≤ b → a ^ 2 ≤ b ^ 2 := fun a b hab => by
    rw [← sq_abs]; nlinarith [abs_nonneg a]
  exact mem_closedBall_euc4_of_sq_le_local (by norm_num) (by
    have s0 := hsq_le _ _ hx0
    have s1 := hsq_le _ _ hx1
    have s2 := hsq_le _ _ hx2
    have s3 := hsq_le _ _ hx3
    linarith)

/-- **Chart-Lifted Symmetric Contraction with Certified `IsSmooth2DTrace`**:
Constructs `ManifoldSymmetricContractionData C` (`4 * C.scale < C.radius`) explicitly from
`DiffTop.contractionDiscEmb` and `DiffTop.contractionDiscImm` and certifies BOTH
`IsSmooth2DTrace (D.discEmb '' Metric.closedBall 0 1)` and
`IsSmooth2DTrace (D.discImm '' Metric.closedBall 0 1)`! -/
theorem manifold_symmetric_contraction_with_smoothTrace
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (hR : 4 * C.scale < C.radius) :
    ∃ D : ManifoldSymmetricContractionData C,
      D.discEmb = C.scaledEmbed ∘ DiffTop.contractionDiscEmb ∧
      D.discImm = C.scaledEmbed ∘ DiffTop.contractionDiscImm ∧
      IsSmooth2DTrace (D.discEmb '' Metric.closedBall (0 : Euc2) 1) ∧
      IsSmooth2DTrace (D.discImm '' Metric.closedBall (0 : Euc2) 1) := by
  have hm := DiffTop.model_symmetric_contraction_4d
  let S := DiffTop.modelCappedSurface4D
  let discEmb : Euc2 → M := C.scaledEmbed ∘ DiffTop.contractionDiscEmb
  let discImm : Euc2 → M := C.scaledEmbed ∘ DiffTop.contractionDiscImm
  have hRle : 4 * C.scale ≤ C.radius := hR.le
  have hEmb4 := C.scaledEmbed_isEmbedding hRle
  have hEmb_sub4 : DiffTop.contractionDiscEmb '' Metric.closedBall (0 : Euc2) 1 ⊆
      Metric.closedBall (0 : Euc4) 4 := by
    rintro _ ⟨p, hp, rfl⟩; exact contractionDiscEmb_mem_closedBall4 hp
  have hImm_sub4 : DiffTop.contractionDiscImm '' Metric.closedBall (0 : Euc2) 1 ⊆
      Metric.closedBall (0 : Euc4) 4 := by
    rintro _ ⟨p, hp, rfl⟩; exact contractionDiscImm_mem_closedBall4 hp
  have hEmb_ball_sub4 : DiffTop.contractionDiscEmb '' Metric.ball (0 : Euc2) 1 ⊆
      Metric.closedBall (0 : Euc4) 4 :=
    (Set.image_mono Metric.ball_subset_closedBall).trans hEmb_sub4
  have hD_emb_sub : discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rw [Set.image_comp]; exact Set.image_mono hEmb_sub4
  have hD_imm_sub : discImm '' Metric.closedBall (0 : Euc2) 1 ⊆
      C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rw [Set.image_comp]; exact Set.image_mono hImm_sub4
  have hT_sub4 : DiffTop.modelCliffordTorus ⊆ Metric.closedBall (0 : Euc4) 4 := fun x hx =>
    mem_closedBall_euc4_of_sq_le_local (by norm_num) (by linarith [hx.1, hx.2])
  have hCapA_sub4 : DiffTop.modelCapA ⊆ Metric.closedBall (0 : Euc4) 4 := fun x hx =>
    mem_closedBall_euc4_of_sq_le_local (by norm_num) (by rw [hx.2.1, hx.2.2]; linarith [hx.1])
  have hCapB_sub4 : DiffTop.modelCapB ⊆ Metric.closedBall (0 : Euc4) 4 := fun x hx =>
    mem_closedBall_euc4_of_sq_le_local (by norm_num) (by rw [hx.1, hx.2.1]; linarith [hx.2.2])
  have hD_emb_isEmb : Topology.IsEmbedding ((Metric.closedBall (0 : Euc2) 1).domRestrict discEmb) := by
    let g : Metric.closedBall (0 : Euc2) 1 → Metric.closedBall (0 : Euc4) 4 :=
      fun p => ⟨DiffTop.contractionDiscEmb p.1, contractionDiscEmb_mem_closedBall4 p.2⟩
    have hg_emb : Topology.IsEmbedding g := by
      rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
      exact hm.2.2.2.2.2.2.1
    exact hEmb4.comp hg_emb
  let D : ManifoldSymmetricContractionData C :=
    { torusM := C.scaledEmbed '' S.torus
      bodyM := C.scaledEmbed '' S.body
      bdryM := C.scaledEmbed '' S.bdry
      capAM := C.scaledEmbed '' S.capA
      capBM := C.scaledEmbed '' S.capB
      discEmb := discEmb
      discImm := discImm
      emb_boundary := by rw [Set.image_comp, hm.2.1]
      emb_ball_disjoint_torus := by
        rw [Set.image_comp]
        exact C.scaledEmbed_disjoint hRle hEmb_ball_sub4 hT_sub4 hm.2.2.1
      emb_disjoint_caps := by
        rw [Set.image_comp, ← Set.image_union]
        exact C.scaledEmbed_disjoint hRle hEmb_sub4 (union_subset hCapA_sub4 hCapB_sub4) hm.2.2.2.1
      emb_injOn := fun p hp q hq hEq =>
        hm.2.2.2.2.1 hp hq
          (C.scaledEmbed_injOn hRle (contractionDiscEmb_mem_closedBall4 hp)
            (contractionDiscEmb_mem_closedBall4 hq) hEq)
      emb_isEmbedding := hD_emb_isEmb
      emb_isCompact := by
        rw [Set.image_comp]
        exact C.scaledEmbed_isCompact hRle hEmb_sub4
          ((isCompact_closedBall _ _).image hm.1.continuous)
      emb_subset := hD_emb_sub
      emb_disjoint_K := C.disjoint_K.mono_left (hD_emb_sub.trans (C.scaledEmbed_subset_imgBall hRle))
      imm_agrees_sphere := fun p hp => congrArg C.scaledEmbed (hm.2.2.2.2.2.2.2.2.1 p hp)
      imm_boundary := by rw [Set.image_comp, hm.2.2.2.2.2.2.2.2.2.1]
      imm_pos_double := congrArg C.scaledEmbed hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      imm_neg_double := congrArg C.scaledEmbed hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      imm_double_points := fun p hp q hq hEq =>
        hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp q hq
          (C.scaledEmbed_injOn hRle (contractionDiscImm_mem_closedBall4 hp)
            (contractionDiscImm_mem_closedBall4 hq) hEq)
      imm_pos_sign := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      imm_neg_sign := hm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      imm_isCompact := by
        rw [Set.image_comp]
        exact C.scaledEmbed_isCompact hRle hImm_sub4
          ((isCompact_closedBall _ _).image hm.2.2.2.2.2.2.2.1.continuous)
      imm_subset := hD_imm_sub
      imm_disjoint_K := C.disjoint_K.mono_left (hD_imm_sub.trans (C.scaledEmbed_subset_imgBall hRle)) }
  refine ⟨D, rfl, rfl, ?_, ?_⟩
  · exact isSmooth2DTrace_scaledEmbed_comp C (by norm_num) hR
      DiffTop.contractionDiscEmb_contDiff (fun _ hp => contractionDiscEmb_mem_closedBall4 hp)
  · exact isSmooth2DTrace_scaledEmbed_comp C (by norm_num) hR
      DiffTop.contractionDiscImm_contDiff (fun _ hp => contractionDiscImm_mem_closedBall4 hp)

/-- **Parallel Smooth Annulus Tubes inside Any `SmoothChart4D M K`**:
Constructs `k` pairwise disjoint compact annulus tubes `tubes : Fin k → Set M` inside `C.imgBall \ K`
(`tubes j ≃ₜ [-1, 1] × S¹`, disjoint from `PlaneA`) AND proves **`IsSmooth2DTrace (tubes j)`**! -/
theorem exists_parallel_smooth_annulus_tubes_in_chart
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} (C : SmoothChart4D M K) (k : ℕ) :
    ∃ (R : ℝ) (hR : 0 < R) (tubes : Fin k → Set M),
      let C' := C.rescale R hR
      (∀ j, tubes j ⊆ C.imgBall) ∧
      (∀ j, Disjoint (tubes j) K) ∧
      (∀ j, IsCompact (tubes j)) ∧
      (∀ j, IsSmooth2DTrace (tubes j)) ∧
      (∀ j, Disjoint (tubes j) (C'.scaledEmbed '' (DiffTop.PlaneA ∩ Metric.closedBall (0 : Euc4) R))) ∧
      Pairwise (fun j₁ j₂ => Disjoint (tubes j₁) (tubes j₂)) ∧
      (∀ j, Nonempty (tubes j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) := by
  obtain ⟨ε, y, _, _, hε_bounds, hdisjA, hpair_shift, hhomeo⟩ :=
    DiffTop.tubedSurface_parallel_pushoffs k
  let Y : ℝ := ∑ j : Fin k, |y j|
  have hY_nonneg : 0 ≤ Y := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let R₀ : ℝ := Y + 2
  let R : ℝ := Y + 3
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let C' := C.rescale R hR_pos
  have hRmul : R * C'.scale ≤ C'.radius := le_of_eq (C.rescale_mul_scale R hR_pos)
  have hR₀_lt : R₀ * C'.scale < C'.radius := by
    have heq := C.rescale_mul_scale R hR_pos
    have hlt : R₀ < R := by dsimp [R₀, R]; linarith
    nlinarith [C'.scale_pos]
  let coreEuc : Fin k → Set Euc4 := fun j =>
    {x ∈ DiffTop.ShiftedTubedSurface (y j) (ε j) | x 2 ^ 2 + x 3 ^ 2 ≤ 1}
  have hcore_subR₀ : ∀ j : Fin k, coreEuc j ⊆ Metric.closedBall (0 : Euc4) R₀ := by
    intro j z ⟨⟨x, hxT, hzx⟩, h23⟩
    have hyj : |y j| ≤ Y :=
      Finset.single_le_sum (f := fun l : Fin k => |y l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hx0sq : x 0 ^ 2 ≤ 1 := by
      rcases hxT with (⟨hS0, _⟩ | ⟨h0a, h0b, _, _⟩) | ⟨hS1, _⟩
      · rw [hS0.1]; norm_num
      · nlinarith
      · rw [hS1.1]; norm_num
    have hx1 : x 1 = 0 := by
      rcases hxT with (⟨hS0, _⟩ | ⟨_, _, h1, _⟩) | ⟨hS1, _⟩
      · exact hS0.2
      · exact h1
      · exact hS1.2
    have hz0 : z 0 = x 0 := by rw [← hzx]; change x 0 + 0 = x 0; ring
    have hz1 : z 1 = y j := by rw [← hzx]; change x 1 + y j = y j; rw [hx1, zero_add]
    have hz1sq : z 1 ^ 2 ≤ Y ^ 2 := by rw [hz1, ← sq_abs]; nlinarith [abs_nonneg (y j)]
    exact mem_closedBall_euc4_of_sq_le_local hR₀_pos.le (by rw [hz0]; dsimp [R₀]; nlinarith)
  have hcore_subR : ∀ j : Fin k, coreEuc j ⊆ Metric.closedBall (0 : Euc4) R := fun j =>
    (hcore_subR₀ j).trans (Metric.closedBall_subset_closedBall (by dsimp [R₀, R]; linarith))
  have hcore_cpt : ∀ j : Fin k, IsCompact (coreEuc j) := by
    intro j
    obtain ⟨e⟩ := hhomeo j
    have : CompactSpace (coreEuc j) := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr this
  let tubes : Fin k → Set M := fun j => C'.scaledEmbed '' coreEuc j
  have hEmbR := C'.scaledEmbed_isEmbedding hRmul
  have htubes_imgBall : ∀ j, tubes j ⊆ C.imgBall := fun j =>
    (Set.image_mono (hcore_subR j)).trans (C'.scaledEmbed_subset_imgBall hRmul)
  -- Prove `IsSmooth2DTrace (tubes j)` by covering `coreEuc j` with 3 explicit `C^∞` 2D parametrizations!
  have htubes_trace : ∀ j : Fin k, IsSmooth2DTrace (tubes j) := by
    intro j
    have hyj : |y j| ≤ Y :=
      Finset.single_le_sum (f := fun l : Fin k => |y l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have hyjsq : y j ^ 2 ≤ Y ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (y j)]
    have hεj_pos : 0 < ε j := (hε_bounds j).1
    have hεj_lt : ε j < 1 / 4 := (hε_bounds j).2
    let toEuc4 : (Euc 2 → ℝ) → (Euc 2 → ℝ) → (Euc 2 → ℝ) → (Euc 2 → ℝ) → Euc 2 → Euc 4 :=
      fun f0 f1 f2 f3 u => WithLp.toLp 2 (fun i : Fin 4 => ![f0 u, f1 u, f2 u, f3 u] i)
    have hcd_toEuc4 : ∀ {f0 f1 f2 f3 : Euc 2 → ℝ},
        ContDiff ℝ ∞ f0 → ContDiff ℝ ∞ f1 → ContDiff ℝ ∞ f2 → ContDiff ℝ ∞ f3 →
        ContDiff ℝ ∞ (toEuc4 f0 f1 f2 f3) := fun {f0 f1 f2 f3} h0 h1 h2 h3 => by
      have hpi : ContDiff ℝ ∞ (fun u : Euc 2 => fun i : Fin 4 => ![f0 u, f1 u, f2 u, f3 u] i) := by
        refine contDiff_pi.mpr fun i => ?_
        fin_cases i <;> assumption
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
    let g0 : Euc 2 → Euc 4 := toEuc4 (fun _ => 0) (fun _ => y j) (fun u => u 0) (fun u => u 1)
    let g1 : Euc 2 → Euc 4 := toEuc4 (fun _ => 1) (fun _ => y j) (fun u => u 0) (fun u => u 1)
    let g2 : Euc 2 → Euc 4 := toEuc4 (fun u => u 0) (fun _ => y j)
      (fun u => ε j * Real.cos (u 1)) (fun u => ε j * Real.sin (u 1))
    have hc0 : ContDiff ℝ ∞ (fun u : Euc 2 => u 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hc1 : ContDiff ℝ ∞ (fun u : Euc 2 => u 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hg0 : ContDiff ℝ ∞ g0 := hcd_toEuc4 contDiff_const contDiff_const hc0 hc1
    have hg1 : ContDiff ℝ ∞ g1 := hcd_toEuc4 contDiff_const contDiff_const hc0 hc1
    have hg2 : ContDiff ℝ ∞ g2 := hcd_toEuc4 hc0 contDiff_const
      (contDiff_const.mul (Real.contDiff_cos.comp hc1))
      (contDiff_const.mul (Real.contDiff_sin.comp hc1))
    let A0 : Set (Euc 2) := Metric.closedBall (0 : Euc 2) 1
    let A2 : Set (Euc 2) := {u : Euc 2 | 0 ≤ u 0 ∧ u 0 ≤ 1}
    have hA0_sub : ∀ u ∈ A0, g0 u ∈ Metric.closedBall (0 : Euc 4) R₀ := fun u hu => by
      have hn : ‖u‖ ≤ 1 := by simpa [A0, Metric.mem_closedBall, dist_zero_right] using hu
      have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_local]; nlinarith [norm_nonneg u]
      exact mem_closedBall_euc4_of_sq_le_local hR₀_pos.le (by dsimp [g0, toEuc4, R₀]; nlinarith)
    have hA1_sub : ∀ u ∈ A0, g1 u ∈ Metric.closedBall (0 : Euc 4) R₀ := fun u hu => by
      have hn : ‖u‖ ≤ 1 := by simpa [A0, Metric.mem_closedBall, dist_zero_right] using hu
      have hsq : u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by rw [← euc2_norm_sq_local]; nlinarith [norm_nonneg u]
      exact mem_closedBall_euc4_of_sq_le_local hR₀_pos.le (by dsimp [g1, toEuc4, R₀]; nlinarith)
    have hA2_sub : ∀ u ∈ A2, g2 u ∈ Metric.closedBall (0 : Euc 4) R₀ := fun u hu => by
      have hcs : (ε j * Real.cos (u 1)) ^ 2 + (ε j * Real.sin (u 1)) ^ 2 = ε j ^ 2 := by
        have := Real.cos_sq_add_sin_sq (u 1); nlinarith
      exact mem_closedBall_euc4_of_sq_le_local hR₀_pos.le (by
        change u 0 ^ 2 + y j ^ 2 + (ε j * Real.cos (u 1)) ^ 2 + (ε j * Real.sin (u 1)) ^ 2 ≤ R₀ ^ 2
        have hu0 : u 0 ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        dsimp [R₀]; nlinarith)
    have hcov : coreEuc j ⊆ g0 '' A0 ∪ g1 '' A0 ∪ g2 '' A2 := by
      rintro z ⟨⟨x, hxT, rfl⟩, h23⟩
      have hz2 : (x + WithLp.toLp 2 ![0, y j, 0, 0]) 2 = x 2 := by change x 2 + 0 = x 2; ring
      have hz3 : (x + WithLp.toLp 2 ![0, y j, 0, 0]) 3 = x 3 := by change x 3 + 0 = x 3; ring
      have hx23 : x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by simpa [hz2, hz3] using h23
      rcases hxT with (⟨hS0, _⟩ | ⟨h0a, h0b, h1, hcirc⟩) | ⟨hS1, _⟩
      · left; left
        refine ⟨WithLp.toLp 2 ![x 2, x 3], ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖(WithLp.toLp 2 ![x 2, x 3] : Euc 2)‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
            rw [euc2_norm_sq_local]; rfl
          nlinarith [norm_nonneg (WithLp.toLp 2 ![x 2, x 3] : Euc 2)]
        · ext i; fin_cases i
          · change 0 = x 0 + 0; rw [hS0.1]; ring
          · change y j = x 1 + y j; rw [hS0.2]; ring
          · change x 2 = x 2 + 0; ring
          · change x 3 = x 3 + 0; ring
      · right
        let w : ℂ := ⟨x 2, x 3⟩
        have hw_norm : ‖w‖ = ε j := by
          have hsq : ‖w‖ ^ 2 = ε j ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
          nlinarith [norm_nonneg w]
        have hw_ne : w ≠ 0 := fun h0 => by rw [h0, norm_zero] at hw_norm; linarith
        refine ⟨WithLp.toLp 2 ![x 0, w.arg], ⟨h0a, h0b⟩, ?_⟩
        ext i; fin_cases i
        · change x 0 = x 0 + 0; ring
        · change y j = x 1 + y j; rw [h1]; ring
        · change ε j * Real.cos w.arg = x 2 + 0
          rw [Complex.cos_arg hw_ne, hw_norm]; field_simp [hεj_pos.ne']; change x 2 = x 2 + 0; ring
        · change ε j * Real.sin w.arg = x 3 + 0
          rw [Complex.sin_arg, hw_norm]; field_simp [hεj_pos.ne']; change x 3 = x 3 + 0; ring
      · left; right
        refine ⟨WithLp.toLp 2 ![x 2, x 3], ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖(WithLp.toLp 2 ![x 2, x 3] : Euc 2)‖ ^ 2 = x 2 ^ 2 + x 3 ^ 2 := by
            rw [euc2_norm_sq_local]; rfl
          nlinarith [norm_nonneg (WithLp.toLp 2 ![x 2, x 3] : Euc 2)]
        · ext i; fin_cases i
          · change 1 = x 0 + 0; rw [hS1.1]; ring
          · change y j = x 1 + y j; rw [hS1.2]; ring
          · change x 2 = x 2 + 0; ring
          · change x 3 = x 3 + 0; ring
    have hsubM : tubes j ⊆
        (C'.scaledEmbed ∘ g0) '' A0 ∪ (C'.scaledEmbed ∘ g1) '' A0 ∪ (C'.scaledEmbed ∘ g2) '' A2 := by
      intro p hp
      rcases hp with ⟨z, hz, rfl⟩
      rcases hcov hz with (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩
      · exact Or.inl (Or.inl ⟨u, hu, rfl⟩)
      · exact Or.inl (Or.inr ⟨u, hu, rfl⟩)
      · exact Or.inr ⟨u, hu, rfl⟩
    exact isSmooth2DTrace_mono hsubM
      (((isSmooth2DTrace_scaledEmbed_comp C' hR₀_pos hR₀_lt hg0 hA0_sub).union
        (isSmooth2DTrace_scaledEmbed_comp C' hR₀_pos hR₀_lt hg1 hA1_sub)).union
        (isSmooth2DTrace_scaledEmbed_comp C' hR₀_pos hR₀_lt hg2 hA2_sub))
  refine ⟨R, hR_pos, tubes, htubes_imgBall,
    fun j => C.disjoint_K.mono_left (htubes_imgBall j),
    fun j => C'.scaledEmbed_isCompact hRmul (hcore_subR j) (hcore_cpt j),
    htubes_trace,
    fun j => C'.scaledEmbed_disjoint hRmul (hcore_subR j) inter_subset_right
      ((hdisjA j).mono (fun _ hx => hx.1) inter_subset_left),
    fun j₁ j₂ hne => C'.scaledEmbed_disjoint hRmul (hcore_subR j₁) (hcore_subR j₂)
      ((hpair_shift j₁ j₂ hne).mono (fun _ hx => hx.1) (fun _ hx => hx.1)),
    fun j => ?_⟩
  obtain ⟨e⟩ := hhomeo j
  let f : coreEuc j → (tubes j : Set M) := fun z => ⟨C'.scaledEmbed z.1, ⟨z.1, z.2, rfl⟩⟩
  have hf_emb : Topology.IsEmbedding f := by
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    have hcomp : (Subtype.val ∘ f : coreEuc j → M) =
        ((Metric.closedBall (0 : Euc4) R).domRestrict C'.scaledEmbed) ∘
          (fun z => ⟨z.1, hcore_subR j z.2⟩) := rfl
    rw [hcomp]
    refine hEmbR.comp ?_
    rw [← Topology.IsEmbedding.subtypeVal.of_comp_iff]
    exact Topology.IsEmbedding.subtypeVal
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, z, hz, rfl⟩; exact ⟨⟨z, hz⟩, rfl⟩
  exact ⟨(hf_emb.toHomeomorphOfSurjective hf_surj).symm.trans e⟩

/-! ### 2.2 Controlled Geometric Casson Tubing Bound (BKKPR Prop. 16.1 Step 1) -/

/-- **Controlled Geometric Casson Tubing Bound (`controlled_geometric_casson_tubing_bound`)**:
Given ANY target continuous positive control radius `η : ControlRadius`, let
`δ := chainControlRadius η 5 (by omega)`. For ANY `P : SmoothCInfDETInput r δ K ι` and ANY
intersection multiplicity assignment `mult : ι → ι → ℕ` (recording how many parallel push-offs of
`g_j` are tubed into `f_i` for each meeting disc `j`, covering BOTH self-intersections `j = i` and
mutual intersections `j ≠ i`), unconditionally executes `Prop16GeometricSurgery.finite_meeting_discs`
and `Smooth4DSurgeryMoves.manifold_parallel_tubing_into_framed_dual`, producing compact tubed
configurations `TubedF i ⊆ M \ K` with:
- `Set.range (P.boundary i).map ⊆ TubedF i`,
- `CoreTraceF i ⊆ TubedF i` and `IsSmooth2DTrace (CoreTraceF i)`,
- `IsCompact (TubedF i)`, `Disjoint (TubedF i) K`,
- **`HasControlDiameter r η (TubedF i)`** (exact 5-step geometric Casson chain!), AND
- **unconditional global `LocallyFinite TubedF`**! -/
theorem controlled_geometric_casson_tubing_bound
    (η : ControlRadius) :
    let δ : ControlRadius := chainControlRadius η 5 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι)
      (mult : ι → ι → ℕ),
      let meetingDiscs : ι → Finset ι := fun i => (P.finite_meeting_discs i).toFinset
      ∃ (tubes : ∀ i j, Fin (mult i j) → Set M)
        (offs : ∀ i j, Fin (mult i j) → ClosedD2),
        (∀ i j l, tubes i j l ⊆ (P.diag_charts j (P.diag_dual j).distinguished).chart.imgBall) ∧
        (∀ i j l, IsCompact (tubes i j l)) ∧
        (∀ i j l, Disjoint (tubes i j l) K) ∧
        (∀ i j, Pairwise (fun l₁ l₂ => Disjoint (tubes i j l₁) (tubes i j l₂))) ∧
        (∀ i j l, Nonempty (tubes i j l ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        (∀ i j l, (offs i j l : Euc 2) ≠ 0) ∧
        (∀ i j, Function.Injective (offs i j)) ∧
        let TubedF : ι → Set M := fun i =>
          Set.range (P.discCInf i).framing ∪
          (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).framing) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j), tubes i j l) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
            Set.range ((P.dualCInf j).parallelPushoff (offs i j l)))
        let CoreTraceF : ι → Set M := fun i =>
          Set.range (P.discCInf i).core ∪
          (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).core) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
            Set.range ((P.dualCInf j).parallelPushoff (offs i j l)))
        (∀ i, Set.range (P.boundary i).map ⊆ TubedF i) ∧
        (∀ i, CoreTraceF i ⊆ TubedF i) ∧
        (∀ i, IsCompact (TubedF i)) ∧
        (∀ i, Disjoint (TubedF i) K) ∧
        (∀ i, IsSmooth2DTrace (CoreTraceF i)) ∧
        (∀ i, HasControlDiameter r η (TubedF i)) ∧
        LocallyFinite TubedF := by
  intro δ M _ _ _ _ r K ι P mult meetingDiscs
  classical
  -- For each pair `(i, j)`, run `manifold_parallel_tubing_into_framed_dual` at the distinguished
  -- intersection `p_j ∈ f_j ∩ g_j` with `mult i j` nonzero distinct parallel push-offs!
  have hpair : ∀ i j : ι,
      ∃ (t : Fin (mult i j) → Set M) (v : Fin (mult i j) → ClosedD2),
        (∀ l, t l ⊆ (P.diag_charts j (P.diag_dual j).distinguished).chart.imgBall) ∧
        (∀ l, IsCompact (t l)) ∧
        (∀ l, Disjoint (t l) K) ∧
        Pairwise (fun l₁ l₂ => Disjoint (t l₁) (t l₂)) ∧
        (∀ l, Nonempty (t l ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        (∀ l, (v l : Euc 2) ≠ 0) ∧
        Function.Injective v := by
    intro i j
    let dj := (P.diag_dual j).distinguished
    let pj : M := (P.discCInf j).core dj.1.1
    have hpj_eq : pj = (P.dualCInf j).core dj.1.2 :=
      (Set.ext_iff.mp (P.diag_dual j).eq_coincidence dj.1).mp dj.2
    have hpj_mem : pj ∈ Set.range (P.discCInf j).core := ⟨dj.1.1, rfl⟩
    let Cj : SmoothChart4D M K := (P.diag_charts j dj).chart
    have hCj0 : Cj.scaledEmbed 0 = pj := (P.diag_charts j dj).center_eq
    let v : Fin (mult i j) → ClosedD2 := distinctNonzeroOffsets (mult i j)
    obtain ⟨_, _, t, hsub, _, hcpt, _, hpw, hhom, _, _⟩ :=
      manifold_parallel_tubing_into_framed_dual
        (P.dualCInf j).toFramedImmersedSphere hpj_eq hpj_mem Cj hCj0 Subset.rfl (mult i j) v
    exact ⟨t, v, hsub, hcpt, fun l => Cj.disjoint_K.mono_left (hsub l), hpw, hhom,
      distinctNonzeroOffsets_ne_zero (mult i j), distinctNonzeroOffsets_injective (mult i j)⟩
  choose tubes offs hsub hcpt hdisjK hpw hhom hne_off hinj_off using hpair
  let TubedF : ι → Set M := fun i =>
    Set.range (P.discCInf i).framing ∪
    (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).framing) ∪
    (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j), tubes i j l) ∪
    (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
      Set.range ((P.dualCInf j).parallelPushoff (offs i j l)))
  let CoreTraceF : ι → Set M := fun i =>
    Set.range (P.discCInf i).core ∪
    (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).core) ∪
    (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
      Set.range ((P.dualCInf j).parallelPushoff (offs i j l)))
  -- Key 2-step bidirectional proximity from ANY `x ∈ TubedF i` to `Set.range (P.discCInf i).framing`!
  have h2hop : ∀ (i : ι) (x : M), x ∈ TubedF i →
      ∃ b a : M, a ∈ Set.range (P.discCInf i).framing ∧
        dist (r x) (r b) < δ (r x) ∧ dist (r b) (r x) < δ (r b) ∧
        dist (r b) (r a) < δ (r b) ∧ dist (r a) (r b) < δ (r a) := by
    intro i x hx
    have hmeet_pt : ∀ j ∈ meetingDiscs i,
        ∃ q ∈ Set.range (P.discCInf i).framing, q ∈ Set.range (P.discCInf j).framing := fun j hj => by
      have hne : (Set.range (P.discCInf i).framing ∩ Set.range (P.discCInf j).framing).Nonempty :=
        (P.finite_meeting_discs i).mem_toFinset.mp hj
      rcases hne with ⟨q, hqi, hqj⟩
      exact ⟨q, hqi, hqj⟩
    rcases hx with ((hxI | hxJ) | hxT) | hxP
    · exact ⟨x, x, hxI,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion₂.mp hxJ with ⟨j, hj, hxj⟩
      obtain ⟨q, hqi, hqj⟩ := hmeet_pt j hj
      exact ⟨q, q, hqi,
        P.disc_small j x hxj q hqj, P.disc_small j q hqj x hxj,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion₂.mp hxT with ⟨j, hj, hxjl⟩
      rcases mem_iUnion.mp hxjl with ⟨l, hxl⟩
      obtain ⟨q, hqi, hqj⟩ := hmeet_pt j hj
      let dj := (P.diag_dual j).distinguished
      let pj : M := (P.discCInf j).core dj.1.1
      have hpj_chart : pj ∈ (P.diag_charts j dj).chart.imgBall := by
        let C := (P.diag_charts j dj).chart
        have hmem : C.scaledEmbed 0 ∈ C.imgOpenBall := C.center_mem_imgOpenBall
        rw [(P.diag_charts j dj).center_eq] at hmem
        exact C.imgOpenBall_subset_imgBall hmem
      have hpj_disc : pj ∈ Set.range (P.discCInf j).framing :=
        (P.discCInf j).range_core_subset ⟨dj.1.1, rfl⟩
      have hx_chart : x ∈ (P.diag_charts j dj).chart.imgBall := hsub i j l hxl
      exact ⟨pj, q, hqi,
        (P.diag_charts j dj).imgBall_small x hx_chart pj hpj_chart,
        (P.diag_charts j dj).imgBall_small pj hpj_chart x hx_chart,
        P.disc_small j pj hpj_disc q hqj,
        P.disc_small j q hqj pj hpj_disc⟩
    · rcases mem_iUnion₂.mp hxP with ⟨j, hj, hxjl⟩
      rcases mem_iUnion.mp hxjl with ⟨l, hxl⟩
      obtain ⟨q, hqi, hqj⟩ := hmeet_pt j hj
      let dj := (P.diag_dual j).distinguished
      let pj : M := (P.discCInf j).core dj.1.1
      have hpj_eq : pj = (P.dualCInf j).core dj.1.2 :=
        (Set.ext_iff.mp (P.diag_dual j).eq_coincidence dj.1).mp dj.2
      have hpj_dual : pj ∈ Set.range (P.dualCInf j).framing :=
        (P.dualCInf j).range_core_subset ⟨dj.1.2, hpj_eq.symm⟩
      have hpj_disc : pj ∈ Set.range (P.discCInf j).framing :=
        (P.discCInf j).range_core_subset ⟨dj.1.1, rfl⟩
      have hx_dual : x ∈ Set.range (P.dualCInf j).framing :=
        (P.dualCInf j).range_parallelPushoff_subset (offs i j l) hxl
      exact ⟨pj, q, hqi,
        P.dual_small j x hx_dual pj hpj_dual,
        P.dual_small j pj hpj_dual x hx_dual,
        P.disc_small j pj hpj_disc q hqj,
        P.disc_small j q hqj pj hpj_disc⟩
  refine ⟨tubes, offs, hsub, hcpt, hdisjK, hpw, hhom, hne_off, hinj_off,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `Set.range (P.boundary i).map ⊆ TubedF i`
    rintro i _ ⟨p, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨p.1, (P.discCInf i).agrees_boundary p⟩))
  · -- `CoreTraceF i ⊆ TubedF i`
    intro i x hx
    rcases hx with (hxI | hxJ) | hxP
    · exact Or.inl (Or.inl (Or.inl ((P.discCInf i).range_core_subset hxI)))
    · rcases mem_iUnion₂.mp hxJ with ⟨j, hj, hxj⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hj, (P.discCInf j).range_core_subset hxj⟩)))
    · exact Or.inr hxP
  · -- `IsCompact (TubedF i)`
    intro i
    have hc1 : IsCompact (Set.range (P.discCInf i).framing) :=
      isCompact_range (P.discCInf i).framing.continuous
    have hc2 : IsCompact (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).framing) :=
      (meetingDiscs i).isCompact_biUnion fun j _ =>
        isCompact_range (P.discCInf j).framing.continuous
    have hc3 : IsCompact (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j), tubes i j l) :=
      (meetingDiscs i).isCompact_biUnion fun j _ => isCompact_iUnion (hcpt i j)
    have hc4 : IsCompact (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
        Set.range ((P.dualCInf j).parallelPushoff (offs i j l))) :=
      (meetingDiscs i).isCompact_biUnion fun j _ => isCompact_iUnion fun l =>
        isCompact_range ((P.dualCInf j).parallelPushoff (offs i j l)).continuous
    exact ((hc1.union hc2).union hc3).union hc4
  · -- `Disjoint (TubedF i) K`
    intro i
    refine Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_left (P.discCInf i).disjoint_K
          (disjoint_iUnion₂_left.mpr fun j _ => (P.discCInf j).disjoint_K))
        (disjoint_iUnion₂_left.mpr fun j _ => disjoint_iUnion_left.mpr (hdisjK i j)))
      (disjoint_iUnion₂_left.mpr fun j _ => disjoint_iUnion_left.mpr fun l =>
        (P.dualCInf j).parallelPushoff_disjoint_K (offs i j l))
  · -- `IsSmooth2DTrace (CoreTraceF i)`
    intro i
    have htr1 : IsSmooth2DTrace (Set.range (P.discCInf i).core) := (P.discCInf i).isSmooth2DTrace_core
    have htr2 : IsSmooth2DTrace (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).core) :=
      isSmooth2DTrace_biUnion_finset (meetingDiscs i) fun j _ => (P.discCInf j).isSmooth2DTrace_core
    have htr3 : IsSmooth2DTrace (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
        Set.range ((P.dualCInf j).parallelPushoff (offs i j l))) := by
      refine isSmooth2DTrace_biUnion_finset (meetingDiscs i) fun j _ => ?_
      have heq : (⋃ l : Fin (mult i j), Set.range ((P.dualCInf j).parallelPushoff (offs i j l))) =
          ⋃ l ∈ (Finset.univ : Finset (Fin (mult i j))),
            Set.range ((P.dualCInf j).parallelPushoff (offs i j l)) := by ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun l _ =>
        (P.dualCInf j).isSmooth2DTrace_parallelPushoff (offs i j l)
    exact (htr1.union htr2).union htr3
  · -- `HasControlDiameter r η (TubedF i)` via exact 5-step chain!
    intro i
    refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
    obtain ⟨bx, ax, hax, hxbx, _, hbxax, _⟩ := h2hop i x hx
    obtain ⟨by_, ay, hay, _, hbyy, _, hayby⟩ := h2hop i y hy
    refine ⟨![x, bx, ax, ay, by_, y], rfl, rfl, fun k => ?_⟩
    fin_cases k
    · exact hxbx
    · exact hbxax
    · exact P.disc_small i ax hax ay hay
    · exact hayby
    · exact hbyy
  · -- Unconditional global `LocallyFinite TubedF` via 2-step proper-`r` proximity!
    have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r P.locally_finite ?_
    intro R
    obtain ⟨M₁, _, hM₁⟩ := exists_bound_controlRadius_on_Iic δ R
    obtain ⟨M₂, _, hM₂⟩ := exists_bound_controlRadius_on_Iic δ (R + M₁)
    refine ⟨R + M₁ + M₂, fun i x hx hxR => ?_⟩
    obtain ⟨b, a, ha, hxb, _, hba, _⟩ := h2hop i x hx
    have hδx : δ (r x) ≤ M₁ := hM₁ (r x) hxR
    have hrb : (r b).1 ≤ R + M₁ := by
      have habs : |(r x).1 - (r b).1| < δ (r x) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hxb
      linarith [(abs_lt.mp habs).1]
    have hδb : δ (r b) ≤ M₂ := hM₂ (r b) hrb
    have hra : (r a).1 ≤ R + M₁ + M₂ := by
      have habs : |(r b).1 - (r a).1| < δ (r b) := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hba
      linarith [(abs_lt.mp habs).1]
    exact ⟨a, Or.inl ha, hra⟩

/-- Sub-scale specialization of `controlled_geometric_casson_tubing_bound` targeting
`chainControlRadius ε 2 _` (ready for two further `< chainControlRadius ε 2 _` stages within `ε`!). -/
theorem controlled_geometric_casson_tubing_bound_subscale
    (ε : ControlRadius) :
    let δ : ControlRadius := chainControlRadius (chainControlRadius ε 2 (by omega)) 5 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      (P : SmoothCInfDETInput r δ K ι)
      (mult : ι → ι → ℕ),
      let meetingDiscs : ι → Finset ι := fun i => (P.finite_meeting_discs i).toFinset
      ∃ (tubes : ∀ i j, Fin (mult i j) → Set M)
        (offs : ∀ i j, Fin (mult i j) → ClosedD2),
        let TubedF : ι → Set M := fun i =>
          Set.range (P.discCInf i).framing ∪
          (⋃ j ∈ meetingDiscs i, Set.range (P.discCInf j).framing) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j), tubes i j l) ∪
          (⋃ j ∈ meetingDiscs i, ⋃ l : Fin (mult i j),
            Set.range ((P.dualCInf j).parallelPushoff (offs i j l)))
        (∀ i, Set.range (P.boundary i).map ⊆ TubedF i) ∧
        (∀ i, IsCompact (TubedF i)) ∧
        (∀ i, Disjoint (TubedF i) K) ∧
        (∀ i, HasControlDiameter r (chainControlRadius ε 2 (by omega)) (TubedF i)) ∧
        LocallyFinite TubedF := by
  intro δ M _ _ _ _ r K ι P mult meetingDiscs
  obtain ⟨tubes, offs, _, _, _, _, _, _, _, h1, _, h3, h4, _, h6, h7⟩ :=
    controlled_geometric_casson_tubing_bound (chainControlRadius ε 2 (by omega)) P mult
  exact ⟨tubes, offs, h1, h3, h4, h6, h7⟩

/-! ### 2.3 Controlled Clifford Sphere-Factory Contraction & Tubing (BKKPR Prop. 16.1–16.2) -/

/-- **Controlled Multi-Chart Clifford Sphere-Factory Contraction & Tubing
(`controlled_clifford_sphere_factory_tubing`)**:
Given `ε : ControlRadius`, let `δ := chainControlRadius ε 4 (by omega)`. For ANY smooth compact
base surface `Base ⊆ M \ K` (`IsSmooth2DTrace Base`, `HasControlDiameter r δ Base`) and ANY finite
collection of transverse crossings `T : ∀ a : Fin m, SmoothTransverseChart r δ K (A a) (B a) (p a)`
centered at points `p a ∈ Base` with tube multiplicities `k : Fin m → ℕ`, simultaneously constructs:
1. Embedded Clifford tori `TC a : ManifoldCliffordTorusData (T a).chart` and smooth 2D Clifford
   tori `torus2D a` (`IsSmooth2DTrace`),
2. Normal `CInfFramedDisc` caps `capA a, capB a` (`KirbyGropeModel4D.resolve_crossing_with_clifford_caps`),
3. Parallel symmetric contractions `SC a : ManifoldSymmetricContractionData (T a).chart`
   (both embedded `discEmb` and opposite-sign immersed `discImm`, with certified `IsSmooth2DTrace`!),
4. Pairwise disjoint compact smooth annulus tubes `tubes a j ≃ₜ [-1, 1] × S¹` inside `(T a).chart.imgBall`,

and proves that the entire tubed sphere-factory configuration `FactoryCompact` (and its 2D trace
`FactoryTrace`, AND even after tubing in an additional `δ`-small smooth sheet `Aux` meeting `Base`!)
stays strictly within **`HasControlDiameter r ε`**, preserves **`Disjoint K`**, and preserves
**`IsSmooth2DTrace`**! -/
theorem controlled_clifford_sphere_factory_tubing
    (ε : ControlRadius) :
    let δ : ControlRadius := chainControlRadius ε 4 (by omega)
    ∀ {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K Base : Set M}
      (hBase_cpt : IsCompact Base)
      (hBase_disjK : Disjoint Base K)
      (hBase_trace : IsSmooth2DTrace Base)
      (hBase_small : HasControlDiameter r δ Base)
      {m : ℕ} (A B : Fin m → Set M) (p : Fin m → M)
      (hpBase : ∀ a, p a ∈ Base)
      (T : ∀ a : Fin m, SmoothTransverseChart r δ K (A a) (B a) (p a))
      (k : Fin m → ℕ),
      ∃ (TC : ∀ a : Fin m, ManifoldCliffordTorusData (T a).chart)
        (torus2D : Fin m → Set M)
        (bA bB : Fin m → FramedDiskBoundary M K)
        (capA : ∀ a, CInfFramedDisc (bA a))
        (capB : ∀ a, CInfFramedDisc (bB a))
        (SC : ∀ a : Fin m, ManifoldSymmetricContractionData (T a).chart)
        (tubes : ∀ a : Fin m, Fin (k a) → Set M),
        let FactoryCompact : Set M :=
          Base ∪
          (⋃ a : Fin m, closure (torus2D a)) ∪
          (⋃ a : Fin m, Set.range (capA a).framing) ∪
          (⋃ a : Fin m, Set.range (capB a).framing) ∪
          (⋃ a : Fin m, (SC a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ a : Fin m, (SC a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ a : Fin m, ⋃ j : Fin (k a), tubes a j)
        let FactoryTrace : Set M :=
          Base ∪
          (⋃ a : Fin m, torus2D a) ∪
          (⋃ a : Fin m, Set.range (capA a).core) ∪
          (⋃ a : Fin m, Set.range (capB a).core) ∪
          (⋃ a : Fin m, (SC a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ a : Fin m, (SC a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
          (⋃ a : Fin m, ⋃ j : Fin (k a), tubes a j)
        (∀ a, (TC a).torus ⊆ (T a).chart.imgBall) ∧
        (∀ a, ∃ xA : ClosedD2, (capA a).core xA ∈ A a) ∧
        (∀ a, ∃ xB : ClosedD2, (capB a).core xB ∈ B a) ∧
        (∀ a, Pairwise (fun j₁ j₂ => Disjoint (tubes a j₁) (tubes a j₂))) ∧
        (∀ a j, Nonempty (tubes a j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) ∧
        Base ⊆ FactoryCompact ∧
        FactoryTrace ⊆ FactoryCompact ∧
        IsCompact FactoryCompact ∧
        Disjoint FactoryCompact K ∧
        IsSmooth2DTrace FactoryTrace ∧
        HasControlDiameter r ε FactoryCompact ∧
        (∀ Aux : Set M, Disjoint Aux K → IsSmooth2DTrace Aux →
          HasControlDiameter r δ Aux → (Base ∩ Aux).Nonempty →
          Disjoint (FactoryCompact ∪ Aux) K ∧
          IsSmooth2DTrace (FactoryTrace ∪ Aux) ∧
          HasControlDiameter r ε (FactoryCompact ∪ Aux)) := by
  intro δ M _ _ _ r K Base hBase_cpt hBase_disjK hBase_trace hBase_small m A B p hpBase T k
  classical
  -- Step 1: Resolve each transverse crossing `T a` into Clifford torus + normal `CInfFramedDisc` caps.
  have hcl : ∀ a : Fin m,
      ∃ (TCa : ManifoldCliffordTorusData (T a).chart)
        (tor : Set M) (bAa bBa : FramedDiskBoundary M K)
        (cA : CInfFramedDisc bAa) (cB : CInfFramedDisc bBa),
        TCa.torus ⊆ (T a).chart.imgBall ∧
        tor ⊆ (T a).chart.imgBall ∧
        IsSmooth2DTrace tor ∧
        Set.range cA.framing ⊆ (T a).chart.imgBall ∧
        Set.range cB.framing ⊆ (T a).chart.imgBall ∧
        (∃ xA : ClosedD2, cA.core xA ∈ A a) ∧
        (∃ xB : ClosedD2, cB.core xB ∈ B a) := by
    intro a
    obtain ⟨TCa, tor, bAa, bBa, cA, cB, hTC_sub, _, htor_sub, htor_tr, _,
      hcA_sub, hcB_sub, _, _, hhitA, hhitB⟩ :=
      resolve_crossing_with_clifford_caps (T a)
    exact ⟨TCa, tor, bAa, bBa, cA, cB, hTC_sub, htor_sub, htor_tr, hcA_sub, hcB_sub, hhitA, hhitB⟩
  choose TC torus2D bA bB capA capB hTC_sub htor_sub htor_tr hcA_sub hcB_sub hhitA hhitB using hcl
  -- Step 2: Construct smooth-trace symmetric contractions `SC a` in EVERY chart `(T a).chart`.
  have hsc : ∀ a : Fin m,
      ∃ SCa : ManifoldSymmetricContractionData (T a).chart,
        IsSmooth2DTrace (SCa.discEmb '' Metric.closedBall (0 : Euc2) 1) ∧
        IsSmooth2DTrace (SCa.discImm '' Metric.closedBall (0 : Euc2) 1) := by
    intro a
    obtain ⟨SCa, _, _, htrE, htrI⟩ :=
      manifold_symmetric_contraction_with_smoothTrace (T a).chart (T a).scale_four
    exact ⟨SCa, htrE, htrI⟩
  choose SC hSC_trE hSC_trI using hsc
  -- Step 3: Construct parallel smooth annulus tubes `tubes a` in EVERY chart `(T a).chart`.
  have htubes : ∀ a : Fin m,
      ∃ ta : Fin (k a) → Set M,
        (∀ j, ta j ⊆ (T a).chart.imgBall) ∧
        (∀ j, Disjoint (ta j) K) ∧
        (∀ j, IsCompact (ta j)) ∧
        (∀ j, IsSmooth2DTrace (ta j)) ∧
        Pairwise (fun j₁ j₂ => Disjoint (ta j₁) (ta j₂)) ∧
        (∀ j, Nonempty (ta j ≃ₜ (Set.Icc (-1 : ℝ) 1 × Metric.sphere (0 : Euc2) 1))) := by
    intro a
    obtain ⟨_, _, ta, hsub, hdisj, hcpt, htr, _, hpw, hhom⟩ :=
      exists_parallel_smooth_annulus_tubes_in_chart (T a).chart (k a)
    exact ⟨ta, hsub, hdisj, hcpt, htr, hpw, hhom⟩
  choose tubes htube_sub htube_disjK htube_cpt htube_tr htube_pw htube_hom using htubes
  -- Useful containment helpers inside `(T a).chart.imgBall`:
  have hcl_tor_sub : ∀ a, closure (torus2D a) ⊆ (T a).chart.imgBall := fun a =>
    closure_minimal (htor_sub a) (T a).chart.isCompact_imgBall.isClosed
  have hcl_tor_cpt : ∀ a, IsCompact (closure (torus2D a)) := fun a =>
    (T a).chart.isCompact_imgBall.of_isClosed_subset isClosed_closure (hcl_tor_sub a)
  have hSC_emb_sub : ∀ a, (SC a).discEmb '' Metric.closedBall (0 : Euc2) 1 ⊆ (T a).chart.imgBall :=
    fun a => (SC a).emb_subset.trans ((T a).chart.scaledEmbed_subset_imgBall (T a).scale_four.le)
  have hSC_imm_sub : ∀ a, (SC a).discImm '' Metric.closedBall (0 : Euc2) 1 ⊆ (T a).chart.imgBall :=
    fun a => (SC a).imm_subset.trans ((T a).chart.scaledEmbed_subset_imgBall (T a).scale_four.le)
  let FactoryCompact : Set M :=
    Base ∪
    (⋃ a : Fin m, closure (torus2D a)) ∪
    (⋃ a : Fin m, Set.range (capA a).framing) ∪
    (⋃ a : Fin m, Set.range (capB a).framing) ∪
    (⋃ a : Fin m, (SC a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin m, (SC a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin m, ⋃ j : Fin (k a), tubes a j)
  let FactoryTrace : Set M :=
    Base ∪
    (⋃ a : Fin m, torus2D a) ∪
    (⋃ a : Fin m, Set.range (capA a).core) ∪
    (⋃ a : Fin m, Set.range (capB a).core) ∪
    (⋃ a : Fin m, (SC a).discEmb '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin m, (SC a).discImm '' Metric.closedBall (0 : Euc2) 1) ∪
    (⋃ a : Fin m, ⋃ j : Fin (k a), tubes a j)
  -- Bidirectional `< δ` hop from ANY `x ∈ FactoryCompact` to `Base`!
  have hhop : ∀ x ∈ FactoryCompact, ∃ b ∈ Base,
      dist (r x) (r b) < δ (r x) ∧ dist (r b) (r x) < δ (r b) := by
    intro x hx
    have hchart_hop : ∀ a : Fin m, x ∈ (T a).chart.imgBall →
        ∃ b ∈ Base, dist (r x) (r b) < δ (r x) ∧ dist (r b) (r x) < δ (r b) := by
      intro a hxa
      have hpa : p a ∈ (T a).chart.imgBall := by
        let C := (T a).chart
        have hmem : C.scaledEmbed 0 ∈ C.imgOpenBall := C.center_mem_imgOpenBall
        rw [(T a).center_eq] at hmem
        exact C.imgOpenBall_subset_imgBall hmem
      exact ⟨p a, hpBase a, (T a).imgBall_small x hxa (p a) hpa, (T a).imgBall_small (p a) hpa x hxa⟩
    rcases hx with (((((hxB | hxTor) | hxA) | hxCapB) | hxE) | hxI) | hxT
    · exact ⟨x, hxB, by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxTor with ⟨a, ha⟩; exact hchart_hop a (hcl_tor_sub a ha)
    · rcases mem_iUnion.mp hxA with ⟨a, ha⟩; exact hchart_hop a (hcA_sub a ha)
    · rcases mem_iUnion.mp hxCapB with ⟨a, ha⟩; exact hchart_hop a (hcB_sub a ha)
    · rcases mem_iUnion.mp hxE with ⟨a, ha⟩; exact hchart_hop a (hSC_emb_sub a ha)
    · rcases mem_iUnion.mp hxI with ⟨a, ha⟩; exact hchart_hop a (hSC_imm_sub a ha)
    · rcases mem_iUnion.mp hxT with ⟨a, ha⟩
      rcases mem_iUnion.mp ha with ⟨j, hj⟩
      exact hchart_hop a (htube_sub a j hj)
  have hBase_sub : Base ⊆ FactoryCompact :=
    subset_union_left.trans (subset_union_left.trans (subset_union_left.trans
      (subset_union_left.trans (subset_union_left.trans subset_union_left))))
  have hTrace_sub : FactoryTrace ⊆ FactoryCompact := by
    intro x hx
    rcases hx with (((((hxB | hxTor) | hxA) | hxCapB) | hxE) | hxI) | hxT
    · exact hBase_sub hxB
    · rcases mem_iUnion.mp hxTor with ⟨a, ha⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a, subset_closure ha⟩))))))
    · rcases mem_iUnion.mp hxA with ⟨a, ha⟩
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a, (capA a).range_core_subset ha⟩)))))
    · rcases mem_iUnion.mp hxCapB with ⟨a, ha⟩
      exact Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨a, (capB a).range_core_subset ha⟩))))
    · exact Or.inl (Or.inl (Or.inr hxE))
    · exact Or.inl (Or.inr hxI)
    · exact Or.inr hxT
  have hCpt : IsCompact FactoryCompact :=
    (((((hBase_cpt.union (isCompact_iUnion hcl_tor_cpt)).union
      (isCompact_iUnion fun a => isCompact_range (capA a).framing.continuous)).union
      (isCompact_iUnion fun a => isCompact_range (capB a).framing.continuous)).union
      (isCompact_iUnion fun a => (SC a).emb_isCompact)).union
      (isCompact_iUnion fun a => (SC a).imm_isCompact)).union
      (isCompact_iUnion fun a => isCompact_iUnion (htube_cpt a))
  have hDisjK : Disjoint FactoryCompact K :=
    Disjoint.union_left
      (Disjoint.union_left
        (Disjoint.union_left
          (Disjoint.union_left
            (Disjoint.union_left
              (Disjoint.union_left hBase_disjK
                (disjoint_iUnion_left.mpr fun a => (T a).chart.disjoint_K.mono_left (hcl_tor_sub a)))
              (disjoint_iUnion_left.mpr fun a => (capA a).disjoint_K))
            (disjoint_iUnion_left.mpr fun a => (capB a).disjoint_K))
          (disjoint_iUnion_left.mpr fun a => (SC a).emb_disjoint_K))
        (disjoint_iUnion_left.mpr fun a => (SC a).imm_disjoint_K))
      (disjoint_iUnion_left.mpr fun a => disjoint_iUnion_left.mpr (htube_disjK a))
  have hTr : IsSmooth2DTrace FactoryTrace := by
    have hfin_u : ∀ (F : Fin m → Set M), (∀ a, IsSmooth2DTrace (F a)) →
        IsSmooth2DTrace (⋃ a : Fin m, F a) := fun F hF => by
      have heq : (⋃ a : Fin m, F a) = ⋃ a ∈ (Finset.univ : Finset (Fin m)), F a := by ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun a _ => hF a
    have htr_tubes : IsSmooth2DTrace (⋃ a : Fin m, ⋃ j : Fin (k a), tubes a j) := by
      refine hfin_u _ fun a => ?_
      have heq : (⋃ j : Fin (k a), tubes a j) =
          ⋃ j ∈ (Finset.univ : Finset (Fin (k a))), tubes a j := by ext x; simp
      rw [heq]
      exact isSmooth2DTrace_biUnion_finset Finset.univ fun j _ => htube_tr a j
    exact (((((hBase_trace.union (hfin_u _ htor_tr)).union
      (hfin_u _ fun a => (capA a).isSmooth2DTrace_core)).union
      (hfin_u _ fun a => (capB a).isSmooth2DTrace_core)).union
      (hfin_u _ hSC_trE)).union
      (hfin_u _ hSC_trI)).union
      htr_tubes
  have hDiam : HasControlDiameter r ε FactoryCompact := by
    refine hasControlDiameter_of_chain (N := 4) (by omega) fun x hx y hy => ?_
    obtain ⟨bx, hbx, hxbx, _⟩ := hhop x hx
    obtain ⟨by_, hby, _, hbyy⟩ := hhop y hy
    refine ⟨![x, bx, by_, by_, y], rfl, rfl, fun j => ?_⟩
    fin_cases j
    · exact hxbx
    · exact hBase_small bx hbx by_ hby
    · exact hBase_small by_ hby by_ hby
    · exact hbyy
  refine ⟨TC, torus2D, bA, bB, capA, capB, SC, tubes,
    hTC_sub, hhitA, hhitB, htube_pw, htube_hom,
    hBase_sub, hTrace_sub, hCpt, hDisjK, hTr, hDiam, ?_⟩
  -- Extra `< δ` smooth sheet `Aux` meeting `Base` still fits strictly inside `HasControlDiameter r ε`!
  intro Aux hAux_disjK hAux_tr hAux_small hAux_meet
  refine ⟨Disjoint.union_left hDisjK hAux_disjK, hTr.union hAux_tr, ?_⟩
  rcases hAux_meet with ⟨q0, hq0_Base, hq0_Aux⟩
  have hhop_all : ∀ z ∈ FactoryCompact ∪ Aux, ∃ b ∈ Base,
      dist (r z) (r b) < δ (r z) ∧ dist (r b) (r z) < δ (r b) := by
    rintro z (hzF | hzA)
    · exact hhop z hzF
    · exact ⟨q0, hq0_Base, hAux_small z hzA q0 hq0_Aux, hAux_small q0 hq0_Aux z hzA⟩
  refine hasControlDiameter_of_chain (N := 4) (by omega) fun x hx y hy => ?_
  obtain ⟨bx, hbx, hxbx, _⟩ := hhop_all x hx
  obtain ⟨by_, hby, _, hbyy⟩ := hhop_all y hy
  refine ⟨![x, bx, by_, by_, y], rfl, rfl, fun j => ?_⟩
  fin_cases j
  · exact hxbx
  · exact hBase_small bx hbx by_ hby
  · exact hBase_small by_ hby by_ hby
  · exact hbyy

end GeometricCassonAndSphereFactory

/-! ## Part 3 — Controlled BKKPR Prop. 16.2 Local Isolation on Whitney-Disc Systems -/

section WhitneySystemIsolation4D

/-- The combined Whitney-disc obstacle `K_W := K ∪ ⋃ i, Set.range (F' i).core` is **CLOSED**
whenever `K` is closed and the framed discs `F'` are locally finite! -/
theorem isClosed_obstacle_union_disc_cores
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {ι : Type}
    (hK_closed : IsClosed K)
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ i, CInfFramedDisc (b i))
    (hF'_lf : LocallyFinite (fun i => Set.range (F' i).framing)) :
    IsClosed (K ∪ ⋃ i : ι, Set.range (F' i).core) := by
  refine hK_closed.union ?_
  have hcore_lf : LocallyFinite (fun i => Set.range (F' i).core) :=
    hF'_lf.subset fun i => (F' i).range_core_subset
  exact hcore_lf.isClosed_iUnion fun i => (isCompact_range (F' i).core.continuous).isClosed

/-- **Controlled BKKPR Prop. 16.2 Local Isolation on Whitney-Disc Systems
(`exists_disjoint_controlled_whitney_nbhds`)**:
Whitney-disc analogue of `Prop16ToDisjointGropes4D.exists_disjoint_controlled_grope_nbhds`:
Given a `SmoothCInfDETInput r δ K ι`, modified smooth framed immersed discs
`F' : ∀ i, CInfFramedDisc (P.boundary i)` (`LocallyFinite`), combined closed obstacle
`K_W := K ∪ ⋃ i, Set.range (F' i).core`, Whitney circle boundaries
`b_W : κ → FramedDiskBoundary M K_W`, and a locally finite, pairwise disjoint family of compact
height-2 capped grope configurations `G_W : κ → Set M` bounded by `b_W` with
`HasControlDiameter r (chainControlRadius ε 3 _) (G_W k)` and `Disjoint (G_W k) K_W`,
unconditionally constructs **pairwise disjoint, locally finite, `ε`-controlled compact 4D
neighborhoods `N_W : κ → Set M` inside `M \ K_W`** isolating every Whitney grope
`G_W k ⊆ interior (N_W k)`! -/
theorem exists_disjoint_controlled_whitney_nbhds
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι κ : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (F' : ∀ i, CInfFramedDisc (P.boundary i))
    (hF'_lf : LocallyFinite (fun i => Set.range (F' i).framing))
    (b_W : κ → FramedDiskBoundary M (K ∪ ⋃ i : ι, Set.range (F' i).core))
    {G_W : κ → Set M}
    (hGW_bdy : ∀ k, Set.range (b_W k).map ⊆ G_W k)
    (hGW_cpt : ∀ k, IsCompact (G_W k))
    (hGW_disjKW : ∀ k, Disjoint (G_W k) (K ∪ ⋃ i : ι, Set.range (F' i).core))
    (hGW_pw : Pairwise (Disjoint on G_W))
    (hGW_lf : LocallyFinite G_W)
    (hGW_small : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (G_W k)) :
    let K_W : Set M := K ∪ ⋃ i : ι, Set.range (F' i).core
    IsClosed K_W ∧
    ∃ N_W : κ → Set M,
      (∀ k, IsCompact (N_W k)) ∧
      (∀ k, G_W k ⊆ interior (N_W k)) ∧
      (∀ k, Set.range (b_W k).map ⊆ interior (N_W k)) ∧
      (∀ k, Disjoint (N_W k) K_W) ∧
      (∀ k, Disjoint (N_W k) K) ∧
      (∀ k i, Disjoint (N_W k) (Set.range (F' i).core)) ∧
      Pairwise (Disjoint on N_W) ∧
      LocallyFinite N_W ∧
      (∀ k, HasControlDiameter r ε (N_W k)) := by
  intro K_W
  have hKW_closed : IsClosed K_W :=
    isClosed_obstacle_union_disc_cores P.isClosed_K F' hF'_lf
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  obtain ⟨N_W, hN_cpt, hN_int, hN_disjKW, hN_pw, hN_lf, hN_small⟩ :=
    exists_disjoint_controlled_compact_nbhds P.continuous_r P.proper_r hKW_closed
      hGW_cpt hGW_disjKW hGW_pw hGW_lf hGW_small
  refine ⟨hKW_closed, N_W, hN_cpt, hN_int, fun k => (hGW_bdy k).trans (hN_int k),
    hN_disjKW,
    fun k => (hN_disjKW k).mono_right subset_union_left,
    fun k i => (hN_disjKW k).mono_right ((subset_iUnion (fun j => Set.range (F' j).core) i).trans
      subset_union_right),
    hN_pw, hN_lf, hN_small⟩

/-- **Disjoint Flat Embedded Whitney Discs from Single-Neighborhood `GeneralKirbySkyscraper`s
(`disjoint_flat_whitney_discs_of_isolated_skyscrapers`)**:
Once each Whitney circle `b_W k` (avoiding `K_W := K ∪ ⋃ i, Set.range (F' i).core`) is isolated
inside its own pairwise disjoint, locally finite, `ε`-controlled neighborhood `N_W k ⊆ M \ K_W`,
constructing a `GeneralKirbySkyscraper (b_W k)` inside EACH SINGLE `N_W k` automatically produces
pairwise disjoint, locally finite, `ε`-controlled `FlatFramedDiskEmbedding (b_W k)`s avoiding
`K_W = K ∪ ⋃ i, Set.range (F' i).core`! -/
theorem disjoint_flat_whitney_discs_of_isolated_skyscrapers
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {ε : ControlRadius} {K : Set M} {ι κ : Type}
    {b : ι → FramedDiskBoundary M K}
    (F' : ∀ i, CInfFramedDisc (b i))
    (b_W : κ → FramedDiskBoundary M (K ∪ ⋃ i : ι, Set.range (F' i).core))
    {N_W : κ → Set M}
    (hNW_pw : Pairwise (Disjoint on N_W))
    (hNW_lf : LocallyFinite N_W)
    (hNW_small : ∀ k, HasControlDiameter r ε (N_W k))
    (S_W : ∀ k, GeneralKirbySkyscraper (b_W k))
    (hSW_sub : ∀ k, Set.range (S_W k).embedSky.embed ⊆ N_W k) :
    let K_W : Set M := K ∪ ⋃ i : ι, Set.range (F' i).core
    ∃ W : ∀ k : κ, FlatFramedDiskEmbedding (b_W k),
      (∀ k, Set.range (W k).map ⊆ N_W k) ∧
      (∀ k, Disjoint (Set.range (W k).map) K_W) ∧
      (∀ k, Disjoint (Set.range (W k).map) K) ∧
      (∀ k i, Disjoint (Set.range (W k).map) (Set.range (F' i).core)) ∧
      Pairwise (fun k₁ k₂ => Disjoint (Set.range (W k₁).map) (Set.range (W k₂).map)) ∧
      LocallyFinite (fun k => Set.range (W k).map) ∧
      (∀ k, HasControlDiameter r ε (Set.range (W k).map)) := by
  intro K_W
  let W : ∀ k : κ, FlatFramedDiskEmbedding (b_W k) := fun k =>
    FlatFramedDiskEmbedding.ofStandardSkyscraper (S_W k).embedSky
      (generalKirbySkyscraper_isStandard (S_W k))
  have hrange : ∀ k, Set.range (W k).map = Set.range (S_W k).embedSky.embed := fun k =>
    FlatFramedDiskEmbedding.range_ofStandardSkyscraper (S_W k).embedSky
      (generalKirbySkyscraper_isStandard (S_W k))
  have hW_sub : ∀ k, Set.range (W k).map ⊆ N_W k := fun k => by
    rw [hrange k]; exact hSW_sub k
  refine ⟨W, hW_sub,
    fun k => (W k).disjoint_obstacle,
    fun k => (W k).disjoint_obstacle.mono_right subset_union_left,
    fun k i => (W k).disjoint_obstacle.mono_right
      ((subset_iUnion (fun j => Set.range (F' j).core) i).trans subset_union_right),
    fun k₁ k₂ hne => (hNW_pw hne).mono (hW_sub k₁) (hW_sub k₂),
    hNW_lf.subset hW_sub,
    fun k => (hNW_small k).mono (hW_sub k)⟩

/-- **End-to-End Whitney-Grope Isolation + Single-Neighborhood Skyscraper Assembly**:
Chains `exists_disjoint_controlled_whitney_nbhds` and
`disjoint_flat_whitney_discs_of_isolated_skyscrapers`: isolating compact Whitney gropes `G_W`
and constructing one `GeneralKirbySkyscraper (b_W k)` inside each isolated compact 4D neighborhood
`N_W k ⊆ M \ K_W` unconditionally yields pairwise disjoint, locally finite, `ε`-controlled flat
embedded Whitney discs avoiding `K_W = K ∪ ⋃ i, Set.range (F' i).core`! -/
theorem exists_disjoint_flat_whitney_discs_of_gropes_and_local_skyscrapers
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι κ : Type}
    (P : SmoothCInfDETInput r δ K ι)
    (F' : ∀ i, CInfFramedDisc (P.boundary i))
    (hF'_lf : LocallyFinite (fun i => Set.range (F' i).framing))
    (b_W : κ → FramedDiskBoundary M (K ∪ ⋃ i : ι, Set.range (F' i).core))
    {G_W : κ → Set M}
    (hGW_bdy : ∀ k, Set.range (b_W k).map ⊆ G_W k)
    (hGW_cpt : ∀ k, IsCompact (G_W k))
    (hGW_disjKW : ∀ k, Disjoint (G_W k) (K ∪ ⋃ i : ι, Set.range (F' i).core))
    (hGW_pw : Pairwise (Disjoint on G_W))
    (hGW_lf : LocallyFinite G_W)
    (hGW_small : ∀ k, HasControlDiameter r (chainControlRadius ε 3 (by omega)) (G_W k))
    (hLocalSky : ∀ (k : κ) (N : Set M),
      IsCompact N → G_W k ⊆ interior N →
      Disjoint N (K ∪ ⋃ i : ι, Set.range (F' i).core) →
      HasControlDiameter r ε N →
      ∃ S : GeneralKirbySkyscraper (b_W k), Set.range S.embedSky.embed ⊆ N) :
    let K_W : Set M := K ∪ ⋃ i : ι, Set.range (F' i).core
    ∃ W : ∀ k : κ, FlatFramedDiskEmbedding (b_W k),
      (∀ k, Disjoint (Set.range (W k).map) K_W) ∧
      Pairwise (fun k₁ k₂ => Disjoint (Set.range (W k₁).map) (Set.range (W k₂).map)) ∧
      LocallyFinite (fun k => Set.range (W k).map) ∧
      (∀ k, HasControlDiameter r ε (Set.range (W k).map)) := by
  intro K_W
  obtain ⟨_, N_W, hN_cpt, hN_int, _, hN_disjKW, _, _, hN_pw, hN_lf, hN_small⟩ :=
    exists_disjoint_controlled_whitney_nbhds P F' hF'_lf b_W
      hGW_bdy hGW_cpt hGW_disjKW hGW_pw hGW_lf hGW_small
  have hS_ex : ∀ k : κ, ∃ S : GeneralKirbySkyscraper (b_W k),
      Set.range S.embedSky.embed ⊆ N_W k := fun k =>
    hLocalSky k (N_W k) (hN_cpt k) (hN_int k) (hN_disjKW k) (hN_small k)
  choose S_W hSW_sub using hS_ex
  obtain ⟨W, _, hW_disjKW, _, _, hW_pw, hW_lf, hW_small⟩ :=
    disjoint_flat_whitney_discs_of_isolated_skyscrapers F' b_W hN_pw hN_lf hN_small S_W hSW_sub
  exact ⟨W, hW_disjKW, hW_pw, hW_lf, hW_small⟩

end WhitneySystemIsolation4D

end Poincare4DModern.Core
