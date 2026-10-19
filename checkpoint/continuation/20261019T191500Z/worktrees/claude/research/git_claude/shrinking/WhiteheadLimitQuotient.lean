import PrototypeLimitQuotientContract
import WhiteheadWhComponents

/-!
# The prototype limit quotient (CL-PROTOTYPE-LIMIT-QUOTIENT)

The packet contract `PrototypeLimitQuotientContract` (`e747a5c4`, source sha256 `c86605ae…`) is imported unchanged.

**CP1** (`limit_trace_checkpoint : LimitTraceCheckpoint`).
* The actual spatial Whitehead continuum `whSpatial = ⋂ rotStage n` is compact, nonempty and connected.
  - Compactness and nonemptiness come from the nested compact stages.
  - Connectedness uses the existing `isPreconnected_iInter_of_nested` (`WhiteheadDefining`); the stages are
    connected as continuous images of `stageT` (`isConnected_rotStage`).
* A point `p` of the WHOLE original truncated disk has its placed spatial image in `whSpatial` iff `p` lies in the
  model limit set.
  - Forward: `placed_mem_whSpatial_iff` (`443a83ef`).
  - Reverse: `placed_mem_whSpatial_of_hatchLimit`.

**CP2** (`quotient_injectivity_checkpoint : QuotientInjectivityCheckpoint`).
* `levelCollapse x = (collapseMap whSpatial (x.1, x.2.2), x.2.1)` is continuous.
* It has the exact fibre law, from the existing `collapseMap_eq_iff` with CP1's closed nonempty `whSpatial`.
* It is injective on the whole union of the SAME one-tag-per-gap placed disks of `exists_outer_family_wh`. That
  family keeps its tagged output, its membership in `A − J` and its distinct-gap disjointness (Freedman p. 409,
  `i ∘ π` injective on the threaded disks, for the prototype). `levelCollapse` collapses every radial slice, a
  stronger collapse than keeping only the Cantor levels.

Not claimed: identification with the signed/ramified design's `i ∘ π` or `α`, flatness, nullity,
`gaps⁺`/`holes⁺`, Casson standardness, DET, the Poincaré theorem.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract

open Set Metric Topology

/-! ### CP1: the limiting spatial set and the whole-disk trace -/

theorem isCompact_whSpatial : IsCompact whSpatial :=
  (isCompact_rotStage 0).of_isClosed_subset (isClosed_iInter fun n => (isCompact_rotStage n).isClosed)
    (iInter_subset _ 0)

theorem whSpatial_nonempty : whSpatial.Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed rotStage rotStage_succ_subset
    (fun n => (isConnected_rotStage n).nonempty) (isCompact_rotStage 0) (fun n => (isCompact_rotStage n).isClosed)

theorem isConnected_whSpatial : IsConnected whSpatial :=
  ⟨whSpatial_nonempty, isPreconnected_iInter_of_nested isCompact_rotStage
    (fun k => (isConnected_rotStage k).isPreconnected) rotStage_succ_subset⟩

/-- The reverse trace: a model limit point of the original disk is placed into the spatial Whitehead continuum. -/
theorem placed_mem_whSpatial_of_hatchLimit {v : List Bool} {θ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ truncDisk 2)
    (hl : p ∈ hatchLimitSet) :
    ((parentLift v.length (heightLift θ p)).1, (parentLift v.length (heightLift θ p)).2.2) ∈ whSpatial := by
  obtain ⟨h, z, hz, hpz, hall⟩ := hl
  have hT := spanMap_mem_stageT_of_truncDisk hp
  have hdeep : ∀ m, spatialParent v.length (spanMap p) ∈ rotStage (v.length + m) := by
    intro m
    cases m with
    | zero => exact placedDisk_spatial_mem hp
    | succ m => exact (spatialParent_mem_rotStage_iff v.length (m + 1) hT).2 (hall m)
  refine mem_iInter.2 fun n => ?_
  exact (antitone_nat_of_succ_le rotStage_succ_subset (Nat.le_add_left n v.length)) (hdeep n)

/-- **CP1.** -/
theorem limit_trace_checkpoint : LimitTraceCheckpoint :=
  ⟨isCompact_whSpatial, whSpatial_nonempty, isConnected_whSpatial, fun _ _ _ hp =>
    ⟨placed_mem_whSpatial_iff hp, placed_mem_whSpatial_of_hatchLimit hp⟩⟩

/-! ### CP2: the levelwise collapse and its injectivity on the whole placed disk union -/

theorem continuous_levelCollapse : Continuous levelCollapse :=
  ((continuous_collapseMap whSpatial).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).prodMk
    (continuous_fst.comp continuous_snd)

/-- **The exact fibre law** of the actual levelwise collapse, from `collapseMap_eq_iff` and CP1. -/
theorem levelCollapse_eq_iff (x y : Ambient) : levelCollapse x = levelCollapse y ↔
    x = y ∨ ((x.1, x.2.2) ∈ whSpatial ∧ (y.1, y.2.2) ∈ whSpatial ∧ x.2.1 = y.2.1) := by
  have hK := collapseMap_eq_iff whSpatial isCompact_whSpatial.isClosed whSpatial_nonempty (x.1, x.2.2) (y.1, y.2.2)
  constructor
  · intro h
    have h1 : collapseMap whSpatial (x.1, x.2.2) = collapseMap whSpatial (y.1, y.2.2) := congrArg Prod.fst h
    have h2 : x.2.1 = y.2.1 := congrArg Prod.snd h
    rcases hK.1 h1 with he | ⟨hx, hy⟩
    · left
      have e1 : x.1 = y.1 := by have h' := congrArg Prod.fst he; exact h'
      have e2 : x.2.2 = y.2.2 := by have h' := congrArg Prod.snd he; exact h'
      exact Prod.ext e1 (Prod.ext h2 e2)
    · exact Or.inr ⟨hx, hy, h2⟩
  · rintro (rfl | ⟨hx, hy, h2⟩)
    · rfl
    · exact Prod.ext (hK.2 (Or.inr ⟨hx, hy⟩)) h2

/-- **CP2.** The SAME prototype family as `exists_outer_family_wh (fun _ => Unit)`, with `θ v := oldθ v ()`. It keeps
the tagged output, membership in `A − J` and distinct-gap disjointness, and the actual levelwise collapse is injective on
the whole union of the placed disks.
* A trivial fibre gives the same point.
* A nontrivial fibre is one Whitehead slice. Slice-(4) gives the same gap, then slice-(3) the same point. -/
theorem quotient_injectivity_checkpoint : QuotientInjectivityCheckpoint := by
  refine ⟨continuous_levelCollapse, levelCollapse_eq_iff, ?_⟩
  obtain ⟨W, θ', ε, κ, hgood, h1, h2, h3, h4⟩ := exists_outer_family_wh (fun _ : List Bool => Unit)
  refine ⟨W, fun v => θ' v (), ε, κ, hgood, fun v x hx => h1 v () x hx, fun v v' hne => h2 v v' hne () (), ?_⟩
  intro x hx y hy hxy
  obtain ⟨v, hxv⟩ := mem_iUnion.1 hx
  obtain ⟨v', hyv⟩ := mem_iUnion.1 hy
  rcases (levelCollapse_eq_iff x y).1 hxy with he | ⟨hxs, hys, hlev⟩
  · exact he
  · have hxS : x ∈ whSlice x.2.1 := ⟨hxs, rfl⟩
    have hyS : y ∈ whSlice x.2.1 := ⟨hys, hlev.symm⟩
    have hsame := h4 x.2.1 ⟨v, ()⟩ ⟨v', ()⟩ ⟨x, hxv, hxS⟩ ⟨y, hyv, hyS⟩
    have hvv : v = v' := congrArg Sigma.fst hsame
    subst hvv
    exact h3 v () x.2.1 ⟨hxv, hxS⟩ ⟨hyv, hyS⟩

end Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract
