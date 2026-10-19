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

end Poincare4D.BingShrinking.Whitehead.PrototypeLimitQuotientContract
