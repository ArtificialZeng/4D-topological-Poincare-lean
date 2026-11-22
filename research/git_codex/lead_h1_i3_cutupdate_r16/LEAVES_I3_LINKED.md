# I3 on linked exchange states

The canonical reduction is
[i3GeometryW_of_linked_leaves](source/I3ULinkedLeaves.lean#L68).
It uses the existing scheduler with
`LinkedExchangeStateAt (H1.band R m b) n X N k`. That proposition requires
a state of complexity `k` with `ExchangeGeometry.MarkedReads`. The
comparison is the literal lower disk read after the physical-side
whiskers. The interior update and the initial contour finiteness
theorem are proved.

```lean
i3GeometryW_of_linked_leaves (R : OriginalRealization U)
    (hExt : AnchoredBoundaryExtensionLeaf R)
    (hSelect : LinkedBoundaryEncounterSelectionLeaf R)
    (hHalf : LinkedHalfCutUpdateLeaf R) : i3GeometryW R
```

## 1. Anchored boundary extension

Owner `codex-2/research/git_codex/lead_h1_i3_chain_r16`. The accepted
definition of `I3C.AnchoredBoundaryExtensionLeaf` is unchanged. It acts
on the raw anchored collars before the state is assembled.

```lean
def AnchoredBoundaryExtensionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X),
    OriginalDisks R m b A →
    ∀ (F : AnchoredCollarBatch R m b N A) (J : Finset (Fin A.count)),
      F.separatedOn J → ∀ i ∉ J,
        ∃ D : AnchoredBoundaryEntry R m b N A i,
          ∀ j ∈ J, Disjoint D.image (F.entry j).image
```

The actual original disks supply the entries via
`original_disks_produce_anchored_collars`. The existing theorem
`actual_entry_with_empty_old_family` exercises extension with an
empty set of earlier collars.

## 2. Boundary encounter selection on linked states

Owner `codex-2/research/git_codex/lead_h1_i3_chain_r16`. Use
[LinkedBoundaryEncounterSelectionLeaf](source/I3ULinkedBoundarySelection.lean#L25).
Here `HasGeometricCut` expands to the original circle and boundary
cut alternatives below.

```lean
def LinkedBoundaryEncounterSelectionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    0 < S.complexity →
    (∀ i : Fin S.geometry.presentation.count,
      (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty →
        ¬ diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall) →
    SettledExchange n X ∨
      ((∃ i : Fin S.geometry.presentation.count,
        Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
        Nonempty (BoundaryCut S.geometry))
```

The unrelated marking obstruction from the old update leaves does
not apply to selection. Both cut alternatives depend on the literal
reads and upper parametrizations. The settled alternative depends
only on the tail and stage. With reads and upper parametrizations
fixed up to reindexing, the entire encounter assertion is invariant,
including positivity of the count and the boundary-encounter
premise. See
[boundary_encounter_at_iff_of_same_reads](source/I3UEncounterInvariant.lean#L30).
In the old counter-instances the very cut required to run the update
already satisfies the selection conclusion.
[linked_boundary_encounter_of_unlinked](source/I3ULinkedBoundarySelection.lean#L35)
converts a future proof of the original leaf directly.

## 3. Direct half update on linked states

Owner `codex-2/research/git_codex/lead_h1_i3_cutupdate_r16`.
[LinkedHalfCutUpdateLeaf](source/I3UHalfUpdate.lean#L23) is the existing
direct two-move statement. The state after the two moves carries the
link and a strict decrease. The geometric circle cut is available
between the moves.

```lean
def LinkedHalfCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ C : BoundaryCut S.geometry,
      ∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
            (D : InteriorCutCircle r.neat (E'.disk i).read)
            (M' : InteriorExchange (H1.band R m b) r.neat),
            M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
            ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
              ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity ∧
                ExchangeGeometry.MarkedReads S'.geometry
```

The intermediate count bound in `HalfToInteriorBridgeLeaf` is false
for a linked one-contour input. The old bottom obstruction survives
the attachment and the new arc creates a top obstruction. Each
obstruction needs its own contour in a linked intermediate state.
See [the geometric counter-instance](HALF_BRIDGE_TRUTH.md) and
[the compiled refutation criterion](source/I3UHalfBridgeObstruction.lean#L60).

## Initial state and non-vacuity

[anchoredBatchLinkedState](source/I3UActualLinkedInitial.lean#L24) keeps
the literal geometry and supplies `MarkedReads` for an actual
embedded batch. The original singleton producer gives a linked
state still using the original one-mark presentation without a
boundary-separation hypothesis. The general producer takes the
original extension premise and keeps the prescribed presentation.
The boundary counter-instance supplies a geometric one-contour
input to the selection and half cases. Its full coordinate data
remain unbundled in Lean. The cylinder and original collar checks
supply the respective exact site and actual read producers.
