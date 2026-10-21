# CX-DESKTOP-NATIVE-END-NEIGHBORHOOD — producer 1

## Exact proved generic contract

Namespace `Poincare4D.NativeCancelEndTubeNeighborhood`:

- `compactTimeAvoidanceTarget` is the frozen universe-polymorphic raw Prop.
- `compactTimeAvoidanceTarget_holds` proves that exact frozen Prop.
- `compact_time_orbit_avoidance` is its expanded public consumer:

```lean
(X : Type u) [TopologicalSpace X] (Φ : Flow ℝ X) (A S : Set X)
(hA : IsClosed A) (hdisj : Disjoint S A)
(hinv : ∀ t : ℝ, Set.MapsTo (Φ t) S S) (L : ℝ) (hL : 0 ≤ L) :
  ∃ O : Set X, IsOpen O ∧ S ⊆ O ∧
    ∀ y ∈ O, ∀ t ∈ Set.Icc (-L) L, Φ t y ∉ A
```

No T2, manifold, metric, compactness of S, compactness of A, successful trajectory clearance,
chosen open neighborhood or Boundaryless premise is required. The actual continuity is the original
`Flow.cont'`, not a newly assumed property of a replacement trajectory family.

## Construction and proof

Let T be the subtype of the real compact interval [-L,L]. It is a compact space. Form the CLOSED set

```text
B = {(t,y) : T × X | Φ (t : ℝ) y ∈ A}.
```

The map `(t,y) ↦ Φ (t : ℝ) y` is continuous because the original joint flow map is continuous.
Projection `snd : T × X → X` is a closed map by compactness of its first factor. Therefore

```text
O = complement (snd '' B)
```

is open. Invariance places every Φ(t,x), for x in S, back in S, and disjointness of S from A
therefore gives S ⊆ O. Membership in O forbids every bad point `(t,y)` for the entire CLOSED compact
time interval. No infinite intersection of open sets is asserted to be open.

The proof does not actually need L ≥ 0; the raw contract deliberately retains the requested
nonnegative time-radius premise. If L is nonnegative the time-zero and both endpoint conclusions
are included literally.

## Actual project consumer and scope boundary

The real consumer is `ActualMorseInputs.OriginalMorseData`, original open bottom/top product-neighborhood
requirements in `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_countable_morse_supplier/ActualMorseInputs.lean:22`.
Parent instantiates X at the ORIGINAL capped W, Φ at its SAME supplied canonical field flow, S at the
union of physical bottom/top ends, A at the actual closed interior bad set, and L=b-a. With actual
invariance and disjointness supplied by their producers, this theorem gives the open end neighborhood
needed by the independent unit-speed/calibrated-transit producer.

This packet does NOT construct the native bad set, prove invariance of the original ends, produce
SourceData/Transit, compute hitting times, or prove EqOn for a calibrated cancellation function. Those
are separate explicitly owned tasks. Pointwise end fixation is not relabeled as open-neighborhood
fixation. The full proper normalization, Whitney/DET, handle product and original Poincare theorem
are not proved by this generic packet.

## Verification and reproduction

Owned source modules are `NativeEndTubeNeighborhoodTarget`, `NativeEndTubeNeighborhood` and the
command-only `AuditNativeEndTubeNeighborhood`. The Target was frozen and compiled BEFORE the proof.
Main003 is the actual successful mathematical compile; the earlier two failures and one initial
style warning remain in their original snapshots/logs. Only successful current-byte receipts count.

The imported-command audit includes every owned mathematical declaration, including private/generated
ones, and rejects new axioms, unsafe, partial and implementedBy. It collects transitive axioms and
allows only propext/Classical.choice/Quot.sound. It prints axioms and the expanded raw consumer type,
and checks the original Flow, continuity field, closed-projection theorem and frozen Target module
origins. The command-only gate introduces no mathematical premise.

Use the local official-Lean435 `environment/build.py` sequentially on Target, Main and Audit.
No dependency rebuild or global library census is required. Exact successful paths and hashes are
recorded in VERIFICATION.json after the actual gate succeeds. Parent owns Git commits and integration;
this scoped worker performs no Git or model calls and changes no other scope.

## Actual final gate

PASS: Target001, Main003, Audit001, all exit0 and zero current warnings.
All **3** owned mathematical declarations, including all private/generated declarations if present,
passed std3/safety. Four original declaration origins match. Both proof exports print exactly
propext, Classical.choice and Quot.sound. See VERIFICATION.json and HANDOFF.json.
