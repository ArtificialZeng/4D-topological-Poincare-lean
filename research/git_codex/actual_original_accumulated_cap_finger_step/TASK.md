# LEAD-CX-Q2 phase 1 — iterable original cumulative cap finger

Owner: Codex under Claude lead. Scope: `research/git_codex/actual_original_accumulated_cap_finger_step` only. Phase 1 freezes statements and stops for independent raw review. No producer, Core or finite-induction proof is supplied here. Original theorem INCOMPLETE.

## Exact raw statement in words

Fix the SAME original T/hT/w, v/j, original R/K/z₀/Qt, original F and historical cap g with `OriginalImmersionWitness T hT w F g`; the SAME continuous S and mark S s₀ = g z₀, E/i/j/D/C, historical lens β₀, and lower-twist disk d. Fix t₀ in the original jet interval, with D.Δ t₀ in the open cap ball and its whole historical K-fibre a singleton. This is one fixed genuine exit datum for the entire induction; it is not a future matched chart or a terminal avoidance assumption.

Require the immutable historical read: frontier simplicity of β₀ on the whole closed lens; finite historical lens self-pairs and finite historical mixed set M₀; at every historical mixed pair, open-ball membership, whole-K singleton cap fibre, whole-lens singleton lens fibre, and native tangent complementarity; finite historical sphere feet; and no historical mixed/sphere triple. These are exactly the historical geometric inputs used by Q1/B1, with no successful arc or window.

For EVERY data state s = (β, f, O, Pacc, Removed, addedPairs, addedImages) satisfying the state read below, and EVERY selected remaining mixed pair (p,y), produce a state s′ satisfying the IDENTICAL state predicate with identical historical parameters. Produce, as conclusions, one actual lens detour B/Hβ/U/γ, one A₂ and a matched Ewin/a/b inside it, and one actual compact cap finger G/Pnew/r with all transition clauses in `capFingerStepRead`. The terminal maps are literally s′.β = B 1 and s′.f = G 1. The support is literally Pacc ∪ Pnew; the deleted set is literally insert (p,y) Removed. The whole terminal mixed ledger is the old current mixed set minus exactly {(p,y)}. Its finite cardinal decreases by exactly one.

The raw target uses three named proposition helpers for readability. The full literal independently expands ALL three helpers, including both the input and output state reads, while retaining only the data structure `CapFingerState` and established external primitives. The required equivalence is `Iff.rfl`; no producer is asserted by it.

## Two ledgers and the decreasing measure

Write L = complexLens, K = closedBall 0 R, M(β,f) = {(z,x) | z ∈ interior L, x ∈ K, β z = f x}, and M₀ = M(β₀,g).

The measure is **Set.ncard (M₀ \ Removed) = Set.ncard M(β,f)**, a finite set by the historical read and exact ledger. It counts remaining lens–cap intersection pairs, not self-intersections of f. Each step asserts `ncard M(s′.β,s′.f) + 1 = ncard M(s.β,s.f)` and deletes a member not already in Removed. This guarantees progress for every chosen remaining pair.

A finger adds TWO physical cap self-intersection images and FOUR ordered cap self-pairs. Those are accumulated exactly in addedImages/addedPairs; they do not decrease. Clearing the mixed set does not make the cap embedded.

## State input/output correspondence

All rows use precisely `capFingerStateRead` again at s′. Historical parameters and the original same-F witness predicate are never replaced.

| Input field at s | Output at s′ feeding the same next-round field |
|---|---|
| Complete original same-F witness for f | Complete `OriginalImmersionWitness T hT w F (G 1)` |
| O open, closure compact, closure ⊆ interior L | O′ = O ∪ U, with U open and compact closure inside interior L; identical O′ properties |
| β = d off closure O | β′ = d off closure O′ |
| β globally smooth, native rank and interior values on L | Identical properties for β′ = B 1 |
| Whole-L collisions of β agree iff with β₀ | Identical iff for β′; no global injectivity assumed |
| All-source pointwise equality iff over g '' K ∪ range S | Identical historical value read for β′ |
| β-to-β₀ germs over g '' K and over range S | Both historical germ fields for β′ |
| β-to-β₀ germs on frontier L | Identical frontier germ for β′ |
| Pacc compact, Pacc ⊆ open cap ball | Pacc′ = Pacc ∪ Pnew, compact and inside the same ball |
| f = g off Pacc | f′ = g off Pacc′; G t = g there for every t |
| Removed ⊆ M₀, Removed finite | Removed′ = insert (p,y) Removed, with (p,y) ∉ Removed; same subset/finiteness |
| M(β,f) = M₀ \ Removed | M(β′,f′) = M₀ \ Removed′ = M(β,f) \ {(p,y)} |
| L ∩ β⁻¹ Wacc = L \ fst '' Removed | Same equation with Wacc′ = (g '' Pacc′ ∪ f′ '' Pacc′)ᶜ and Removed′ |
| For all source x and q ∈ range S ∪ Qt, f x = q iff g x = q | Identical full-source iff for f′ |
| addedPairs and addedImages finite | Union with the explicit four ordered pairs and two images, both still finite |
| selfPairs f K = selfPairs g K ∪ addedPairs | Same equation for f′ and addedPairs′; exact one-step union also retained |
| doublePointImages f K = doublePointImages g K ∪ addedImages | Same equation for f′ and addedImages′; exact one-step union also retained |
| Accumulated pair/image sets disjoint from historical pair/image sets | Same disjointness after the union; fresh additions disjoint from all CURRENT doubles |
| addedImages ⊆ f '' Pacc | addedImages′ ⊆ f′ '' Pacc′, making their values part of the next protected obstacle |
| selfTriples f K = selfTriples g K | Same exact triple ledger for f′ |
| NativeSelfTransverse g K implies NativeSelfTransverse f K | Same conditional transfer for f′; no extra original transversality premise is invented |
| Selected (p,y) ∈ M(β,f) | No selected pair is stored in the next state; the theorem quantifies over ANY remaining pair next time |

The historical read and the fixed exit hypotheses are outside the state predicate and are literally reused. `Fw` in the generic state-definition helper is instantiated in the original target ONLY by `OriginalImmersionWitness T hT w F`; it is not an arbitrary successful predicate in the exported target.

## Exact geometric transition retained

`capFingerStepRead` records γ with γ 0 = p and γ 1 the original upper-lens source; smoothness, injectivity and its interior trace; B/Hβ/U with B 0 = β, Hβ 0 = id, the whole-lens ambient formula and off-lens equality; all-time protected values and source germs for f '' K ∪ Bacc ∪ range S. It does not assert that Qt is fixed by Hβ.

A₂ avoids Qsafe = (Bacc ∪ range S) ∪ Qt. The SAME γ is the closed axis of A₂ and Ewin, including both inverse reads; Ewin.target ⊆ A₂.target. The two matched source charts have exact centres y and D.Δ t₀, lie in the same open cap ball, are disjoint, have the exact start/exit formulas, cover the whole K-preimage of Ewin.target, and read the whole lens there. The start source contains only the chosen mixed pair.

The finger is the actual `StraightArcCassonMove.move r hr` in this Ewin. Its selected radius has its own full tube bound; it is not assumed to equal a previous tube radius. Pnew is exactly a.symm '' closedBall 0 (4*r); it contains y and is disjoint from Pacc. G is jointly smooth, starts at f, fixes the complement of Pnew at all real times, and retains native rank/interior values on the entire original K. The whole-lens terminal iff and exact single-pair deletion are retained. All-source protected value iff and germs are retained for G at every real time.

The four distinct source points are a.symm(±r) and b.symm(±r i); the two distinct images are Ewin(1,±r). Both complete K-fibres are specified. Exact old/new ordered self-pair, physical double-image and triple ledgers are retained, as are native complementarity and opposite ±1 chart coefficients in Ewin.symm, including reverse-order coefficients.

## Intended proof DAG (phase 2 only)

1. Unpack the state read and immutable history. Invoke `originalAccumulatedSphereQtMatchedWindowTarget_holds` ONCE at the same F/g/f/β₀/β/O/Pacc/Removed, selected (p,y) and fixed t₀. It chooses γ, B/Hβ/U/A₂ and its matched a/b/Ewin. No successful window is an input of this step target.
2. Use THESE a/b/Ewin and β′ = B 1 with `actual_second_cap_finger_native`. Despite its historical name its statement is generic in the CURRENT cap, with no first-finger restriction. It consumes `nativePipingCompactCapClearanceTarget_holds` and the generic double/signed-ledger geometry. Do not feed the historical D/g to a cap-finger supplier expecting D on the current f; that mismatched shortcut is invalid.
3. Transfer the complete original same-F witness with `originalProtectedFingerWitnessTransferTarget_holds`, applied to the CURRENT witness and G. Qt protection comes from the SAME Ewin target. No new F and no independent witness choice.
4. Invoke `accumulatedRoomTarget_holds` with historical g/β₀, current f, before/after lens maps, G, Pacc/Pnew, the SAME start chart source, and Removed. Its exact cumulative support/obstacle/source equation and deletion conclusions supply the next room.
5. Compose Q1's historical value/germ/frontier/collision fields with the original state. Combine current and new cap double ledgers, preserving old values on Pacc and the new-image containment in f′ '' Pacc′. The generic ledger-combination/preservation arguments in the accepted second-finger packet are templates/suppliers, not a theorem saying an arbitrary next state already exists.
6. Use finiteness of M₀ \ Removed and membership of (p,y) for the exact ncard successor equation. Every next-round field is a conclusion, never a successful-state premise.
7. Later, prove `originalAccumulatedCapFingerIterationTarget` by finite induction from the step target. Its explicit premise is the complete step supplier. For any admissible initial state with n remaining mixed pairs, it asks for states : ℕ → CapFingerState, states 0 = s, the same state read for all k ≤ n, an actual step at every k < n, and no remaining mixed pair at n (Removed_n = M₀). Only the first n transitions are constrained; the tail past n carries no new work. This file only DEFINES that target.

## Nonclaims and review boundary

Neither the step supplier nor finite iteration is proved in phase 1. The literal equivalence is only a statement-expansion check. Initial original geometry, a valid initial state and a qualified historical exit datum remain genuine inputs; initialization and exit selection are not proved here. No whole finite general-position theorem, embedded cap/Whitney disk, framing, Whitney move, DET, Casson standardness or original Poincaré theorem is claimed. No automatic next phase, task dispatch, Git mutation, environment repair, public push or other-scope write is authorized by this freeze.

The independent reviewer should especially check (1) completeness and attainability of EVERY next-state field, including germs and same-F witness; (2) use of the SAME Q1 matched chart and whether every requested cap-finger/ledger output follows from the named generic suppliers; (3) mixed-pair measure versus growing cap doubles, fixed-exit admissibility through every round, and the exact finite-iteration statement.

## Supplier pins

See `DEPENDENCIES.json` for exact first-resolved objects, source/object SHA-256 and source-bound official receipts. The following table records immutable last-source commits (not a claim of an independent new rebuild).

| Supplier module | Last source commit |
|---|---|
| `OriginalAccumulatedSphereQtMatchedWindowCore` | `351c2163c223176ea1f095ab8ff1c95a6ab150b8` |
| `OriginalQtProtectedSecondCapFingerMoveNative` | `fc5ba613a64d12fde0dda6830854ea53b04f6f0b` |
| `OriginalProtectedFingerWitnessTransferCore` | `911ae2a6bdffdfaa72e23ce9807b2a82764847fd` |
| `AccumulatedRoomCore` | `9f84ffca2d5e77c47c49cd82bf677570144b9652` |
| `NativeWhitneyCapFingerDoubleLedgerGeometry` | `6e1cf37bc2e65d9bb466264bc4d4adde1d4fee54` |
| `NativeWhitneyCapFingerSignedDoublesGeometry` | `6ae9e75efaa1f9c984d2465df7a25647cdd35c66` |
| `NativeWhitneyCapFingerSignedDoublesTransfer` | `6ae9e75efaa1f9c984d2465df7a25647cdd35c66` |
