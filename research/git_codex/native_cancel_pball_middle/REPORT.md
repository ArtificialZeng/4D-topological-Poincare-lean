# LEAD-001: whole original closed p-ball to actual middle

`Poincare4D.NativeRelativeCriticalSwap.PBallMiddle.nativePClosedBallReachMiddleTarget_holds`
proves the unchanged frozen raw
`NativePBallMiddleTargets.nativePClosedBallReachMiddleTarget` on the original
capped W. For every point in the literal existing
`NativePFirstAxialEntryTargets.pClosedBall C`, the supplied arbitrary actual
same-field Flow reaches `k.middle.carrier ∩ g ⁻¹' Icc k.middle.lo₂ k.middle.hi₁`
at exact height `k.middle.lo₂`, with the entire preceding closed time interval
inside that original closed p-ball. The raw inputs remain exactly the assigned
original D/F/hg/hp/hq/ε/hε/hchart/hlt/C/K/NativeGood/Φ/hcurve. There are no added
radius, cutoff, entry, exit, or stay hypotheses and no Boundaryless instance
or replacement flow.

The proof is a native port of reference `CancelFlow.lean:2127–2160`.
It invokes `PFirstAxialEntry.nativePFirstAxialEntryTarget_holds` (26781b71)
once. That actual producer internally invokes the WithControls inner-angular
exit producer (a54676b4) and returns one radius ρs with its cutoff controls,
first-entry witnesses, and all prior closed-ball stay segments. This same ρs
is used in the existing closed-ball union identity and the actual
annulus-to-middle terminal (10101b38). No second radius is selected.

For the inner-angular piece, first entry takes time t₁ and the annulus stage
takes time t₂. The supplied Flow's `map_add` identifies the endpoint at
t₁+t₂. For each s in the whole closed interval, s≤t₁ uses the first producer's
stay segment; s>t₁ uses the annulus segment at s−t₁ and the existing annulus
subset of the same closed ball. The annulus starting piece uses that subset
directly. DS201's pointwise bridge (38ab810c) is already consumed inside the
annulus-to-middle producer and is not a new premise here.

Official Lean 4.35.0 compiled all three modules with exit 0, without warnings:

| Check | Generated receipt |
|---|---|
| Frozen raw Target001 | `build/NativePBallMiddleTarget-001.json` |
| Main001 | `build/NativePBallMiddle-001.json` |
| Gate001 | `build/AuditPBallMiddle-001.json` |

Gate001 audits ALL7 declarations: 5 in Target, including its three generated
proof declarations and private instance, and 2 in Main, including its private
instance. Transitive axioms are restricted to propext/Classical.choice/Quot.sound;
owned axioms, unsafe, partial, and implementedBy declarations are rejected.
Both separately checked consumers pass: the exact frozen raw Target, and a
literal original chart-ball point with no supplied radius or controls. The
gate also prints the full raw Target and terminal axiom list.

`environment/verify.py` ran successfully and generated `build/verification.json`.
It checks all current source/snapshot/environment/log/object receipt bindings,
the frozen target hash, unchanged read-only native sources, actual gate counts
and consumer markers, and the three fixed supplier receipt bindings without
recompilation. Existing dependency objects were reused; no old bank or entire
dependency closure was rebuilt. `PROVENANCE.json` records the source hashes,
receipt hashes, original reference, and exact producer chain.

The initial Git permission failure is preserved in
`build/GIT_FREEZE_BLOCKER.txt`. The subsequent explicit leader update approved
Target001 and reported its checkpoint commit as **c8911f4ec** on agent/codex.
That supplied abbreviated SHA is recorded without a Git query. Since that
update, Codex has used no Git at all. Main and Gate files await the leader's
checkpoint commit; no Main commit SHA is claimed.

There is no remaining proof gap in this local raw Target. Independent semantic
review remains pending. Mathematical author: Codex. All changes are confined
to this new scope; prior scopes are read only. No model was dispatched,
integration file edited, or push performed.

Scope ends at whole closed p-ball to middle only. This is not q-side escape,
cancellation, a product/DET result, or the original Freedman theorem.
