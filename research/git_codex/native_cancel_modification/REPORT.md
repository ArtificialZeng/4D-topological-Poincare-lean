# LEAD-005 — native cancellation-function consumer and bottom-reach DAG

Owner: Codex desktop; branch `agent/codex-desk`; exclusive scope is this directory.
Leader contract: integration `8260ca76b9244769eeeec6bf1472a410a0e6fc66`.
Reference: qinz1yang/differential-geometry `fd2f07fba4c6c102ba626c59153ad98da8f0d442`.
No other worktree was written, no model dispatched, and nothing pushed.

## Read this first

**The conditional function-construction Core is proved. The unconditional
whole-strip bottom-reach theorem is NOT proved.** This packet is not handle
removal, Whitney/DET, a product theorem, or the original Poincare theorem.
Independent mathematical/semantic acceptance remains the leader's review step.

1. Three exact raw Props were frozen and compiled first, in commit
   `a18321ca73dbcbaf1e8a16b0c3d43785a73907a9`.
2. `NativeCancelModificationCore.nativeCancelModificationTarget_of_reach`
   proves the raw modification Target from the TWO named raw reach Props.
   Proof commit `e4a9d189e4c6efef91ea2db21cf4943021aa828b`;
   handoff commit `c3d7bef8a`.
3. `NativeCancelReachTop.nativeReachTopTarget_of_bottom` proves the upper
   reach Target FROM the lower reach Target. There is no independent new
   p/q premise in this implication.
4. `NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom` therefore
   leaves exactly **ONE named raw whole-strip input**, `nativeReachBottomTarget`.
5. The lower-reach obligations are now actual compiled Lean Props, and three
   conditional DAG assemblers are proved. The remaining geometric nodes are
   explicitly OPEN, not axioms or hidden hypotheses in the original Targets.

## Exact raw contract and reference correspondence

All three Props in `source/NativeCancelModificationTarget.lean` quantify the
original native D/F, smooth g, hp/hq, epsilon and its chart/gap inequalities,
fixed canonical C/K, the complete actual NativeGood G, and **ANY supplied
Flow Phi of the SAME assembled field**. W is literally
`CappedCylinder (U : Set P)`, with model `fiveModel`.

- `nativeReachBottomTarget`: for each x with g x in [a,b], there is t >= 0
  with g(Phi t x)=a and g(Phi s x)>a for 0 <= s < t.
  Reference `Flow/CancelFlowExit.lean:1189-1207`.
- `nativeReachTopTarget`: both the analogous first backward hit of b and
  its positive-time version when g x < b.
  Reference `Flow/CancelFlowBack.lean:156-179`.
- `nativeCancelModificationTarget`: exists g' on that SAME W, with literal
  `ModifiedWithin g a b g'`, literal `MorseStrip fiveModel g' a b`, and no
  critical point with g' value in (a,b).
  Reference `CancelFunction.lean:731-735`.

`ModifiedWithin` and `MorseStrip` are reused verbatim; no native redefinition
or weaker replacement was made. Their fields include equality off the
original open strip, preservation of the open strip, smoothness, compact
closed strip and regular endpoint levels. No `Boundaryless W` was asserted. The requested raw output does NOT assert
that g'=g on physical-end points whose original height lies inside (a,b).
No such additional relative-boundary equality is claimed by this packet.

### How the actual native Core closes

`NativeCancelTimeCalculus.lean` ports reference `CancelFunction.lean:226-735`
into a generic calculus with EXPLICIT source/transit records. Those records
are internal helper interfaces, not extra hypotheses of the frozen raw Target.
The native Core constructs every field of both records from the raw data and
only HB/HT:

- compactness of the original closed height strip from the original D;
- compact perturbation carrier plus compact closed Morse-chart caps, strictly
  inside the strip, giving a common positive collar width;
- exact unit height rate in those two collars;
- comparison with the original relative flow by **boundary-valid C1 native
  uniqueness**, giving collar bounds in both time directions;
- the given Phi inherits smooth time slices from the EXISTING smooth flow of
  its same field by uniqueness; the modification still uses the GIVEN Phi;
- first-hit times, their uniqueness and collar formulas;
- local shifted collar formulas give smooth hitting times;
- the reference interpolation yields a globally smooth modified height,
  unchanged on endpoint collars, with strictly negative derivative along Phi
  in the open strip, hence no critical points and the literal MorseStrip.

The reference itself uses local shifted collar formulas for this last
smoothness step; no unproved implicit-function theorem was inserted.
See NOTICES.md and LICENSE.reference for attribution and explicit port changes.

## Top is conditional on bottom, not an independent closed leaf

At `CancelFlowBack.lean:153`, a nonempty compact alpha-limit set is fed into
`reaches_bottom`. In this port the same argument is implemented in
`NativeCancelTopTools.alphaLimit` and `NativeCancelReachTop`:

- backward trajectories stay above a;
- if they never reach b, their alpha-limit set lies in the compact strip;
- lower reach plus strict continuation below a contradicts invariance;
- a first closed-set hit gives the exact upper level and minimality;
- if the initial point is below b, the first-hit time is positive.

Thus the exact open input inherited by top is **nativeReachBottomTarget**.
No claim of unconditional top reach is made.

## Bottom: shared notation and exact compiled statements

The authoritative FULL Lean types, with every raw quantifier, are in
`source/NativeReachBottomLeaves.lean`. A definition of a Prop is not a proof
of it. This module is deliberately statement-only.

Here B means the complete raw context above, including arbitrary given Phi
and its actual integral curves. All sixteen Props universally quantify B.
Write:

- PB = existing `NativePFirstAxialEntryTargets.pClosedBall C`;
- PA(r) = existing `NativePFirstAxialEntryTargets.pAxialAnnulus C K r`;
- M = actual middle carrier intersect g^{-1}[lo2,hi1];
- Q = existing `NativeQRegionGeometryTargets.qRegion ...`;
- Q+ = existing `NativeQPositiveFaceTargets.qPositiveRegion ...`;
- Q- = literal reference negative coordinate-region image on the SAME q chart;
- N = q-chart image of norm-squared <= 3 epsilon and signed uq <= 0;
- A(r) = p-chart image of r <= morseNorm <= rhoB;
- X(r) = A(r) union M union Q+;
- E(r) = p-chart image of morseNorm=r union (Q+ intersect N);
- R(r) = the numerical `radiusControls ... r`: rhoA <= r < rhoB,
  the existing 9/10 cutoff bound, and the existing 1/10 reversal-weight bound.
  It contains NO exit, stay, or successful-entry assertion.
- Down(S) = forall x in S, exists T >= 0, g(Phi T x) <= a.

The radius-indexed obligations quantify r with R(r). They are INTERNAL
conditional obligations, not extra premises of any of the three frozen raw
Targets. A consumer must use ONE radius and its controls consistently; the
proved carrier assembler gets them from the existing first-axial producer.
Their full native proofs, and their correspondence to every reference
constant property, remain review obligations; statements alone earn no
mathematical completion credit.

## Frozen bottom interface table

`OPEN` means the exact named native Prop is not proved in this packet.
A nearby compiled supplier is not counted as proof of a stronger interface.
“Reference consumer” denotes the accurate reference DAG; native wiring is
OPEN unless a named conditional assembler is listed below.

| Frozen Prop (namespace `NativeReachBottomLeaves`) | Exact conclusion under B (and R(r) where stated) | Reference / primary consumer | Exact native status and available supplier |
|---|---|---|---|
| `nativeHitCarrierOrBottom` | x in strip -> exists t>=0, Phi t x in carrier OR height<=a, and every 0<=s<t avoids carrier and has height>a | `CancelFlow` first carrier/bottom hit -> Exit:1182 | OPEN; compact old-flow comparison and first-hit port still needed |
| `nativeCarrierCover` | carrier subset PB union M union Q | Q2 carrier-cases -> Exit:1174 | OPEN; requires actual middle-end slice identifications and p/q support containments |
| `nativeQNegativeBottom` | Down(Q-) | Q2 negative-arm descent -> Exit:1003 | OPEN; consumes actual G.harm only after reaching the correct original arm and proving same-new-flow/old-flow agreement |
| `nativeSignedQFaceBottom` | x in Q and signed uq(x)=-2 delta -> exists T>=0, height(Phi T x)<=a | Q2 face descent -> Exit:1093 | OPEN; depends on negative-region/arm connection, not merely q finite exit |
| `nativeQPositiveNonpositiveBottom` | x in Q+ intersect N -> exists T>=0, height(Phi T x)<=a | Exit:1003-1007 -> Exit:1009 and 1066 | OPEN adapter to negative-region descent; no proof inferred from a sign label |
| `nativeCrossingLocal` | z in X(r) outside E(r) -> exists e>0, forall u in [0,e], Phi u z in X(r) | Exit:971-983 -> Exit:985 | OPEN; p-annulus outer-face/tube, middle lo/hi faces and q-positive local continuation must all refer to the SAME X(r) |
| `nativeCrossingFiniteExit` | forall x in X(r), exists t>=0, Phi t x outside X(r) | Exit:733 -> Exit:995 | OPEN; ACTUAL mixed p/q/middle Lyapunov function, overlap identities and its zero-set dynamics still need native port |
| `nativeCrossingFirstExit` | forall x in X(r), exists t>=0, Phi t x in E(r), with WHOLE [0,t] segment in X(r) | Exit:985-1001 -> Exit:1009/1066 | OPEN; finite exit + local continuation + compact/closed region/exit geometry; qRegion first exit is a different region |
| `nativeAxialMiddleBottom` | x in PA(r) intersect M and g x=lo2 -> exists T>=0, height(Phi T x)<=a | Exit:1009-1058 -> Exit:1060 | OPEN; hardest local consumer: exclude the INNER p-sphere alternative using actual crossing Lyapunov monotonicity and outward derivative, then use q-negative descent |
| `nativePClosedBallAxialMiddle` | exists ONE r with R(r), forall x in PB, exists t>=0 with Phi t x in PA(r) intersect M and height=lo2 | reference Flow:2127-2160 -> Exit:1060 | EXPORT ADAPTER OPEN. LEAD-001 `7edd24b96` proves PB->M at lo2 with closed PB stay; its proof uses one r and annulus stay but its public Target erases PA endpoint. Preserve/re-export this evidence rather than redo PB dynamics |
| `nativePClosedBallBottom` | Down(PB) | Exit:1060-1064 -> Exit:1066/1174 | CONDITIONAL assembler `pClosedBallBottom_of_axial_entry` PROVED from preceding axial-entry and axial-middle-bottom Props; unconditional Prop OPEN |
| `nativeCrossingBottom` | Down(X(r)) | Exit:1066-1078 -> Exit:1113/1174 | OPEN; first exit gives inner sphere -> PB bottom or Q+ intersect N -> negative bottom. Do not use itself to discharge axial-middle-bottom (circular) |
| `nativeHiFaceSmallProductMiddle` | x in Q, height=hi1, qNormProductSq<=bound -> x in M | Exit:1105-1114 -> Exit:1087 | native public adapter OPEN; LEAD-004 `e254d13c1` supplies `hi1_face` and `qNormProductSq_eq_zeta` helpers, DS202 `fe7b3ff06` supplies sign. A sign statement alone is not this membership conclusion |
| `nativeHiFaceLargeProductReturn` | x in Q, height=hi1, bound<qNormProductSq -> exists t>=0, height<=a OR Phi t x in PB union M | Exit:1124-1172 -> Exit:1087 | OPEN; prove start outside actual carrier, old-field strict initial descent before next carrier hit, then EXCLUDE Q reentry by height<hi1 |
| `nativeQRegionBottom` | Down(Q) | Exit:1087-1172 -> Exit:1174 | OPEN; actual first q-face `b362b82dd` and positive-face `e254d13c1` are available, but must be connected to signed-face bottom and the two hi1 branches |
| `nativeCarrierBottom` | Down(actual carrier) | Exit:1174-1180 -> Exit:1182 | CONDITIONAL assembler `carrierBottom_of_regions` PROVED from cover, PB bottom, crossing bottom and Q bottom; unconditional Prop OPEN |

### Already compiled suppliers: exact scope, no duplicate work

| Supplier commit | Existing statement / what it does NOT give |
|---|---|
| `7edd24b96c04343331b560a74b210e58772e0b8d` (LEAD-001, Codex CLI #1) | whole PB -> actual M, lo2 height, whole preceding PB stay; PA endpoint/radius not exported in its public Target |
| `10101b38d63cb50133b91f4bc9d510d0f86aaff4` | same-r PA -> M at lo2 with WHOLE PA stay; can recover the axial endpoint when assembling a stronger PB export |
| `26781b71411537c5e0fbe2b183c38e64a91fc44e` | same internal radius and numerical controls, inner-angular -> first PA entry with preceding PB stay; consumed by the proved carrier conditional assembler |
| `aa38b67d575d3d336718951c14b71faf4451cee9` | finite exit from Q; NOT finite exit from X(r) |
| `b362b82dd` (LEAD-002, Claude) | actual Q designated-face first hit with prior Q stay and avoidance; NOT descent below a |
| `e254d13c1c6521079ba151dfe797eecde5fb175b` (LEAD-004, Codex CLI #2) | q-positive face exit or hi1 middle entry, plus actual q-product control; NOT crossing-region escape or negative-arm bottom descent |
| `fe7b3ff06` (DS202, DeepSeek) | actual hi1-face signed axial inequality; consumed by LEAD-004; not a new-flow bottom hit |

No LEAD-001 or LEAD-004 leaf proof was reimplemented here. The conditional
assemblers combine NAMED open Props; they do not make them true.

## DAG and circularity guard

Reference edges below are mathematical port obligations, not assertions that
all native adapters are implemented. Solid named assemblers correspond to
actual compiled Lean theorems; everything marked OPEN remains open.

```text
existing same-radius p-entry / annulus-to-middle
  -> axial endpoint export OPEN
  -> nativePClosedBallAxialMiddle -----+
                                     +-- pClosedBallBottom_of_axial_entry [PROVED conditional]
crossing local continuation OPEN     |       -> nativePClosedBallBottom
crossing mixed Lyapunov exit OPEN    |
  -> nativeCrossingFirstExit OPEN    |
  -> inner-sphere exclusion OPEN ----+-- nativeAxialMiddleBottom OPEN
negative q-region/arm descent OPEN --+
  -> nativeQPositiveNonpositiveBottom OPEN
  -> nativeSignedQFaceBottom OPEN

nativeCrossingFirstExit + PB bottom + Q+ nonpositive bottom
  -> nativeCrossingBottom OPEN

actual q first face [b362b82dd]
  + signed face bottom + hi1-small-product middle adapter OPEN
  + hi1-large-product strict-descent/restart OPEN
  + crossing bottom
  -> nativeQRegionBottom OPEN

nativeCarrierCover OPEN + PB bottom + crossing bottom + Q bottom
  -- carrierBottom_of_regions [PROVED conditional] -> nativeCarrierBottom
nativeHitCarrierOrBottom OPEN + nativeCarrierBottom
  -- reachBottom_of_carrier [PROVED conditional] -> nativeReachBottomTarget
nativeReachBottomTarget
  -- nativeReachTopTarget_of_bottom [PROVED conditional] -> nativeReachTopTarget
both raw reach Props
  -- nativeCancelModificationTarget_of_reach [PROVED conditional] -> raw modification
```

The special axial/middle node at Exit:1009 is what breaks the apparent
PB-bottom / crossing-bottom recursion. Replacing it with a use of the general
crossing-bottom theorem would introduce a cycle. None of the proved
conditional assemblers does that.

## Verification / reproduction / honest remainder

Core: actual official Lean 4.35.0; 178 Target/Core declarations plus the audit
module's 2 declarations passed std3/safety and exact expanded raw consumer.
See CORE_VERIFICATION.json, `build/AuditNativeCancelModification-001.json`
and `build/CoreGateAcceptance-001.json`.

Final top/DAG verification is complete: 20 current owned source modules compile
with zero warnings; the disjoint audit batches cover 178+2+42+2 = **224** owned
declarations, including private/generated ones. Only propext/Classical.choice/
Quot.sound occur. The exact single-bottom-input raw consumer and original
module/declaration identity checks pass. See FINAL_VERIFICATION.json. Old environment bytes are retained by SHA under
`environment/archive/`; new receipts include an immutable environment snapshot.
Every actual failure/source snapshot is retained, including compiler timeouts
and internal-error logs. Their bulk is evidence, not mathematical progress.

**Remaining:** unconditional `nativeReachBottomTarget`, the explicitly OPEN
native geometric nodes/adapters above, semantic peer review and leader
integration. No closure of Whitney/DET, geometric handle cancellation, proper
product or original Freedman/Poincare is claimed. No public/private remote was
pushed in this task.
