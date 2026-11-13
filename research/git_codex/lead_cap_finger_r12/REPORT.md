# Cap finger residuals R1/R2

Original `poincare_4d_topological` is INCOMPLETE.

## Item 1A — BLOCKED by the frozen conclusion

`actual_original_cap_finger_joint_data/source/OriginalJointDataTarget.lean`
lines 82–85 existentially require `ι/S/s₀/E/i/j/D/C` before the trajectory,
with `D : ProtectedOriginalSignedBoundaryData S g R E i j` and
`C : CorrectedOriginalWhitneyData D`. Lines 86–88 define d, s and n only after
that tuple. Line 89 additionally requires the unchanged literal-d
`initialMixedPacket` and `initialExitPacket D` before the states.
These obligations survive n=0. The reserved `none` in `Option (Sum J J)`
does not supply the paired labels required by the selected-pair chain when
`IsEmpty J`. Furthermore, residual emptiness is about the sphere/cap ledger,
whereas n counts the lens/cap mixed set after D/C have already been selected.
No supplier identifying residual emptiness with n=0 is present in this interface.

The permitted small probe `dev/probe/EmptyResidualObstruction.lean` proves
`originalCapFingerIterationTarget → originalJointDataTarget` by projecting
exactly that tuple and its three packets. Run 002 passes, exit 0, 63 seconds.
Thus a zero-round trajectory alone cannot discharge the frozen conclusion.
This is an interface obstruction, without a countermodel claim.
`iteration_of_emptyResidual` and `originalCapFingerIteration_of_R2` are absent.

## Item 1B — DONE for the explicit retained-read premises

The theorem `pairPreparation_of_label` in module `PairPreparationOfLabel`
has namespace `Poincare4D.ActualOriginalCapFingerJointData`. It proves, for original T/hT/w
and given original F/g/full witness, an existing `k : J` and the premises below,

```lean
∃ P : PairPreparation (ieSet T v) g R z₀,
  ∃ A : OriginalPairInputs T hT w,
    A.F = F ∧ A.g = g ∧ HEq A.preparation P
```

Here v/R/z₀ are exactly the frozen original definitions. The supplied maps
are retained literally, and the original witness is stored in A. The proof
calls `thickenedPreparationTarget_holds` once on the SAME S/g/E/hg/y0,
`hWhisker`, `hThickened` and k. It transports only the mark via `hy0`.
The supplier itself extracts S′/E′ from that one read, extracts the realizing
L and paired-label equality from the old whisker clause, uses its retained
`hCorners L hRealizes k (hMatched k)`, and transports coefficients on that S′/E′.

The explicit binder names and frozen hypotheses are as follows.

| Binders | Exact content and source module |
|---|---|
| `T hT w F g hFg` | `OriginalImmersionWitness T hT w F g`, OriginalImmersionCapPairTarget |
| `J [Fintype J] S hg E qUnit y0 hu` | One continuous S, continuous g on K, `E : Option (Sum J J) ≃ expandedSphereHits S g R`, and `hu : S qUnit = g y0` |
| `hy0` | `(y0 : ℂ) = z₀`, needed to retain the original marked point |
| `oX mu sigmaUnit` | The SAME orientation, residual signs and reserved sign from the retained read |
| `hR` | `0 < R` |
| `hSmoothG` | `ContMDiff IPlane JFour ∞ g` |
| `hRankG` | `∀ z ∈ closedBall 0 R, Injective (mfderiv IPlane JFour g z)` |
| `hInteriorG` | `∀ z ∈ closedBall 0 R, JFour.IsInteriorPoint (g z)` |
| `hDoubleG` | `(doublePointImages g (closedBall 0 R)).Finite` |
| `hMu` | `∀ k, mu k = 1 ∨ mu k = -1` |
| `hLower hUpper` | The exact orientedSpherePlaneCoefficient equations at E(some(inl k)) and E(some(inr k)), with values `-mu k` and `mu k` under positiveFrame |
| `hWhisker` | `selectedResidualWhiskerClause S ⟨fun y => g y.val,hg⟩ E qUnit y0 hu mu sigmaUnit`, ResidualGroupClauseTarget |
| `hThickened` | `repairedSphereAtWithThickenedCornersProperty S g R hg E qUnit y0 hu oX mu sigmaUnit`, OriginalWhitneyThickenedAtTarget |
| `k` | An existing element of this SAME J |

The selected thickened-family supplier also keeps its parameter conditions
explicit. `OriginalWhitneyThickenedSelectedTarget.lean:161–178` supplies
`hWhisker` on the retained parameter `v : ball 0 etaSign`, but its thickened
read additionally requires `v.val ∈ ball 0 nu` and `v.val ≠ 0`, where
`0 < nu` and `nu < etaSign`. Its E is the SAME `E vi`, with
`vi := ⟨v.val,ball_subset_ball hSign.le v.property⟩`.
These conditions cannot be discarded when extracting hThickened.

The geometric/sign/read premises after hFg are explicit inputs. This module
does not extract the full deeply nested original family into those inputs.
It therefore supplies the requested retained-read bridge conditional on those
precise premises. Universal `originalPairPreparationTarget` remains open.

Probe run 003 passes, exit 0. Official `build/PairPreparationOfLabel-001.json`
passes, exit 0, peak RSS 4,763,888 KiB. Failed official builds 0, failed probes 0.
The log retains style warnings about letI and signature binders hy0/k whose
values are used in the proof.

## Item 2 — DONE decision, freeze blocked by the assembly interface

All paths below are under
`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/`.
The complete executable occurrences in the initial assembly outside the five
mixed-packet fields are listed here. Namespace `open` declarations only resolve
names and do not use a disk as data.

| Source file and line | Use outside the five packet fields |
|---|---|
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:63` | Introduces the canonical let-bound d/s/n along with the tuple |
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:64` | Calls `initialLensTarget_holds` on D/C, implicitly fixing its result at the literal corrected d |
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:66` | Passes d to `initialEmptyTarget_holds` |
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:67` | Supplies smoothness, rank and interior from hLens, independently of hMixed |
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:68` | Builds `capFingerHistoryRead ... g d R S` |
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:69` | Supplies boundary injectivity and finite selfPairs from hLens, then the five mixed fields from hMixed |
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:73` | Passes d as β₀ to the iteration with SAME D/C, whose canonical reference remains d |
| `actual_original_cap_finger_initial_state/source/InitialStateAssembly.lean:74` | Passes s/n/hInit and uses rfl for the initial mixed cardinal |

The namespace opens mentioning `lowerTwistActualDisk` are
`InitialStateAssembly.lean:23,41` and `InitialStateAssemblyTarget.lean:19,37`.
They contribute no additional executable occurrences. In the frozen assembly
statement, outside its packet hypothesis at line 75, all d occurrences are

| Source file and line | Use |
|---|---|
| `actual_original_cap_finger_initial_state/source/InitialStateAssemblyTarget.lean:71` | Defines d literally from D/C |
| `actual_original_cap_finger_initial_state/source/InitialStateAssemblyTarget.lean:72` | Defines `s := emptyInitialState g d` |
| `actual_original_cap_finger_initial_state/source/InitialStateAssemblyTarget.lean:73` | Defines n using d's actual mixed set |
| `actual_original_cap_finger_initial_state/source/InitialStateAssemblyTarget.lean:79` | Uses d as both historical lens β₀ and fixed exterior reference |
| `actual_original_cap_finger_initial_state/source/InitialStateAssemblyTarget.lean:86` | Defines the terminal Removed ledger using d |

The five independent lens facts are exactly
`InitialLensTarget.lean:23` (smoothness), `:24` (rank), `:25` (interior),
`:26` (whole-lens boundary injectivity), and `:27` (finite selfPairs).
`InitialLensTarget.lean:37` fixes that read at `lowerTwistActualDisk ...`.
`InitialLensCore.lean:17–24` derives them from `C.twist` and
`nativeWhitneyTwistSelfPairsTarget_holds` on that SAME canonical disk.
They are absent from the five-field `initialMixedPacket` in
`InitialResidualTarget.lean:28–43`.

The iteration has a further fixed-reference requirement. In
`actual_original_accumulated_cap_finger_step/source/OriginalAccumulatedCapFingerIterationTarget.lean`,
line 61 defines the canonical d, line 68 requires the initial
`capFingerStateRead ... g β₀ d ...`, and line 71 retains it at every round.
`CapFingerIteration.lean:50` introduces it, `:52` fixes it in the invariant V,
and `:76` passes the SAME D/C/β₀ to the step supplier. The state read's
`OriginalAccumulatedCapFingerStepTarget.lean:85` requires
`EqOn s.β d (closure s.O)ᶜ`. The empty state has β equal to its lens argument
and O=∅ (`InitialEmptyTarget.lean:23–26`). Thus merely initializing at a
replacement β while keeping the iteration's canonical reference d would
require β=d globally in the initial read. The supplier's relative EqOn clause
outside closure O supplies less than this requirement.

A revised assembly would need the independent five-field `initialLensRead`
at the prepared β as well as its five-field mixed packet, and a compatible
initial state/reference-support contract for the downstream step and iteration.
The SAME jointFramedPairOutput read has the extra lens facts
(`OriginalWhitneyJointFramedFamilyTarget.lean:101–108`), but connecting its β,
O and canonical d requires those interface changes to be reviewed by the lead.

Per the explicit gate, `R2PreparedLensTarget.lean` and
`TARGET_FREEZE.sha256` are absent. No revised R2 or assembly target was proved.

## Item 3 — DONE

`CapFingerR12Audit` elaborates the full literal type of
`pairPreparation_of_label` and throws if it is not definitionally equal to
the actual theorem type. It also throws if either blocked iteration theorem
has appeared under its requested name.

Every persistent declaration of the owned mathematical module is enumerated
from moduleData with an origin check. Owned axioms, unsafe/partial declarations,
and implementation overrides throw. A separate explicit stack walk visits
all constants in declaration types, theorem/definition/opaque values, recursor
rule right-hand sides, inductive families and constructors. An unknown name
throws before any further inspection. Each reachable axiom must be one of
`propext`, `Classical.choice`, `Quot.sound`. The six inherited Lean-core runtime
implementation pairs recognized in the accepted predecessor audit are matched
exactly. No owned implementation override is introduced.

The exact-type and closure audits passed in probe 004 and official
`build/CapFingerR12Audit-001.json`, both exit 0. The result is

```
EXACT_TYPE pairPreparation_of_label SAME_F_g_PREPARATION
ROOT_CLOSURE_PASS ROOTS 1 CONSTANTS 84058 UNKNOWN_THROWS
ALL 1 private 0 generated 0 CLOSURE 84058 EXACT_CONTRACTS 1 EXPLICIT_PREMISES_REMAIN STD3 #[propext, Classical.choice, Quot.sound]
```

`CapFingerR12FinalAudit` additionally checks that the command-only exact audit
has zero persistent declarations and repeats the closure audit over both imported
owned modules. Probe 005 and official `CapFingerR12FinalAudit-001` pass, exit 0,
with the same one root and 84,058-constant closure.

## Official receipts and failed counts

| Receipt | Exit | Failed official builds | Failed probes |
|---|---|---|---|
| `build/PairPreparationOfLabel-001.json` | 0 | 0 | 0 |
| `build/CapFingerR12Audit-001.json` | 0 | 0 | 0 |
| `build/CapFingerR12FinalAudit-001.json` | 0 | 0 | 0 |

No cap increase, guard hit, environment edit, Git mutation, network access,
sub-agent or out-of-scope write occurred. The original six frozen input files
match their prior `TARGET_FREEZE.sha256`; hashes are in `dev/frozen_inputs.json`.
This run supplies a conditional original preparation bridge and an interface
audit. Universal R1, literal-d R2, and the full original theorem remain open.

## Evidence verification

`VERIFICATION.json` records PASS for all three official source/snapshot/log/object
and environment hashes, identical prior passing probes, all six frozen inputs,
29 inspected source hashes and six first-resolved supplier objects with matching
source-bound receipts. Probe 001 was prepared by the lead before this run.
Probes 002–005 and all three official builds completed with exit 0.
The initial lexical verification matched the word partial in an audit error
message. Excluding string literals corrected that auxiliary check. This was
not a Lean probe or official-build failure.

No full original-family extraction was proved. No empty-residual iteration or
R2-only iteration theorem is delivered. The lead must decide the frozen
zero-round tuple interface and the prepared-lens support/reference interface
before those branches can continue. All requested work that follows from the
current frozen interfaces is complete to the conditional scope stated above.
