# CL-ACTUAL-SIGNED-COFACE — first original geometric comparison

Owner: Claude, worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`.
Exclusive new file: `research/git_claude/shrinking/ActualSignedCoface.lean` plus its own evidence/handoff. Root owns route selection; implementation is the author's. Do not resume prototype wrappers or re-read the repository.

## Exact two checkpoints

Import this packet's `ActualSignedCofaceContract`. Namespace
`Poincare4D.ActualSignedRamifiedDesignBridge`.

1. `coface_boundary_checkpoint : CofaceBoundaryCheckpoint`.
   For BOTH signs, prove that EVERY point of `actualCoface s`, the literal `ArbitraryTree.cap (fun _ : Fin 1 => s) 0 0` applied to the entire closed **coattaching** face, lies in the original parent product boundary and misses the parent's ENTIRE original attaching solid torus. The avoidance half already follows from `outer_not_mem_cap` (reverse a hypothetical equality); the nontrivial part is actual boundary location. No boundary-preservation/normal-form hypothesis is available as an input.
2. `signed_framed_whitehead_checkpoint : SignedFramedWhiteheadCheckpoint`.
   On the SAME literal parent product boundary, construct an ambient homeomorphism fixing EVERY original parent attaching-face point, and take the SAME actual child coface onto the concrete signed `tubeChart` in the parent's coface coordinates, by the exact full-parameter equation in the contract. The two returned constant orientation bits specify longitude reversal and transverse conjugation. They retain all source information and allow the mirror-orientation convention omitted by Freedman; they do not permit any longitude-dependent fibre twist or arbitrary torus reparameterization. An assumed pair homeomorphism, framing certificate, already normalized child torus, or desired disk is not an input.

The target sign convention is false = positive, true = negative, consistent with the existing signed-normal-index convention (`correction = -2 * Σ(if sign then -1 else1)`). The concrete mirror is reflection of the prototype spatial normal coordinate. Establish the full framed formula from the actual gluing; do not treat a setwise knot image as enough. If this concrete parametrized target has a genuine framing/sign obstruction, report the exact invariant or original seam equation that fails before changing the target. Typechecking the specification does not settle this mathematical question.

## Constructed nonempty gate — already supplied, do not repeat

`ActualCofaceNonvacuity.lean` really proves, using the original cap embedding:
- `cofaceParam_injective` and `continuous_cofaceParam`;
- `actualCoface_injective`, `continuous_actualCoface`, `isClosedEmbedding_actualCoface` for both signs;
- literal `actualCore s u := actualCoface s (u,0)`, its injectivity and **closed embedding**, and the explicit resident `actualCore s 0`.

Official Lean4.35 compiles these with only the standard three axioms. Thus this is an actual nonempty embedded torus and circle on the old compact handle, not an empty proof predicate. The gate does not assert they lie on the global boundary; CP1 must prove that.

## Critical face distinction

Freedman §5 defines the 3D stage tori by `X_n = ∂W_n ∩ ∂H`: these are the children's **coattaching** faces `D² × ∂D²`. Existing `cap_trace` / `node_trace` instead parameterize the **attaching seam** `∂D² × D²`. That seam meets the parent block in an internal gluing interface and cannot simply be renamed the external Whitehead-link torus.

`cofaceParam q (u,z)` uses the original normal-circle longitude `normalRadius * u.toCircle` and the entire original base disk `(outerRadius q /2) * z` (‖z‖≤2). No point or rim is removed. `actualCoface` uses the original existing `cap`, hence the original `finitePair`, corrected child marking and explicit original parent tube. The parent fixed-face equation retains the full longitude and every original closed normal parameter of the root attaching pair.

## Literal core point check and why CP1 remains a real obligation

The fixed point is exactly `actualCoface s (0,⟨0,by simp⟩)` for each sign. Its original child input `cofaceParam 0 (0,0)` has base0 and normal coordinate `normalRadius * 1`, so it lies on the child's coattaching boundary, not its attaching face. The actual output is the existing `finitePair` applied to the exact original child inclusion. `finitePair` reduces to the existing local marked-pair map; `arbitraryRadiusMarkedPair` uses an opaque `Classical.choose` witness of the accepted full marked-pair theorem. Hence that output's numerical coordinates do not reduce computationally, and **this packet does not claim even this image point's global boundary membership is proved**.

There is no observed counterexample. The precise additional argument is intrinsic boundary preservation: the actual cancellation map retains the child's normal coordinate (`FiniteSingleCancellation.cancellation_children_normal` / `SingleKinkCancellation.cancellation_cell_normal`), and `GeneratorCompressionSphere.bidiskBall_mem_sphere_iff` identifies the resulting ball boundary. Transport that intrinsic boundary through the actual marked pair and exclude its full outer attaching face using the pair's exact parameter formula. In the arbitrary-finite target assembly, `targetBlock` and the normal phase rotations then preserve the normal-boundary norm. These are specific existing maps/lemmas, not the false inference that any cap embedding maps its boundary to the parent's boundary. In particular, `cap_trace` alone does not prove CP1.

If the actual chosen cap fails this boundary characterization, give the exact original point/coordinate and quarantine CP2; do not substitute a newly chosen cap or fill in a boundary certificate. A typechecked target and the proved nonempty gate are not a PASS for CP1.

## Small read allowlist and exact reuse

Canonical root is `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182`.
Only expand below for a specific referenced API or failed proof state:

1. `stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/ActualFiniteCaps.lean`: `cap`, `capCoordinates`, `cap_trace`, `outer_not_mem_cap`.
2. `.../TreeRealization/ArbitraryChildReplacement.lean`: `baseRescale`, `traceRescale`, complete original marking equations.
3. `.../FiniteCancellation/FiniteMarkedPair.lean`: actual `finitePair` construction from the original host and filled blocks; follow `localPair`/`arbitraryRadiusMarkedPair` only as needed.
4. `.../FiniteCancellation/ActualFiniteMarkedPair.lean` and `ActualTorusStandardization.lean`: the already completed original **outer retained** torus comparison. Do NOT re-prove it or call it the child coface theorem.
5. `.../FiniteCancellation/ExplicitCorrectedAttachment.lean`: exact corrected child leg and unmodified explicit parent leg, all normal parameters.
6. Claude `WhiteheadTube.lean`, `WhiteheadSpanningDiskSlice.lean`: the actual concrete tubeChart and its normal-coordinate bound; the original longitude disk is `WhiteheadSpanningDisk.lean` if needed after CP2.

The original infinite data are not absent: canonical `BranchingData.LevelTree` preserves all finite widths, kink counts, signs and child incidence. `ActualTreeRegions` already produces arbitrary-tree signed cap regions, full trace equations and layer cover. `InfiniteCorrectedBlockQuotient.homeomorph` already identifies the exact corrected block quotient with the root compact handle minus its cap limit, pointwise on every original block/root outer parameter. Those are genuine existing results; do not regenerate them.

## Real recursive consumer; explicit remaining gap

This one-parent/one-child signed task is the first missing local geometry needed to read the canonical actual cap regions as the 3D signed Whitehead stages used by the prototype longitude-disk construction. The same original `cap` occurs at every node in `ActualTreeRegions.nodeEmbedding`.

After this task, an arbitrary parent needs the simultaneous **multi-child** extension, with its exact index/sign assignment and one common ambient parent map fixing the whole parent attaching face. Child base-radius change is already explicit (`baseRescale`); it does not permit discarding deeper child signs or their whole trace. After the multi-child local comparison one still needs compatible choices through depth, the dyadic τ-label/six-stage control and radial coherence of §5 to form the actual `X_n` family. None is automatic transport from the unramified prototype.

The OLD `InfiniteBranchingTower` uses `FiniteKinkGeneratorTubes` and RAW child marks. The corrected finite-pair/cap chain uses explicit tubes and corrected marks. No theorem read here identifies these framed structures, and `ExplicitCorrectedAttachment` explicitly disclaims that comparison. The new theorem cannot be advertised as an arbitrary old-raw-tower theorem without separately establishing that comparison/zero-framing specification. Also LevelTree permits leaves; a genuine infinite Casson handle needs the original no-terminal-vertices condition, not a renamed unrestricted tree.

## Primary source anchors (local, no broad search)

`research/sources/freedman1982.txt`:
- lines1552–1609, printed pp.393–394: Thm5.1, signed finitely branching tree, preferred zero framings, recursive ramified Whitehead tori;
- lines1610–1659, printed p.395: footnote8 identifies the zero-framing by the filled marked pair; `X_n = ∂W_n ∩ ∂H`; original finite-stage comparison;
- lines1733–1815, pp.398–400: associated τ-labelled dyadic tree with SIX-stage tower labels and three constraints (not simply the original LevelTree);
- lines1873–1916, pp.401–402: radial coherence, original four-dimensional product-radial defining sequence;
- lines2101–2129, p.407: actual ramified-link longitude disks and conditions(1)–(4).

The historical `parallel_codex/casson_relative/round7` report is stale relative to later canonical ActualTorusStandardization/FiniteMarkedPair. Core reembedding's actual disk clearing is useful separate geometry, but its own report leaves original Whitney boundary data/full Casson/DET open; it does not supply this cap boundary-link identification.

## Build and handoff

Use official Lean4.35.0 and supplied read-only object banks. Packet `environment.json` puts the complete canonical Poincare4D and DifferentialGeometry banks before partial old namespace banks (necessary for these imports). Copy environment/compile to own scope, change cwd/objects and prepend own objects; keep this packet objects for exact contract and nonvacuity imports. No old full-library rebuild.

Source `ActualSignedCoface.lean`; author compilation plus the two terminal `#print axioms` queries, standard three axioms, no sorry/admit/added axiom. Commit a substantive checkpoint as soon as it compiles, then continue the other checkpoint without ordinary review wait; Handoff the fixed proof SHA and exact remaining geometry. A failed target must be diagnosed with an actual original map/invariant, not “the classical theorem is open”. Do not claim full Casson standardness, DET, α-ABH, proper product or the Poincaré theorem.

## Root dispatch / initial gate

Fixed specification3a9f383b, handoff7dd975b8. Read-only contract source/object/compiler environment: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_signed_ramified_design_bridge/`. Copy its environment/driver into a new owned evidence directory and prepend own objects; retain fixed contract/nonvacuity bank.

Before broad CP2, test the literal actual core point `actualCoface s (0,0)` for BOTH signs against the exact parent boundary. This is a first proof obligation, not a previously passed gate. finitePair contains a Classical.choose homeomorphism, so do not invent numerical target coordinates. Follow the named intrinsic-boundary lemmas and original full markings. If a real counterexample or framing invariant contradicts the target, preserve it and report; CP2 is then quarantined, not patched by changing cap or adding a desired-normal-form assumption. Otherwise proceed directly to CP1 then the whole framed CP2.

Task claim is exclusive to Claude. DS069 separately owns all-family threaded quotient image nullity. Your2169e8b9 and DS22dd5059 partially overlap; retain both source histories and author credit, do not recompute either. No additional prototype nullity/flatness followup is assigned here. Before starting another module, check current shared reservation and future packet; submit an idea without new Lean code if its mathematics overlaps a live owner. A submitted author candidate can continue an already assigned READY successor immediately; ordinary review is never a wait condition.
