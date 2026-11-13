| Question | Verdict | Evidence and disposition |
|---|---|---|
| 1. `torusOffTarget` satisfiability | **PASS** | **COMPILED**, `build/TorusOff-001.json`, exit 0. `torusOffTarget_holds` proves the exact frozen target for every tree. **ARGUED**, the avoidance obstruction to `Row3Output` is removed. Its cap fields remain open. |
| 2. Ten targets against Freedman | **MAJOR** | **ARGUED**, the target-by-target table below identifies the subgroup information lost by `NoLinking`, the geometric hypotheses absent from the duality interface, and the incomplete clean-collar configuration. |
| 3. Composition and official wrapper | **MAJOR** | **COMPILED**, `build/ReviewChecks-001.json`, exit 0, proves the block-pin adapter conditional on `row3OutputTarget`. **ARGUED**, the frozen `GeometricTower` lacks that pin. The explicit official wrapper has the same defining data. Its existence theorem alone supplies no identification of an arbitrary field. |
| 4. Instances and vacuity | **PASS_WITH_SCOPE** | **ARGUED**, the displayed instances meet their advertised limited roles and the empty families are explicitly labeled. **COMPILED**, `ReviewChecks-001` checks an actual linear-tree filling, a proper zero-tree inclusion, exclusion of the zero tree by `LowNonterminal`, and a vacuous zero-tree `NoLinking` instance. |

# LEAD-CX-REVIEW-ROWS34

**ARGUED — overall verdict MAJOR.** The package is usable as a scoped collection of definitions, auxiliary targets and the accepted conditional meridian transfer. It needs specification changes before its ten targets can stand for the complete source steps in rows 3–4. Theorem 5.1 and the original Poincaré theorem remain open.

## Evidence and notation

**ARGUED.** This review concerns Claude's package at `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34`, identified by the assignment with commit `4cc70d450`. `C`, `R3`, `R4`, `I` and `X` below mean its `source/R34Carrier.lean`, `R34Row3.lean`, `R34Row4.lean`, `R34Instances.lean` and `R34Transfer.lean`. File references give actual source line numbers.

**ARGUED.** `PG` and `CS` mean `source/PlacementGeometryR3.lean` and `source/CorrectedStageR3.lean` under `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3`. `W` means `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_spines_r3_wrapper/source/SpinesR3Instances.lean`. `F` means the supplied `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`. Page numbers are printed pages, and line numbers are OCR-file lines. Source judgments use these local materials.

**ARGUED.** The three frozen source hashes match `TARGET_FREEZE.sha256`. The current sources and objects of the six author modules match their final official receipts, including `R34Audit-002.json`. These are filesystem/provenance observations.

**COMPILED.** The independent check modules use the supplied Lean 4.35.0 environment and official runner. Receipts are local to this review scope.

| Module | Receipt | Result |
|---|---|---|
| `TorusOff` | `build/TorusOff-001.json` | exit 0, exact avoidance theorem |
| `ReviewChecks` | `build/ReviewChecks-001.json` | exit 0, conditional composition and instance checks |
| `AuditReview` | `build/AuditReview-003.json` | exit 0, all 406 declarations of the five reviewed mathematical modules and two check modules audited, closure 82,893 constants, exactly `propext`, `Classical.choice`, `Quot.sound` |

## 1. Avoidance theorem

**COMPILED**, `source/TorusOff.lean:37`, receipt `TorusOff-001`.

```lean
theorem torusOffTarget_holds : torusOffTarget
```

**COMPILED.** `TorusOff.lean:10` proves that the local torus point misses the block core. The plumbing homeomorphism gives realization coordinates `normalRadius • p.1` and `faceRadius • p.2`. Each is nonzero because the corresponding circle coordinate has norm one and each radius is positive. `ThreeStageMeridian.local_not_core` then applies.

**COMPILED.** `TorusOff.lean:41` uses `ThreeStageMeridian.child_mem` to place that point outside the earlier low spine. `X:72` transfers any hypothetical membership in the corrected low spine back to the earlier low spine, giving a contradiction. The comparison equation is `X:40`. This reuses the existing block-contact analysis through `child_mem`.

**ARGUED.** A4 is closed on the frozen definitions, including trees with terminal vertices. A continuous torus into the complement can consequently be formed by subtype restriction of `distinguishedTorus`. This proves the necessary avoidance condition. Satisfiability of the complete `Row3Output` for a low-nonterminal tree still requires `compression` and `dualCap`, and the universal output target also requires its filling hypothesis gap to be closed.

## 2. Faithfulness of all ten targets

**ARGUED.** “Right within scope” below refers to the corrected, zero-framed, visible-nonterminal model fixed by placement revision 3. Coverage of the actual geometric inputs remains a separate requirement. A stronger marked conclusion and a restriction of the quantified input class can occur in the same target.

| Frozen target and location | Verdict | Source assessment | Source evidence |
|---|---|---|---|
| `secondMeridianNullTarget`, R3:230 | **PASS_WITH_SCOPE** | **ARGUED — right within scope.** A prescribed disk in the actual complement expresses nullity of the chosen small linking circle. Visible nonterminal coverage is narrower than the finite-tower source. The existing proof uses a stronger infinite-tree hypothesis. | p. 388, F:1310–1312. |
| `lowSpinePi1Target`, R3:236 | **PASS_WITH_SCOPE** | **ARGUED — right for Lemma 4.1's inclusion-isomorphism clause.** Bijectivity of the induced group homomorphism at every basepoint expresses that clause. Nonempty complement prevents one empty-domain shortcut. Connectedness and the free basis of the preceding sentence are separate missing assertions. | p. 387, F:1273–1274, and p. 386, F:1245–1265. |
| `torusOffTarget`, R3:244 | **PASS** | **ARGUED — right as the needed avoidance assertion.** The torus belongs to the complement used by the proof of 4.1. This is an auxiliary geometric assertion implicit in that use. **COMPILED**, `TorusOff-001`. | p. 388, F:1321–1324. Torus origin p. 377, F:886–890. |
| `torusMeetsOnceTarget`, R3:250 | **MAJOR** | **ARGUED — too weak for the geometric hypothesis of Lemma 4.2.** It counts parameters lying in the extended third-stage spine. It supplies neither transversality nor an oriented immersed surface meeting the torus. The spine includes the connecting cylinder, so identification with the extended core surface also needs a geometric construction. | p. 388, F:1313–1316 and 1323–1325. |
| `row3OutputTarget`, R3:255 | **MAJOR** | **ARGUED — too weak as the algebraic-dual output of this source step.** The two generator caps express the required torus nullity. The record carries neither the core/torus intersection datum nor the signed, group-ring intersection conclusion for the surgered sphere. It is a suitable auxiliary nullhomotopy-data target. | p. 388, F:1313–1327. |
| `theorem41Target`, R4:127 | **PASS_WITH_SCOPE** | **ARGUED — too strong as a literal transcription of the unmarked conclusion.** It adds pointwise root marking, equal root kink counts and path-connected exterior. These are plausible normalized output conditions. Agreement and the inclusion-induced isomorphism have the source shape. A normalization/coverage justification remains required. | p. 385, F:1216–1227. |
| `theorem42Target`, R4:134 | **MAJOR** | **ARGUED — too weak in its no-linking conclusion.** `NoLinking` allows the homotopy's basepoint to move independently for every loop. It records conjugacy into the old upper-part image. Freedman specifies inclusion of images using the common word system. The same marked-output qualifications as 4.1 apply. | p. 385, F:1228–1233, p. 386, F:1245–1265, p. 388, F:1328–1337. |
| `theorem43Target`, R4:142 | **PASS_WITH_SCOPE** | **ARGUED — too strong literally through the shared marked/negligible output conditions.** Its `Nullity` correctly expresses the zero induced map by contracting every based image loop. The missing proof ingredients are acknowledged in the package. | p. 385, F:1234–1239, pp. 389–391, F:1379–1471. |
| `theorem44Target`, R4:150 | **PASS_WITH_SCOPE** | **ARGUED — too strong literally through the same shared normalization.** The six-stage input, seven-stage output, three-core agreement and negligible-complement map match the final source statement within this model. | p. 386, F:1242–1244, pp. 391–392, F:1472–1484. |
| `cleanCollarTarget`, R4:158 | **MAJOR** | **ARGUED — too weak as the final clean-annulus configuration used in the proof.** It covers one collar and omits negligibility of the annulus union and transverse intersections. `CleanAnnulus.injective` additionally demands embedded annuli, while Freedman's corrected annuli are immersed after Casson moves. It can serve a separately identified embedded-shadow step. | p. 389, F:1351–1378, especially 1359–1375. |

### Nonterminal hypotheses

**ARGUED.** `R3:225` restricts only the visible levels. `CoreCassonTarget.NoTerminalVertices` restricts every level and implies this condition. `X:122` therefore proves a conditional result on a smaller class of trees than `secondMeridianNullTarget` requires. Applying it directly to `G.nonterminal` would be invalid. The compiled prefix adapter uses `G.nonterminal` only to obtain `LowNonterminal T 2` and explicitly takes `row3OutputTarget` as an input.

**ARGUED.** Freedman's finite-tower definition, p. 378, F:923–935, and his finite reembedding statements impose no arbitrary infinite-tail condition. A finite-prefix invariance/extension argument or a locally stated supplier would resolve the transfer gap. The visible positive-kink restriction also leaves terminal branches outside the formal targets' coverage. Revision 3's existing review already records terminal reduction as open. This review establishes no terminal-reduction theorem.

### Three author readings

**ARGUED — path-connectedness is a reasonable strengthening requiring geometric proof.** `R4:67` requires `PathConnectedSpace I.Outside` and bijectivity at every basepoint. In particular it requires a nonempty exterior. This rules out the identity/empty-exterior shortcut. The printed group-isomorphism statement at p. 385, F:1227,1231,1237 and p. 386, F:1244 does not explicitly state path-connectedness of the whole exterior. The construction should supply it or the target should advertise this additional conclusion. The source's connected-spine/neighborhood picture supports the choice, but the group-isomorphism formula alone does not prove it.

**ARGUED — the pointwise root condition is a stronger relative normalization.** `R4:43–45` identifies complete closed root solid tori pointwise after a cast requiring equal root kink counts. The printed convention at p. 385, F:1216–1217 is setwise boundary agreement. Keeping the first core and choosing compatible relative neighborhood parametrizations plausibly permits the stronger output and is useful for grafting. Setwise `Agreement` alone supplies no Lean proof of this parametrized normalization. Required follow-up is a relative-neighborhood/root-marking lemma, or an explicitly supplied root reparametrization with compatibility data.

**ARGUED — free homotopy loses the specified subgroup information.** `R4:77–80` permits arbitrary basepoint tracks. In a free group on `X,Y`, the subgroup `X⟨Y⟩X⁻¹` has every element conjugate into `⟨Y⟩`, while it is not contained in that fixed subgroup. Freedman's distinguished-point word system distinguishes these subgroups, p. 386, F:1247–1265. The actual tower geometry could supply an equivalence, but the package contains no such argument. Specify common basepoints and access paths, or the identified free-group maps with image containment. For several upper components, include the corresponding coherent componentwise access data. Free-loop homotopies can remain a consequence.

## 3. Exact composition change

**COMPILED**, `ReviewChecks.lean:11`, receipt `ReviewChecks-001`. For any `D : Spines T m`, the following block equalities imply equality of the entire records.

```lean
(∀ d v, D.block d v = BlockSpineInstances.blockSpine (T.sign d.val v))
  → D = carriedSpines T m
```

**COMPILED.** Existing `edge_eq` determines every edge map pointwise. Continuous-map extensionality and subtype extensionality identify the edges, and proof irrelevance handles the equation fields. No additional edge pin is needed.

**ARGUED — the author's upstream pin recommendation is sound for this model.** Add the following field to `GeometricTower` after its `spines` field, or include it in the hypotheses of the row-4 targets while retaining a separate coverage obligation.

```lean
spines_block_eq : ∀ d v,
  spines.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)
```

**COMPILED**, `ReviewChecks.lean:32`. Given that pin, `hm : 2 ≤ m`, `G : GeometricTower T m`, and a proof of `row3OutputTarget`, the check proves

```lean
Nonempty (Row3Output (restrictSpines hm G.spines))
```

**ARGUED.** `C:111` then sends each complement-valued map and disk into the larger stage. `C:67` supplies canonical restriction coherence, and `R3:65,109` preserve the named circles and tori. Apply the pin to both old and new tower records. Coverage still requires showing the chosen accepted block presentations realize the geometric towers needed upstream. The adapter closes the spine mismatch conditional on row 3, while algebraic duality, smooth realization and reembedding remain separate open steps.

### Official wrapper versus existence theorem

**ARGUED.** `W:36–40` defines `SpinesR3Assembly.finiteSpines` by the same `spinesOfEdges` application and the same finite edge maps as `C:52–56`. The only differing argument is an equality proof. Thus the two explicit definitions are definitionally equal by proof irrelevance under their current source bodies.

**COMPILED**, `ReviewChecks.lean:26`. `wrapper_body_eq` checks `rfl` for exactly that application with an arbitrary proof of its edge equations. This validates the comparison of the defining bodies.

**ARGUED.** The named `SpinesR3Instances` module is absent from this review's supplied `LEAN_PATH`. The equality against its actual imported constant was consequently assessed from its source plus the compiled generic body comparison. `W:65`, `spinesR3Target_holds`, proves a `Nonempty` proposition. It has a different type from a spine record. An arbitrary `G.spines`, or a value chosen from that existence theorem, acquires no equality with the explicit witness from the existence statement alone. Select the named `finiteSpines` definition, or require the block pin above.

## 4. Instances, empty families and triviality

**ARGUED.** The following roles agree with the source definitions and the author's labels.

| Instance | Assessment and evidence |
|---|---|
| `linearFilling`, `linearFillingSix`, X:135,140 | **ARGUED**, genuine prescribed meridian fillings on the one-kink tree, transported through the actual complement maps. **COMPILED**, exact three-stage filling type rechecked in `ReviewChecks-001`. |
| `zeroInternal`, I:265 | **ARGUED**, genuine smaller codimension-zero topological inclusion, obtained by positive normal scaling fixed on the root attaching region. Its image misses an explicit old-stage point. **COMPILED**, properness rechecked in `ReviewChecks-001`; author receipt `R34Instances-002` checks its boundary and agreement proofs. |
| `zeroCompression`, `zeroDiskFilling`, I:417,431 | **ARGUED**, genuine longitude caps of the explicitly defined coordinate torus. Their torus and cap have nonconstant images. The zero tower has no distinguished kink torus. They test the generic cap/surgery records. |
| `zeroRow3Output`, I:441–448 | **ARGUED**, correctly labeled DEGENERATE. There are no second-stage vertices. **COMPILED**, `ReviewChecks-001` proves `¬ LowNonterminal zeroTree 2`, so this example supplies no witness for the quantified input class of `row3OutputTarget`. |
| `constantMove`, I:452–464 | **ARGUED**, correctly labeled trivial. Its support is empty and it proves no move/reembedding theorem. |
| `zeroCleanCollar`, I:468–472 | **ARGUED**, correctly labeled DEGENERATE. It has no port-indexed annuli. In particular this family supplies no individual `CleanAnnulus` witness. The zero tree also fails the input condition of `GeometricTower`. |

**COMPILED**, `ReviewChecks.lean:55`. `zero_noLinking` supplies `(zeroInternal m n).NoLinking D` for every zero-tree spine `D`, by eliminating the empty upper-part vertex family. This is another explicitly vacuous instance. The report's `REPORT.md:46–47` should describe missing supplied terms in that package. An assertion of mathematical nonexistence would be false for `NoLinking`. The absence of a supplied `SmoothStage` likewise establishes no theorem that the type is empty.

**ARGUED.** None of the ten universal targets is shown trivially false by this review. Avoidance is now proved true and has genuine indexed torus points on `linearTree`. The other four row-3 targets quantify over real low-nonterminal examples, including `linearTree`. The five row-4 targets have no supplied `GeometricTower` instance. Their current non-vacuity is unverified. Proving `GeometricTower` empty would make their universal statements vacuous, but no such emptiness result is established here.

**ARGUED — minor plan correction.** `PROOF_DAG.md:35` proposes a common radial retract to the normal rim for the zero-tree negligibility example. At a base point with `‖z‖ = outerRadius 0`, `I:131` gives `scale z = 1`, so the entire normal fiber belongs to the internal image. The exterior's rim therefore lies only over interior base points. A common-retract proof needs a compatible inward base deformation or another homotopy-equivalence argument. This observation does not refute the expected negligibility result.

## 5. Required changes and acceptance boundary

**ARGUED.** The lead can retain the compiled definitions and meridian-transfer result while addressing these specification obligations.

1. **ARGUED — preserve subgroup content.** Replace or supplement `NoLinking` with coherent based image containment, or prove equivalence in the actual tower setting before consuming it as Theorem 4.2(3).
2. **ARGUED — identify the collar stage.** Give the current embedded-shadow configuration its precise role. Represent the corrected immersed annuli, transverse incidence and negligibility of their union before treating `cleanCollarTarget` as the configuration used at F:1369–1378. The iterated collar chain remains a further required construction.
3. **ARGUED — close the spine interface.** Pin blocks upstream or explicitly require the pin at the consumer, select the named official wrapper, and retain the geometric coverage obligation. The compiled conditional adapter gives the exact restriction equation needed.
4. **ARGUED — separate auxiliary nullhomotopy data from algebraic duality.** Add the extended-core surface, transverse oriented intersection and algebraic-dual conclusion required by Lemma 4.2, with a bridge from `TorusCompression.sphere`. The existing targets can remain auxiliary inputs.
5. **ARGUED — justify normalization and input coverage.** Prove the visible/infinite hypothesis bridge, document terminal reduction, and supply the pointwise root and connected-exterior normalizations for actual reembeddings. Revise claims of missing terms to avoid assertions of type emptiness.

**COMPILED.** The audit rejects new axioms, unsafe/partial declarations and compiler overrides in owned mathematical modules. It walks their transitive types, values, constructors and recursor rules and permits exactly the three standard axioms. `AuditReview-003` passes without warnings.

**ARGUED.** Official attempts were `TorusOff` 1 successful, `ReviewChecks` 1 successful, and `AuditReview` 3 attempts with one failure. The first audit erroneously extended the owned-module compiler-override prohibition to all library dependencies and rejected `Nat.repr`. The corrected audit retains the owned prohibition and the transitive axiom/safety checks. Its second run passed with an unused-binding warning, which the third run removes. Review-created probes were 002–005, with one failure for `TorusOff` and one for `ReviewChecks`. Pre-existing import probe 001 also succeeded. All runs stayed within the supplied time/RSS caps.
