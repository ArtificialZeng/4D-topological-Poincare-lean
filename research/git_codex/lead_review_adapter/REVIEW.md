# Independent pre-proof review: frozen I2 adapter targets

Reviewer: Codex, under Claude's lead; 2026-11-11. Reviewed scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter`.

| Frozen proposition | Verdict |
|---|---|
| `oneStepAdapterTarget` / `IsOneStepAdapter` | **PASS** |
| `treePathDesignTarget` | **PASS** |
| `treeTubeAdapterTarget` | **PASS_WITH_SCOPE** |
| `decompositionAdapterTarget` | **PASS_WITH_SCOPE** |

**ARGUED:** All four propositions appear true as stated; no mathematical counterexample or contradictory field was found. These are statement-review verdicts, not proof acceptance. The general existence targets have not been proved in this review. The scope qualification concerns the later actual/ideal and four-dimensional assembly, not a discovered false clause.

`COMPILED` below means a successful, no-`sorry` scratch elaboration or sanity lemma, with its exact extent specified. `ARGUED` means source inspection and mathematical reasoning only. Imported proofs are not described as independently reproved. Scratch is not project evidence.

## Findings, ordered by severity

1. **SCOPE — downstream α comparison remains a separate obligation.** `source/IdealTreeAdapterTarget.lean:35–36,58–64` and `source/IdealDecompositionAdapterTarget.lean:30–39`; correctly disclosed in `SPEC.md:165–175`. **ARGUED:** The conclusion is a homeomorphism of root boundary-sphere end quotients for one `LevelTree`. Its path design repeats that tree over Cantor cells of equal length. It supplies neither a comparison for arbitrary branch-dependent trees nor a heightwise quotient, `Wh`, or the complete `D(α)` quotient. Thus it cannot by itself transfer the lead's four-dimensional α result to the original Casson construction. **Concrete fix:** retain this explicit scope and require a separate, source-bound height/branch comparison statement before using I2 in the final α assembly. The required statement is described in (e). No correction to these frozen clauses is required for their advertised 3D scope.

2. **SCOPE — the actual-to-ideal comparison is available by composition, but is not exported by these targets.** `source/IdealTreeAdapterTarget.lean:55–59,93–105`; lead plan §3.3 I2, line 79. **ARGUED:** The new tube data is literally standard → ideal. The plan's wording asks for actual → ideal tube data. The existing `rootDecomposition_holds` supplies actual → standard, with exactly the same standard middle quotient, so an actual → ideal quotient homeomorphism follows by composition. The frozen packet does not itself assert a composed `IsTubeData` record or export that composed quotient theorem. **Concrete fix:** after proving this packet, export a named original-actual → ideal root comparison with the composed exterior and same-path laws; if a later consumer requires an actual → ideal `IsTubeData` record, explicitly compose the finite families too. Do not relabel `rootStandardTube` as an actual tube.

3. **LOW — “one S3 application” needs the canonical-set rewrites and an extra relative argument.** `source/IdealDecompositionAdapterTarget.lean:31–39`; `DesignDecompositionTarget.lean:72–77`. **COMPILED:** `LocalChecks.lean` applies the actual S3 theorem using `.tubes` on both ambient spaces, checks the root residual-set rewrites, and checks that the exterior homeomorphism fixes every exterior point off `rootSupport`. **ARGUED:** S3 supplies the first four clauses, not the final identity-off-support clause. Both depth-1 unions lie in `rootSupport`, so points outside that region escape at depth 1; exterior agreement then gives the added identity. **Concrete fix:** the eventual corollary proof must include those rewrites, depth-1 support inclusions, and this relative calculation. This is a proof obligation, not a false statement.

No BLOCKER or MAJOR defect was found in the frozen statements. All findings above concern scope or the exact work required of a future proof.

## (a) Well-formedness and agreement with SPEC, clause by clause

**COMPILED:** Byte-identical scratch copies of all three frozen source files were elaborated successfully, in addition to importing the prepared target modules. Their hashes equal the frozen source hashes. This checks well-formed statements, not their truth.

The following SPEC correspondence is **ARGUED** by reading the actual source fields; separate computational checks are identified afterward.

| Location | Exact content and SPEC agreement |
|---|---|
| One-step 24–34 | Closed core radius `2*c`, open hosting radius `9*c/4`, and correction pulled back through `Z ↦ c⁻¹ • (Z-a)`, with the inverse constant phase. Matches SPEC §§1–2. |
| One-step 39–44 | One continuous real lift, one additive shear for all children, prescribed phase on every core, zero lift off the hosting blocks, and one radial collar `0<ρ<2`. No phase-budget, lifting, or valence-bound hypothesis. |
| One-step 45–48 | Frame preservation, factorization only on `stageT`, and equality of the entire partial-chart sources. Matches the distinction in SPEC §1. |
| One-step 51–53 | Universal in `n` and the full sibling-sign function; existence is the conclusion. Includes `n=0`. |
| Tree 27–36,71–78 | Append the newest step on the right; length, injectivity, equality to `relIdeal`, `IsPathDesign`, and exclusion of `[]`. The tree design uses depth `|e|+1`, as specified. |
| Tree 42–68 | Standard tubes are the original `stdPath`/`standardPoint` ranges. Ideal parameter tubes are the stated `toPair` preimages, then mapped through the same `rootCoface`. Support is a hosting region. |
| Tree 81–88 | Parameter stages, exact indexed `IsTubeData`, identity at zero, global hosting support, and the deepest pointwise parametrization formula. All are required of the existentially produced family. |
| Tree 91–105 | Corresponding root stages and indexed data, identity at zero and outside root support, plus the exact coface intertwining formula. No root pointwise deepest field is missing: that formula and parameter deepest give it on the parametrized tubes. |
| Decomposition 21–39 | Canonical root standard/ideal relations; adapter existence; quotient homeomorphism; exterior agreement; partners in both directions; same-index end-class law; and identity off hosting support. Matches SPEC §5. |

**ARGUED:** The normalizations do not assert convergence on residual sets, diameter decay, or an uncollapsed ambient extension. SPEC §6 correctly excludes these conclusions. The prose's “standard → ideal” direction agrees with the formal `F.A`/`F.S` direction.

## (b) Truth checks and counterexample search

### One-step

**COMPILED — actual-definition computation:** `LocalChecks.raw_factor` proves, for arbitrary `n`, all sibling signs, every port, and every ambient point,

```text
stepChart sign k x = rawCorrection sign k (idealStep sign k x)
rawCorrection sign k (θ,Z) =
  (angleH.symm (correctionPhase sign k Z * angleH θ), Z).
```

This is the raw circle-valued correction, with no cutoff and no real-lift existence claim. The proof unfolds the actual maps, not an assumed factorization. The common prefix is exactly `gaugeH(sign k)`, `twistH`, `tubeChart`, `conjH(sign k ^^ true)`. Affine cancellation and `Real.Angle.toCircle_add` give the claimed correction. **COMPILED:** the second coordinates of `stepChart` and `idealStep` are definitionally equal, and the ideal chart depends on the sibling-sign function only through `sign k`. Both conjugation choices are covered by these universally quantified computations.

**COMPILED:** `PhaseChecks.unary_phase` gives, for both unary signs and all `Z`, `correctionPhase = angleH(-idealShift)`. Thus the direction is negative σ in the unary case. **ARGUED:** since `0 < idealShift < 2π`, this raw correction is nonidentity everywhere; treating it as the supported adapter would fail the collar requirement. The frozen target correctly calls for a cut-off real lift instead. This is a counterexample to that tempting raw-global construction, not to the target.

**COMPILED:** `correctionPhase` is continuous on all of ℂ; there is no hidden angular input beyond its complex argument. `childPhase` takes the entire sibling-sign function as a fixed parameter, which is compatible with one simultaneous shear. Its dependence on those signs cannot be discarded on the standard side.

**COMPILED:** The core radius is positive and strictly less than the hosting radius; twice the hosting radius is less than the adjacent-centre spacing `2/(n+1)`; every hosting disk has `‖childA k‖ + (9/4)*childC < 2`; ideal images of `stageT` lie in `childCore`; `nodeSupport 0 = ∅`; and the full chart sources agree. **ARGUED:** these inequalities imply disjoint closures of different hosting disks, room for cutoffs, and a common radial boundary collar at each fixed finite valence. The actual child image has the same normal coordinate and the same core containment.

**ARGUED — truth of the complete one-step target:** a continuous map ℂ → Circle has a continuous real phase lift because ℂ is simply connected. Choose lifts for the finitely many ports, cut them off on the disjoint hosting disks, and sum. This has no small-phase requirement. The shear and its inverse preserve the normal coordinate; frame preservation is automatic. The verified raw identity applies on the cores containing the child images. For `n=0` the zero lift and identity shear meet the requirements. No obstruction was found; the lift/cutoff construction itself was deliberately not formalized here.

### Tree path and finite tube adapters

**COMPILED:** `vertexPath T 0 w = []`; for the explicit unary tree, depths 1 and 2 produce respectively one and two steps in the declared order. The ideal map's sign locality was also checked. **ARGUED:** right append is the correct order for the fold-right `pathMap` and for `relIdeal`/`stdPath`. The `children` equivalence recovers parents and ports, giving injectivity and a first unequal port with equal valence in the `anti` clause. A depth-`|e|+2` path extends its depth-`|e|+1` ancestor by one step. Therefore `IsPathDesign` and no-empty-path have the intended depth convention. Empty/extinct levels cause no violation: there is no requirement that a vertex have a child.

**COMPILED:** The depth-zero ideal parameter tube is all `Parameters`; both depth-zero root tubes are `range (rootCoface T)`. **ARGUED:** this root tube is the coattaching solid torus, not the entire root boundary sphere. `G 0 = id` is consistent on both ambient spaces. Omitting depth zero from `treeDesign` changes no end intersection, because all later tubes lie in that full root frame.

**ARGUED — truth of the complete tree targets:** the inverse one-node shear has exactly the standard → ideal direction needed for the finite correction. Its collar permits conjugation into the ideal parent tubes and pasting with the identity. The nesting and same-index tube conditions preserve every shallower tube, while the last correction supplies the deepest pointwise law. Successive corrections are supported in the target depth-D union; the first correction has the larger hosting support. The boundary-fixing parameter maps admit the existing root coface lift. No requirement forces an impossible identity outside the depth-1 child tubes. These general existence and tree-bridge claims remain unproved in this scratch review.

### Decomposition

**COMPILED:** S3 accepts both `.tubes` fields without a changed parent map, tube family, or extra hypothesis; root stage equations identify its residual sets with `rootStdEnds` and `rootIdealEnds`.

**ARGUED:** Once the tree/root adapter is produced, S3 gives the four quotient clauses. Hosting support gives the additional relative clause as in finding 3. Consequently this target appears true. No pointwise limit over the ends is needed. This reasoning was not turned into a proof of `decompositionAdapterTarget`.

## (c) Consumer adequacy

**COMPILED:** The exact applications in `LocalChecks.lean` use `decompositionHomeomorph_holds F (parent T) (standardTube T) (idealTube T) hF.tubes`, and the literal root analogue. Hausdorff/topology instances resolve. No adapter or family existence is supplied by these conditional checks.

**ARGUED:** After rewriting the ends, S3's other three clauses have precisely the requested quantifiers and same-index membership equivalences. The final relative clause needs the additional calculation already noted. Hence “one application” is accurate for the S3 part, not for every line of the strengthened corollary with no intervening rewrites.

**ARGUED:** The root result is the requested homeomorphism between the standard and ideal **end decomposition spaces**. It fixes the complement of `rootSupport`, including the attaching side and a coattaching boundary collar. It does not promise identity on the complement of the depth-1 child-tube union. A consumer requiring that stronger relative set has not been supplied.

**ARGUED:** `treePathDesignTarget` supplies exactly `IsPathDesign (treeDesign T)` and `∀e, [] ∉ treeDesign T e`, the design hypotheses of the lead's disk and Step 2 statements. Step 1 requires `IsPathDesign`. The Step 2 theorem additionally consumes the disk-family, tolerance, separation and Step 1-map data; those are separate suppliers, not supplied by I2. The general branch-dependent versions of the lead's theorems can be specialized to this tree design, but this specialization does not compare every branch-dependent original design to it.

## (d) Non-vacuity and strength

**COMPILED:** `WitnessChecks.unaryTree s` is an explicit `LevelTree` with width and valence 1 at every depth, arbitrary fixed sign, and a genuine parent/port equivalence. Every `treeDesign (unaryTree s) e` is nonempty. There are also compiled library-backed checks that `uniformDesign 1 false 1` is a path design, has nonempty levels, and excludes the empty path. These witnesses rule out an empty input type or a purely extinct-level reading; they are not witnesses for the full adapter existence conclusion.

**ARGUED:** The universal one-step input has no success hypotheses: `n=1` and either sign are ordinary instances. The complete tree and decomposition propositions likewise take only `T : LevelTree`. `SupportedFamily`, `IsTubeData`, and the adapter fields are inside existential conclusions. Supplying them as assumptions in a future conditional wrapper would not prove these targets. No conclusion is smuggled into an input hypothesis.

**COMPILED / ARGUED distinguished:** source equality is independently COMPILED and needs no new adapter construction. Frame preservation follows formally from the additive shear formula (ARGUED here). Depth-zero tube matching follows from the compiled root/frame identities plus `G 0=id` (ARGUED). Stage equations repeat information available in `.tubes.A_eq`/`.S_eq` with the canonical stage names (ARGUED by definition inspection). These are harmless normalizations/redundancies. The substantive claims—supported simultaneous lift, finite maps and indexed correspondence, quotient comparison—are not trivially true.

**ARGUED:** Zero valences may make later unions and end sets empty, in which case end-partner clauses are vacuous. That allowed special case does not trivialize the universal statement, which includes the nonextinct unary witness.

## (e) The next needed statement and its inputs

The following names describe missing consumer statements; they are not existing declarations or new proof assignments.

1. **ARGUED: `actualIdealRootDecompositionTarget`.** For the original `range (actualPoint T d w)` relations, export a homeomorphism to `idealEndRel T`, with the composite exterior map, both partner clauses, the same-index path law, and the original relative boundary marking. `rootDecomposition_holds` and a proof of the frozen `decompositionAdapterTarget` supply the quotient-composition inputs. The middle standard relation is literally the same one. If the consumer needs a finite actual → ideal family, compose and verify that family explicitly instead of only composing quotient maps.

2. **ARGUED: `heightwiseBranchDesignComparisonTarget` (the substantive post-I2 gap).** For the actual design used by the Casson/α construction, specify its branch-dependent indexing and obtain a comparison to the ideal four-dimensional design, commuting with the relevant quotient maps, preserving height/Cantor endpoint identifications and required exterior/attaching markings. It must identify the original collapsed continua with the appropriate ideal stage-piece/`Wh` classes and preserve the disk/hole incidences used in the assembly, or supply an explicit equivalent identification with the final `D(α)` target. The frozen packet supplies the local shear, one-tree finite/root correspondence and a valid ideal path-design special case. It does **not** supply branch variation, height/endpoint compatibility, four-dimensional quotient identification, or these disk/hole comparison inputs. A root quotient homeomorphism alone supplies no shrinkability transport theorem.

**ARGUED:** The resulting scope agrees with SPEC §6 and is narrower than treating I2 as the completed connection to the original four-dimensional α target. This review does not claim Step 3, Theorem 8.1, Casson standardness, DET, proper product, or Poincaré.

## Review order and integrity

The first hash check preceded source review. I read the targets, SPEC and underlying map/S3 definitions and formed the initial view recorded above (correct parent correction and direction, plausible finite pasting, explicit 3D/4D scope gap) before opening the reviewed packet's `PROOF_DAG.md`. Its proposed route is consistent with that view; no proof in that document was treated as an established supplier.

Only this review directory was written. No reviewed source was edited; no Git operation, install, session control, or sub-agent was used. All Lean runs used the prepared `python3 dev/probe/run.py` wrapper. Archived failed scratch attempts are retained below and do not count as compiled claims.

## Scratch provenance

The tables below are generated from the final scratch bytes and the runner's retained source snapshots/logs. `001-Imp` was prepared before this review; it is listed separately for completeness. Final successful checks contain no `sorry`. The successful witness run has only two style-linter warnings about `<;>`; no failed mathematical goal is included in its exit-0 snapshot.

| Current scratch file | SHA256 | Successful run / exit |
|---|---|---|
| `dev/probe/FrozenDecomposition.lean` | `b81396d134e5d94b5372c5b87b692c89bd96cef127da27bfdf1fe0d0c00d2c0d` | `014-FrozenDecomposition` / 0 |
| `dev/probe/FrozenOneStep.lean` | `a6cf9ee1617fa799b723f6118f5fbd6bb2c564ec7d052e72bc8b7f4115b85f7b` | `013-FrozenOneStep` / 0 |
| `dev/probe/FrozenTree.lean` | `e8a44bc0fa417b865a65f846bc427402f8b858e2b16e3317a346878b07ad8ca9` | `012-FrozenTree` / 0 |
| `dev/probe/Imp.lean` | `f00a0d2fd1316a8e8d8f45e382d8ece1db6df0879643792e771ec79bed11f83b` | `001-Imp` / 0 |
| `dev/probe/Inspect.lean` | `66633a066a3731a92ca96179735a734bfaec13ad2f56093bc0afbd5b8cedd856` | `002-Inspect` / 0 |
| `dev/probe/LocalChecks.lean` | `01ad62c5351dfc0fbbdfc78da50d1762e4746e3a1e5d763389fbea9eba82ff12` | `011-LocalChecks` / 0 |
| `dev/probe/PhaseChecks.lean` | `1fca24802ed1eed725f0c0c8b478254263535ee4ec383113b7397bf7ddd25740` | `010-PhaseChecks` / 0 |
| `dev/probe/WitnessChecks.lean` | `50a5182f746023f8b775cdc717a47150a7d041587a3f266d0cbb14d6046d9128` | `009-WitnessChecks` / 0 |
| `dev/probe/run.py` (prepared, unchanged) | `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5` | runner; not a Lean module |

All retained Lean snapshots, including failed intermediate versions (paths are under `dev/probe/runs/`):

| Run / source snapshot directory | Snapshot SHA256 | Exit |
|---|---|---|
| `001-Imp` | `f00a0d2fd1316a8e8d8f45e382d8ece1db6df0879643792e771ec79bed11f83b` | 0 |
| `002-Inspect` | `66633a066a3731a92ca96179735a734bfaec13ad2f56093bc0afbd5b8cedd856` | 0 |
| `003-LocalChecks` | `ef99a9f38e65d2ae1b1ef1b797e8d3c5caedcdfce12f747eca18a9cabcf161fe` | 1 |
| `004-LocalChecks` | `f67653cbb5be4f64bb98cf8ab6e7f2d884d71079568f8cedd5c17f7cda16a7dd` | 1 |
| `005-LocalChecks` | `93f9254475a6920a167e53651e8504465c8123575278613879c76e6e9d60b05e` | 1 |
| `006-WitnessChecks` | `49c6430458576b863fd4afde64fa56253ec5240ac746cb662777284390c82a07` | 1 |
| `007-LocalChecks` | `806d428c676bfd1979bd5afc6523b99f94441abe6ee582072b8c4c42bcfce4e7` | 0 |
| `008-WitnessChecks` | `e0d430a4ceb9eb780fc15d49eccad3acfb2472f7ecfaa21e71743bdbd2643853` | 1 |
| `009-WitnessChecks` | `50a5182f746023f8b775cdc717a47150a7d041587a3f266d0cbb14d6046d9128` | 0 |
| `010-PhaseChecks` | `1fca24802ed1eed725f0c0c8b478254263535ee4ec383113b7397bf7ddd25740` | 0 |
| `011-LocalChecks` | `01ad62c5351dfc0fbbdfc78da50d1762e4746e3a1e5d763389fbea9eba82ff12` | 0 |
| `012-FrozenTree` | `e8a44bc0fa417b865a65f846bc427402f8b858e2b16e3317a346878b07ad8ca9` | 0 |
| `013-FrozenOneStep` | `a6cf9ee1617fa799b723f6118f5fbd6bb2c564ec7d052e72bc8b7f4115b85f7b` | 0 |
| `014-FrozenDecomposition` | `b81396d134e5d94b5372c5b87b692c89bd96cef127da27bfdf1fe0d0c00d2c0d` | 0 |

Each directory contains the exact `*.lean.txt` snapshot and `log.txt`. Failures 003–005 were scratch simplification/definitional-reduction mistakes; 006 and 008 were scratch arithmetic/lemma-name mistakes. They were corrected only inside this review scope. The final successful snapshots, not those failures, support the COMPILED claims.

## Final freeze check

Observed command checks: `shasum -a 256 -c TARGET_FREEZE.sha256` exited **0 both before review and at the end**; all three entries were `OK` both times. The frozen hashes, also matched by the independently elaborated scratch copies, are:

| Reviewed source | SHA256 |
|---|---|
| `source/IdealOneStepAdapterTarget.lean` | `a6cf9ee1617fa799b723f6118f5fbd6bb2c564ec7d052e72bc8b7f4115b85f7b` |
| `source/IdealTreeAdapterTarget.lean` | `e8a44bc0fa417b865a65f846bc427402f8b858e2b16e3317a346878b07ad8ca9` |
| `source/IdealDecompositionAdapterTarget.lean` | `b81396d134e5d94b5372c5b87b692c89bd96cef127da27bfdf1fe0d0c00d2c0d` |
