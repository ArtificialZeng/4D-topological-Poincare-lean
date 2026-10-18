# Actual cut-parent collar absorption

Final author gate: **PASS**, official Lean 4.35.0. Independent peer review pending.
Canonical dependency baseline: 433. The three own files contain 51 public declarations (26/15/10).

`ExtendedCrossArms` defines the actual long arms `((1+3t) • z,w)` and their original signed swap. It proves injection, disjointness, exact old-cross overlap only at `t=0`, and coverage of `closedCrossSet normalRadius 1`.

`NormalizedCutCross` proves the full actual representative fibres and obtains an honest quotient homeomorphism using the existing reference `adjunctionHomeomorphOfFibers`. The source is compact and target Hausdorff; these properties are derived from the literal spaces, not assumed geometric comparison fields.

`CutParentCross` transports the entire actual half-outside collars by canonical `HalfOutsideCollar.halfCollarHomeomorph`; the inner-port sphere angle and full closed normal disk agree pointwise. `cutCrossHomeomorph negative` identifies the genuine `ActualParentKirbyBridge.CutSpace negative` with `closedCrossSet (1/8) 1`. Exact local-piece and complete collar-coordinate formulas are public.

No Kirby zero framing, preferred normal gauge, ambient equivalence, unknot comparison or Casson standardness is claimed. The sphere/closed-ball comparison can be composed with the separately proved canonical `ClosedCrossBall.homeomorph`. The current batch does not assert that the fold to the original self-plumbing is a homeomorphism.

Run `python3 research/cut_parent_cross/verify.py` from the workspace root. The final checker excludes hidden package trees, resolves actual transitive import headers, records configurations/checker/freeze hashes before and after, compiles the original reference dependency plus all three own sources into new objects, and checks every public declaration's axioms. The only axioms are `propext`, `Classical.choice`, `Quot.sound`; source diagnostics, unresolved imports and forbidden tokens are absent. Reference source is unchanged; only its generated object is rebuilt.

`raw_import_stage/` is historical. Its kernel checks succeeded, but it predates canonical-import migration and used the old hidden-package source-candidate search. The final `evidence/verification.json` supersedes it. The import-only migration changed no mathematical proof body.

`COCORE_ROUTE.md` describes the next explicit marked co-core calculation; its proposed time-one statement is not a theorem of this batch.
