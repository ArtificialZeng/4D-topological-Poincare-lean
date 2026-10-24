# Same prepared cap in the actual two-lift sphere

Task CX-RESUME-SAME-PREPARED-CAP-TWO-LIFT (integration 47b2444fc). Codex proof engineer, agent/codex-3, exclusive actual_same_prepared_cap_two_lift. All three targets frozen in d99692eab after official compilation, before proof. Prepared-cap dependency d499748e6.

## Producers

Import `SamePreparedTwoLiftMain`, namespace `Poincare4D.ActualSamePreparedCapTwoLift`:

- `fixedCapTwoLiftTarget_holds`: full original two-lift sphere/profile/cap/middle statement with a FIXED input d and actual positive original collar epsilon0. The output additionally has epsilon < epsilon0. It does not choose a new cap.
- `fixedCapOpposingLedgerTarget_holds`: fixed-d opposing-map ledger. The same epsilon/a/b/theta/ell witnesses carry ALL original sphere/profile/marking data AND every original ledger clause.
- `samePreparedCapTwoLiftTarget_holds`: original T/hT/w, delta/rho and a finite smooth compact-plane image cover of the literal original C3 produce the original-data preparedCap and the actual sphere/ledger using THAT cap.

The three literal quantified consumers are `fixedCapTwoLift_raw`, `fixedCapOpposingLedger_raw` and `samePreparedCapTwoLift_raw`.

`FixedSphereData` and `FixedOpposingLedgerData` name only explicit OUTPUT propositions for already fixed witnesses. The former literally repeats the complete original sphere conclusions with epsilon < epsilon0 added; the latter conjoins it with the complete old opposing ledger. They do not redefine any sphere, cap, phase, coordinate, incidence or derivative.

## Source-faithful proof

The old `actual_phase_lift_compression_repair/source/TwoLiftCore.lean` selected a fresh d before its analytic construction. `FixedCapTwoLiftCore` transplants exactly the construction AFTER that selection and takes d, its smoothness/rank and actual marked collar as inputs. The radius remains min(epsilon0/2,rho/2). Original `jointCollarTarget_holds`, `compressionProfilesTarget_holds`, native middle/cap derivative proofs, original sphere charts and literal plus/minus-delta cap markings are reused.

`FixedCapOpposingCore` transplants the original `TwoLiftOpposingLedgerMain` proof, but its sphere choice uses the new fixed-d theorem. The opposing-map annulus is chosen first, then epsilon is bounded by rho, that annulus radius and epsilon0. Original signed caps, retained noncap source pair and native radial transversality are proved for that same sphere. The old sources are read-only and unchanged.

`SamePreparedTwoLiftCore` calls d499748e6 ONCE, retains all original d0/d and preparedCap clauses, and passes that preparedCap with collar a/2 into the fixed-d ledger. The opposing map is literal `truncC3Map T w`; its source is the original compact source, its retained point is the explicit original crossingSource at time 1/8, and its torus phases are original crossingAngles. The actual canonical `truncC3Map_single_torus_incidence` discharges incidence; no incidence input is introduced.

## What is preserved on the SAME witness

Every original d0/d clause remains. The SAME preparedCap still has global smoothness/interiority, native immersion on the unit disk, self-transversality, no triples, finite selfPairs/doublePointImages, actual pair involution, two actual relative replacements, whole small marked collar, compact collar injectivity, exact parameterized attaching-circle formula, actual collar/annular original-C3 avoidance and finite preparedCap-source hits on the whole unit disk.

That preparedCap appears literally in the final `twoLiftCompressionMap` and `jointCap` formulas. The same sphere carries lower cap plus-delta, upper cap minus-delta and the original pointwise middle cylindrical marking; it is a native smooth immersion. Both actual cap cores are nonempty; actual lower-cap points have SignedPair; the entire noncap opposing incidence is exactly the retained sphere source p and original opposing source y0.

## Exact limits

The finite smooth compact-plane image cover of the WHOLE ORIGINAL opposing C3 remains an explicit geometric input. No finite cap hits, genericity, cap choice or collar avoidance is an extra input of the final original-data theorem.

The native transversality field is to the literal original RADIAL DISK, as in the old ledger. It must not be advertised as transversality to the full opposing C3 map merely from unique incidence. The final theorem retains finite cap-source hits together with the sphere ledger; it does not yet enumerate all sphere-source hits or claim sphere embedding. Exact same-cap finite enumeration, subsequent protection/clearing, Whitney disks, DET, Casson standardness and Poincare completion remain downstream obligations.

## Evidence

Official Lean 4.35 source-bound receipts and snapshots are in build/. The all-owned/private/generated gate checks std3, no owned new axiom/unsafe/partial/implementedBy override, the transitive terminal closure, actual construction supplier use, exact frozen theorem types and the literal raw consumers.

A separate fixed-input dependency closure verifies that neither fixed-input producer calls `actualIncomingImmersedCapTarget_holds`, old `actualTwoLiftCompressionTarget_holds` or old `twoLiftOpposingLedgerTarget_holds`. The final original-data proof legitimately consumes its existing cap producer once before passing the resulting fixed cap onward. Import compatibility reuses the established canonical chart forwarding shim; no supplier modules were modified or rebuilt. All seven modules pass on build001 with zero warnings and no failed attempt. The gate checks 22 owned declarations (zero private, ten generated), std3 only, and a 92,212-constant terminal closure without unsafe declarations; five existing core implementation annotations are reported. Eleven real suppliers and all three exact targets pass. The 84,013-constant fixed-input closure excludes all three forbidden fresh-cap/existential producers. Source/log hashes and receipts are in VERIFICATION.json. Author compilation is not independent semantic acceptance.
