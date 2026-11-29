# Handoff — LEAD-R18-F (`lead_r18_row10_attack_n`)

## Status

Independent attack of Row 10 frame R4.5 (`Poincare4D.R10F.R45.row10Target_of_named_leaves_R45`) is **COMPLETE** across all 10 items (9 leaves + chain), plus conclusion-consumer verification, proposed minimal repairs (`*R46`) with compiled ground witnesses on all three test trees, and full axiom/constant audit.

- **Verdict counts**: `FALSE: 2` (`CF`, `Chain`), `EMPTY/TRIVIAL: 3` (`J`, `O`, `Bind`), `SURVIVES: 5` (`P`, `U`, `M`, `SphereSource`, `B8`), `NOT ATTACKED: 0`.
- **Full report**: `ATTACK_R45.md`.

## Officially Built Modules & Receipts (All ≤ 300 Lines, Exit 0)

1. `source/R10XAttackCF.lean` (223 lines) — `build/R10XAttackCF-002.json` (exit 0)
   - `cf_false_on_pinched`, `cf_false_unary`, `cf_false_unaryPos`, `cf_false_binaryMixed`.
2. `source/R10XAttackCollar.lean` (241 lines) — `build/R10XAttackCollar-002.json` (exit 0)
   - `j_empty_of_boundary_hit`, `canonical_closedFrame_breaks_J_and_target`, `canonical_j_empty_unary`, `canonical_j_empty_unaryPos`, `canonical_j_empty_binaryMixed`, `canonical_not_row10Target_unary`, `canonical_not_row10Target_unaryPos`, `canonical_not_row10Target_binaryMixed`.
3. `source/R10XAttackO.lean` (196 lines) — `build/R10XAttackO-001.json` (exit 0)
   - `constantOrderedAssociation`, `o_trivial_every_nonterminal`.
4. `source/R10XAttackOrderBind.lean` (147 lines) — `build/R10XAttackOrderBind-002.json` (exit 0)
   - `bind_empty_on_restricted_meeting`, `bind_empty_in_r45_telescope`.
5. `source/R10XRepairs.lean` (294 lines) — `build/R10XRepairs-003.json` (exit 0)
   - Proposed `*R46` statements (`InteriorClosedFrameR46`, `InteriorFramedTowerR46`, `RepairedBallIterationLeafR46`, `CoupledDesignBindingLeafR46`, `row10Target_of_repaired_leaves_R46`), tapered ground witness (`taperedFramedTowerR46`, `taperedInteriorClosedFrame`, `taperedAnnulus_boundary_contact`), and compiled inhabitants (`unary_repairs_inhabited`, `unaryPos_repairs_inhabited`, `binaryMixed_repairs_inhabited`).

## Compiled Probes & Audit

- `dev/probe/SurvivesProbes.lean` — `dev/probe/runs/016-SurvivesProbes/log.txt` (exit 0): probes `P`, `U`, `M`, `SphereSource`, `B8` across `unary`, `unaryPos`, `binaryMixed`, and `mixedOneChildTree`; proves `sphereResidualOn_invariant_s` and `sphereResidualOn_invariant_t`.
- `dev/probe/AuditR10X.lean` — `dev/probe/runs/017-AuditR10X/log.txt` (exit 0): jointly imports all 5 `R10X*` modules; `AUDIT_OWNED_CONSTANTS=195`, `AUDIT_BAD_OWNED=0`, `AUDIT_BAD_AXIOMS=0`, `AUDIT_PASS=true`; `#print axioms` confirms `{propext, Classical.choice, Quot.sound}` only on all 20 theorems.

## Decisions Needed from Lead

1. **Adopt `*R46` frame repairs**: Replace `RepairedFramedTower` + `ClosedFrameLeafR45` with `InteriorFramedTowerR46` + `InteriorClosedFrameR46` (requiring `boundary_contact`), replace the broken `canonicalRepairedFramedTower` / `closedFrameOnCorrectedStage` ground witness in `R10FNonVacuity` / `R10FJoint` with the tapered witness (`taperedFramedTowerR46` / `taperedInteriorClosedFrame`), and replace the uncoupled triple `(O, M, Bind)` with `CoupledDesignBindingLeafR46`.
2. **Resolve downstream H4/H5 conclusion disconnect**: Decide whether to port H3/H4/master from `ThreadingRequestR3` (`H45.H4aTarget` / `H4R4.H4aTarget`) to `R10F.Corrected.Request` (`R41.Threaded`), or build an adapter bridging `R41.row10Target` back to `ThreadingRequestR3`.
3. **Optional tightening of `protectedEngulfingR45`**: Expose compact support `EqOn move id (⋃ v, U.opens v)ᶜ` alongside `_interior`, `_protected`, `_strict` if future proofs of `J` need it.
