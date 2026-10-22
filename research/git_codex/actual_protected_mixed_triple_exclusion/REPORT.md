# Actual protected global mixed-triple exclusion

The frozen `protectedMixedTripleExclusionTarget` is proved in the original native smooth four-manifold. `ProtectedMixedTripleCore-002` and the literal expanded `ProtectedMixedTripleConsumer-001` actually exited 0. `AuditProtectedMixedTriple-001` checks the exact frozen type and all 14 owned declarations across five proof modules, including four generated declarations and zero private declarations: standard `propext`, `Classical.choice`, `Quot.sound` only, with no axioms, unsafe, partial or implementedBy declarations. Accepted builds have zero warnings. This is an author proof packet, not an independent mathematical or full Freedman semantic review.

## Exact original contract

Inputs are the same X, globally smooth d : ℂ → X and fixed smooth g : CellBoundary 3 → X; compact S, C, A with C ⊆ S and A ⊆ S; open permitted U; original rank, native interior, self-transversality and absence of self-triples on S; original A-versus-S clean fibres; mixed transversality on C × sphere; and the explicit condition that both disk points of every original mixed triple lie in U. The raw target has no finite cover, successful parameter, small common ball, replacement map, boundaryless manifold, or final genericity witness as input. No injectivity or immersion of g is silently required.

The output is one actual globally smooth β in the SAME X, retaining rank, interior, self-transversality, no self-triples, A/S cleanliness, genuine compact-relative replacement in U, and mixed transversality on C. Its mixed-triple set on the WHOLE S is empty. The same β also has finite actual mixed coincidences on C, complementary native derivative ranges there, and a unique disk preimage in all of S at each such coincidence. The fixed sphere g never changes.

## Noncircular proof chain

1. The actual finite-cover producer constructs the finite original chart/bump packets from compactness, original rank/self-transversality and the explicit two-point movability hypothesis. Its compact residual theorem works for every positive separation scale; no preselected final scale is passed to cover construction.
2. Those packets fix the actual 2n-coordinate master family. Generic-master stability then supplies a common parameter ball and ONE uniform near-diagonal separation scale, after the family is fixed. This retains rank, interior, self-transversality, absence of self-triples and future chart safety. Boundary-clean stability and the existing exact mixed-master adapter shrink this SAME ball to preserve both additional compact conditions.
3. The residual is the compact set of separated source pairs times the whole sphere outside the interiors of all cores. The original map has no mixed coincidence on it. The proved two-coordinate finite chooser remains in the actual common ball and successively clears the residual and all cores, using the same SUM-coordinate updates. It supports n = 0 without a nonempty-packet premise.
4. Any final mixed triple either has separation smaller than the uniform scale, contradicting equality of distinct source points, or is in a core or the residual, contradicting the chooser result. This proves emptiness of all actual mixed triples, including new coincidences outside the original zero set.
5. The union of finitely many actual bump supports is compact and contained in U. `mixed_master_relative_replacement` uses the actual radial parameter homotopy and fixed source germs outside that compact set; it does not merely assert endpoint agreement.

## Reuse and reproducibility

`SOURCE_PINS.json` records first-resolution objects, actual source bytes and matching successful receipts for the selected suppliers; `VERIFICATION.json` binds all owned sources, objects, snapshots and logs. The nine selected supplier modules include the C2 finite cover (92eaa08388758748f51eff2004c439f0c8f6ed76), the finite chooser (08f91e94474f7e8231d2154eb9567d2228fa3629), the generic-master and mixed-master stability producers, protected boundary-clean stability, actual relative replacement, and native mixed-derivative algebra. All direct selected supplier receipts bind the current source/object bytes. No dependency compilation, all-bank hash, source rewrite, or foreign file edit was performed.

The official Lean 4.35 harness limits each build to 240 seconds and 5 GiB RSS. It records measured peak RSS, source before/after hashes, immutable source snapshots, exact environment snapshots and object/log hashes. `TARGET_FREEZE.json` binds Target-001, frozen before proof, with SHA256 `556ac616fd906b2b252e66d6c7b02607d3d87d56bb6482f0264c49e4581bdafe`.

Three unsuccessful Lean attempts are preserved: Ball-001 and Ball-002 attempted an unnecessary product-model conversion; the accepted Ball-003 directly consumes the existing exact JointModel adapter. Core-001 attempted loading before the Ball object existed. No failed attempt is counted as proof, and no accepted source contains sorry. A mistyped shell path to the build harness exited before invoking Lean; it did not produce or replace any Lean evidence.

## Scope and downstream boundary

The original marked-disk assembly is owned separately and may consume this exact theorem to discharge its final producer parameter. This packet does not itself reconstruct a new ProtectedGenericDisk/Whitney collar, prove a geometric dual or clearing move, eliminate the explicit original movability hypothesis without that assembly, or prove embeddedness, a Whitney move, DET, infinite Casson standardness, or the full topological Poincaré theorem. The original complete Freedman semantic certification remains NOT_REVIEWED.
