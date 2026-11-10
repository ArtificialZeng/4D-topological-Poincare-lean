# LEAD-CX-OB-GLUING — proof report

Both frozen obligations are proved, with exactly the original target constants as types, in namespace `Poincare4D.IdealHandleModel`:

```lean
majorantTransport_holds : majorantTransportTarget
annularCollarGluing_holds : annularCollarGluingTarget
```

The transport module was officially compiled before work on the gluing modules. Both endpoint official builds passed on attempt 001. `HANDOFF.md` records the receipts, failures, audit and complete hash ledger.

## Majorant transport

`MajorantTransport` first proves continuity of the supplied map from its constant-error approximations. For each point and error ε, one homeomorphic approximant at error ε/3 and its continuity give continuity of the original map by the triangle inequality. Continuity of q is therefore proved, not silently assumed.

For a continuous map `q : X → Y`, a continuous target coordinate change f, and positive continuous source error η, form the closed bad-pair set

```text
B = {(x,y) | η(x) ≤ dist(f(q(x)), f(y))} ⊆ X × Y.
```

The graph point `(x,q(x))` is outside B. If B is nonempty, its distance from that graph point is a continuous positive function δ(x). A perturbation with `dist(q(x),y) < δ(x)` cannot belong to B, because the product distance between `(x,q(x))` and `(x,y)` is exactly `dist(q(x),y)`. If B is empty, any positive constant control works. This produces the continuous fine tolerance required for arbitrary target homeomorphisms. No uniform continuity or global positive minimum is used, and no partition-of-unity leaf remains open.

Apply this with the requested error pulled back along the inverse source homeomorphism. The original majorant approximation at tolerance δ, composed with the two coordinate homeomorphisms, gives the prescribed error and the exact transported fixed-set equation. The argument in fact needs no local compactness; the theorem retains the frozen local-compactness premise in its exact type.

## Controlled collar extension

`ControlledPaste` provides the metric extension lemma. Given an open saturated set U and a homeomorphism `h : U ≃ₜ q(U)`, define H to be h on U and q elsewhere. Two separate controls are used:

- `dist(q(x),h(x)) ≤ dist(x,z)` for every z outside U, proving continuity at the source frontier.
- `dist(q(x),h(x)) ≤ dist(q(x),y)/2` for every y outside q(U), proving closedness at the target frontier.

The second inequality implies `dist(q(x),y) ≤ 2 dist(H(x),y)` for every x and every exterior target point y. Consequently, an exterior limit point of H(D), for closed D, lies in the closure of q(D). Closedness of q then supplies a point of D over y, where H agrees with q. For an interior target point, the annular homeomorphism and openness of q(U) give the closed-image condition locally. Thus H is a closed map. This is the inverse-end control; forward continuity alone is not used to infer a homeomorphism.

`PuncturedGluing` chooses the annular tolerance as the minimum of the requested punctured source error, distance to the source complement, and half the distance of q(x) to the target complement. Both complements are closed and nonempty, and the source and image points lie in their open complements, so these controls are continuous and strictly positive on U. The source control proves continuity of H; the target control proves closedness. H is onto, has the same central fibre C, and its restriction off C is injective when the original exterior fibres are singleton. The closed-map restriction to the saturated complement of C is a continuous closed bijection, hence a homeomorphism. The error and fixed-set equations descend directly to this restriction.

`AnnularCollarGluing` specializes this result to the exact handle geometry. The annular region is open and disjoint from CIII by the frozen coordinate sanity facts. If a point is outside both the annulus and CIII, the handle cover puts it in the collar. Its whole q-fibre is also outside the annulus by saturation, and outside CIII by the exact central fibre. The cover then places all points of that fibre in the collar, whose restricted quotient is injective. Thus these fibres are singleton, as required. The pasted approximation agrees with q on the protected collar and has exactly the requested source-majorant error on `typeIIIᶜ`.

Properness supplies continuity and closedness of q; its quotient-map property supplies surjectivity. Some remaining frozen collar hypotheses are stronger than needed by this direct controlled-extension argument. They are retained unchanged in the endpoint's exact type. No source-manifold packaging, new Bing shrinking construction, environment change or additional assumption is used.

## Audit and execution

`AuditMajorantGluing` throws unless both proof types are syntactically `mkConst` of their frozen target names and those targets originate in `IdealHandleTargets`. It also pins the frozen target object's resolved path and the SHA-256 of the frozen target source and object.

The gate enumerates every constant, including generated declarations, from `MajorantTransport`, `ControlledPaste`, `PuncturedGluing` and `AnnularCollarGluing`: **17 constants**. It rejects owned axioms, unsafe/partial declarations, implementedBy replacements, or transitive axioms outside `propext`, `Classical.choice`, and `Quot.sound`. Both endpoint axiom reports contain only these three standard axioms. The audit itself is an executable command module with no mathematical result asserted by a new axiom.

All official commands use `python3 environment/build.py <Module>`. All probe commands use the supplied `python3 dev/probe/run.py dev/probe/<Module>.lean [<Module>.olean]`. The prepared runners and environment were unchanged; the 240-second / 8-GiB caps were never raised or hit. Probe snapshots/logs are development records and are not official proof evidence. Official logs contain only a few style/unused-binding lints in the successful helper modules.

There were **zero failed official builds** and **five failed probes**: one in `ControlledPaste` (deprecated restriction API and coercions), three in `PuncturedGluing` (subtype equality and equality transport through a local definition), and one early `AnnularCollarGluing` import before its helper object was available. Corrected probes passed. No module reached a strike threshold. The final handoff contains every receipt with exit code and a per-run ledger.

## Scope and boundaries

These are two obligations used by the ideal-design reduction. They do **not** prove Theorem 8.1, the whole ideal handle theorem, Step 3, actual Casson-handle standardness, the actual marked quotient comparison, β-side approximation, or the §10 threading/return contract. The original theorem remains **INCOMPLETE**.

All writes stayed inside `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_handle_majorant_gluing`. Frozen statements, other scopes, environment/configuration, toolchains and Git state were not edited. No installation, sub-agent, session control or external message was used. No unresolved leaf lemma is left as an explicit intermediate hypothesis.
