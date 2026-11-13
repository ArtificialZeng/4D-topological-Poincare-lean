# HA0c report — partial, stopped with analytic gaps

Date: 2026-11-14. Lead: Claude. Proof engineer: Codex.
The original four-dimensional topological Poincare theorem is INCOMPLETE.
HA0c is NOT proved. No theorem named `handleNormalFormTarget_holds` was introduced.

## Item status

1. `PLAN.md` gives an explicit construction route, inverse recovery and treatment of the entire radius-40 model. `source/HNFStatements.lean` officially compiles and its original SHA is preserved in `STATEMENT_FREEZE.sha256`. The route is a proposal until its two analytic producers are proved.
2. Eight modules of definitions/proofs compile. The strongest endpoint is conditional. Algebra, domain regularity, smooth-left-inverse immersion, complete geometric assembly, site sign seeds, the smooth base diffeomorphism and scalar saturation seeds are proved. The two producer predicates below remain unproved.
3. `HNFAudit` passed its throwing official audit; this report, `HANDOFF.md`, `VERIFICATION.json`, `SOURCE_MANIFEST.json`, source-bound logs, snapshots and receipts are present. This is author verification of a partial result, not independent acceptance or completion of HA0c.

## Exact remaining hypotheses

The endpoint `Poincare4D.H1.Handle.handleNormalFormTarget_of_signControl_coordinates` has the ordinary context `{P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold I(Real,Euclidean4) infinity P] {U : Opens P}`, and exactly these additional mathematical inputs:

- `hA : Poincare4D.H1.Handle.hnf_signControlTarget U`.
- `hQ : Poincare4D.H1.Handle.hnf_coordinatesTarget`.

`hA` quantifies over every X, NeatFrontier N, finite site batch S, support O, CollarData C, TubeData T and site i. It supplies positive a,b with a<1 and `N.c <= N.rho (T.tube i w) iff 1 <= norm(w.1)^2` when w is in the model region, norm(w.1)<1+a and norm(w.2)<b.

`hQ` quantifies over placements p, 1<=k<=2 and all 0<a<1, b>0. It supplies `HNFCoordinates p k a b`: a smooth compressed map, a smooth left inverse on its whole closed image, image in the original modelOpen, relatively open image of modelOpen, exact unit-core identity, face equivalence, the two smallness inequalities and the radial normal-sign equivalence. See the frozen source for the literal Lean fields.

`hnf_domainTarget` is now supplied unconditionally by `hnf_domainTarget_holds`; it is not an extra hypothesis of this endpoint. The auxiliary `HNFcore_radial` separately assumes `UniqueDiffWithinAt` for the core domain at the attaching point; that explicit auxiliary hypothesis is not hidden in the endpoint.

## Construction and proof meaning

Use q=x/sqrt(1+norm(z)^2), a positive small delta, and Psi(x,z)=(R(q),delta*z), where R is the radial map from the primitive in HNFSaturation. It fixes the core exactly and converts the mu0 sign into the tube radial threshold. No use of an unprovided collar group law, collar injectivity, or containment of a flowed point in a tube occurs. The collar-level correction lemma states both band/time bounds explicitly, but the assembly uses only the tube geometry and C.G subset O.

The geometric assembly is substantive: inverse smoothness is established on the full closed chart image; the open-image proof uses the tube inverse on its open image; immersion follows from the derivative left inverse and the convex full-dimensional model region; face, off-face, disjointness and support are transferred through actual tube containment. Domain regularity includes outer edges and half-space faces. The finite batch's supplied TubeData already contains disjointness, so the separate site-disjointness argument of the frozen target is unused in the assembly.

The base map and inverse are smooth globally for nonzero delta. HNFSaturation proves positivity and smoothness of the density, its exact plateau and exponential tail, smoothness and strict monotonicity of its primitive H, H(r)=r for r<=1, and the exact threshold H(r)>=1 iff r>=1. A bound on its range and the radial inverse/relative-open-image package are still missing.

## Exact stopping point and continuation

A: Pointwise facts do not yet prove a common annulus and transverse radius. Transfer the derivative of the tube's defining function from the core slice into the full model region, respecting within derivatives at faces. Prove uniform positive radial derivative near the compact attaching sphere, uniform strict negativity near the inner compact core, and integrate radially using the adapted zero slices. This must produce `HNFSignControl`; no such producer is currently present.

B: From HNFSaturation prove H(r)<1+2e for r>=0, build R(q)=H(norm(q))*q/norm(q) with R(0)=0, use the identity near zero for smoothness, and construct/prove the smooth inverse on its radial image. Choose 0<e<a/2 and 0<delta<min(b/41,1/2), then prove every field of HNFCoordinates, including relative openness at the model face. Neither the base diffeomorphism nor scalar monotonicity alone supplies those fields.

After A and B, the proved conditional endpoint gives the exact frozen target by application. There is no counterexample or claim that the frozen statement is false; these are unfinished formal analytic arguments. Per the non-interactive instruction, work stops here with a handoff.

## Official evidence

Command per module: `python3 environment/build.py <Module>`, after a successful probe. Official compiler: pinned Lean 4.35.0 from the unchanged environment file. All modules used exactly one official attempt; no strike limit was approached, no watchdog fired. Each proof module is <=300 lines and HNFStatements is <=400 lines.

| Module | Attempt | Exit | Peak RSS KiB |
|---|---|---|---|
| HNFStatements | 001 | 0 | 4265168 |
| HNFAlgebra | 001 | 0 | 4158896 |
| HNFImmersion | 001 | 0 | 4265120 |
| HNFAssembly | 001 | 0 | 4259728 |
| HNFDomain | 001 | 0 | 4218976 |
| HNFSiteFacts | 001 | 0 | 4287920 |
| HNFBase | 001 | 0 | 4268160 |
| HNFSaturation | 001 | 0 | 4129616 |
| HNFAudit | 001 | 0 | 4700352 |

HNFAudit checks exact conditional endpoint type and frozen target provenance, every owned declaration including generated/private declarations and the audit-local witness, absence of prohibited owned declaration kinds, and transitive type/value/constructor/recursor axiom closure. It reports 129 owned constants, 29,906 constants in the endpoint closure and 43,559 in the combined closure. The only axioms found are `Classical.choice`, `propext`, `Quot.sound`.

Probe 028 first rejected imported Lean.Name.num under an overly broad compiler-metadata restriction on every imported dependency. That restriction was corrected to the existing project audit scope: prohibited declaration kinds are checked for all owned constants; mathematical axioms are checked throughout the full closure. Probe 029 and the first official HNFAudit run pass. This does not allow prohibited owned declarations or nonstandard axioms.

All probe runs, including failed explorations, remain archived. Runs 002-029 are from this session; 001 was pre-existing. No network, sub-agents, installation, Git state changes or environment edits were used. All writes were within the assigned scope. Imported source files were read only. `SOURCE_MANIFEST.json` binds local sources and the read-only frozen target/reduction sources. The statement freeze and prohibited-source-token scan pass. Non-fatal linter/deprecation notices remain in the archived logs.
