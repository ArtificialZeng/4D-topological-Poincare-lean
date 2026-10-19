# After p1/p2/p3: the first actual Theorem B consumer

Bounded nonauthor/source review, 2026-10-18. This report proves and compiles no new mathematics. It does not accept unfinished author packages, claim full p3, Theorem B, Lees/S2, or Poincare. Internal Codex review is not a Claude reciprocal review. Existing frozen sources and evidence were only read.

## 1. Current p3 freeze readiness

- `three_handle_initial_and_stages/FINAL_FREEZE.json` exists, SHA `0cabfb8aa50a031347af8843f6a9f2320a78fb9e96aad2de14addcfa25c6df6b`. Its current author verification, SHA `b85a77324c7b90191f8f8d645379021920136672597a657d25ef7a8102243a5b`, records fresh5/all80, zero diagnostics, standard3/safe. The five targets are Regions/InitialPatch/SeamGoodPosition/TwoStageExtension/NormalizedExtension. Its earlier SOURCE_FREEZE status still says pending formal; that historical label is superseded only for author-build status by the actual current verification/FINAL, not by a claim of independent acceptance.
- `three_handle_model_self_compression/evidence/verification.json` currently records author fresh2/all44 PASS, zero diagnostics/std3/safe, SHA `75031bafbbf0f74aea507f36dfdff24c4c742977946d2be714a7561ad4d85fb7`. At this read there is **no FINAL_FREEZE.json, HANDOFF.md or REPORT.md**. SOURCE_FREEZE is present, SHA `32235b36da01639997d521f29dda7d61cfa14e63fdb5cbc526e77521e6466191`. Thus the body/evidence can be indexed, but the final package is not yet locked. No competing author work or fresh runner was started.
- These are prerequisites to the later complete p3 lifting review, not a substitute for that review. The eight currently visible lifting targets are FiniteCharts/GermTransport/OriginalRestoration/FixedFactorizationChart/FixedIncoming/GridStage/FiniteGridAssembly/OriginalBinding. The binding source contains a no-hmodel theorem, but a source being present is not an independent full-eight PASS. Wait for root's immutable source/env/final handoff before the scoped fresh8/all-owned gate.
- Previously completed p3 geometry/compression independent fresh3/all109 remains exactly its recorded scope; it cannot be expanded to either batch above.

## 2. Primary source, with formulas checked against scans

Primary: Lashof, *The immersion approach to triangulation and smoothing*, Aarhus proceedings, local PDF `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.pdf`. Printed p corresponds to PDF page p−281. This review read the primary OCR pp296,310–317 and directly checked the displayed p296 restriction theorem and p313 pair/reduction formulas against the PDF scans. OCR is not used to guess the missing symbols.

- **p296:** X is closed in M, either compact or a closed locally flat submanifold; every component of M\X has noncompact closure. B is the restriction `Imm(M,Q) → Imm_germ(X,Q)` being a **Kan fibration**. The codomain identifies representatives on smaller spatial neighborhoods of X. This is not a single handle or one cube-front statement.
- **pp310–311:** nearby immersion factorization and its compact-neighborhood parametric corollary concern an actual total regular family, not global spatial injection. These supply the local factorization step already used by the finite-chart constructions.
- **pp312–313, reduction 1:** use the handle pair `(D^p×D^(n−p), ∂D^p×D^(n−p))`, p<n. The attaching part is not the entire handle boundary. The source explicitly reduces by coordinate neighborhoods and then handles, and omits top-dimensional handles using the hypotheses on M and X.
- **p313, reduction 2:** the parameter pair `(Δ,Λ)` is homeomorphic to a cube with its front face. For a d-simplex, the corresponding front has dimension d−1. The existing contract's `Cube k×I` therefore corresponds to a `(k+1)`-simplex, not a k-simplex.
- **pp313–314:** subdivision into small parameter cubes and previously treated incoming faces implements local-factorization compatibility. That is the finite parameter issue addressed by the full-front/grid machinery; it is not the general spatial-coordinate globalization of reduction 1.
- **pp315–317:** good position supplies the relative regular extension; vertical displacement uses a nonzero free direction, p<n. In dimension four the positive handle indices are 1,2,3. Full B does not require adding a p4 transverse squeeze contrary to this hypothesis.

## 3. What the actual signatures give

`LashofHandleContract.CubicalIndexOneHandleInput` (`LashofHandleContract.lean:206`) quantifies all k, arbitrary original U inside expanded containing outerAttaching, a regular family on the **whole cube front**, and one common original attaching germ. It outputs an actual N containing the entire core, original front pointwise, and a common germ of the SAME g. The literal target in this public p1 contract is Euclidean4.

`LashofOriginalCubicalTwoHandleRestoration.CubicalIndexTwoHandleInput` (`OriginalCubicalTwoHandleRestoration.lean:21`) has that same contract on actual Plane×Plane. The no-hmodel original binding has independently passed fresh5/all35. The deeper `LashofTwoHandleGridAssembly.exists_model_family_extension` additionally accepts arbitrary `Q` with `[TopologicalSpace Q] [T2Space Q]`; that real generic result should be reused rather than requiring the immersion image to lie in one target chart.

The visible p3 original contract (`three_handle_lifting/OriginalCubicalThreeHandleRestoration.lean:21`) has the same form on literal Side3×Free1. The model theorem likewise has generic T2 target Q. Its eventual full package needs its own formal independent gate; this report does not supply that gate.

These statements use one common open spatial witness uniformly over the parameter. That witness is adequate for **finitely** many compatible horn faces: intersect finitely many representatives. It does not by itself construct the simplicial germ quotient, choose compatible representative families from quotient equality, or produce a general-source filler.

## 4. First bounded missing consumer: genuine horn-to-front transport

The closest precise next consumer after the three single-handle contracts is **actual horn handle lifting**, not another finite-grid lemma. For m≥0 let

```text
S_m := StdSimplex.coordinateSet ℝ (Fin(m+2))
H_i := {z:S_m | ∃j:Fin(m+2), j≠i ∧ z j=0}.
```

First actually construct a pair homeomorphism

```lean
-- Proposed; not a declaration proved by this report.
∀ (m : ℕ) (i : Fin (m+2)),
  ∃ e : (LashofHandleContract.Cube m × unitInterval) ≃ₜ S_m,
    e '' Set.range (LashofHandleContract.front m) =
      Set.range (Subtype.val : H_i → S_m)
```

Then, for each physical handle, the exact consumer is:

```text
f : RegularFamily H_i expanded Q
g : RegularFamily S_m U Q
AgreeNear attaching f.eval (g.along hornInclusion)
⇒ ∃ N, core⊆N ⊆expanded, F : RegularFamily S_m N Q,
   (∀z:H_i ∀x:N, F.eval(z.val,x)=f.eval(z,x))
   ∧ AgreeNear attaching F.eval g.eval.
```

This is a proposed type, not an assumed F/certificate and not an implemented theorem. Keep the original `U≤expanded`, `outerAttaching⊆U`, and original f/g throughout. The homeomorphism identifies the complete front with H_i; its induced restriction gives the front-to-horn homeomorphism, so reparametrize f and g, invoke the existing cubical theorem, and reparametrize back. True `RegularFamily.reparam` preserves total local-homeomorphism regularity; the original `along` operation alone only claims continuity.

The targeted read/search found a real continuous horn retraction/extension in `PoincareLib/.../SimplexHorn.lean:25,104` and continuous compatible-face descent in `SimplexHornFilling.lean`, but **not this pair homeomorphism or the relative regular-family horn consumer** in the current Lashof directory. A retraction extends f on H_i by precomposition, but generally fails the prescribed g germ over the interior of S_m, so is not a proof of the relative lifting problem. Do not confuse the already proved lower-facet cube pair with the simplex-horn pair without an actual comparison.

For p2/p3 generic T2 Q, the generic model/restoration operations provide a concrete route. The current p1 public endpoint is Euclidean-target only: a p1 generic-Q adapter or a proved target-coordinate globalization is still needed for arbitrary-Q B. No assertion that one chart contains the whole image is justified by compactness alone.

## 5. Still required after that consumer; no automatic full B

1. **Zero handle:** p=0 is not the E–K `ZeroHandleAdapter.exists_zero_localDeformation`, whose input/output concern near-identity embeddings. The genuine Lashof zero-handle front extension is elementary: precompose the given front family with projection `Cube k×I→Cube k`; attaching is empty, so its germ condition is vacuous. Its true total regularity follows from accepted regular base change. This exact p0 theorem was not located in the inspected Lashof contracts; it needs an actual small adapter, not a new geometric squeeze.
2. **Germ representative/horn bridge:** translate compatible simplicial horn data in the germ quotient into one finite common spatial representative, preserve the existing whole-source horn family, and prove the produced filler represents the specified germ simplex. Continuous singular-complex Kan filling by itself is a different object.
3. **General spatial source:** implement the actual p313 coordinate-neighborhood/handle extension and locally finite exhaustion for the ORIGINAL M,X,Q, with open-neighborhood choices locally stabilized so the final total map is regular, exact on the entire given horn, and agrees with the original germ over X. Noncompact complements and omission of top handles require their own actual construction; nesting or finite handle results cannot supply it by name.
4. Only then package the restriction as a Kan fibration (p296). Lees' formal-differential comparison/open-immersion realization is another subsequent consumer, not a corollary of the three handle flags alone.

A useful exact general-source target, without pretending it already exists in Lean, is: for S_m,H_i above, a given `RegularFamily H_i M Q` and `RegularFamily S_m U Q` compatible on a common neighborhood of closed X⊆U should extend to `RegularFamily S_m M Q`, pointwise on ALL H_i×M and agreeing on one actual open neighborhood of X. M,Q are boundaryless 4-manifolds; X and every complementary component retain the p296 hypotheses. This target does not supply a wanted extension, preferred handlebody or target chart as an input. It is a much stronger spatial theorem than the current single-handle contracts.

## 6. Verification boundary

This was a bounded source/primary-text review only: no compiler run, new Lean proof, source/cache change, Git action, or whole-B acceptance. Existing author counts were read from their actual verification JSON, not treated as fresh nonauthor checks. The self-compression package was still awaiting its complete final document freeze at the read. Later root assembly or receipts may supersede this snapshot; they do not retroactively enlarge its evidence.

Primary PDF SHA256: `fd98b17803f5e09149896cff345784e0946cdc2efb4034f64964a71f3d21bf08`.
Primary text SHA256: `f3e37c2640501ac0d03814e5c5d5ed99c42d36879883ebd2f5ee3966cd47c1b5`.
