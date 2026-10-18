# Independent review: finite parameter pasting

**INDEPENDENT REVIEW PASS; root acceptance pending.** The reviewer authored none of this target. The full 310-line `FiniteParameterPasting.lean` body was read, then freshly compiled into an initially empty independent object prefix. No mathematical defect or source change was found.

Source SHA-256: `c5cad7943b78e057bebf0a5f2644dcfd5c7022a032316e4dda6f0ee446c5982a`. Author FINAL_FREEZE SHA-256: `cfcb778eb3e81decdc916e28b7535be8e2b9bfa751fe4a9688f6be6d76f71dfb`; all 70 author frozen artifacts, including failed-attempt history, match. The final body is precisely the explicit `Nat.rec` version.

## Mathematical findings

- `correctedRight` uses `Homeomorph.trans` in its actual left-first application convention. Its ambient function is exactly `R_t ∘ R_s⁻¹ ∘ L_s`. At the seam, this equals the ENTIRE ambient map `L_s`. The inverse is `L_s⁻¹ ∘ R_s ∘ R_t⁻¹`, also equal to `L_s⁻¹` at the seam. `continuous_paste` and `continuous_paste_symm` prove joint continuity on parameter × time × ambient space by ordered closed-half pasting with these actual seam equalities.
- `pasteTotal` and `finiteTotal` explicitly construct total homeomorphisms of `(P × unitInterval) × X`. Both preserve all parameter coordinates. The forward/inverse functions and both inverse laws are actual constructions; fiberwise continuity is not substituted for joint continuity.
- The reference `j_i(p,y)` can vary with BOTH the piece and every other parameter. The equality at the seam uses the SAME original `f` to identify `L_s(j_0(p,y))` with `R_s(j_1(p,y))`. Applying `R_s⁻¹` therefore recovers exactly the right reference point. No equality of reference embeddings, chosen reference point, or ambient extendibility of an arbitrary reference is assumed. In fact the algebraic agreement lemmas need only reference functions; stronger geometric hypotheses are unnecessary there.
- `finitePaste` starts with `A 0` and adds `A (n+1)` at `cut n`. The induction proves agreement with the SAME `f`, at the ORIGINAL `j 0`, on the ENTIRE same source `Y` for every `t ≤ cut n`. Monotonicity, rather than strict increase, suffices; repeated cuts and `n=0` are included. `cut n=1` gives agreement throughout the original unit interval. The source is not successively shrunk by this finite algebraic assembly.
- Off `K0 ∪ K1`, both local maps and the required inverse `R_s⁻¹` fix the actual point. Thus the correction needs only that finite union, with no image-of-support term. `finiteSupport K n` is the actual union of `K 0` through `K n`; compactness and fixedness use exactly the finitely many hypotheses `i≤n`. An infinite support union is not introduced. Compactness is a separate theorem applied when the local sets are compact, not a hidden assumption on the constructed finite map.
- At time zero, `0≤cut n` ensures the left branch is used, so `finitePaste_initial` retains precisely `A 0 (p0,0)`. Identity normalization follows if that original vertex was identity. The stronger all-times `p0`-slice identity theorem explicitly requires the corresponding identity on EVERY used local family and is not deduced from vertex normalization alone.
- `pasted_translations_move_zero` is a concrete nonconstant calculation: the final image of zero is `3/2`, with an actual nontrivial seam correction. These translations are expressly not claimed compactly supported. The example demonstrates nonvacuity of pasting, while the preceding general proofs establish the composition order and support claims.

The hypotheses supply actual local ambient homeomorphism families, their forward/inverse joint continuity, and their local reference equations. They do not supply the desired global pasted homeomorphism. This file is a genuine finite assembly producer from those data. It does not produce the local sections, an open-time cover, continuous clamping, or the outer parameter-dimension induction. Root identified `TimeCoverAssembly` as the next consumer; it is not an input or an independently reviewed conclusion of this gate. Full Theorem C/B, open immersion, smoothing and original Poincare completion are not claimed.

## Independent compiler gate

Compiler: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

The sole write scope and exact environment are in this independent-review directory. Only its own fresh target prefix and existing Mathlib/package/toolchain prefixes occur on its Lean object search path. Author, development and historical-attempt target objects are absent. Project/canonical/reference object prefixes were removed as unused. The actual recursive source headers and loader confirm that there are no research proof inputs.

The actual target compilation returned exit code zero and ZERO diagnostic bytes. The all-owned native scan sets exporting false, enumerates actual constants and their module ownership, and audits all **36 declarations = 22 public + 14 internal/generated + 0 private**. The observed zero-private count is measured, not an omission. No generated names are filtered. Every declaration passes `collectAxioms` with only `propext`, `Classical.choice`, `Quot.sound`; own axioms, unsafe, partial and `implemented_by` are rejected. The whole fresh object family has 1 actual emitted file, inventoried in `evidence/fresh-object-artifacts.json`.

Actual loader: **3,020 modules = 1 fresh + 3,019 old native modules**. Every actual native source, selected object and available cache-family companion is matched against root-accepted canonical750 native provenance. The accepted native baseline's 63 frozen regular artifacts are checked read-only. This reviewer previously performed canonical integration work for that old baseline; it is an old prerequisite receipt, not a new nonauthor mathematical result. No research objects are reused. Native libraries are NOT freshly rebuilt here, and no default Lake build or canonical integration is performed.

**28,414 tracked source/cache-family/compiler/config/control hashes** agree before and after all Lean invocations. The final read-only pass rechecks them all, the locked target body, the fresh family and the 70 author artifacts plus 63 old baseline artifacts. All pass. Each actual Lean invocation (prior loader, whole source, all-owned reader) returned zero. Commands, timings and complete actual logs are frozen in `evidence/`.

The author's first equation-style recursive version compiled but its generated `finiteSupport._unsafe_rec` genuinely FAILED the all-owned safety gate; that full source, object, logs and runner remain in the author freeze. An intermediate Nat.rec proof-unfolding failure also remains. The final body uses explicit `Nat.rec`, and its independently compiled all-owned scan passes the unchanged rejection rule. Nothing is omitted to hide the generated unsafe constant.

One reviewer preparation mistake resolved a root-relative author manifest path relative to the author directory. It stopped before any Lean invocation or evidence prefix creation. Only mechanical path resolution was corrected, as recorded in `preflight-history.json`. There was no independent Lean failure or mathematical source edit.

Zero diagnostics refers to this bounded fresh source/readers; it does not claim that an unperformed full default build or all inherited source diagnostics are absent.

## Frozen evidence

- Combined independent verification: `verification.json`, SHA `d9edf7b7d9457d1ae693efbba627c2598f50e1f848b9e1b226b08de67acc22e3`.
- Actual fresh1 gate: `evidence/verification.json`, SHA `38bdb240af6659843ee19041fb6d2f93e56585855a3398df15a486710a12867b`.
- Source lock: `SOURCE_FREEZE.json`, SHA `e54f77984eac10f38aca6a77a71209c8d919a43f8982505b720871fb25d30c9b`.
- Independent whole-source checklist: `semantic-review.json`.
- Native actual ownership and loader: `evidence/all-compiled-declarations.json`, `evidence/actual-loader.json`, `evidence/cache-reuse.json`, with full logs.
- Final recheck: `final-recheck.json`.
- `FINAL_FREEZE.json` binds all current regular review artifacts except its own self-hash. Root acceptance remains a separate decision.
