# CX-101-SPATIAL independent peer review (Claude)

- **Task:** CX-101-SPATIAL — actual common-germ compression and restoration (`coord/tasks/CX-101-SPATIAL.md`, sha256 `95d67bf3ab0450f637db6dcb435a55b3f8294fbd204a31464decdf0f9f539426`, identical at `c54011de` and at `agent/codex` tip `cb258d2b` at review time).
- **Commit under review:** `c54011de3cc7d4d36695d9efddeb6f0606f5bede` on `agent/codex` ("CX-101-SPATIAL: distinguish retained audit module names for whole-commit gates", author "Codex proof engineer", 2026-10-18 11:58:07 +0800). It is a pure rename commit (`R100` × 2, blob ids unchanged: `bf5c6b48…`, `ba26ef67…`) on top of the mathematical commit `16a5af57a7d0bb9b451632dfba4e51c05032a114` ("compress arbitrary attaching germs and transport true regular families", 18 files, +62324), whose parent is the recorded base `9d59f30a04adb728dd823a4d139c7237c39a4b11`. `git diff --name-status 9d59f30a c54011de` touches only `research/git_codex/collar_germ_compression/`, `research/git_codex/cubical_germ_bridge_review/NOTES.md`, `coord/tasks/CX-101-SPATIAL.md` and the two milestone directories; no frozen source (`stable435/`, `docs/`, `research/parallel_codex/`, `research/terminal_codex_wave_20261018/`) is modified.
- **Handoff:** `coord/handoffs/CX-101-SPATIAL-c54011de.md` (sha256 `a9b05cfa…aeb143`, commit `c8ba6016`), read from `agent/codex`.
- **Reviewed sources (from the Git blobs at `c54011de`, sha256 recomputed with `shasum -a 256`):**
  - `research/git_codex/collar_germ_compression/SourceOpenTransport.lean`, 59 lines, `5858188310f33ad0813606d703db84992963e6be238b40c541b9655a40d332f7`
  - `research/git_codex/collar_germ_compression/CollarGermCompression.lean`, 218 lines, `8a77455f55d94137437752cc8ac0e0c12885d4e7ac07077a1514bed144295655`
  - `research/git_codex/collar_germ_compression/CollarGermTransport.lean`, 105 lines, `d3b3ab14a95470e105939e05256ae4581b105de1dda351113f2b464a2e323d61`
  - All three equal the values in `coord/milestones/CX-101-SPATIAL/20261018T035556Z/verification.json` and `AUTHOR_CHECK.json`; identical at `16a5af57` and `c54011de`.
- **Reviewer:** Claude (nonauthor). Only this report was written; no `lake build` was run; the Codex worktree and the legacy caches were only read. Scratch compilation happened in `/private/tmp/claude-502/…/scratchpad/review-cx101s/`.

## 1. Summary verdict

**ACCEPT** commit `c54011de` (mathematics in `16a5af57`) as *peer-verified for the stated target*: all three signatures are character-for-character the contract's; the hypotheses are jointly satisfiable (kernel-checked witness compiled below); the compression `e` is an explicit, fully proved radial construction with no assumed property; `pullOpen` is a genuine regular-family producer; the author kernel gate (Lean 4.35.0, exit 0, zero diagnostics, 55/55 owned declarations on `propext`/`Classical.choice`/`Quot.sound`) was reproduced from a scratch object directory with **byte-identical** `.olean` files.

Scope of this acceptance, stated precisely:

1. It accepts the **three new sources and their kernel gate**; the task may move to `peer_verified`. The result is a spatial bridge lemma for the index-one Euclidean handle model. It does **not** prove `CubicalIndexOneHandleInput` (CX-101), Lashof B, S2, Casson standardness, DET or Poincaré, and neither the author nor this review claims it does.
2. Dependencies are exactly the canonical `Poincare4D.Freedman.Smoothing.OpenImmersion.Lashof.LashofHandleContract` (source blob `16f30b5a`, sha256 `abc8751d…38258`, identical on `main`, `agent/codex`, `agent/claude`), the reference `DifferentialGeometry.Topology.ClosedBall.RadialCompression` (sha256 `c095183c15fc87bc80085c76d49706ea7090f723fcbb2c8177c59c91886c4500`) and pinned Mathlib (`56a00585…`, `v4.35.0`). No CX-001/TwoStage/Seam/initial-patch/time-pasting import, as the contract requires.
3. Five non-blocking evidence/process follow-ups are listed in §8. None affects the mathematics or the kernel result.

Three most important findings: (i) exact statement match with the contract for all three theorems, and all imported definitions verified unchanged by `#print` from the actual loaded objects; (ii) the proof is substantive and explicit — a product of reference radial stretches, with core preservation, pointwise fixing of the attaching set and the collar-into-`V` inclusion all proved (the zero-parameter degeneration appears only inside the tube-lemma compactness step); (iii) independent scratch recompilation reproduced the three `.olean` hashes exactly (`ce559b63…`, `cc881351…`, `01bd995e…`) and the full 55-line DECL audit, with `#print axioms` giving only the three standard axioms.

## 2. Statement match

Mechanical check: each ` ```lean ` block of the contract was whitespace-normalised and compared with the text of the corresponding `theorem … := by` header in the committed source. Result: `exists_collar_compression` **EXACT MATCH** (in `CollarGermCompression.lean`), `exists_straightened_front` **EXACT MATCH**, `restore_handle_extension` **EXACT MATCH** (both in `CollarGermTransport.lean`). Namespaces are as contracted: `LashofCollarCompression`, `LashofCollarGermTransport`; `pullOpen` resolves to `LashofSourceTransport.pullOpen` via `open … LashofSourceTransport`.

Committed signatures (verbatim):

```lean
theorem exists_collar_compression
    (V : TopologicalSpace.Opens Euclidean4) (hV : attaching ⊆ V) :
    ∃ e : Euclidean4 ≃ₜ Euclidean4,
      e '' handleCore = handleCore ∧
      (∀ x ∈ attaching, e x = x) ∧
      MapsTo e (expanded : Set Euclidean4) expanded ∧
      MapsTo e (collar : Set Euclidean4) V
```

```lean
theorem exists_straightened_front (k : ℕ)
    (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Euclidean4)
    (g : RegularFamily (Cube k × unitInterval) U Euclidean4)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ e : Euclidean4 ≃ₜ Euclidean4,
      e '' handleCore = handleCore ∧
      (∀ x ∈ attaching, e x = x) ∧
      ∃ hE : MapsTo e expanded expanded,
      ∃ hU : MapsTo e collar U,
      ∀ (p : Cube k) (x : collar),
        (pullOpen e expanded expanded hE f).eval
          (p,⟨x.val,collar_subset_expanded x.property⟩) =
        (pullOpen e collar U hU g).eval ((p,0),x)
```

```lean
theorem restore_handle_extension (k : ℕ)
    (U : TopologicalSpace.Opens Euclidean4)
    (f : RegularFamily (Cube k) expanded Euclidean4)
    (g : RegularFamily (Cube k × unitInterval) U Euclidean4)
    (e : Euclidean4 ≃ₜ Euclidean4)
    (hcore : e '' handleCore = handleCore)
    (hfix : ∀ x ∈ attaching, e x = x)
    (hE : MapsTo e expanded expanded) (hU : MapsTo e collar U)
    (N : TopologicalSpace.Opens Euclidean4)
    (hcoreN : handleCore ⊆ N) (hNE : N ≤ expanded)
    (F : RegularFamily (Cube k × unitInterval) N Euclidean4)
    (hfront : ∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
      (pullOpen e expanded expanded hE f).eval (p,⟨x.val,hNE x.property⟩))
    (hgerm : AgreeNear attaching F.eval (pullOpen e collar U hU g).eval) :
    ∃ (V : TopologicalSpace.Opens Euclidean4) (_ : handleCore ⊆ V)
      (hVE : V ≤ expanded) (H : RegularFamily (Cube k × unitInterval) V Euclidean4),
      (∀ (p : Cube k) (x : V), H.eval ((p,0),x) =
        f.eval (p,⟨x.val,hVE x.property⟩)) ∧ AgreeNear attaching H.eval g.eval
```

Elaborated forms (`#check @…` against my fresh objects) resolve every identifier to the pre-existing canonical declarations: `Poincare4D.Euclidean4` (`EuclideanSpace ℝ (Fin 4)`), `LashofHandleContract.{RegularFamily, AgreeNear, handleCore, attaching, expanded, collar, Cube, front, RegularFamily.along, collar_subset_expanded}`. The three files define no new copy of any of these.

Imported definitions, printed from the **loaded objects** (not from source text) and compared with the Git-tracked `LashofHandleContract.lean` — all identical in content:

- `structure RegularFamily (P M Q) … where eval : C(P × M, Q); regular : IsLocalHomeomorph fun z => (z.1, eval z)` — total parameter-preserving local homeomorphism, as the contract requires.
- `RegularFamily.along f r = f.eval.comp ⟨fun z => (r z.1, z.2), _⟩` (continuity only).
- `AgreeNear X f g = ∃ W, ∃ (_ : X ⊆ ↑W) (hWU : W ≤ U) (hWV : W ≤ V), ∀ p (x : W), f (p, ⟨x, _⟩) = g (p, ⟨x, _⟩)` — one open neighbourhood of the **whole** set, uniform in the parameter.
- `transverse x = WithLp.toLp 2 fun i => x.ofLp i.succ`; `handleCore = {x | |x.ofLp 0| ≤ 1 ∧ ‖transverse x‖ ≤ 1}`; `attaching = {x | |x.ofLp 0| = 1 ∧ ‖transverse x‖ ≤ 1}`; `expanded = {x | |x.ofLp 0| < 2 ∧ ‖transverse x‖ < 2}`; `collar = {x | 1/2 < |x.ofLp 0| ∧ x ∈ expanded}`; `Cube k = Fin k → unitInterval`; `front k = ⟨fun q => (q, 0), _⟩`.
- `CubicalIndexOneHandleInput` printed unchanged (the eventual CX-101 target).
- `DifferentialGeometry.Topology.radialStretch δ c x = ((δ + c * (max δ ‖x‖ - δ)) / max δ ‖x‖) • x`; `radialStretchHomeomorph δ c hδ hc : E ≃ₜ E` with inverse `radialStretch δ c⁻¹`; lemma statements `radialStretch_of_norm_le`, `radialStretch_of_le_norm` as in the reference file.

New definitions in the candidate (all in `SourceOpenTransport.lean` / `CollarGermTransport.lean`, nothing shadows a canonical name):

```lean
def precomposeOpen (f : RegularFamily P M Q) (j : N → M)
    (hj : IsOpenEmbedding j) : RegularFamily P N Q
def openMap (e : M ≃ₜ N) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (h : MapsTo e U V) : U → V
theorem isOpenEmbedding_openMap … : IsOpenEmbedding (openMap e U V h)
def pullOpen (e : M ≃ₜ N) (U : TopologicalSpace.Opens M)
    (V : TopologicalSpace.Opens N) (h : MapsTo e U V)
    (f : RegularFamily P V Q) : RegularFamily P U Q
@[simp] theorem pullOpen_eval … :
    (pullOpen e U V h f).eval (p,x) = f.eval (p,⟨e x.val,h x.property⟩) := rfl
def imageOpen (e : M ≃ₜ N) (U : TopologicalSpace.Opens M) : TopologicalSpace.Opens N
theorem symm_mapsTo_imageOpen … : MapsTo e.symm (imageOpen e U) U
```

No definition was changed or weakened. The candidate's `MapsTo e expanded expanded` is the inclusion form that `NOTES.md` §3 argues is the right (and sufficient) one.

## 3. Vacuity

- **`exists_collar_compression`:** `V = collar` with the canonical `attaching_subset_collar : attaching ⊆ ↑collar` is an admissible input (checked by `#check`), as is `V = ⊤` and any open `V ⊇ attaching`. The hypothesis is a single inclusion; nothing is false or contradictory. The conclusion is nontrivial for small `V` (for `V = ⊤` the identity would do, which is consistent, not vacuous).
- **`exists_straightened_front`:** `identity_handle_data k : ∃ f g, AgreeNear attaching f.eval (g.along (front k))` (canonical, with `U = collar`) supplies the inputs.
- **`restore_handle_extension`:** its 13 hypotheses are exactly the output shape of `exists_straightened_front` plus the shape of a model-coordinate extension (`N ⊇ handleCore`, `N ≤ expanded`, regular `F`, front equality against the pulled-back `f`, germ agreement against the pulled-back `g`). They are jointly satisfiable: `e = Homeomorph.refl`, `N = expanded`, `f = inclusion (Cube k) expanded`, `g = inclusion _ collar`, `F = inclusion (Cube k × I) expanded`.
- **Kernel-checked witness.** I compiled a scratch file against my fresh objects instantiating all three theorems with exactly these canonical data (`exists_collar_compression collar attaching_subset_collar`; `exists_straightened_front k collar f g hfg` with `⟨f,g,hfg⟩ := identity_handle_data k`; `restore_handle_extension k collar f g (Homeomorph.refl _) … expanded core_subset_expanded le_rfl F hfront hgerm` with `hfront := fun _ _ => rfl`, `hgerm := ⟨collar, attaching_subset_collar, collar_subset_expanded, le_rfl, fun _ _ => rfl⟩`). Exit 0; the only output was an unused-variable linter warning on my own binder. So every hypothesis set is inhabited and no antecedent is false.
- **`pullOpen` really produces a `RegularFamily`.** `pullOpen e U V h f := precomposeOpen f (openMap e U V h) (isOpenEmbedding_openMap e U V h)`, and `precomposeOpen` discharges the `regular` field by `f.regular.comp ((Homeomorph.refl P).isOpenEmbedding.prodMap hj).isLocalHomeomorph`, i.e. composition of the given total local homeomorphism with the open embedding `id × j`. `isOpenEmbedding_openMap` is proved by `IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal (e.isOpenEmbedding.comp U.isOpen.isOpenEmbedding_subtypeVal)` — `Subtype.val ∘ openMap = e ∘ Subtype.val`. No regularity, injectivity or surjectivity onto `V` is assumed anywhere; the only input is `MapsTo e U V`.

## 4. Proof substance

**Compression (`CollarGermCompression.lean`).** The homeomorphism is explicit and built only from the reference radial stretches:

- `split : E ≃ₜ ℝ × EuclideanSpace ℝ (Fin 3)`, `x ↦ (x 0, transverse x)`, inverse `WithLp.toLp 2 (Fin.cons z.1 z.2)`, both continuity proofs given.
- `axis c s := (2/(1+c)) • radialStretch (1/2) c s`. Proved: `|axis c s| = (1 + c(2|s| − 1))/(1+c)` for `|s| ≥ 1/2` (`abs_axis_large`), `|axis c s| ≤ 1` for `|s| ≤ 1/2` (`abs_axis_small`), `|axis c s| ≤ 1 ↔ |s| ≤ 1` for `c > 0` (`axis_core_iff`), `|s| < 2 → |axis c s| < 2` for `0 ≤ c ≤ 1` (`axis_expanded`). In particular `axis c (±1) = ±1`.
- Transverse factor `radialStretch 1 c`: identity on `‖t‖ ≤ 1`, norm `1 + c(‖t‖−1)` beyond (`norm_stretch_large`); `stretch_core_iff`, `stretch_expanded` analogous.
- `compression c hc : E ≃ₜ E := split.trans (((radialStretchHomeomorph (1/2) c _ hc).trans (Homeomorph.smulOfNeZero (2/(1+c)) _)).prodCongr (radialStretchHomeomorph 1 c _ hc)) |>.trans split.symm` — a `Homeomorph` by construction, for every `c > 0`.
- `deformation (c : Icc 0 1) x := split.symm (axis c (x 0), radialStretch 1 c (transverse x))`, with `continuous_deformation : Continuous fun q : Param × E => deformation q.1 q.2` (joint continuity, proved via `continuous_stretch`), and the link `he (x) : e x = deformation p x := rfl` for `p = ⟨c, _⟩`, `c > 0`.

The image of the model collar is `{1/(1+c) < |x₀| < (1+3c)/(1+c), ‖·‖ < 1 + c}`, a neighbourhood of `attaching` shrinking to it as `c → 0`; that is the "reduction of a neighbourhood of the attaching set to the model collar" realised as a source change.

**Zero-parameter degeneration — used only where claimed.** `deformation ⟨0,_⟩` collapses `|x₀| ∈ [1/2, 2]` to `±1` and radially projects `‖t‖ ≤ 2` onto the unit ball; `deformation_zero` proves it maps the compact `closedCollar = {1/2 ≤ |x₀| ≤ 2, ‖t‖ ≤ 2}` (compactness proved in `compact_closedCollar` via `split.symm` image of `Icc × closedBall`) **into `attaching`** (with `|x₀| = 1` exactly). The only uses of the degenerate parameter are `continuous_deformation`, `deformation_zero` and the `generalized_tube_lemma` application on `{0} ×ˢ closedCollar ⊆ preimage V`; it is never claimed to be a homeomorphism. The returned parameter is `c := min (ε/2) (1/2) > 0`, inside the metric ball of the tube's open `A ∋ 0`, so `MapsTo e collar V` follows from `A ×ˢ B ⊆ preimage V` and `collar ⊆ closedCollar ⊆ B`. This is exactly the contract's "positive parameter in every attaching neighbourhood".

**`e '' handleCore = handleCore` is proved, not assumed:** `hcore : e x ∈ handleCore ↔ x ∈ handleCore` by `change` to `|axis c (x 0)| ≤ 1 ∧ ‖radialStretch 1 c (transverse x)‖ ≤ 1` then `axis_core_iff hc`, `stretch_core_iff hc`; the set equality uses `hcore` forward and `e.symm` backward (`⟨e.symm x, (hcore _).mp (by simpa using hx), e.apply_symm_apply x⟩`). The interior of the core is moved (the file's docstring says so); only setwise preservation is contracted.

**Pointwise fixing of `attaching`:** `split.injective` + `Prod.ext`; the axis component by `radialStretch_of_le_norm` with `|x 0| = 1` and `field_simp; ring`; the transverse component by `radialStretch_of_norm_le` with `‖transverse x‖ ≤ 1`.

**`MapsTo e expanded expanded`:** `axis_expanded hc.le hc1`, `stretch_expanded hc.le hc1` (needs `c ≤ 1`, guaranteed by `c ≤ 1/2`).

**Straightened front (`CollarGermTransport.lean`).** Unpacks `hfg` to `A, hA, hAE, hAU, hag`; applies `exists_collar_compression A hA`; sets `hU := fun x hx => hAU (hcollar hx)`; the equality on every `x : collar` and parameter `p` is `hag p ⟨e x.val, hcollar x.property⟩`, which is literally `f.eval (p, ⟨e x, _⟩) = g.eval ((p,0), ⟨e x, _⟩)` (both sides reduce by `pullOpen_eval := rfl` and `along`/`front` unfolding). Original `f`, `g` and parameter spaces are untouched; only the spatial source is reparametrised by `e`.

**Restoration.** `V := imageOpen e N` (open by `e.isOpenMap`); `handleCore ⊆ V` from `hcore` (`handleCore = e '' handleCore ⊆ e '' N`); `V ≤ expanded` from `hE ∘ hNE`; `H := pullOpen e.symm V N (symm_mapsTo_imageOpen e N) F` is regular by construction; the front identity is `hfront p ⟨e.symm x, _⟩` rewritten with `e.apply_symm_apply`, which yields **exactly the original `f`** on all of `V`; the germ witness is `B := imageOpen e A` for the model witness `A` (`attaching ⊆ B` uses `hfix` pointwise, `B ≤ V` from `A ≤ N`, `B ≤ U` from `hU ∘ hAcollar`), with `heq p ⟨y, hy⟩` rewritten by `e.symm_apply_apply`. So the output is a common germ with the **original `g`** on an actual open neighbourhood of the whole attaching set, inside the original `U`.

**Hygiene.** `grep -nE 'sorry|admit|axiom|unsafe|partial|implemented_by|native_decide|extern|opaque'` over the three sources: no hits (only `set_option autoImplicit false`). No `run_cmd`/`#eval`/`initialize`/`macro`/`elab`/`syntax`. Imports: `LashofHandleContract`, `RadialCompression`, `Mathlib.Topology.Homeomorph.Lemmas` only.

**Remark for consumers (not a defect):** `e` is a global homeomorphism of `E⁴`, not compactly supported and not the identity near infinity (asymptotically it scales `x₀` by `≈ 2c/(1+c)` and the transverse part by `≈ c`), and it fixes `attaching` pointwise but not a neighbourhood of it. The contract and the proposed next consumer (`NOTES.md` §5) use only the four proved controls plus `e.symm`, so this is adequate; a step that needed "fixed outside a compact set" would require a cutoff variant.

## 5. Kernel evidence

`coord/milestones/CX-101-SPATIAL/20261018T035556Z/verification.json` (sha256 `662572bc588e21b4f75f9c6ca3657143eb89e1e21a8d46baccb387af4a8ed144`, equal to `AUTHOR_CHECK.json.receipt_sha256`):

- `status`: `AUTHOR_KERNEL_PASS_PENDING_PEER`; `peer_review_complete: false`; `full_original_theorem_proved: false` (honest).
- `tool_version`: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`; `tool_sha256` `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf` — both reproduced locally for `toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.
- Three `runs`, each `exit_code: 0`, `diagnostics: ""`, command `lean -DautoImplicit=false -DmaxHeartbeats=8000000 --root=<codex>/research/git_codex/collar_germ_compression <file> -o <codex>/.lake/collaboration/CX-101-SPATIAL/20261018T035556Z/objects/<Module>.olean`. The three `*.txt` compile logs in the milestone are empty (zero diagnostics).
- `all_owned_count: 55`, `axiom_audit_exit: 0`, `allowed_axioms: [propext, Classical.choice, Quot.sound]`.
- Source sha256 values equal `git show c54011de:<path> | shasum -a 256` for all three files (§ header).
- `target_object_hashes`: `SourceOpenTransport.olean` `ce559b63c70785cb3a737004d296d78874a05cea1c78817bf9a5c7546f9a0b97`, `CollarGermCompression.olean` `cc8813519e8d3f09374485bc219347b05637043bc80a225d0e8139810c457e85`, `CollarGermTransport.olean` `01bd995ed82a9a9865d8240005a0f1325fa5e231cf0f9c099050f54e05b83ab3`; the files exist in the Codex worktree (mtime 11:55–11:56 +0800) and their hashes match.
- `source_commit_at_start/end`: `9d59f30a` — the gate ran on the working tree before `16a5af57` was committed; the committed blobs are byte-identical to the gated sources, so the binding is sound.

`axioms.txt`: 6382 `LOAD` lines (identical to `actual-loader.json`) and exactly **55 `DECL` lines**; parsing every DECL axiom list gives only subsets of `{propext, Classical.choice, Quot.sound}` (several are `[propext]` or `[Quot.sound]` alone). Per module: `CollarGermCompression` 40, `SourceOpenTransport` 9, `CollarGermTransport` 6 (the last includes the auto-generated `LashofSourceTransport.pullOpen.congr_simp`). The audit module `SpatialCompressionAudit.lean` (renamed from `AllOwned.lean`, blob unchanged) iterates `env.constants` with `setExporting false`, rejects `isAxiom`/`isUnsafe`/`isPartial`/`implemented_by`, and throws on any axiom outside the allowed list; `sorryAx` would therefore fail it. The earlier `CX-101-SOURCE-TRANSPORT/20261018T035239Z` receipt (SourceOpenTransport alone, all 9, same object hash `ce559b63…`) is consistent historical evidence.

**LEAN_PATH / dependency provenance.** The receipt does not record `LEAN_PATH` explicitly; I reconstructed the root set from the 6382 loader entries. Roots: the pinned toolchain `lib/lean` (2380 modules); `stable435/formal/.lake/packages/{mathlib (3583), aesop, batteries, importGraph, Qq, plausible, proofwidgets, LeanSearchClient}`; `stable435/differential-geometry/.lake/build/lib/lean` (129); `stable435/formal/.lake/build/lib/lean` (3 Poincare4D modules: `BasicTopology`, `Microbundle.ParametricOpenEmbedding`, `Lashof.LashofHandleContract`); and the candidate's own fresh objects directory (3). **No** object from the Claude worktree, from `research/` development caches, or from any provisional package is loaded. Caveats, disclosed by the receipt itself (`dependency_cache_hash_lock: "Not provided…"`): the legacy caches live in git-ignored, user-writable `.lake` directories of the preservation checkout, and the Poincare4D cache (333 of 860 oleans, including `LashofHandleContract.olean`) was rebuilt by a standard lake build at 10:28–10:30 +0800 on the gate day (lake trace: input `stable435/formal/…/LashofHandleContract.lean` from the main checkout, `-DautoImplicit=false`, Lean 4.35.0). I therefore did not rely on mtimes: the `#print` outputs of every imported definition used (§2) were taken from the loaded `.olean` files and agree with the Git-tracked source. `stable435/differential-geometry` is not tracked in this repository at all (`git ls-tree c54011de stable435/` shows only `formal` and `staging.json`); the reference source's provenance is hash-only (`c095183c…`, equal to the top-level `differential-geometry/` copy; olean mtime Oct 16 13:06).

## 6. Reproduction

Scratch directory `/private/tmp/claude-502/-Users-zeng--codex--chatgpt-projects-g-p-6ad1415d97d4819196422fe58fd19182/28dff9d2-837e-4a05-bbae-7d2de667d629/scratchpad/review-cx101s/` with `src/` (the three files extracted from the `c54011de` blobs) and an initially **empty** `obj/`. `LEAN_PATH = <scratch>/obj : <the eleven recorded legacy roots in loader order>` (the Codex objects directory excluded). Pinned binary `toolchains/lean-4.35.0-darwin_aarch64/bin/lean`, flags `-DautoImplicit=false -DmaxHeartbeats=8000000 --root=<scratch>/src`.

| module | exit | diagnostics | wall time | fresh olean sha256 | equals receipt |
|---|---|---|---|---|---|
| `SourceOpenTransport` | 0 | none | 4.26 s | `ce559b63c70785cb3a737004d296d78874a05cea1c78817bf9a5c7546f9a0b97` | yes |
| `CollarGermCompression` | 0 | none | 3.56 s | `cc8813519e8d3f09374485bc219347b05637043bc80a225d0e8139810c457e85` | yes |
| `CollarGermTransport` | 0 | none | 2.16 s | `01bd995ed82a9a9865d8240005a0f1325fa5e231cf0f9c099050f54e05b83ab3` | yes |

`#print axioms` via `lean --stdin` (importing `CollarGermTransport` from the scratch objects), exact output:

```
'LashofCollarCompression.exists_collar_compression' depends on axioms: [propext, Classical.choice, Quot.sound]
'LashofCollarGermTransport.exists_straightened_front' depends on axioms: [propext, Classical.choice, Quot.sound]
'LashofCollarGermTransport.restore_handle_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
'LashofSourceTransport.pullOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LashofSourceTransport.precomposeOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Re-running the author's `SpatialCompressionAudit.lean` (read in full; it only prints and throws) against the scratch objects: exit 0, 6382 `LOAD` + 55 `DECL` lines; `diff` of the sorted DECL lines against the committed `axioms.txt`: **identical**; the LOAD lines differ only in the three target paths (Codex objects dir → my scratch dir). No prerequisite olean was missing and none was built.

Nonvacuity witness file (§3) compiled against the same objects: exit 0.

## 7. Semantics and remaining gap

**Place in Lashof's Theorem B route (Aarhus 1970, pp. 312–315; local transcription lines ≈ 948–1040).** The Lemma on p. 312 reduces B to the handle `M = D^p × D^{n−p}` with attaching set `X = ∂D^p × D^{n−p}` (here `p = 1, n = 4`: `attaching = {|x₀| = 1, ‖t‖ ≤ 1}`), and p. 313 states the obligation: given regular `f` on `M` and `g` on a neighbourhood `U` of `X` "agreeing on a neighbourhood of `X`", extend `f` over a neighbourhood of `M` agreeing with `g` near `X`. From there the paper works with **fixed model neighbourhoods** (`V`, `V₁`, and on p. 315 `V₂ = (3/2 D^p − 1/8 D^p) × 5/4 D^{n−p}`, "we may assume that `h_t` was originally defined on a slightly larger neighbourhood `V₂ ⊇ V`"). The formal input `AgreeNear attaching f.eval (g.along (front k))` only supplies an arbitrary, possibly very thin open `A ⊇ attaching`. The three theorems close precisely this gap for the Euclidean index-one model: an explicit ambient homeomorphism fixing `X` pointwise and preserving the core setwise carries the whole model `collar` into `A` (`exists_collar_compression`, with `e '' collar ⊆ A` exactly as `NOTES.md` §3 requested); pulling `f`, `g` back along it gives **true regular families that agree on all of the fixed collar for all parameters** (`exists_straightened_front`); and any extension later produced in model coordinates is carried back by `e⁻¹` with the original `f` on the whole front and an actual common germ with the original `g`, on an open `V = e(N) ⊇ handleCore` inside `expanded` (`restore_handle_extension`). This is the contract's "common-germ compression and restoration" and matches the handoff's description; nothing stronger is claimed in the files.

**What remains for CX-101 (`LashofHandleContract.CubicalIndexOneHandleInput`).** Everything on pp. 313–317 after this reduction, in model coordinates, plus the final composition:

1. **Model extension producer** (the heart): from `f' : RegularFamily (Cube k) expanded E⁴` and `g' : RegularFamily (Cube k × I) collar E⁴` with `f'(p,x) = g'((p,0),x)` on all of `collar`, produce `N ⊇ handleCore`, `N ≤ expanded`, regular `F` with `F((p,0),·) = f'` and `AgreeNear attaching F.eval g'.eval` (the germ witness must lie in `collar`, since `restore_handle_extension` types it against `pullOpen e collar U hU g`). This needs: parameter-local factorization `g_t = g_{t₀} ∘ h_t` on a fixed precompact sub-collar (p. 313; the accepted `LocalRegularAmbientFactorization` applied to the pulled-back family on `collar`, as sketched in `NOTES.md` §4 with `C = closure W₀`); good position / `J` / vertical squeeze `q` (pp. 315–316, "this is where we need p < n") and the normalized sample extension — CX-001 is author-verified only and rests on unaccepted TwoStage/Seam/initial-patch/time-pasting prerequisites.
2. **Finite parameter assembly** (pp. 313–314): uniform subdivision of `I^k` into cubes small enough for the local factorization, little-cube-by-little-cube extension with the previously prescribed incoming faces (whose union must be identified with a front disk, "see Phillips" — the contract's GAP-KAN), compatible shared-face values and total regularity of the glued family. Note the compression `e` depends on the current germ witness `A`; after a stage shrinks the germ, the subdivision/cover must be re-justified or a controlled invariant maintained (`NOTES.md` §6).
3. **Final composition** `exists_straightened_front` → (1) → `restore_handle_extension` into the exact `CubicalIndexOneHandleInput` type for every `k`, `U`, `f`, `g` (its `U ⊆ expanded` and `outerAttaching ⊆ U` hypotheses are not consumed by this bridge; `hVE : V ≤ expanded` is definitionally the required `(V : Set) ⊆ expanded`).

The handoff and contract list the same residue and explicitly disclaim B, S2, Casson standardness, DET and Poincaré. The parameter-local consumer proposed in `NOTES.md` §5 (`exists_parameter_local_germ_handle_extension`) is still only a proposal.

## 8. Requested changes

**Blocking:** none.

**Non-blocking follow-ups (evidence/process; may be done in a metadata commit):**

1. Record the exact `LEAN_PATH` string in `verification.json` (currently only recoverable from `actual-loader.json`), and the path of the gate driver whose `driver_sha256_at_start` (`cc8c1451…`) is cited — no committed file at `c54011de` can be matched to that hash.
2. Record the sha256 of the reference `DifferentialGeometry/Topology/ClosedBall/RadialCompression.lean` (`c095183c15fc87bc80085c76d49706ea7090f723fcbb2c8177c59c91886c4500`) in the receipt or `AUTHOR_CHECK.json`, since `stable435/differential-geometry` is not Git-tracked in this repository.
3. `AUTHOR_CHECK.json` still has `"source_commit": null`; the handoff binds `16a5af57`/`c54011de`, but the JSON should be updated for machine readers.
4. Project-level, not specific to this task: the legacy `.lake` caches under the preservation checkout are user-writable and were rebuilt on the gate day; a dependency hash lock (as the receipt itself notes is missing) would let future reviews skip the manual `#print` cross-check performed here.
5. Add one sentence to the `CollarGermCompression.lean` module docstring stating that `e` is not compactly supported and fixes `attaching` only pointwise, so downstream designers do not assume otherwise.
