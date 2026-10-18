# Native reference flags: bounded independent diagnosis

**Verdict: the frozen 277-reference batch correctly remains `SOURCE_COMPILE_PASS / STRICT_SAFETY_FAIL`. Its ten flags are generated executable-recursion companions, not newly discovered mathematical axioms. There is no demonstrated proof hole in these observations. No rule, audit, old receipt or acceptance state was changed.**

This is a Codex nonauthor diagnosis, not independent approval of all 277 reference proofs or a new centered-target compile. Only this new review directory was written.

## Frozen evidence and exact facts

The reviewed batch is `research/git_codex/ds006_inherited_rebuild/`:

- FINAL SHA256 `572a9eae38ffd51c1b42d1a8df59b30c02b46e1994b6819ef6b16085a75ff71e`.
- Combined verification SHA256 `66b8ad6c6f65731a1e6032781d4f1c994141c4618d5939d532033b905105bbc4`.
- Its reported 277 original-source compiles all exited zero with no diagnostics. The complete diagnostic inventories 24,571 stored declaration instances, 24,546 unique names, 25 duplicate instances and ten strict safety rejections. All reported axiom sets are within `propext`, `Classical.choice`, `Quot.sound`. These remain the author's complete-batch build/audit results; I read the records and performed the additional bounded inspections below.

`Mathlib.Algebra.Homology.HomologicalComplex` has exact source SHA256 `60b251568c352476f0a89f850c9b05d08a3759b4790256c71b26bbed2d92c5d4` and fresh main-object SHA256 `4b5086c136c2ceb5dc975e918c967402360cc519c3993172fa9020eb24addcfe`. `mkHomAux` at original source lines 835–840 is ordinary structural recursion on `Nat`; it is not authored as `partial`, `unsafe`, an axiom or `implemented_by`. The corresponding cochain definition is at 1030–1035. The Homotopy and DG Subdivision sources likewise use decreasing natural recursion (snapshots captured).

The ten rejected companions are the `_unsafe_rec` versions of:

- `ChainComplex.mkHomAux`, `ChainComplex.mkAux`, `CochainComplex.mkHomAux`, `CochainComplex.mkAux`;
- `Homotopy.mkCoinductiveAux₁`, `Homotopy.mkInductiveAux₁`;
- `DifferentialGeometry.Topology.SingularPair.AffChain.barycentricSubdivision`, `iteratedBarycentricSubdivision`, `subdivisionHomotopyMap`, and `DifferentialGeometry.Topology.SingularPair.iteratedBarycentricSubdivisionMap`.

All ten are `isPartial=true`, `isUnsafe=false`, `isAxiom=false`, `implemented_by=none`. The two `mkAux` companions have no axiom dependencies; the two `mkHomAux` companions use only `propext`; the remaining six use only the standard three. My independent read-only native query reproduces these flags. It also finds each corresponding **original mathematical definition safe, nonpartial, nonaxiomatic and without an `implemented_by` attribute**. `ChainComplex.mkHomAux`'s actual kernel body refers to `Nat.brecOn` and its auxiliary function, not its executable companion.

## Why the flags differ from an axiom/proof failure

The pinned official tool is Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` (tool hash/version recorded in `TOOL.json`). Its bundled source explicitly explains and implements this separation:

1. `Lean/Compiler/Old.lean:44–48` documents the generated `_unsafe_rec` implementation name for a regular recursive definition.
2. `Lean/Elab/PreDefinition/Structural/Main.lean:191–198` first adds the nonrecursive, recursor-based mathematical definition and then generates executable recursion. `PreDefinition/Basic.lean:280–295` marks that generated companion `DefinitionSafety.partial`.
3. `Lean/Declaration.lean:116–117,453–466` defines `.safe`, `.unsafe` and `.partial` separately. Thus partial true with unsafe false is intentional, not contradictory metadata.
4. `Lean/Compiler/LCNF/ToDecl.lean:19–27` selects the executable companion for code generation. This selection does not require an `implemented_by` attribute, so `implemented_by=none` does not mean the runtime ignores the companion.
5. `Lean/Util/CollectAxioms.lean:37–67` examines kernel types/bodies or their exported axiom summaries. It is an **axiom-dependence** computation, not a proof that all executable code terminates or agrees with its logical counterpart. An allowed axiom set alone is therefore not a blanket safety certificate for arbitrary partial code.

The [exact-version kernel type checker](https://raw.githubusercontent.com/leanprover/lean4/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/kernel/type_checker.cpp), lines 100–107, rejects an unsafe or partial constant in a safe checked declaration. The [kernel environment implementation](https://raw.githubusercontent.com/leanprover/lean4/eb6cafb7290e8bd5f2937522d8d804f58f02bafc/src/kernel/environment.cpp), lines 177–191 and 208–249, checks ordinary theorem bodies in the safe checker and handles partial mutual executable definitions separately. These facts explain the logical barrier; they do not certify arbitrary code-generation behavior. Pinned primary files and hashes are retained under `primary-kernel/`.

I independently exercised that barrier in `KernelBoundary.lean`: an ordinary terminating natural-number recursion has a safe logical definition and an automatically generated partial companion, both with **no axioms**. Its elementary equation is proved by `rfl`. A subsequent attempted safe definition directly using the companion is actually rejected by the official kernel. `kernel-boundary.log` records the expected rejection; its exit 1 is **not** relabeled as a successful strict native gate. Three preliminary diagnostic harness errors are retained under `attempts/`.

## Duplicate generated declarations

The complete batch reports 25 repeated stored names, all with identical `ConstantInfo`, literal raw type and literal raw value. Most are generated `.congr_simp`, `.hcongr_*` or `.eq_1` declarations; exact pairs are captured in `snapshots/`.

This is not itself contradictory redefinition. `Lean/Meta/CongrTheorems.lean:399–442` realizes congruence lemmas under deterministic reserved names. `Lean/Environment.lean:2248–2284` expressly supports compatible theorem realizations in different imported modules, checking matching identity/type/universes; it permits different proof bodies in the theorem case. The batch's literal equality checks are stronger than that particular import compatibility check.

Both counts must remain visible: 24,571 instances were inspected, representing 24,546 unique names. Silently discarding duplicates before inspecting each stored instance would lose audit evidence. Identical duplicate lemmas are not evidence that an arbitrary conflicting body may be accepted, and I made no duplicate-name policy change.

## Existing centered target: actual logical-dependency check

The independent `Probe.lean` inspection reads the existing, frozen centered target object, SHA256 `2728fd2ee718cd9a96dd6d8439c8f582d61b0d07373850ffdb05eb6707f6b388`, while selecting **all 277** new reference main objects first. The actual 6,376-module loader is logged. Every selected rebuilt source/main matches its frozen fresh-pair entry; the three particularly relevant physical objects and all 21 captured source/rule/diagnostic inputs remain unchanged.

For each original theorem I walked kernel type/value constant dependencies, with a visited set and inductive constructors. There were no missing constants:

| Existing theorem | Distinct constants reached | Rebuilt ten partial companions reached | Their ten safe original base names reached | Axioms |
|---|---:|---:|---:|---|
| `exists_centered_puncture_chart` | 43,586 | 0 | 0 | standard three |
| `exists_original_point_omission` | 43,762 | 0 | 0 | standard three |
| `exists_original_neighborhood_omission` | 43,763 | 0 | 0 | standard three |

This distinguishes **module import dependence** from actual theorem-proof dependence. The paths still contain six stock Lean/Init constants with `implemented_by` attributes (the `Lean.Name` constructors, `Nat.repr`, `List.attachWith`, `Array.foldlM`); none is unsafe or partial. They are listed explicitly in `DIAGNOSTIC_RESULTS.json`, not suppressed. This inspection neither audits all stock runtime implementations nor applies a new all-transitive-flags exemption.

Crucially, the target object was **not recompiled**. Inspecting it with a different reference bank is diagnostic evidence, not the next exact-source compile gate or a replacement for the prior pending provenance status.

## Project rule boundary and next action

`docs/GOAL_AND_RULES.md:13` requires original-statement fidelity, genuine compilation, all-target transitive axiom checking and independent review; it allows only the standard three mathematical axioms and bans unproved custom axioms/sorry. `docs/COLLABORATION.md:21` includes private/generated target-owned declarations. The concrete gate is stricter still: `tools/proof_orchestrator/validation.py:682` and `tools/lean_check.py:44` reject any target-owned `isPartial`, unsafe, axiom or `implemented_by` flag.

Consequently the present strict reference audit has **correctly failed its implemented predicate**. Calling this proof unsoundness would conflate that predicate with the narrower mathematical axiom prohibition. Conversely calling the batch strict PASS because the companions are generated would silently change the audited contract. Neither is justified.

Recommended root disposition, without automatic approval:

- Preserve the batch's exact strict FAIL and the complete diagnostic evidence. No reference source, flag or checker needs to be rewritten merely to manufacture a green receipt.
- If root chooses to accept these stock reference implementations under a separately declared reference-library disposition, bind it to the **exact ten names, original source/main families, safe logical counterparts, compiler version and allowed axioms**. A suffix-only or blanket private/generated exemption would be unjustified; new authored mathematical targets retain their existing strict safety gate. This review does not enact such a disposition.
- A switch to the fresh277 bank still requires a **new scoped compile of the affected target/dependency sources** with exact source/loader/object hashes and the unchanged strict target-owned native/axiom audit. The read-only dependency walk above does not substitute for it. Rebuilding the same 277 original sources again solely because these deterministic companions exist will not remove the implementation flags.

Final status of this review: **diagnosis complete; mathematical inconsistency not demonstrated; strict reference FAIL preserved; reference disposition and fresh downstream acceptance pending root.**
