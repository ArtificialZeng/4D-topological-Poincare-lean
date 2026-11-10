# H10 phase 1 — proposed proof DAG, no proofs authorized

The three proposition definitions in `source/` are frozen statements only. All producer names below refer to existing read-only code; arrows are planned Lean dependencies. The accepted C′ object is not an import. Step 3 remains an explicit hypothesis. The full-handle item (b) is DESIGN-OPEN; no arrow silently supplies it.

```mermaid
graph TD
  S3[Explicit idealStepThreeTarget hypothesis] --> A[a: idealCompactAssemblyTarget]
  AS[Proved idealAssembly_holds] --> A
  CORE[Proved core/stages/disks/holes bounds] --> R[c1: idealAmbientRelationTarget]
  LAWS[Existing three quotient fibre laws] --> R
  R --> C[c2: idealAmbientLocalizationTarget]
  A --> C
  EX[Proved Step 1 / disk quotient / hole quotient existence] --> C
  CQ[Proved CompactQuotient tools] --> C
  LOC[Proved Localization.glue_homeomorph] --> C
  C -. annular chart and marked gluing missing .-> B[b: full-handle alpha endpoint DESIGN-OPEN]
  CELL[Literal type III cell and collar data MISSING] -.-> B
  AD[3D/root end adapter TARGETS ONLY] -. 4D heightwise bridge missing .-> B
  B -. actual design and gaps identification missing .-> ACT[Actual H to CH/gaps+ theorem]
```

## A. Compact-core corollary (a)

Frozen: [`idealCompactAssemblyTarget`](source/IdealCompactAssemblyTarget.lean), module `IdealCompactAssemblyTarget`.

Inputs to consume:

1. The explicit `idealStepThreeTarget` assumption, with its exact family, separation and quotient quantifiers ([IdealStepThreeTarget.lean:80–87](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealStepThreeTarget.lean:80)).
2. Existing `Poincare4D.IdealDesign.idealAssembly_holds` ([IdealAssembly.lean:71](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealAssembly.lean:71)).

Planned operation: specialize Step 3 to the same `P, θ, π, α₂`, producing exactly its `hstar`; apply the existing assembly with the same `α₃, A, m`. Preserve **both** conclusions, including approximation of `α₃`. No new quotient construction, approximation estimate or geometric lemma is required.

Estimated proof: **15–40 Lean lines**, one module, low elaboration risk. A later exact-type audit should pin both imported targets and check actual consumption of `idealAssembly_holds` and the Step 3 parameter. No such proof or audit theorem is supplied in phase 1.

## R. Relation and compact support (c1)

Frozen: [`idealAmbientRelationTarget`](source/IdealAmbientRelationTarget.lean), module `IdealAmbientRelationTarget`.

This node does **not** need Step 3, M, a full-handle chart, or a new geometric smallness estimate.

### R1. Generator support and equivalence closure

Consume:

- `idealCore_holds`, `isCompact_coreK`, `isOpen_coreU` and the subset/frontier clauses ([IdealStepTwo.lean:340–349](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwo.lean:340), [IdealStepTwoTarget.lean:70–79](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwoTarget.lean:70)).
- The Wh generator implies membership in stage 0; all such stages are in `coreU`.
- The disk and hole generators are supported in `coreU` under the stated disk-family and nonempty-path hypotheses.
- Induction on Mathlib `Relation.EqvGen` to show that a chain starting outside `coreU` remains at its initial point. Hence any nontrivial equivalence class is entirely inside `coreU`.

Estimate: **60–140 lines**. The singleton diagonal must be treated separately; do not claim that every class, including exterior singletons, lies in `coreU`.

### R2. Fibre relation of the core composite

Consume the literal fibre laws in:

- [IdealStepOneTarget.lean:49–51](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_one/source/IdealStepOneTarget.lean:49);
- [IdealStepTwoTarget.lean:62–67](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwoTarget.lean:62);
- [IdealHolesTarget.lean:48–52](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealHolesTarget.lean:48).

Forward direction: unfold equality through `α₃`, then `α₂`; choose representatives in the appropriate disk/hole or Step 1 fibre. Show that each intermediate equality is a finite chain of the prescribed generators. Representatives are in `coreK` because the supporting sets lie in `coreU ⊆ coreK`.

Reverse direction: show that the composite is constant on each generator, then on its equivalence closure. R1 ensures any nontrivial chain between points of `coreK` stays in `coreK`, so the subtype map is legitimate. In particular, account for a disk point represented by a Wh hair: do not replace the closure by a one-step disjunction.

Estimate: **150–320 lines**, likely two small auxiliary lemmas for representatives and closure. R1+R2 total **210–460 lines**, one or two proof modules. The target deliberately does not assume the fibre comparison it is intended to prove.

## C. Whole Ambient localization (c2)

Frozen: [`idealAmbientLocalizationTarget`](source/IdealAmbientLocalizationTarget.lean), module `IdealAmbientLocalizationTarget`.

This completes the **Ambient α-minus model**, not the full standard handle. Proposed subnodes:

### C1. A closed compact relation on the core and a genuine global quotient

Use the existing existence suppliers:

- `idealStepOne_holds` ([IdealStepOne.lean:112](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_one/source/IdealStepOne.lean:112));
- `exists_diskQuotient` ([IdealStepTwo.lean:196](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwo.lean:196));
- `idealHoles_holds`, hole quotient existence ([IdealHolesTarget.lean:65–71](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealHolesTarget.lean:65)).

The continuous core composite into a metric compact quotient, together with R2, gives the closed restricted relation. R1 gives the diagonal outside the compact support. Start from the canonical topological `Quot` of the generators, not a new space chosen to be homeomorphic to Ambient by definition.

New work: prove that this global quotient is Hausdorff, locally compact and metrizable, and that the projection is closed/proper. A possible route generalizes the finite-basis saturated-neighborhood argument in `CompactQuotient.lean`: compact fibres lie in the compact support, and exterior fibres are singletons. A somewhat larger compact frame can provide compact saturated neighborhoods. Only then install a compatible metric on a metric realization.

**Do not apply the compact metric quotient theorem directly to Ambient.** Ambient is noncompact. Also, a closed graph alone is not being cited as a metrizability theorem for an arbitrary noncompact quotient. The compact-support and quotient-topology arguments are necessary.

Estimate: **300–700 lines**, potentially 2–3 modules. This is the largest new purely topological part of (c2), and the uncertainty is real: inspect the available perfect-map/quotient metrization API after statement review.

### C2. Compare the core restriction of each quotient with the existing composite

For every metric `q` with `IsAmbientMinusQuotient`, use R2 to identify `q|coreK` with `α₃α₂α₁` by the compact quotient universal property. Both maps have the same fibres. Apply `compactQuotient_holds` factorization in both directions to obtain a homeomorphism between their compact images; no homeomorphism of the ambient source spaces is assumed.

Transfer (a), including relative agreement on `A ∩ coreK` and the artificial collar. For the requested fixed set, use the union of that closed relative set with `coreK \ coreU`. The latter misses a stage, disks and holes by the existing core/hole bounds. This is exactly the relative clause needed for gluing.

Estimate: **130–280 lines**. Watch subtype coercions and the different target metrics; compact uniform continuity transfers the error estimate.

### C3. Extend approximants and pass from constants to majorants

Consume:

- `SupportedIn` and `glue_homeomorph` ([Localization.lean:29–47](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/Localization.lean:29));
- the proof pattern of `nearHomeomorphism_of_nearHomeomorphismRel_subtype` ([Localization.lean:146–178](/Users/zeng/Lean4D-worktrees/claude/research/git_claude/shrinking/Localization.lean:146)).

Support/saturation/closedness must be **produced from C1 and R1**, not added as hypotheses to the final target. Glue the compact approximant by the given quotient outside the compact core. It agrees with the quotient on `A` and everywhere off `coreU`. For an arbitrary positive continuous source majorant `η`, choose a positive minimum on `coreK`; outside the core the error is zero. Thus a compact uniform estimate gives the requested majorant estimate without a new global shrinking theorem.

The canonical quotient is homeomorphic to every genuine quotient with the same fibres; use its quotient topology to transfer the chosen homeomorphism to the canonical `AmbientMinusQuotient` and preserve the exterior formula. This supplies the canonical homeomorphism clause, not just a metric-space existence statement.

Estimate: **150–300 lines**, 1–2 modules. C1–C3 total **580–1280 lines**, with metrizability and subtype/metric transfer the main risks. Split before raising the 240-second/8-GiB caps. These are planning ranges, not evidence of proved results.

## B. Full-handle endpoint (b), not frozen

No formal producer or target is claimed. The following selection and geometry precede a sound statement:

1. **Literal handle/collar/cell definitions.** Choose the standard open handle pair, its marked attaching collar and the actual type III product cell. `Ambient` and `coreK` cannot be substituted for them.
2. **A four-dimensional annular chart and design comparison.** Match the literal indexed tubes, the heightwise relations, the padded endpoint convention, disks and holes. The adapter under review supplies the special one-tree 3D/root end quotient, not this map and not arbitrary branch-dependent `S(Q)`.
3. **Completion across the collar and central cell.** Show the localized α-minus maps preserve the overlap data, then produce the residual single-flat-cell quotient with the correct cell and relative set. The generic `nearHomeomorphismRel_of_single_flatFourCell` is available only after these facts, and in a compact neighborhood in its current formulation. It is not permission to assume a cell-shaped residual fibre.
4. **Actual α identification for the ultimate application.** Identify the full ideal quotient and its collar with `CH/{gaps⁺}` constructed from the actual design. An end-quotient homeomorphism does not do this. The β side, framing/model comparison and reembedding remain separate.

Once explicit geometry is fixed, the single-flat-cell/localization/composition bookkeeping could plausibly be **150–400 lines**, but this does not estimate the missing chart/overlap/actual-design geometry. That work has **no defensible line estimate before its statement is fixed**; it is the design-open node, not a theorem assumed in a record. The phase-1 reviewer/lead must settle it before any claim that (c2) closes Theorem 8.1.

## Proof-start boundary

All three statements should be reviewed before any producer is written. The first review should resolve:

1. The exact generated relation and its agreement with the three successive quotient maps; no omitted hairs or unintended amalgamation.
2. Quotient topology, properness/metric existence, arbitrary majorants and the relative collar in (c2).
3. Whether to accept the explicit (b) fallback or specify the missing marked handle/cell/annular geometry first.

This packet ends here. It does not implement any of R1–C3, the corollary proof A, or the full-handle operations.
