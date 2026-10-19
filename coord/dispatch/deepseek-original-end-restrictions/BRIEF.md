# DS-081: original all-cell adjunction boundary restrictions

Owner: external DeepSeek CLI in deepseek-4. Writable mathematical scope ONLY:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-081-original-adjunction-end-restrictions/`.
No DS080/Codex mathematical edits, Engine changes, new workers, Git staging/commits, or broad project reading. Root handles commits from a truthful READY manifest. This packet prewrites no Lean source.

## Dependencies and bounded reading

Import `OriginalAllCellAdjunction`, namespace `Poincare4D.ActualAllStrataPairPasting`. Read that DS080 source and its exact final producer once. Actual successful source SHA256 is `cf6b85972b372a5a14916998376f112f89688b79f83941166ff68d0b4d865b89`; formal DS080 proof commit is `2b16db2245ba56f4d2bca2c5878050608ee7bd46`. Its objects are already in the supplied environment. Also inherited: actual all-pasting `f1f93b5474998d1478bea647724b62e8dd160e76`, original-end preservation `2c63c2b6a4bc014341fab1ed8bb574c992e9e868`.

Endpoint definitions are in `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/proper_recognition/round3/StandardCappedCylinder.lean:18`: original `bottom U x=⟨(x,0),...⟩`, original `top U x=⟨(x.val,1),...⟩`. Source: Freedman (1982), §10 proper Morse/handle construction; this task is the exact boundary-relative consumer of the already proved finite original-cell crossing. It is not Whitney cancellation or a proper product.

## CP1: literal original trace spaces and actual restrictions

For the SAME `A : JointRoundings F c ρ` produced by DS080, define:

```lean
def originalBottomTrace (A : JointRoundings F c ρ)
    (z : A.cut.adjunction) : Prop :=
  (∃ x : A.cut.lowerSet,
    x.val ∈ Set.range (ProperCobordism.bottom (U : Set P)) ∧
    z = A.cut.lowerCopy x) ∨
  (∃ q : A.cut.cells,
    A.cut.allCellMap q ∈ Set.range (ProperCobordism.bottom (U : Set P)) ∧
    z = A.cut.cellCopy q)
```

Define top trace with the original top. Retain every original interior, bottom and top cell. Construct genuine homeomorphisms:

```lean
{z : A.cut.adjunction // originalBottomTrace A z} ≃ₜ
{w : ProperCobordism.CappedCylinder (U : Set P) //
  g w ≤ c + A.b/4 ∧
  w ∈ Set.range (ProperCobordism.bottom (U : Set P))}
```

and the top analogue, from the actual DS080 comparison and its two trace iff statements. Nested subtypes may be intermediate, but provide the actual homeomorphism to the displayed conjunct subtype. Keep both inverse laws, continuity, and actual map values. Helpers may accept a proved Φ and trace iff, but the FINAL producer must internally produce them, not assume them.

## CP2: actual original f₀/f₁ sublevels

Strengthen the targets to `{x : P // f₀ x ≤ c+A.b/4}` and `{x : U // f₁ x ≤ c+A.b/4}` using the ORIGINAL hbottom/htop identities already in DS080. Do not assume endpoint embeddings or additional inverse maps. Existing generic Mathlib APIs suffice: prove embedding of actual bottom/top by `IsEmbedding.of_comp_iff` with outer `Subtype.val`; bottom composition reduces to `x ↦ (x,0)` (`isEmbedding_prodMkLeft`), top to original U inclusion followed by `x ↦ (x,1)`. Then use `.toHomeomorph` onto the actual range and `.subtype`. An explicit continuous first-coordinate inverse on each end range is also legitimate. No specialized named endpoint homeomorphism was found in the bounded search; do not spend a turn only searching names. Handle U=∅ correctly.

Required forward point formulas, for the SAME DS080 Φ:

```lean
ProperCobordism.bottom (U : Set P) ((eB z).val) = (Φ z.val).val
ProperCobordism.top (U : Set P) ((eT z).val) = (Φ z.val).val
```

Also give inverse formulas expressing `Φ ((eB.symm x).val)` as literal original `bottom U x.val`, and top likewise. Retain DS080 lower-copy and cell-copy point formulas for source witnesses on each end. These identify actual boundary sublevel maps, not just unlabelled homeomorphism existence.

If CP2 genuinely blocks after concrete Lean attempts, preserve CP1 as a compiled partial checkpoint with the exact failed API/type. Do not label a W-end-intersection target as an f₀/f₁ target.

## CP3: both maps from ONE selected actual A

Use EXACT DS080 assumptions: F, hends, c, hc, η, hη, hg, hsub, hbottom, htop and existing IsManifold Euclidean4 P/T2P. Invoke `exists_originalAdjunction_upper_comparison` ONCE and produce:

```lean
∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ η ∧
  ∃ A : JointRoundings F c ρ,
  ∃ E : W ≃ₜ W,
  ∃ Φ : A.cut.adjunction ≃ₜ ({w : W | g w ≤ c+A.b/4} : Set W),
  ∃ eB : {z : A.cut.adjunction // originalBottomTrace A z} ≃ₜ
    {x : P // f₀ x ≤ c+A.b/4},
  ∃ eT : {z : A.cut.adjunction // originalTopTrace A z} ≃ₜ
    {x : U // f₁ x ≤ c+A.b/4},
  -- exact forward/inverse point formulas and both lower/cell trace formulas
  ...
```

Here W is the literal existing `CappedCylinder (U : Set P)`, not a replacement manifold. Write out the final property rather than introducing an uninformative opaque Prop. The actual final theorem must not take Φ, trace preservation, desired homeomorphisms, flow, or desired product as inputs. Do not separately produce A for each endpoint.

No lower-cut fixing claim is authorized. Specifically ambient E fixes g≤c-A.b, but the pasted pair still has a distinct collar-depth gap; Codex owns that proof. Do not infer this from end preservation or from outside-regions identity.

## Execution, acceptance and immediate checkpoint

Write real Lean immediately after the bounded read. New scope contains ONLY inherited `environment.json` and `compile.py`. Create its `objects/` directory before compiling. Use `python3 compile.py OriginalAdjunctionEndRestrictions` (module names, no .lean suffix). Never rebuild predecessors. The two absent inherited optional prefixes from the actually successful DS080 environment are recorded in packet preseed-check.json and retained; main dependency olean exists.

Create first checkpoint READY no later than step 24. Final mathematical source + Audit + READY must precede REPORT. The helper writes build logs as `.txt` because repository-global `.log` is ignored; manifest log_path/log_sha256 must use the actual `.txt` file, and files must be trackable. DS080 already proved both source end traces: CONSUME them rather than reprove.

40 CLI-step budget: reserve LAST 8 for saved mathematical source and owned Audit ACTUALLY passing and `READY_FOR_COMMIT.json`. At the FIRST substantive compiled checkpoint, create READY immediately, before any report, then update hashes/receipts after further successes. Do not hit a step limit after narrative and before manifest. Official Lean 4.35.0, zero warnings, no sorry/admit/custom axioms; audit all private/generated owned declarations transitively against only propext/Classical.choice/Quot.sound. Print exact final type.

Reuse the DS080 READY schema: source_files exact repo-relative file→SHA256; files restricted to this scope including source/Audit/REPORT/environment/compile/actual build receipts+logs; build actual saved-main command/cwd/exit_code/finished_at/log_path/log_sha256/inherited_commits; next_step precise CP1/2/3 status. Include actual Audit receipt/outcome. Never fabricate success/hash/commit. Preserve failed logs. No worker Git index operations; root performs administrative commits. No other directory writes.
