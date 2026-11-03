# Actual original upper pair: source trace and next consumer

Task: `CX-UPPER-PAIR-ORIGINAL-CONSUMER-SPEC-20261104`. Author: internal Codex `handle_cellular_consumer_spec`. This is a report-only source/API investigation, not a new proof or an independent acceptance of the original Freedman theorem. Only these two report files were written. No proof source, environment, compiler, model, or immutable checkpoint was changed, and no Git operation was invoked for this investigation.

## Finding

The genuine completed one-value producer identifies the entire actual all-cell union with the entire original upper sublevel, while fixing the quantitative deep sublevel `g ≤ c − A.b`. It does **not** identify the image of the original lower copy with the literal lower sublevel `g ≤ c − A.b/4`.

The executable next comparison is through their **common deep sublevel**, using an already-proved strong deformation retraction of the literal regular-sublevel inclusion. A lower-preserving homeomorphism or equality of the two lower sets is not a necessary target. The remaining new work is actual same-witness pair bookkeeping and relative-homology comparison, after obtaining the required regularity from genuine original critical-value isolation.

At report completion, root has frozen the new raw `UpperSelectedReadTarget` at `a5c7e4954229899ead4060bcd05afef8bf025bef`, appending `lowerBandRegularity F A` to the unchanged original producer tuple. This records a target, not proof of its supplier. Root is proving the actual upper selected read separately; this report does not duplicate that work.

## Exact completed original producer and its boundary

File `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/controlled_all_strata_attachment/ActualRelativeAllCellAttachment.lean:27`, namespace `Poincare4D.ControlledAllStrataAttachment`:

```lean
exists_actual_relative_all_cell_attachment
  (F : JointFamily U g f₀ f₁ u v N) (hends : RegularEndpoints ...)
  (c : ℝ) (hc : c ∈ allCriticalValues F) (η : ℝ) (hη : 0 < η)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (hsub : ∀ a, IsCompact {x | g x ≤ a})
  (hbottom : ∀ x, g (bottom _ x) = f₀ x)
  (htop : ∀ x, g (top _ x) = f₁ x) :
  ∃ ρ, 0 < ρ ∧ ρ ≤ η ∧ ∃ A : JointRoundings F c ρ,
  ∃ E : W ≃ₜ W,
  ∃ e : (A.cut.lowerSet ∪ range A.cut.allCellMap) ≃ₜ {x | g x ≤ c+A.b/4},
  -- exact forward point formula, both deep-fixing laws, both original ends,
  -- and full a/lowerCopy/cellCopy/trace tuple (source lines 39–59).
```

Here `W` abbreviates the unchanged original `CappedCylinder (U : Set P)` only in this report. Source lines 39–41 state

```lean
(e x).val = E (controlledAllStrataPastingHomeomorph A x).val
g x.val ≤ c-A.b → (e x).val = x.val
g y.val ≤ c-A.b → (e.symm y).val = y.val
```

Lines 47–53 retain the actual original adjunction homeomorphism `a`, its full lower-copy point formula, its deep lower-copy point formula, and its full all-cell formula. The proof constructs `e` as `controlledAllStrataPastingHomeomorph A |>.trans e0` at line 64 and `a` from `A.cut.unionHomeomorph hg.continuous |>.trans e` at line 86. No lower-preserving property is hidden in this composition.

Supporting exact APIs:

| Source | Genuine declaration / content |
|---|---|
| `controlled_all_strata_attachment/ControlledAllPasting.lean:27` | `controlledAllStrataPastingHomeomorph`, full all-cell union to normalized upper carrier |
| same file:50 | `controlledAllStrataPastingHomeomorph_deep_fixed`, threshold exactly `c-A.b` |
| same file:62 | inverse deep-fixing; both original ends at lines 74–94 |
| `actual_joint_deep_transport/ActualDeepUpperTransport.lean:37` | `exists_actual_joint_upper_transport_fixing_deep`, actual ambient `E` and normalized-upper-to-original-upper `e0`; deep threshold exactly `c-A.b` |
| `actual_joint_rounding_contract/ActualJointRoundingContract.lean:31` | `JointRoundings`: `positive`, `small`, same original charts, all actual cut data; `cut_eq : cut.δ = b/4` at line 65 |
| `all_strata_common_cut_attachment/AllStrataAdjunction.lean:57` | `lowerSet = {z | g z ≤ c-T.δ}` |
| same file:64–66 | original `adjunction`, `lowerCopy`, `cellCopy` |
| same file:71,79,87 | `unionHomeomorph`, `_lower`, `_cell`, with literal original point formulas |
| `all_strata_common_cut_attachment/AllStrataCells.lean:58–64` | actual `reparam`; `cellMap = oldMap ∘ reparam`, so original source parameters cannot silently be replaced |
| same file:82 | `cellMap_lower_iff`, actual full first boundary-face law |

All paths in this table are under `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/`.

The shell `(c-A.b, c-A.b/4]` is outside the stated fixed set. Neither end preservation, the exact cell formula, nor the fact that `a` is a whole-space homeomorphism proves that its transported lower is the literal lower. A full-space lower-preserving homeomorphism can impose additional boundary/interior restrictions; no such strengthening is required or asserted here. There is no Lean counterexample claim in this observation.

## Actual original regularity is already obtainable

`JointRoundings` itself has no isolated-band/no-other-critical-value field. Arbitrary `A : JointRoundings F c ρ` therefore cannot simply be declared regular on `[c-A.b,c-A.b/4]`.

The genuine isolation supplier exists in the historical **deepseek** worktree, not deepseek-4:

`/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-064-all-strata-critical-values/AllStrataCriticalValues.lean:39`

```lean
Poincare4D.HCAllStrataCriticalValueContract.common_band_checkpoint
    (F : JointFamily U g f₀ f₁ u v N) : CommonBandCheckpoint F
```

Its contract is defined at `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_hc_next_contract/AllStrataCriticalValueContract.lean:45`:

```lean
RegularEndpoints ... → ∀ c ∈ allCriticalValues F,
  ∃ r : ℝ, 0 < r ∧ Icc (c-r) (c+r) ⊆ Ioo u v ∧
  (∀ x, g x ∈ Icc (c-r) (c+r) → IsCriticalPointAt nativeModel g x → g x = c) ∧
  (∀ x, f₀ x ∈ Icc (c-r) (c+r) → IsCriticalPointAt fourModel f₀ x → f₀ x = c) ∧
  (∀ x, f₁ x ∈ Icc (c-r) (c+r) → IsCriticalPointAt fourModel f₁ x → f₁ x = c)
```

Extraction is `⟨r, hr, hinside, hgiso, hf₀iso, hf₁iso⟩`. `RegularEndpoints` has six right-nested fields in this order: `g@u`, `g@v`, `f₀@u`, `f₀@v`, `f₁@u`, `f₁@v` (contract lines 35–41). Its existence proof is actual finite critical-value separation, including the empty remaining-value set; it does not assume simple or distinct stratum critical points.

Call the unchanged entire-upper producer with `η' = min η (r/2)`. It then returns the **same** witnesses used in that call with `A.b ≤ ρ ≤ η' ≤ r/2`, preserving all its original chart, end, lower, cell, and deep fields. On the closed shell `[c-A.b,c-A.b/4]`, every value lies in the isolating band and is strictly less than `c` because `A.positive`. Each actual critical-point hypothesis would force its value equal to `c`, a contradiction. This yields all three fields of the new `lowerBandRegularity F A` without a new final input.

Existing use/proof pattern: `actual_finite_common_critical_attachments/ordering/AllCommonValueBuffers.lean:34` calls this very supplier; `CommonFiniteGapGeometry.lean:97` derives regularity for its own finite gaps. Those finite-gap indices should not be substituted for the present same-critical-value shell.

## Existing strong inclusion supplier; do not reprove the flow

`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_regular_slab_products/ActualNativeSlabProductsSupplier.lean:22`:

```lean
Poincare4D.ActualNativeRegularSlabProducts.has_actual_native_regular_slab_product
  U g f₀ f₁ hg hsub hbottom htop a b hab hreg hBreg hTreg :
  HasNativeRegularSlabProduct U g a b
```

All fields/flows/products are supplied from the unchanged original functions and compact sublevels. The last three arguments are precisely all-three-stratum regularity of `Icc a b`.

`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_native_stage_inclusion_pi1/ActualRegularSublevelDeformation.lean:43`:

```lean
Poincare4D.ActualNativeStageInclusionPi1.exists_strong_sublevel_retraction_of_actual_product
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (hab : a < b)
  (hproduct : HasNativeRegularSlabProduct U g a b) :
  Nonempty (StrongSublevelRetraction g a b hab.le)
```

Its true variable-time flow has `τ(x)=max 0 (g x-a)` (line 49), actual final level (53–65), whole-homotopy confinement (75–89), and fixes **every** lower point (90–94).

`ActualRegularSublevelPi1.lean:20` exposes

```lean
StrongSublevelRetraction.toHomotopyEquiv (S : StrongSublevelRetraction g a b hab) :
  SublevelSpace g a ≃ₕ SublevelSpace g b
```

Its forward map is definitionally `sublevelInclusion hab`, the **literal** inclusion from `ActualRegularSublevelDeformation.lean:25`. This supplies homology in every degree, not merely the already-written π₁ corollary. The wrapper requiring `OriginalMorseData` at line 98 is unnecessary: use the direct product-taking theorem above with the actual original supplier.

Current integral APIs are genuine cached `External/CanonicalTopology` integral singular homology, not an implicit substitution of an older `SingularPair` theory:

* `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/External/CanonicalTopology/Topology/Homology/Homotopy.lean:19`: `integralSingularHomologyHomotopyEquiv n e`, with forward map definitionally `integralSingularHomologyMap n e.toFun`.
* The same directory's `RelativeComparison.lean:10`: `integralRelativeHomologyMap_bijective_of_absolute_and_subspace f hf habs hsub n`. It takes true bijectivity in every degree of the ambient map and its actual `singularPairRestriction`, and proves bijectivity of the actual relative map by the short-exact-chain-sequence comparison. The ambient map below is literal identity.

## One executable next hard raw consumer

Suggested contract: `CX-ORIGINAL-COMMON-DEEP-RELATIVE-COMPARISON`. This is a proposed exact DAG, not a compiled theorem in this report.

For the **same** actual returned `A,E,e,a`, put `d=c-A.b`, `l=c-A.b/4`, `t=c+A.b/4`, `X={g≤t}`. Within `X`, let `D={g≤d}`, `L={g≤l}`, and `B=range (a ∘ A.cut.lowerCopy)`. The final original theorem must retain the entire existing producer tuple and supply, for every `n : ℕ`, bijectivity of the two actual identity pair maps

```text
integralRelativeHomology n X D → integralRelativeHomology n X L
integralRelativeHomology n X D → integralRelativeHomology n X B.
```

1. Supply `lowerBandRegularity F A` internally by original isolation and the small-η call above. Root's current strengthened raw is designed to retain exactly this certificate on the same witness.
2. Apply the genuine regular-slab supplier on `[d,l]`, then the existing SDR theorem and its literal-inclusion homotopy equivalence. Obtain actual integral homology bijectivity of `D ↪ L` in every degree; explicitly identify flattened nested subtypes with the same underlying original point.
3. Construct the actual lower-to-image homeomorphism `L ≃ₜ B` by restricting `e` to the closed lower inside the full physical union. The original lower-copy formula proves its image is exactly `B`. This is a homeomorphism onto the **transported** lower, not a new assertion `B=L`.
4. Use the original exact deep-fixing formula to prove that its composite with literal `D ↪ L` is pointwise the literal `D ↪ B`. This supplies `D ⊆ B` and actual integral homology bijectivity of that inclusion in every degree.
5. Apply `integralRelativeHomologyMap_bijective_of_absolute_and_subspace` twice with identity on `X`. Its subspace maps must be proved equal to the actual inclusions from steps 2 and 4, rather than replaced by arbitrary isomorphisms.
6. The genuine selected upper read is constant at infinity on `B`. Hence its true relative read on `(X,B)` can be transferred to `(X,L)` by `R_* ∘ jB_* ∘ (jL_*)⁻¹`, where `jB` and `jL` are the two actual common-deep maps. Preserve the naturality/commuting equations; do not assert that the same point map `R` is constant on literal `L`.

No successful deformation, pair isomorphism, primitive generator, zero/unit coefficient, basis-image statement, or desired read value is allowed as an input to the final original consumer. Generic intermediate helpers may state their real geometric hypotheses; the original producer must supply them.

## Existing receipts, reuse, and limits

These are existing author-source/receipt records; no compilation or new independent semantic acceptance was performed in this report.

| Supplier | Existing proof/evidence |
|---|---|
| Entire original all-cell attachment | `e6efa5b27c65d39e3b026e10366aa2b38e5e4e75`; scope `verification.json`: 6 mathematical modules, 47 owned declarations, std3; `build/ActualRelativeAllCellAttachment-002.json` exit 0 / zero warnings, source SHA256 `6bddb0c570caa1b24c167d7e20a97a2368cd66cfd978fd85c4afb07dca29f6fb` |
| Actual native regular-slab supplier | `202f637e58ebd3d5ef42d7a046fcfe36c4e0fd24`; `verification.json`: both mathematical modules and audit zero/std3; `build/ActualNativeSlabProductsSupplier-001.json`, source SHA256 `1c0ad07cb422b8144f9aa8798e16c367a070057e07ec67c1fa3350ddcf2b5a81` |
| Strong literal sublevel deformation | `34725beddc6c4d0e8783882fa93752ceef957a0e`; scope `verification.json` AUTHOR_VERIFIED, 40 owned/std3; `build/ActualRegularSublevelDeformation-005.json`, exit 0 / zero warnings, source SHA256 `1daa3927794614bbcbfe5172bb6647c5b75dba976348a39a2e7ac42757e859ba` |
| Its literal-inclusion homotopy equivalence | Same proof; `build/ActualRegularSublevelPi1-002.json`, exit 0 / zero warnings, source SHA256 `3b6068de91c31c2dbd02537158e910cde938129a6c68f97dd48bf6b940165f30` |

All listed scope evidence exists in the corresponding codex-desk scope. Actual historical SDR objects remain at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_native_stage_inclusion_pi1/objects/{ActualRegularSublevelDeformation,ActualRegularSublevelPi1}.olean`; the native slab supplier object exists in that worktree's `actual_native_regular_slab_products/objects/`. These were checked to exist. Root's present selected-read environment does not yet list the SDR module provider. Any following proof must explicitly pin the genuine existing provider/dependencies or perform a targeted scoped source build; silently shadowing same-named modules is not authorized. No full-library rebuild is called for. The current integral `RelativeComparison.olean` exists in the stable435 DG build tree.

This consumer repairs a genuine pair-comparison gap. It does not by itself identify the untransported original core/belt with its transported parametrization, fix orientation conventions, prove an algebraic zero/unit incidence value, remove the prescribed Whitney framing obstruction, or prove embedded Whitney disks, DET, infinite Casson standardness/controlled shrinking, actual cancellation, the same-W product, or the original theorem. Those claims require their actual geometric/homological consumers. Already-completed source 3-disk/naturality and local source 2-core generator work must not be repeated.
