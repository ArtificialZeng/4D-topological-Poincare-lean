# Independent bounded review: actual retained closed tail and regular collar

Review date: 2026-10-20. Reviewer: Codex `closed_tail_milestone_peer`, a nonauthor of every reviewed mathematical source. A read-only nonauthor subreview checked DS118 and the actual original countable-collar producer. This report is the only file written by this review. No Lean compilation, dependency rebuild, Git/index operation, Engine operation, source edit, or whole-repository census was performed.

## Verdict and exact scope

**PASS** for the frozen assembled milestone: the same `R : OriginalRealization U` and `n : ℕ` internally give the compact regular-closed filled hull of the original sublevel, the exact complement-of-interior retained closed tail, its exact retained-level frontier, and a homeomorphism from the retained original level times the original closed buffer interval onto exactly the retained original slab. The homeomorphism preserves the original height, is literally the identity on the lower face, and has both original physical-end membership iff laws.

**DEFECT:** none found in the bounded mathematical or receipt scope below. DS118 has one recorded linter warning; it is not an empty-log result.

**MISSING / successor scope:** an actual finite retained frontier/end-component consumer and the subsequent original handle-exchange/component-injectivity construction remain separate obligations. This milestone does not prove global smooth or proper product, arbitrary countable handle exchange, π₀ injection, working-level simple connectivity, Whitney/DET, cancellation, or the original topological Poincaré theorem. No human-expert certification is claimed.

The commit identities below were supplied in the bounded task. This no-Git review matches the actual source bytes and existing receipt bindings; it does not independently query Git object membership.

| Frozen role | Supplied commit |
|---|---|
| Exact filled-hull/retained/frontier identity | `6b4f449d87d18d303cc5ee73858bdd59eb0751b2` |
| Actual retained product collar | `6db39a118271b3804878d43fb1252e976a53705c` |
| Actual compact-component deletion | `7f97e868c30d6ea7959996b8291dc49e6c43ce65` |
| Actual compact changed region | `3834efcc9e1f38f5681c37df26199da4db2e0e9d` |
| Actual strict-sublevel density | `915d346e5443dfd646df468d0b365a7f9a26713a` |
| Generic retained topology | `6bf06bcf6e57cfea185d0d7005aaa5576903ca25` |
| Retained instant-push density | `7fea0b0585ee6482c365eb8c30cdfe560d9b367e` |
| DeepSeek DS118 | `173dae26f8f564119beaef89c2f00ef76fe52563` |

## Genuine carriers, telescope, and unchanged original realization

The principal sources use only `{P : Type}`, the original topology, `ChartedSpace Euclidean4 P`, `T2Space P`, `IsManifold 𝓘(ℝ, Euclidean4) ∞ P`, `{U : Opens P}`, `R : OriginalRealization U`, and `n`. The native capped-cylinder and open-subspace instances are installed locally. No boundaryless replacement for the original capped cylinder is introduced.

Write `W = CappedCylinder (U : Set P)`, `g = R.function`, `a = R.inputs.level n`, `b = R.inputs.buffer n`, `K = R.exhaustion n`, `F = filledHull K`, and `S = retainedSet R n`. These are abbreviations for unchanged source objects. `R.exhaustion_eq n` identifies `K` with the literal `{x : W | g x ≤ a}`. At [ActualClosedTailCompactRegion.lean:47](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_closed_tail_compact_region/ActualClosedTailCompactRegion.lean:47), `S` is exactly

```lean
{x : W | a ≤ g x ∧ ¬ IsCompact (connectedComponentIn {z : W | a ≤ g z} x)}
```

The filled-hull definition is the original compact-closure predicate for the original complement component, not a new chosen region: [FilledHullDefs.lean:13](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/filled_compact_hull/FilledHullDefs.lean:13). Points of `K` are included because their complement component is empty. `original_filledHull_isCompact R (R.exhaustion.isCompact n)` supplies actual compactness; compactness of a deleted open region is never asserted in its place.

Both target environments first resolve `OriginalCountableMorseDecomposition` to **`actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean`** and its existing object. This is the relevant actual source path, rather than the abbreviated non-actual path in the task prose. Its [OriginalRealization:22](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean:22) contains the original physical ends, proper deformation data, actual Morse data, original levels/exhaustion, genuine source stages and colimit realization on this same `W`. Its endpoint at line 83 produces an `OriginalRealization` from the original Type-0 sphere inputs, supplying smoothing and Morse data internally. The source-colimit realization is not a product theorem. Neither target constructs a new `R`, changes `g`, reindexes levels, or inserts a desired collar/component certificate into the final telescope. No Type-universe generalization is inferred here.

## Proof-body review

### Exact compact piece and frontier — PASS

The eight declarations in [ActualFilledRegularTailIdentity.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_filled_regular_tail_identity/ActualFilledRegularTailIdentity.lean) give a substantive chain:

- Line 24 transports closed-tail component compactness from the internally produced pushed endpoint back to the **original point**. The whole original strict-tail trajectory lies in that point's original `Kᶜ` component, and filled-hull membership is constant on that component. No freely chosen endpoint is substituted.
- Line 36 places all of the original closed sublevel in `closure Sᶜ`, using the strict-sublevel density theorem. Line 50 proves the exact equality `F = closure Sᶜ`; the opposite containment reuses the actual compact-region theorem.
- Line 66 proves `S = closure (interior S)` using the actual original instant push. Lines 80 and 87 then use the standard closure/interior complement identities to obtain `interior F = Sᶜ` and `S = (interior F)ᶜ`. Line 93 proves `F = closure (interior F)`. Together with the existing genuine compactness of `F`, this is the claimed compact regular-closed piece.
- Line 100 proves `frontier S = S ∩ {x | g x = a}`. Closedness and prior frontier containment supply one direction. For a retained point at `g = a`, the original downward density supplies membership in `closure Sᶜ`, hence the reverse frontier direction. The result does not identify the frontier with the entire original level.

The supporting [compact-region theorem:65](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_closed_tail_compact_region/ActualClosedTailCompactRegion.lean:65) uses the exact instant-push height formula to keep an already strict-tail point in its same original open-tail component. It splits only at the true original sublevel. The [deletion package:79](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_closed_compact_component_deletion/ActualClosedCompactComponentDeletion.lean:79) produces closedness, nonemptiness, compactness of `closure Sᶜ`, clopen retention on the original level, literal equality with the original surviving closed-tail components, their noncompactness, and actual witnesses on both physical ends. It does not assume local connectedness of the closed tail. Native local connectedness of `W` is supplied internally.

### Genuine lower and upper density — PASS

At [ActualStrictSublevelDensity.lean:20](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_strict_sublevel_density_takeover/ActualStrictSublevelDensity.lean:20), `HasDerivAt f (-1) 0` gives eventual strict decrease for positive times by the right-hand slope limit. The regular-band theorem at line 35 internally constructs an end-tangent compactly supported field and its complete integral curves. At a point with `g x = a`, it evaluates the field's rate **only at time zero**, applies the actual integral-curve derivative theorem there, and combines eventual strict decrease with continuity at zero. It never asserts that positive-time trajectories below `a` remain in `[a,b]`, and never extrapolates the band's rate formula to a global rate. Physical-end points use the same actual end-tangent flow, with all three regularity inputs discharged by `R` in the line-92 specialization.

At [RetainedInstantPushDensity.lean:16](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/retained_instant_push_density/RetainedInstantPushDensity.lean:16), each whole trajectory is a continuous preconnected subset of the same closed tail, starting at the original point. Component saturation therefore preserves retention at every time, including zero; this part needs neither local connectedness nor positive-time range control. Line 38 uses positive times tending to zero to prove `closure (retained A ∩ B) = retained A`; line 60 combines this with the proved ambient openness in `B` to obtain regular closedness. The final same-`R` application uses `A={g≥a}`, `B={g>a}`, the real `D.deformation`, `D.zero`, and `D.positive`.

### Actual original collar and DS118 component transport — PASS

At [ActualRetainedRegularCollar.lean:21](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_regular_collar/ActualRetainedRegularCollar.lean:21), `originalCollar R n` is literally the `.collar` field of `nextData R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n (stages ...)`. In [ActualCountableTower.lean:64](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_countable_buffered_attachments/ActualCountableTower.lean:64), `nextData` invokes the actual buffered finite producer; the existing `Nat.rec` stage construction and literal transitions at lines 88–102 form its genuine countable consumer. A desired future collar is not an input.

DS118's [product_collar_mem_component:74](/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-118-retained-collar-components/RetainedCollarComponents.lean:74) constructs the actual path obtained by varying the collar parameter from `a` to the point's parameter. The path remains in the same `A g a={x | a≤g x}`, and its endpoints are the original level point and its collar image. [retained_product_collar_iff:87](/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-118-retained-collar-components/RetainedCollarComponents.lean:87) uses equality of those same closed-tail components to transport the noncompactness predicate. It does not postulate a saturation certificate or require local connectedness.

The actual retained theorem at [line 30](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_retained_regular_collar/ActualRetainedRegularCollar.lean:30) has the genuine typed domain

```lean
({q : level R.function (R.inputs.level n) // q.val ∈ S} ×
  times (R.inputs.level n) (R.inputs.buffer n))
```

and exactly the target `{x : W // g x ∈ Icc a b ∧ x ∈ S}`. Lines 49–76 rearrange ordinary product/subtype carriers and restrict the original `C.homeo` with DS118's proved iff. This supplies both directions of the homeomorphism, rather than merely a map into the retained slab. The four terminal laws are inherited by definitional reduction from `C.level_value`, `C.face_value`, `D.bottom_collar`, and `D.top_collar`. The end laws are membership iff on both entire physical ends; no stronger pointwise fixation of every end point at all heights is claimed.

## Existing verification and source/object binding — PASS

This review reuses author compilation and audits under the official Lean 4.35.0 binary recorded in each receipt. For the following final receipts, current source-before/source-after hashes, environment hash, log hash, and output-object hash all match the recorded values. These are byte-binding checks, not fresh compilation claims.

| Package | Final math receipt | Math output | All-owned audit |
|---|---|---|---|
| Exact identity | `ActualFilledRegularTailIdentity-004.json` | exit 0, empty log | `Audit-001`, 8 owned declarations |
| Actual retained collar | `ActualRetainedRegularCollar-002.json` | exit 0, empty log | `Audit-001`, 5 owned declarations |
| DS118 | `RetainedCollarComponents-013.json` | exit 0, one warning | `Audit-001`, 12 owned declarations |
| Strict-sublevel density | `ActualStrictSublevelDensity-006.json` | exit 0, empty log | `Audit-001` |
| Retained instant-push density | `RetainedInstantPushDensity-002.json` | exit 0, empty log | `Audit-001` |
| Actual compact region | `ActualClosedTailCompactRegion-001.json` | exit 0, empty log | `Audit-001` |
| Actual compact deletion | `ActualClosedCompactComponentDeletion-002.json` | exit 0, empty log | `Audit-001` |
| Generic retention | `RetainedClosedComponents-003.json` | exit 0, empty log | `Audit-001`, 10 owned declarations |

The two principal audit sources enumerate constants by module ownership in the loaded environment with exporting disabled; they do not merely print axioms for a selected theorem. Every owned constant is checked with transitive `collectAxioms`, accepting only `propext`, `Classical.choice`, and `Quot.sound`, and rejecting owned axioms, unsafe, partial, and `implementedBy`. The actual collar's count of five includes `originalCollar`, its three generated `_proof_1`/`_proof_2`/`_proof_3` declarations, and the terminal theorem. The identity count of eight is all eight mathematical declarations. The logs report the expected counts and standard-three sets. DS118 analogously audits all 12 owned constants.

DS118 math013 has exactly one warning at source line 17: the automatically included `[TopologicalSpace X]` is unused in private `mem_times_of_unitInterval`. The warning is preserved and has no mathematical or safety consequence. Earlier failed/intermediate receipts, including the generic-retention math002 warning, were not substituted for their final stable-source receipts.

The support `source-manifest.json` files bind the reused closed-tail bridge, instant push, filled-hull, original-end-control, DS116, generic-retention, and selected actual original-realization sources/objects; all listed current bindings checked here match. The target environments resolve the direct imports to these same existing objects. No unchanged dependency was rebuilt or globally reaudited.

Key binding hashes:

| Source / object role | SHA-256 |
|---|---|
| `ActualFilledRegularTailIdentity.lean` | `41b341fb91fab257c6cc4fe6a5f076f355780719ebf8fed723704b18e013e0e1` |
| Its final `.olean` | `bd54c369b484224fdd155c25b39c3d195b8c9a5223d418df4d5c44790bfa3d31` |
| Its `environment.json` | `275a2fc2e5fce340ed6ec5a70a6a8f66cdacc69cc515ffbffa8090a93f656b4f` |
| `ActualRetainedRegularCollar.lean` | `bc381aff551a1206cdae73985efcb566d342be97f20d58901fa7b2d8af866540` |
| Its final `.olean` | `17a3254e4b7a2122b495a04734528c08d79f922a509a88ff5fca8f0171b94774` |
| Its `environment.json` | `aa71ee5ee4157f4bb6df0b7e30bb72a9646ff22a616461505dc5897d3f9cfec4` |
| DS118 source | `cdcbb60ee753ee7e57844148f0635b439f56f89c39a5b5199bdc083d6078b4d9` |
| DS118 selected `.olean` | `f07e98341f23093621676313e2c319899cdea59b2c478ef516f1f25611610ed2` |
| Actual original-realization source | `c207cf3bb7bd57f8e7f86aa76c516f2ac571431a9d8cfe4ff97b3fac995cc096` |
| Actual original-realization selected `.olean` | `ce1376397982085550d01d23c6bb3178765cff412615a091505bae1f27f45c3f` |
| `ActualCountableTower.lean` | `dfb14cbe62adefcb1b28d767349ad87775ef3fb58c04aa2fe804a47d7bd2f1ff` |
| Its selected `.olean` | `1230639f41fbda21a199973aed7153fa825fcd03e4e041a70c8ca2c9602dbb93` |
| `ActualClosedCompactComponentDeletion.lean` | `7b3a2b51e26d14ea13f1b81e5b46aa2d04692a8bcc1abce1e44c950a18c5bb00` |
| `ActualClosedTailCompactRegion.lean` | `cbecbd9fe7b007aec7f7ab3e284f019fc8cd9e653ae198bb12f5f15de95a6916` |
| `ActualStrictSublevelDensity.lean` | `52abdde5845314855a838ba2df7fcd10a107c22a9ad838848cd270efbe051cdf` |
| `RetainedClosedComponents.lean` | `cb9937563b25e453da48c7e1fbef48a3685820c83b22ac9936459d4426aaf565` |
| `RetainedInstantPushDensity.lean` | `901721d22859dce12c7f9a71a21508eaaed2b94d1846041954f05519c0209840` |

The main math logs have the empty-file hash `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`. Their audit log hashes are respectively `37ddc580ea2fea335ee9a3744eafcebbd48b0ca94ba2e7b3a0f71a9fd0cdc2d9` and `8d48355c7f43937e4dd3dd24971a2cc9dab257f4424427218926afb4d5d247f1`. Exact commands, start/end times, source stability and further hashes remain in the linked package receipts.

## Original proof context and next consumer

The local read-only Freedman1982 text at approximately lines 3435–3505 (printed pp.440–441) separates deleting compact connected components of each tail from the subsequent improvement obtaining boundary-component injection by back-and-forth handle exchanges. The present result faithfully supplies an exact closed-tail deletion region together with an actual finite-width regular collar on the original data. Both-end component witnesses do not prove component injection, and a collar for one closed interval does not construct the later global exchange/product.

The immediate valid consumer is the original finite retained frontier/end-component interface, using the exact frontier identity and clopen retained original level together with this actual retained collar. That consumer must preserve the same `R`, `n`, physical ends, and original source objects. Any later index/handle exchange, compatible cofinal cleanup, Whitney/DET, cancellation, or proper-product proof remains a distinct mathematical obligation. The original theorem is incomplete.
