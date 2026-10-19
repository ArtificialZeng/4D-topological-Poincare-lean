# Parameter-local original-germ extension: independent semantic/hash review

2026-10-18. **Semantic PASS; frozen author evidence confirmed. Not yet integration-ready.**
The reviewer did not author these five targets. This is a complete read of their 579 lines,
including private proofs, with the exact old contracts at the invoked interfaces. It is not a
reciprocal Claude review, acceptance of provisional prerequisites, or proof of full CX-101/B/S2.
No Git/model/GUI operation or author-file change was performed.

## Exact result and quantifiers

`LashofParameterLocalGerm.exists_parameter_local_germ_handle_extension`
(`ParameterLocalGermExtension.lean:30–49`) has the advertised ordering:

```
U, A, attaching ⊆ A, A ≤ expanded, A ≤ U, original regular g, p₀
  ⟹ ∃ open V ∋ p₀,
       ∀ k, ∀ continuous a : Cube k × I → V, a(0,0) = p₀,
       ∀ original regular f on expanded matching g(a(p,0),·) on A,
       ∃ physical open N ⊇ handleCore, N ≤ expanded, ∃ regular F on N,
         F((p,0),x) = f(p,x) for EVERY p and x ∈ N,
         AgreeNear attaching F (original g along a).
```

`V` is obtained at lines 55–59, before `intro k a ha f hfrontA` at line 60. It depends
on the original `U/A/g/p₀`, the compression selected from `A`, and the fixed model window,
not on `k`, `a`, or `f`. `N` and the eventual attaching neighborhood may depend on those
later data; the theorem does not assert that they are uniform across all such choices.
Only the single vertex `a(0,0)` is normalized. No hypothesis makes the entire front
`a(p,0)` constant. The proof uses its actual varying values in `hsample` (lines 91–97).

The input `A` and its matching equation are an **explicit common original front-germ
witness**. They are not a factorization, isotopy, good-position datum, or desired extension.
For a particular cubical map these are the data obtained by opening the definition of the
old front `AgreeNear`. The theorem does not manufacture such equality for an arbitrary `f`.
It also does not assume `U ≤ expanded` or `outerAttaching ⊆ U`.

The restriction `range a ⊆ V` is real. Thus this result alone does not extend an arbitrary
full cubical parameter family whose image is not in one such neighborhood. Compatible
incoming faces and finite parameter assembly remain outside its conclusion. Identity
families with `A = collar`, `U = expanded`, and a constant map into the constructed `V`
give honest nonempty inputs for every `k`; no new Lean witness was added in this review.

## Proof checks

1. **Actual compression.** `FlatCollarGermCompression` constructs, rather than assumes, a
   Euclidean homeomorphism using two positive radial stretches. The auxiliary `c=0`
   deformation is used only to place the compact closed collar in `attaching`; a tube
   neighborhood then supplies `0<c≤1`. Only this positive value defines the final
   homeomorphism. It preserves the core setwise, fixes the entire attaching set pointwise,
   sends expanded into expanded, and sends the whole collar into `A`. Setwise core
   preservation is sufficient and is not mislabeled pointwise interior preservation.
2. **Source regularity.** `FlatSourceOpenTransport` composes the actual total regular map
   with `id_parameter × spatial_open_embedding`. It does not infer total regularity from
   mere joint continuity or slice immersion. The original noninjective regular `g` remains
   allowed. The old `reparam` used at line 63 has a genuine parameter-base-change proof;
   `along` alone would provide only a continuous map and is not substituted for it.
3. **Fixed compact source.** `CompactModelWindow` uses the original flat `D₂`, with
   `5/8 ≤ |x₀| ≤ 7/4`, transverse norm `≤3/2` on its closure. The new window has margins
   `9/16 < |x₀| < 15/8`, transverse norm `<7/4`; its compact closure lies in the actual
   collar. In particular the source submitted to the accepted local factorization is
   `closure W₀`, independent of `k/a/f`, not an assumed compact-source certificate.
4. **Genuine model data.** The old local ambient factorization produces whole-collar
   homeomorphisms `R_v`. The actual fiber `τ=G(p₀,·)` is locally a homeomorphism. The new
   `h(u,x)=R_(a u)(x)` is jointly continuous, injective in `x`, and stays in collar.
   Normalization follows from `R_p₀=id`. The factorization applies to every `x∈W₀`
   because `W₀⊆closure W₀⊆L`. Original matching on `A`, together with
   `e(collar)⊆A`, proves precisely the sample theorem's **whole** `W₀∩M₁` front equation.
   Neither a globally injective original `g` nor a desired sample extension is an input.
5. **Whole front and original germ restored.** The normalized theorem is actually called
   at lines 98–100. Its entire `M₁` front equality is used, not just equality near attaching.
   Restoration takes `N=e''M₁` and `F(x)=H(e⁻¹x)`. Core preservation puts the whole
   original core in `N`; expanded containment is proved. The two coordinate changes cancel
   in the equation for every `p` and every `x∈N`. If `B` is the model's common open germ
   witness, the physical witness is `e''B`, which is open, contains all attaching points
   because they are fixed by `e`, lies in both physical sources, and has equality with
   the **original** `g(a(u),x)`. No compressed-source or sample-only germ is left in the
   terminal statement. `AgreeNear` is one common spatial neighborhood for all times and
   cube parameters, not pointwise-in-parameter neighborhoods.

No statement/proof mismatch or strengthened hidden hypothesis was found in these five sources.
This conclusion concerns their stated local consumer, not the correctness of all reused proofs.

## Frozen source/evidence verification

The new `audit.py` independently checked all **25** entries of the author's `SOURCE_FREEZE.json`,
all five source SHAs below, the five zero-exit/empty-diagnostic compile receipts, all eight
explicit reused dependency source/object/path records, and all three compatibility manifests.
The compatibility files are byte-identical to their originals after removing only complete
`import ` lines; each recorded original, new, and non-import-body hash was recomputed.

| Source | SHA256 |
|---|---|
| `FlatSourceOpenTransport.lean` | `d7949ab4a60ca242c66cbffa4f99d16e476b2d7e90dc3ded49dfecdc19eebea9` |
| `FlatCollarGermCompression.lean` | `627d3b6abc45843502a62f30a2aceed3c0d70a6565cd14295ee589d412148037` |
| `FlatCollarGermTransport.lean` | `c37eaa3d98c412df26a54f6aa47a82dde11e4cbb6e8d8709d87436d644f8a8a8` |
| `CompactModelWindow.lean` | `9766fd2922ba22d8d6dceadd57740137de546aa39206ec504096cf5fd73b70ca` |
| `ParameterLocalGermExtension.lean` | `5e2125d29ece706920ca90128bfe5f3570fdf8e3daa0be556f497880dfa0274e` |

Author official Lean 4.35.0 evidence is reused explicitly: fresh whole **5**, zero diagnostics,
all **81** owned declarations / **19** public (9/40/6/23/3 by module), strict native safety and
only `propext`, `Classical.choice`, `Quot.sound`.
Author verification SHA: `c77e60dad37380cb747064ceff170f6d2ebce2d954cd75e9157a5ef8991c3d70`.

The reviewer additionally executed the complete native all-owned query with official 4.35.0
against the frozen **author objects**. It exited 0 and reproduced all 81 declarations and
all **6860 actual loader paths** exactly. The five selected objects are the author's fresh
prefix, and exactly one flat `LashofHandleContract` is loaded. All **44** scoped file hashes
were unchanged before/after. This is an independent native requery, **not** an independent
fresh-five source build. No old closure was rebuilt, no target object was written, and no
claim is made that all 6860 reused modules were semantically reviewed here.

The reproducible results are `verification.json`, `hashes-{before,after}.json`,
`NativeRecheck.lean`, and `native-recheck.log` in this peer directory.

## AUTHOR_VERIFIED versus integration

The author's narrow `AUTHOR_FRESH5_ALL_OWNED_PASS_PENDING_PEER_AND_PROVISIONAL_PREREQUISITES`
label is supported by the checked artifacts. It is not silently upgraded to accepted global CX-101.

- The selected `LocalRegularAmbientFactorization` object and flat contract have accepted-review
  provenance, which was hash-checked, not recreated by this review.
- `NormalizedHandleExtension` (CX-001) is selected from its actual author-proof object; the
  receipt explicitly does not claim peer acceptance.
- `SampleCollarRegions` is the original author sample, while `TwoStageHandleExtension` and
  `SeamGoodPosition` are selected from explicitly provisional development objects.
- The selected flat time-pasting objects are recorded as author checked. A review elsewhere
  of equivalent source does not silently change the acceptance role of these selected artifacts.
- Canonical-qualified and flat contract modules declare the same names and cannot simply be
  imported together. The import-only rebuild solves this batch's **single-flat-identity**
  compilation; it is not an already executed canonical migration or namespace-compatibility
  theorem. Canonical promotion requires its own dependency-identity/import-only checks.

Consequently **do not integrate this batch as a closed accepted chain yet**. Acceptance of the
actual provisional prerequisite chain and the normal project peer/receipt procedure remain
required. The current review supplies a nonauthor semantic/hash check and a reused-object native
recheck, not a new full fresh-peer gate. No mathematical defect was found requiring a source edit.
