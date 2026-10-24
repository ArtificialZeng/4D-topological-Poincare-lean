# Literal C3 → relative smooth immersed disk: bounded source inspection

Follow-up to `NEXT.md`, explicitly requested by root after spec commit `6fdf0e998fc3b82fe54a375e5313d52e0a8534c4`. This report is a **route/specification result, not a new Lean theorem**. No mathematical source was edited, frozen or recompiled. Existing proof receipts are author evidence, not a fresh independent validation.

## Decision

There is a concrete, non-circular route to a **new smooth immersion of the same actual disk source**, homotopic to the literal C3 map, fixed on an open neighborhood of the retained torus crossing, with no other torus intersections. Its analysis should reuse the proved finite manifold smoothing and rank-repair machinery. It need not make every original crease smooth in place.

However, there is **no inspected one-call supplier** with precisely these original-data outputs. Two small but real analytic interface changes and a geometric source adapter remain:

1. Separate the compact set on which rank is required from the allowed modification region. The current final raw theorem requires `U ⊆ S`; that prevents a direct use of a folded-back, exterior-constant plane extension when the original boundary is allowed to move. The finite rank-repair proof already does not use that inclusion.
2. Carry arbitrary compact-source/open-target constraints, including their whole-path version, through both finite inductions and their concatenation. The local path theorem already proves them; the final completion export currently drops them.
3. Construct the actual plane extension, retain the original local smooth immersed germ, and instantiate the constraint with the complement of the whole marked torus. This must refer to the same descended original `f`, not a newly chosen filling with unrelated boundary.

This closes a meaningful intermediate goal **if the outer boundary may move through the produced homotopy**. It does not by itself preserve a specified attaching collar or prove a later relative tower attachment equivalence. It also does not resolve the equal-image cap-pair issue recorded in `NEXT.md`.

## What the original source actually requires

[Freedman 1982, local text lines 1313–1328](/Users/zeng/Lean4D-worktrees/codex-desk/research/sources/freedman1982.txt:1313), printed p. 388, assumes an **oriented immersed surface** meeting the embedded torus transversely once in Lemma 4.2. The proof of Theorem 4.1 then invokes Lemma 3.1 to replace C3. [Lines 1059–1103](/Users/zeng/Lean4D-worktrees/codex-desk/research/sources/freedman1982.txt:1059), printed pp. 382–383, explain that this modifies the surface and its dual simultaneously and permits Casson moves. Thus eternal equality with `truncC3Map` is not a theorem requirement.

Two distinctions remain essential. Lemma 3.1 **starts with an immersion**; invoking it to construct the first immersion would be circular. And its conclusion is a regular homotopy of that immersion, whereas the currently proposed initial smoothing of a merely continuous C3 supplies a **continuous** relative homotopy. These statements must not be conflated. Theorem 3.1/3.2 also mention boundary embedding and common boundary data ([lines 1044–1052 and 1107 onward](/Users/zeng/Lean4D-worktrees/codex-desk/research/sources/freedman1982.txt:1044)); an arbitrary moving-boundary homotopy is not a proof of those later relative attaching requirements.

## Existing actual source and retained germ

Namespace `Poincare4D.ActualOriginalC3TransverseAssembly`:

* `OriginalExpandedDisk T w` is already the literal subtype `closedBall (0:ℂ) R`, with `R = (1+t₁) * FiniteKinkPorts.outerRadius (T.kinkCount 2 w) > 0`. It is not an abstract unnormalized quotient surface.
* `originalDiskSourceTarget_holds` proves that `originalDiskGluing` is a quotient and produces continuous `f` with **all** equalities `f (originalDiskGluing T w y) = truncC3Map T w y` and equal image. See [OriginalDiskSourceTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_c3_transverse_assembly/source/OriginalDiskSourceTarget.lean).
* `originalDiskNativeTarget_holds : originalDiskNativeTarget` additionally gives the actual `ψ`, the retained source point `y0`, the literal source-coordinate identity, an eventual equality of `diskChartedC3` with `nativeTrack`, native transversality at the retained crossing, and `OriginalSingleTorusIncidence` for the **same** `f`. See [OriginalDiskNativeTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_c3_transverse_assembly/source/OriginalDiskNativeTarget.lean).
* `Poincare4D.ActualC3SourceSmoothInverse.sourceSmoothInverseTarget_holds` gives a genuine smooth local inverse for `originalSourceCollar m sign` at every `t > -1`; it applies to both signs. See [SmoothInverse.lean](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_c3_source_smooth_inverse/source/SmoothInverse.lean:101).
* `Poincare4D.ActualThirdCoreTrack.markedTrack_smooth`, `chart_derivative_injective`, and the explicit native transverse proof are in [ThirdCoreNativeCoordinates.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/source/ThirdCoreNativeCoordinates.lean) and [ThirdCoreNativeTransverse.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/source/ThirdCoreNativeTransverse.lean). They give the concrete local route to a C∞ germ with injective differential after transport through the smooth source inverse.

The last composition/shrinking statement on an **open subset of the original complex plane** still needs an explicit adapter: `originalDiskNativeTarget` itself advertises only `MDifferentiableAt` and transversality at the point, plus eventual equality in `ψ` coordinates. One must use the smooth formula, chart-source openness and rank openness to obtain a whole protected neighborhood. It is not legitimate to read a global immersion into its signature.

No global disk normalization is needed to apply the general completion machinery: use `K = closedBall 0 R` directly. If a later consumer insists on the unit disk, the intended identification is the positive linear scaling `z ↦ R • z`, inverse `z ↦ R⁻¹ • z`, restricted to the two closed balls. No inspected C3 export already supplies that exact global source homeomorphism. Its construction is a source adapter, not a new difficult geometry theorem.

## Why existing C3 rounding does not already finish the job

`Poincare4D.ActualC3VariableGlobal.variableGlobalTarget_holds` retains the same original `f`, actual chart and homotopy `G`, and fixes the child disk and entire outer rim. Its C∞/injective differential conclusion applies only to `readoutRect` with `5/64 < t < 11/64`, and its sign premise is `true`. [VariableGlobalTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_c3_variable_global/source/VariableGlobalTarget.lean) explicitly leaves time-band endpoints, the time-zero seam and whole-disk immersion outside its result.

`Poincare4D.ActualC3VariableGlobalPlane.variableGlobalPlaneTarget_holds` upgrades that same band to genuine local smooth immersed extensions in the original complex plane. It does not extend the band to the entire boundary or disk. The earlier `globalRoundingTarget_holds` / `globalPlaneGermTarget_holds` cover a smaller core. Those results remain valid; the proposed relative replacement would use a different final map with an explicit homotopy from the same initial `f`.

Neither whole-C3 finite smooth-plane **image** cover nor a source homeomorphism removes a crease in the actual parameterized map. No such inference is used here.

## The exact proved general machine, and the two lost clauses

`Poincare4D.ManifoldRelativeCompletion.exact_expanded_raw_consumer`, [ManifoldCompletionConsumer.lean:19](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_completion/source/ManifoldCompletionConsumer.lean:19), consumes:

```lean
δ : ℂ → X
Continuous δ
S N U : Set ℂ
IsCompact S; IsCompact N; IsOpen U; N ⊆ U; U ⊆ S
∀ z, z ∉ N → ContMDiffAt IPlane JFour ∞ δ z
∀ z ∈ S, z ∉ U → Injective (mfderiv IPlane JFour δ z)
∀ z ∈ S, JFour.IsInteriorPoint (δ z)
```

and produces globally C∞ `d`, injective differential on `S`, and `RelativeReplacement δ d U`. The latter gives compact support `C ⊆ U`, exact old germs outside `C`, and an actual continuous homotopy fixed outside `U`. The full literal export is copied into `evidence/immersion-route/ManifoldCompletionConsumer.lean.txt`.

The proof `rawTarget_holds` genuinely executes finite smoothing followed by finite rank repair. No successful final map, global chart or Whitney disk is an input. Its existing `RECEIPT.json` reports the identical raw target author-compiled, std3/safety pass, and no open analytic leaves **for that raw target**.

**Rank-set/support-set mismatch.** If `δ` is folded back to a constant outside a large disk, taking the raw theorem's `S` to enclose that disk puts rank-zero points on its boundary. Since `U` is open and `U ⊆ S`, those boundary points lie in `S \ U`, violating the input rank condition. Taking `S` to be only the original disk instead prohibits changes at its boundary. Thus neither choice is an honest direct application.

The precise reusable fix is visible in [FiniteManifoldImmersion.lean:74](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_completion/source/FiniteManifoldImmersion.lean:74): `finiteImmersionTarget_holds` binds `_hUS` and never uses it. Its actual `compact_native_bad_rank` → `choose_chart_patches` → `finite_family_immersion` proof only needs the bad-rank compact in the allowed open region, plus rank on the compact complement. The lower `finite_family_immersion` has **no** `U ⊆ S` hypothesis. A new verified consumer can require rank only on the original compact disk `K`, while permitting modifications in a larger open `U`.

**Open constraints are already proved locally.** In namespace `Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl`,
`chartPath_preserves_finite_constraints : finiteChartPreservationTarget` takes finite compact `A i`, open `O i` and `MapsTo δ (A i) (O i)` and derives a positive common perturbation margin. For every allowed actual perturbation it returns both

```lean
∀ (t : unitInterval) i,
  MapsTo (fun z => chartPath e δ c g V (t,z)) (A i) (O i)
∀ i, MapsTo (chartPaste e δ g V) (A i) (O i)
```

See [FiniteChartRangeTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/finite_chart_range_control/FiniteChartRangeTarget.lean) and its actual proof [FiniteChartRangeControl.lean:90](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/finite_chart_range_control/FiniteChartRangeControl.lean:90). There is no supplied preservation-success certificate.

`smooth_patch_with_constraints` and `immerse_patch_with_constraints` in [FiniteConstraintReplacements.lean](/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/manifold_relative_completion/source/FiniteConstraintReplacements.lean) preserve arbitrary endpoint constraints, but destruct the actual supplier as `⟨hpath, _, hfuture⟩`, discarding its whole-path constraint. Their returned `RelativeReplacement` uses the literal `chartPath` via `chartPaste_replacement`, so the same path can be exposed instead of guessed. `finite_family_smoothing` and `finite_family_immersion` subsequently pass only their future chart-source constraints. Their final exports do not promise an extra arbitrary target-open constraint.

The bounded implementation is therefore to add the external constraints alongside the finite chart constraints (a disjoint sum of indices), retain the actual constrained homotopy witness in both local replacements, and thread it through both finite inductions and path concatenation. Endpoint preservation alone suffices for the final one-intersection statement; whole-path preservation additionally proves that no torus intersection is born during the homotopy. Do not assert the latter from the current endpoint-only export.

## Precise proposed intermediate contract — not frozen or proved here

For a native four-manifold `X` with every point interior (the actual `ieSet` has the used supplier `lIsInteriorPoint`), take:

* continuous `δ : ℂ → X`;
* compact rank-testing set `K`, compact unsmoothed set `N`, open modification set `U`, with `N ⊆ U`;
* C∞ `δ` outside `N` and injective native differential on `K \ U`;
* finite compact `A i`, open `O i`, and `MapsTo δ (A i) (O i)`.

Produce globally C∞ `d`, injective differential on **K**, compact `C ⊆ U`, exact old germs outside `C`, and an explicit same homotopy `H` from `δ` to `d`, fixed outside `U`, satisfying `∀ s i, MapsTo (H s) (A i) (O i)`. Crucially, there is **no `U ⊆ K` clause**. One may retain an auxiliary large compact support/interiority container for the smoothing stage; it is not the rank-testing set. This is the minimum useful strengthened analytic interface, rather than a new general-position theorem.

The actual original-data application can then be split into these small geometric steps:

1. Obtain the same literal descended `f : D_R → X`, `y0`, torus and native chart from `originalDiskNativeTarget_holds`. Construct a protected closed ball about `y0` lying in a genuine smooth immersed original-plane germ and in `interior D_R`.
2. Define a continuous radial folding map `ρ : ℂ → D_R`, equal to the identity on `D_R`, radial return on `R ≤ ‖z‖ ≤ 2R`, and equal to `0` beyond `2R`. For example its radial length is `r` for `r≤R`, `2R-r` for `R≤r≤2R`, and `0` above `2R`; the formula at `z=0` is defined separately. Prove continuity and the subtype bound. Put `δ = f ∘ ρ`. This is exactly `f` on the original disk and constant outside the larger disk, not assumed globally smooth.
3. Choose nested protected radii. Let `A_protect` be a small closed ball in the immersed germ; let `V_small` be a strictly smaller open ball. Use `U` equal to a larger open disk minus `A_protect`; choose `N` to contain all possible nonsmooth points of `δ` while leaving a slightly larger protected smooth neighborhood out. Then `N ⊆ U`, and `δ` is smooth outside `N`. Rank is required only on `K = D_R`, where `K \ U ⊆ A_protect`.
4. Let `τ` be the **whole actual marked torus**, the image of `Circle × Circle` under the actual marked chart. Use the chart-source membership already used in `FixedCapOpposingCore` to prove compactness, hence closedness in the native Hausdorff target. `OriginalSingleTorusIncidence` gives `f⁻¹(τ) = {y0}`. Set `B = D_R \ V_small`, compact, and `O = τᶜ`, open. Then `MapsTo δ B O` is derived, not supplied as a new original-data premise. The protected neighborhood together with `B` covers the original disk.
5. Apply the strengthened completion. Restrict its same homotopy to the original disk. On `V_small`, every time-slice is the same original map; on `B`, every time-slice avoids `τ`. Therefore the exact unique source/ambient marked torus crossing survives, as do its native derivative and transverse coefficient at `y0`. The endpoint is genuinely immersed on the whole original disk.

Folding may create additional copies of the original torus crossing **outside** `D_R`. That is harmless only because the resulting surface is the restriction to `D_R`, and the avoidance constraint is on `B ⊆ D_R`; it would invalidate a claim of a unique intersection on the entire larger working plane. The report does not make that claim.

## Boundary/collar accounting and actual downstream applicability

| Consumer | Exact boundary requirement | What this route supplies |
|---|---|---|
| `fixedCapOpposingLedgerTarget_holds` | The opposing `f : Y → ieSet` only has compact `Y`, continuity, and `OriginalSingleTorusIncidence`; no boundary collar of `f` is an input. The **incoming surgery cap** `d` separately has its prescribed full collar. | After the new producer, the changed opposing disk can instantiate this existing abstract consumer. See [FixedCapTwoLiftTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_same_prepared_cap_two_lift/source/FixedCapTwoLiftTarget.lean). Do not transfer the incoming cap collar to the opposing disk. |
| Current `sameSphereNativeTransverseTarget` / complete cap enumeration | Additional cap hits and their ledger refer to the old literal `range truncC3Map`. | Cannot retain those equalities after changing the opposing disk. Re-run the relevant cap preparation/finite-hit assembly against the actual new map; preserve earlier results as the old literal-map branch. |
| Lemma 4.2 immersed-surface hypothesis | A genuine immersed surface with the specified unique transverse torus crossing, together with the remaining ambient/orientation/π₁ hypotheses. | The proposed producer addresses the first geometric premise only. It does not prove the π₁ statement, a full algebraic dual, or pairwise Whitney geometry. |
| Literal whole outer-boundary equality or a prescribed whole attaching collar | Would need the old boundary/collar already smoothly immersed in the chosen source coordinates, or an explicitly proved permitted change of attaching data. | Not supplied. The existing C3 rounding intentionally fixes that rim and does not prove it smooth. A literal boundary crease cannot become C∞ while the same nonsmooth boundary parametrization is fixed. |
| Subsequent Casson/tower relative attachment | Proper boundary placement, embedded attaching boundary/collar and the relevant marked attaching equivalence must be proved in that consumer's actual model. | The restriction of `H` gives a homotopy of the boundary loops, not a boundary embedding, collar, ambient isotopy or marked attachment equivalence. The later boundary obligation remains explicit. |

Thus **whole-disk homotopy with an unchanged retained germ suffices for the presently inspected abstract opposing-ledger input**. It is not yet enough to assert the final relative Casson-tower consumer. If the next task is scoped to the initial immersed opposing disk, it can move the outer boundary honestly and record the original boundary-loop homotopy. If the next task includes a specified attaching collar, that extra producer must be part of the task rather than hidden in the use of the general immersion theorem.

## Why raw generic Whitney filling is not a shortcut

`Poincare4D.OriginalRawGenericWhitneyFilling.originalRawGenericWhitneyFillingTarget` in [OriginalRawGenericTarget.lean](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/original_raw_generic_whitney_filling/source/OriginalRawGenericTarget.lean) is a real strong producer, but its raw input already includes two `NormalSphereProduct` diffeomorphisms, `A : TubeArcData ...`, and a disk whose **whole boundary equals `circleMap A.arcs.pair`**. It then constructs its whole Whitney collar, source comparison and generic filling. The actual C3 disk does not have those supplied data. Instantiating it here by assuming them would assume part of the later Whitney-boundary geometry and would be circular for the proposed initial-disk route.

Likewise, `NativeImmersedCap.immersedCap_holds` and `actualIncomingGenericCapTarget_holds` produce the other incoming generator cap. Their collar construction is a useful proof template, but they do not return a relative replacement of the literal C3. The existing cross-preparation open-control result starts with a **globally smooth immersed** map, so it cannot perform the first smoothing step.

## Short dispatchable leaf list

1. **Analytic adapter:** actual finite completion with independent compact rank set and compact/open constraints; retain the same constrained path throughout. Reuse the existing local smoothing/rank proofs and finite chart-margin theorem. No new Sard argument.
2. **Original-disk adapter:** retained original-plane smooth immersed neighborhood; explicit radial fold extension; nested protected sets; actual marked torus compactness and exact avoidance constraint; instantiate leaf 1. Output the whole-disk immersion, original-source relative homotopy, and same unique transverse germ. The outer boundary may move and this must be visible in the frozen conclusion.
3. **Separate later obligation:** if demanded by the chosen actual tower consumer, derive the required embedded/marked attaching collar equivalence from the allowed replacement, or first prepare the collar. Do not silently turn a free boundary homotopy into this property.

This is a shorter plausible implementation route to the initial immersed `d`; its new leaves are not yet compiled. It is not a proof that the complete original C3 parameterization is smooth, that the whole Casson/DET chain is closed, or that Freedman's original theorem has been formalized.

## Evidence

`evidence/immersion-route/SOURCE_MANIFEST.json` records exact inspected source hashes and available latest path commits, `INPUT_PINS.json` records the observed worktree heads, and selected `.lean.txt` copies preserve the relevant raw signatures. Existing author receipts are summarized separately. No unchanged library was rebuilt. All earlier source and WIP are preserved.
