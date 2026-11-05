# Original signed-ledger label adapter

Source specification for CX-ORIGINAL-RESIDUAL-GROUP-LABELS-20261106. The predecessor central phase leaf is proved and bound. The following adapter
remains to be proved.

## Exact retained data

Use the existing public `ActualOriginalCommonUnitLedger.actual_original_common_unit_ledger` once on `T hT w`. Keep the returned
`F,g,hFull,ht,hNo,hpairs,hinv,himages,oX,hReady,hUnit`. Let `i := (T.children 1 w).1`, `k := (T.children 1 w).2`, `X := ieSet T i` with its original
instances. Write `ao` for the old original collar parameter and `a,b` for the selected sphere profiles. Set `R := (1+t₁) * FiniteKinkPorts.outerRadius
(T.kinkCount 2 w)`, `B := closedBall (0:ℂ) R`, and `f := ⟨fun y : B => g y.val, hFull.2.2.2.1.continuous.comp continuous_subtype_val⟩`. This is
definitionally the original expanded source from `OriginalDiskSourceTarget.lean:17`. The old Ready inequalities `outerRadius < r` and `r < R` with
`FiniteKinkPorts.outerRadius_pos` give `0<R`. The old `r` only indexes `J := cutIndex cap g r`; the target label uses the entire `B`.

Strengthen only `selectedCommonUnitProperty` under the existing `∃ sigmaUnit` and `∀ v : ball 0 etaSign`. Keep the entire old selected output and its
`hUnitHit`, native mixed result and all-frame coefficient equality. Add actual labels on the very same `E (inc v)`, their value at `none`, the
equalities for `some (Sum.inl j)` and `some (Sum.inr j)`, and the finite signed sum. Keep every old caller width and angle bound, the same
`oX/μ/σUnit`, and all `ηOld/eta/etaSign`. The new labels may be defined for each `v` using source approaches. All choices give the same class.

Use the actual `selectedResidualWhiskerClause` from `ResidualGroupClauseTarget.lean:16`, with bundled `S : C(CellBoundary 3,X)`, `f : C(B,X)` and the
actual `E` (definitionally the whole source incidence). Return `∃ L : Option (Sum J J) → FundamentalGroup X (f y0)` with the all-approach equations
for `retainedUnitWhiskers S f qUnit y0 hUnitHit`, `L none=1`, pair equalities, and
```lean
∑ l, Finsupp.single (L l) (sign l) =
  Finsupp.single (1 : FundamentalGroup X (f y0)) sigmaUnit
```
where the three index forms carry the existing `sigmaUnit,-mu j,+mu j`. If the full raw explicitly binds `∃ finiteJ : Fintype J` immediately after the
old `sigmaUnit` unit proof, supply `Qc.finite_pairs.fintype` there once before all `v`. Inside the existing per-v hit proof, supply `∃ hS : Continuous
(S v.val), hGc : Continuous (fun y : B => g y.val)` with the same slice continuity and fixed `hGc`. Use the explicit `finiteJ` instance in the clause
and `classical` locally. These witnesses introduce no extra selection or nonemptiness condition.

## Assemble one retained profile

1. Destructure `hFixed` as `⟨hProf,hClockL,hClockU,hSJoint,hSZero,hSlice⟩` in the old profile scope. Define `S v := selectedSphere c G' χ κ βCircle δ
   a b v`. The definitions of `selectedSphere` and `maskedTwoCapSphere` both expand to the same two-cap map on `maskedParallel G' χ (±v)` and the same
   clock/radial profiles. Bundle slices by composing `hSJoint` with `continuous_const.prodMk continuous_id` at the existing ball parameter. `congrFun
   hSZero` gives the literal `S 0 p = twoLiftCompressionMap c cap κ βCircle (phaseClock δ b) (radialProfile a b) p`. Use the selected `hFixed` already
   paired with this `E`.
2. Keep the old inclusion `oldv : ball 0 eta → ball 0 ηOld` and define `inc : ball 0 etaSign → ball 0 eta` by the old `hSign.le`. Denote their zero
   values by `v0Old,v0L,v0S`. Use `Subtype.ext rfl` for the composed inclusions, and `Subtype.ext (by simp [negParameter,v0Old])` for `negParameter
   v0Old = v0Old`. The old `hold.1` then gives `(e v0Old j).val = j.val`. The old `hold.2.1` is the actual joint continuity of both continued feet.
3. At zero let `x := ⟨j.val.1, j.property.1⟩ : ActualCapCoordHemisphereIdentification.disk`. The old `sourceDisk` and this disk are both `closedBall 0
   1`. The `hFeet` inverse formulas at `v0L`, after e-zero and neg-zero, identify `qLower v0L j` and `qUpper v0L j` with the literal lower/upper
   hemisphere inverses of this same `x`. Subtype proof differences are removed by `Subtype.ext`; the coordinate values come from e-zero. From `qLower
   v0L j ∈ lowerCore κ` and `lowerHomeomorph_inverse_coordinate x` get `‖x.val‖ ≤ 1-κ/2`. This uses the actual deep-core clause rather than just
   source-disc membership.
4. Let `y : B` be the second coordinate of `E v0L (some (Sum.inl j))`. The two old E second-coordinate formulas and e-zero give `(y:ℂ)=j.val.2` and
   equality of the two expanded-disk endpoints by `Subtype.ext`. The old `MixedPairs` field `j.property.2.2` is `cap x.val=f y` after rewriting that
   equality. Membership in the expanded disk is already carried by E.
5. Feed `actual_original_central_residual_whisker_equality` with this same original chart, `d=cap`, `x,y`, selected widths and profiles, bundled `S 0`
   and its literal formula. The width bound yields both `κ<ao/2` and `κ<collarWidth/2`. Use the original `hmark` second component on the first
   inequality and `Subtype.ext hβ` if a Circle cast is required. Use the resulting label equality at `retainedUnitWhiskers (S 0) f qUnit y0 (hHit 0)`.
   The actual `hHit` is obtained from `(E (inc v) none).property` using `hNone`, as in the previous proof. After rewriting the zero endpoint
   equalities, the phase-provided hit proofs and the actual E hit proofs have the same proposition. Proof irrelevance suffices. For the two opposite
   right approaches use the same path at zero, or convert arbitrary choices with `whiskered_label_source_choice`.

## Transport to every parameter in the old sign ball

Fix the caller's `v : ball 0 etaSign`. Define `tau t := ⟨(t:ℝ) • v.val, ...⟩ : ball 0 etaSign`. For membership, `norm_smul`, `Real.norm_eq_abs`,
`abs_of_nonneg t.property.1` and `mul_le_of_le_one_left (norm_nonneg _) t.property.2` bound the norm by `‖v.val‖`. Its continuity is real scalar
multiplication followed by `Continuous.subtype_mk`. Compose both old inclusions and `negParameter` on the old ball. The latter is continuous by
negation followed by subtype introduction. The endpoint equalities `tau 0 = v0S` and `tau 1 = v` follow by `Subtype.ext` and `zero_smul/one_smul`.

For `F_v : C(unitInterval × CellBoundary 3,X)`, compose `hSJoint` with `(t,p) ↦ (oldv (inc (tau t)),p)`. Its pointwise formula is literally `F_v
(t,p)=S ((t:ℝ) • v.val) p`. The old slice homotopy has the same formula. The fixed-anchor equality is the old `none` equality at `inc (tau t)`. Define
each moving left foot `aL/aU` via the continuous `qLower/qUpper` at `inc (tau t)`. Define each moving right foot using the second projection of the
actual `E (inc (tau t))` at its label, so it already lands in `B`. For continuity rewrite its complex value by the existing `hFeet` formula to the
second coordinate of `e (oldv (inc (tau t))) j` or its negated-parameter analogue. Use the old `hold.2.1`, then subtype continuity. An equivalent
implementation takes those continuous complex functions and introduces the subtype with the membership furnished by E. The actual hit equality is `(E
(inc (tau t)) label).property` transported along its first-coordinate equality.

Feed `trackedWhiskerTarget` once for each of the two real tracks. Use the same fixed `qUnit,y0,f` at both times. Compare `trackedWhiskerSlice F_v 0`
and `trackedWhiskerSlice F_v 1` to the existing bundled `S 0` and `S v` by `ContinuousMap.ext` and the time endpoint scalar identities. Handle
equality of source endpoints and maps before comparing dependent labels. Eliminating these equalities leaves only proof-irrelevant hit casts and the
same base `f y0`. Read the two equalities in chronological order: `L_v(inl j) = L_0(inl j) = L_0(inr j) = L_v(inr j)`. The tracked contract gives
these equalities for all approach choices. Its actual `actual_tracked_whisker` proof is in `TrackedWhisker.lean:36` (official TrackedWhisker001).
There is no continuity premise on `E` as an equivalence.

## Source instances, algebra and original wrapper

The two source instances are local and genuine. `CellBoundary 3` uses the norm-one subtype from
`DifferentialGeometry/Topology/Attachment/Defs.lean:11`. The existing `sphereTwo_source_simplyConnected` proves the metric sphere instance, from
`DifferentialGeometry/Topology/FundamentalGroup/Sphere.lean:126,144`. The new `cellBoundaryThree_simplyConnected` at `OriginalZeroWhiskerCore.lean:16`
performs the actual set transport via `(Homeomorph.setCongr hSphere).toHomotopyEquiv.simplyConnectedSpace`. Reuse that instance proof for the moving
adapter. For `B`, `(convex_closedBall (0:ℂ) R).contractibleSpace ⟨0,mem_closedBall_self hR.le⟩` and `SimplyConnectedSpace.ofContractible` give the
instance. `PathConnectedSpace.somePath` supplies the definitional approach choices. Ambient `X` may have nontrivial fundamental group.

Feed `residualGroupClauseTarget` with the actual all-approach pair equality, `hNone`, and retained `hUnitHit`. Its generic bookkeeping is separate. It
sets `L l` using chosen source approaches for `E (inc v) l`. The existing `whiskered_label_source_choice` gives the defining equation for all
approaches. At `none`, transport the source endpoints by `hNone`, take both approaches reflexive, and use the literal constant whiskers and
`FundamentalGroup.fromPath` on the constant path class. If endpoint casts hide the constant maps, compare the resulting whole `Path` by `apply
Path.ext; funext t` before reducing the class. At each `j\), `Finsupp.single_add` and `neg_add_cancel` cancel the terms with the actual paired label.
`Fintype.sum_option`, `Fintype.sum_sum_type` and `Finset.sum_add_distrib` separate the reserved term and combine the same-index residual terms. The
empty `J` case is included. `GroupRingSignPairing` takes a zero total; here the original reserved term remains, and the explicit residual index
pairing is already fixed.

Carry the new selected clause through the same `hExpanded` tail in `protectedCommonUnitSphereFamilyProperty`. Reuse `χ/V/ηOld/e/μ/σ/a/b`, the whole
old `hold/hSphere` and the same selected witnesses. In normalization reuse
`⟨ε,hε,N,Z,G',hH,hFH,hΩ,hFΩ,hρ,hFρ,hδ,hrooms,hleft,hright,hswap,hfront,hcuts,hcompare,htransport,hwhole,hE,hFamily⟩` and replace only the last
property by its extension. In the original wrapper retain the old Ready branches with `Exists.imp` and `andMapKeepingLeft`; preserve `hmark` and `r<R`
as actual leaf suppliers. The final `∀ T hT w` uses the public common-unit producer once and upgrades that same returned tuple. The forget projection
removes only the added labels/sum.

## Source pins and remaining geometry

- Common original entry and tuple. [Main:95](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitMain.lean:95), [Core:95](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitCore.lean:95), [Ready:162](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitTarget.lean:162), [normalization:93](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitNormalization.lean:93), [family selected and outer:112](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_unit_ledger/source/OriginalCommonUnitFamilyTarget.lean:112). Proof C6cb7b506, source I d338d055.
- Exact old facts. [fixed sphere:92](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_expanded_sphere_ledger_application/source/OriginalExpandedLedgerFamilyTarget.lean:92), [cut and expanded hits:22](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_expanded_sphere_residual_ledger/source/ExpandedSphereResidualTarget.lean:22), [old inverse coordinate:150](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_cap_coord_hemisphere_identification/source/CapCoordHemisphereCore.lean:150), [deep cores:25](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_cap_pairing/source/CapPairingTarget.lean:25).
- Phase predecessor first `OriginalResidualWhiskerMain` from this exact scope's parent, [Main:17](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_residual_whisker_labels/source/OriginalResidualWhiskerMain.lean:17), proof Cf9333ecac, V a14df25d. The new [zero adapter target:18](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_residual_group_labels/source/OriginalZeroWhiskerTarget.lean:18) and [tracked target:15](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_residual_group_labels/source/TrackedWhiskerTarget.lean:15) now have actual TrackedWhisker001 and OriginalZeroWhiskerCore003 proof evidence. Core004 is a linter cleanup at this observation. The original-family lift of these results and the finite bookkeeping are separate proof tasks.
- The actual first `WhiskeredLabelTarget`, `SimplyConnectedSourceComparison`, and `SphereArcLift` objects resolve from codex-3 `whiskered_whitney_nullhomotopy`. [Label definition:37](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/source/WhiskeredLabelTarget.lean:37), [source-choice theorem:13](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/source/SimplyConnectedSourceComparison.lean:13), [metric sphere instance adapter:54](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/whiskered_whitney_nullhomotopy/source/SphereArcLift.lean:54).

The group is the actual `FundamentalGroup X (f y0)`. To apply a later consumer in a smaller open set or another working level requires proof that the
same homotopies and labels transport there. The actual clean arc pair still needs physical injectivity of each chosen mapped arc and interior
avoidance of the entire common image. On the immersed sphere, avoiding finitely many source points or using the central meridian alone supplies
neither of those properties. Group labels and the signed sum do not supply the prescribed Whitney normal winding, an embedded disk, DET, infinite
Casson control or the original theorem.
