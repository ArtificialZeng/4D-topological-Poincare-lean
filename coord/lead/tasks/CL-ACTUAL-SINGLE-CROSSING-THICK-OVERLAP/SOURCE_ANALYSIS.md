# Next actual single-crossing / whole attaching-overlap producer

Bounded read-only source analysis. No Lean compilation, Git, model invocation, census, mathematical source edit or Whitney-collar work. Claude common-level CP3 (`f8a6d8bd8`, parent pin, ALL44) is complete; its older W11 report saying no common-level sphere/chart API is stale.

Aliases: **C**=`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/`; **Q**=`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/`; **H**=`/Users/zeng/Lean4D-worktrees/codex/research/parallel_codex/proper_morse_handle_attachment/`.

## Decision

**A single actual transverse sphere intersection already supplies the local standard crossing chart, but the inspected code does not yet export a theorem identifying the WHOLE restricted original 3-handle attaching region against the actual 2-belt neighborhood with one closed standard bidisk.** This is a useful next bounded W11 task. It must include the all-normal-parameter old-handle equation, not stop at another compact-avoidance wrapper. Even this overlap does not finish M3: the belt neighborhood still needs identification with the actual first-handle-plus-collar trace/free face.

## Existing exact APIs: consume these rather than recreate them

| Existing qualified name | Path and actual signature/output |
|---|---|
| `Poincare4D.FramedSphereTransport.bandBeltTube` / `.bandAttachingTube` | C `actual_framed_sphere_transport/ActualBand{Belt,Attaching}Tube.lean:30`. For SAME `D₂/D₃`, source-level memberships, SAME `B : SmoothTransportFamily U g hg a b R` and `t,ht`, gives `NormalSphereProduct (handleRadius Dᵢ) ≃ₘ⟮NormalProductModel,𝓡∂4⟯ transportedTubeOpen (B.maps source hs t ht) oldTubeOpen`. Full original normal coordinates are retained. |
| Same namespace `.bandBeltTube_apply_val`, `.bandAttachingTube_apply_val` | Same files:42. **Every** tube point maps to `B.maps _ hs t ht (beltTubeMap/attachingTubeMap D w)`. `.band…Tube_inverse_original_coordinates` undoes B first, then the literal old inverse; `.band…Tube_zero_section` gives the actual original sphere, and `.band…Tube_ends` retains both physical ends. |
| `Poincare4D.ActualTransverseSphereCornerChart.ActualCornerChart` | C `actual_transverse_sphere_corner_chart/ActualTransverseCornerChart.lean:137`. Actual `OpenPartialHomeomorph X (E2×E2)`, source contains meeting, is contained in BOTH tube opens, both maps smooth, `chart = pairedNormal` on source, center 0, and first/second coordinate zero iff the respective whole original slice. |
| `…ActualTransverseSphereCornerChart.exists_actual_band_corner_chart` | Same file:275. Given SAME D₂/D₃/B/t, actual parallel belt parameter `a'`, an actual meeting `u,v,h`, and `MeetTransverseAt` of the actual sphere maps, **produces** the corner chart for SAME `bandBeltTube`, `bandAttachingTube` and attaching zero slice. No desired chart input, no global Boundaryless. Set `a'=0` for original zero belt. |
| `Poincare4D.ActualCommonLevelPair.cp1Target_holds`, `.cp2Target_holds`, `.cp3Target_holds` | Q `actual_common_level_pair/source/ActualCommonLevel{Pair,Component}.lean`. Original adjacent charts are genuinely shrunk, one B serves both; actual maps factor through the SAME actual component at a real meeting. CP3 produces the chart and proves **local** intersection uniqueness in its source. It neither assumes/proves global singleton incidence nor closes M3. |
| `Poincare4D.ActualNormalTubeObstacleAvoidance.exists_uniform_normal_radius` | C `actual_normal_tube_obstacle_avoidance/UniformNormalNeighborhood.lean:12`: `hr:0<r`, continuous `T : ({x:E // ‖x‖<r}×S)→Z`, `[CompactSpace S]`, closed K and whole zero-section avoidance → `∃ε,0<ε ∧ ε≤r ∧ ∀x,‖x.val‖≤ε→∀s,T(x,s)∉K`. Already protects CLOSED normal disks uniformly over the whole sphere. |
| `Poincare4D.FiniteNormalTubeSeparation.exists_finite_separated_tube_radii` | C `actual_finite_normal_tube_separation/FiniteTubeRadii.lean:15`. Simultaneous actual tube radii/separation from **disjoint** compact zero sections and closed obstacles. Not directly applicable to two spheres sharing the crossing point; do not assert its disjoint-zero premise. |
| `Poincare4D.ActualMovedBeltCriticalTube.movedBeltWholeTube`, `.movedBeltWholeTube_zero`, `.canonicalMovedBeltFullTube_of_framing`, `.exists_original_moved_belt_critical_tube` | C `actual_moved_belt_critical_tube/{Actual,Original}MovedBeltCriticalTube.lean`. A whole original tube, SAME time-one ambient move, actual canonical q-complement crossing, one uniform closed normal radius and full outgoing diffeomorphism are proved. Not a singleton-intersection or M3 theorem. This particular crossing has q index TWO: it is not automatically the index-three cancelling handle. Retained frame-vs-Tout derivative coherence is explicitly still separate in its report. |
| `Poincare4D.ProperMorseHandleAttachment.closedHandle`, `.handleAttaching`, `.handleAdjunctionHomeomorph` | H `ClosedHandleRealization.lean:44,154,198` (locate by declaration if lines drift). `closedHandle D p = D.χ(modelHandleMap … p)`, genuine closed embedding; `handleAttaching : AttachingRegion k (n-k)→X`; whole lower overlap iff `‖p.1‖=1`; handle adjunction realizes **lower sublevel ∪ whole actual handle**, not automatically a whole higher sublevel. |
| `Poincare4D.TwoCommonCriticalAttachments.secondAttaching`, `.twoCommonModel`, `.twoCommonUpperHomeomorph`, `.secondAttaching_original_point` | C `actual_two_common_critical_attachments/TwoCommonCriticalModel.lean:38–81`. The full actual second cut attaching map is `(previousRealization …).symm ∘ A₂.cut.attaching`; seam is exact, realization maps each whole cell through J₂. `Poincare4D.TwoCommonCriticalAttachments.twoCommonUpper_complete_trace` (`TwoCommonCriticalTraces.lean`, same directory) and retains both stages' whole end-cell contributions. These are quotient/cell realization identities, not the desired thick-handle-to-band-tube comparison. |

## Crucial geometric distinction: the full belt tube is not the original closed handle face

From C `actual_morse_level_spheres/BeltNormalCoordinates.lean:17`, the actual belt normal tube has coordinates
`(negative=n, positive=sqrt(r₂²+‖n‖²) • u)` at height `c₂+r₂²/2`.
The literal `closedHandle D₂` has positive coordinate `r₂ • v`, with `‖v‖≤1` (H formula). Therefore when `n≠0`, the belt-tube point is **outside** that original closed handle. In fact the original closed handle meets this upper level only in the belt sphere. Chart injectivity on the proved source domains makes this a literal geometric distinction.

So claiming `full belt tube ⊆ closedHandle D₂` is false. It becomes a neighborhood of the belt in the actual **post-handle upper boundary/regular trace**, which must be built and marked. A formula for that whole trace, compatible with `CommonCrossing.homeo` cell copies and B, is the real M3 realization obligation. CP3's gap shrinking explicitly does not preserve the old whole cells; matching their centers/χ alone does not identify the realized trace.

The 3-handle side is more direct: its attaching tube is on the true lower level. For `0<δ<r₃`, the whole narrowed attaching face is the actual old `handleAttaching D₃ (u, (δ/r₃) • v)` for `u:S²`, `v:ClosedCell 2`. It has precisely the same formula as `attachingTubeMap D₃ (δ • v,u)`; the negative factor is `sqrt(2*handleHeight D₃+δ²*‖v‖²)`. This equality (including ALL v and the closed normal boundary) must be proved, then transported by the SAME B. A zero-section equality does not replace it.

## Recommended actual W11 raw Target

Freeze a new `nativeSingleCrossingAttachingOverlapTarget` using the **unchanged original-band binder of `exists_actual_band_corner_chart`**, but with zero belt and original attaching sphere. Put
`V = FullLevel U g t`, `β=bandBeltSphere D₂ h₂ B t ht`, `α=bandAttachingSphere D₃ h₃ B t ht`, and T₂/T₃ exactly their existing full tubes. Raw extra hypotheses are only

```lean
(u v : CellBoundary 3) (h : β u = α v)
(hsingle : range β ∩ range α = {β u})
(htrans : MeetTransverseAt β α u v h)
```

For `i=2,3`, define the independently specified **closed** whole tube
`Nᵢ δ = {x | ∃w : NormalSphereProduct rᵢ, ‖w.1.val‖≤δ ∧ (Tᵢ w).val=x}`.
For the actual whole original 3-handle define

```lean
-- nδ(v) is the literal ClosedCell-2 value (δ/r₃) • v.val, with its norm proof.
attach3δ (uv : AttachingRegion 3 2) : V :=
  B.maps _ h₃ t ht
    ⟨handleAttaching D₃ (uv.1, nδ uv.2), handleAttaching_value D₃ _⟩
```

The required OUTPUT, not an input certificate, is:

```lean
∃ δ : ℝ, 0<δ ∧ δ<min r₂ r₃ ∧
∃ C : ActualCornerChart O₂ T₂ O₃ T₃ zero₂ zero₃ (β u),
  (∀ uv, attach3δ uv = (T₃ (⟨δ • uv.2.val, norm_proof⟩,uv.1)).val) ∧
  range attach3δ = N₃ δ ∧
  N₂ δ ∩ range attach3δ ⊆ C.chart.source ∧
  closedBall (0:E2) δ ×ˢ closedBall (0:E2) δ ⊆ C.chart.target ∧
  C.chart '' (N₂ δ ∩ range attach3δ) =
    closedBall (0:E2) δ ×ˢ closedBall (0:E2) δ
```

This is an uncompiled explicit-form specification: expand the already existing atlas instances, normal-ball norm proofs and `nδ` subtype proof when freezing. It retains SAME B/D₂/D₃/g/W/spheres/full tube parameterizations. No desired radius, overlap, product or reparametrization is a raw hypothesis. For nonzero parallel `a'`, replace the first normal bound by `‖w.1.val-a'.val‖≤δ` and require `δ<r₂-‖a'.val‖`, or consume the already constructed actual ambient re-centering diffeomorphism; silently using a zero-centered bound is wrong.

## Short proof route and real downstream consumer

1. Obtain C from the existing actual corner producer; shrink a target ball at 0 to contain a closed bidisk.
2. Reuse `exists_uniform_normal_radius` on the **product** normal variable and compact `S²×S²`, with closed bad set `{(x,y):V×V | x=y ∧ x∉C.chart.source}`. Global hsingle makes the zero section avoid it. This produces simultaneous localization of all thick-tube intersections. No new generic avoidance framework is needed.
3. Prove the all-parameter old `handleAttaching` formula, then `range attach3δ=N₃δ`, by actual normal scaling/inverse. `coordinate_eq=pairedNormal` now proves BOTH inclusions of the exact bidisk equality. This is the main marked-thickness contract, not merely a radius lemma.
4. **M3 consumer:** use that literal attaching overlap as the one standard meridian region while constructing a homeomorphism of the actual two-handle-plus-collar triad to `Poincare4D.Geometric23Cancellation.ReferencePair`'s reference 2/3 pair. Q `reference_23_pair_model/source/ReferencePairModelTarget.lean` already fixes `StandardHandle 2 3`, `StandardHandle 3 2`, attaching regions and sphere inclusions; `.cp3Target_holds` supplies the MODEL product. Do not repeat domain normalization or dome absorption.

The next genuinely larger missing producer remains the compatible actual thick first-handle trace/free-face parametrization and ambient reparametrization extending the meridian-region chart, relative to original lower face and vertical side. A homeomorphism *assumed* between the actual trace and the model would hide M3. `CommonCrossing` and two-stage seam/trace laws are available consumers to retain identities, but their currently exposed interfaces do not equate the band tubes to the whole realized thick cells. Also, moving a sphere into a model can leave global attaching/knotted data; localization alone is not that ambient reparametrization.

**Dispatch:** assign W11 this whole narrowed attaching-face/one-bidisk packet, followed by the literal first-handle-plus-collar free-face comparison. Do not assign C3's Whitney collar or repeat compact avoidance. Actual singleton incidence is an honest future Whitney/DET input; this packet neither manufactures it nor finishes W11, global normalization, DET, proper product or Poincare.

## Root-selected stronger producer: actual domed handle-plus-collar bridge

**Prefer this substantive task over doing only the short attaching-face identity above**, if W11 owns the whole next packet. Existing `actual_whole_handle_free_frontier` proves normal/roof frontier laws for original physical bottom/top HALF-handles (`CofinalFamily`, clock coordinates); it does not supply an interior Morse dome. Existing `actual_critical_closed_tube_seam` identifies four-dimensional incoming/outgoing level complements and exact normal seams, and explicitly leaves the full five-dimensional handle trace open. Neither duplicates this proposal.

Correct constants on SAME index-two D: `m=min D.R D.smoothRadius`, `r0=handleRadius D=m/4`, `h0=handleHeight D=r0²`; choose **independent negative width** `s=2*r0`. Define on `StandardHandle 2 3`
`domeD (x,y) = D.χ(recombine two_le_five (s • x.val) (sqrt(r0²+‖s • x.val‖²) • y.val))`.
Its independently specified coordinate image is `‖neg‖≤s ∧ ‖pos‖²≤r0²+‖neg‖²`. Total Morse norm is at most `sqrt(r0²+2*s²)=3*r0=3m/4<m`, so the whole closed image stays in the SAME source and smooth chart. Original `closedHandle D` has `‖neg‖≤sqrt3*r0<s` and `‖pos‖≤r0`, hence is contained. Explicit inverse is `(neg/s, pos/sqrt(r0²+‖neg‖²))`; establish real closed embedding/homeomorphism to that independently specified image.

The original suggested one-radius formula using negative width r0 does **not** contain `closedHandle D`: the old negative coordinate reaches sqrt3*r0. Even choosing width sqrt2*r0 to preserve the exact old core is insufficient. With s=2*r0, the belt remains **literally the old belt**, the whole positive boundary lies at `c+r0²/2`, and each `‖n‖<r0` free-face point at source `(n/s,u)` equals the literal `beltTubeMap D(n,u)`. The entire old core is retained as a marked subdisk, but the new full core is larger; exact equality of full cores must NOT be asserted.

Critical raw relative condition: on this dome the old lower sublevel is **exactly** the curved cap
`-s²*‖x‖²+(r0²+s²*‖x‖²)*‖y‖²≤-2*h0`, **not** `‖x‖=1`. Thus a source homeomorphism onto the dome is not by itself a standard handle attachment relative to the old lower set. The first meaningful whole-trace task must construct the marked relative union/collar equivalence with this cap included, retaining old lower points and the exact old-handle inclusion, and identify its outgoing full tube with SAME B after transport. No `HasDomeRealization` or preexisting product may be an input.

**Raw target to freeze:** from ONLY original D, its actual chart bounds and the existing real regular-collar/trace data, produce `domeD`'s closed-embedding/independent-image theorem, old-handle containment, literal belt and full tube face equations, exact lower-cap iff, then an explicit SAME-W relative comparison of `oldLower ∪ range(closedHandle D)` with the domed trace plus its actual regular collar, preserving oldLower/vertical-side marks and giving all forward/inverse seam equations. The second part must spell out the actual collar subset and its old inclusion/endpoint maps; its definition is the true unprovided realization data, not a free successful-collar premise. The current `CommonCrossing` interface does not expose it.

**M3 consumer:** combine that real first-handle upper-face realization with the actual narrowed 3-attaching-face/single-bidisk contract above; then construct the meridian reparametrization to the existing reference cancelling pair. This is geometrically substantive, uses Claude's already proved dome/model work, and remains independent of C3's Whitney collar. Feasibility: explicit chart dome and bounds are bounded algebra/embedding work; the marked old-union/regular-collar comparison is the hard actual M3 leaf. Do not claim it follows from containment or a sphere-level corner chart.

## Read-source pins
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_framed_sphere_transport/ActualBandBeltTube.lean` — `feb57647eb3644971b2e5eb0ec49d8364233e71aaf26327676bfa7aef8170e3d`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_framed_sphere_transport/ActualBandAttachingTube.lean` — `c5d193d3d058adfa1d8b72659741df7450f33975b20436de6f0d17773137c3a8`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_transverse_sphere_corner_chart/ActualTransverseCornerChart.lean` — `eef18d188e2331db58116fc956f9dcc2afcacd279eab8710d5d5b01328d64ef7`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_moved_belt_critical_tube/ActualMovedBeltCriticalTube.lean` — `df23d2e4b5a61eb9822d08e55fdb55cfcdc66ccc9fbffd6d01544f297f65e0bc`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_two_common_critical_attachments/TwoCommonCriticalModel.lean` — `309a1ab461b8ba77b47815b1989da810b555ac559b52a0c6e6e5248d483fd503`.
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_common_level_pair/source/ActualCommonLevelComponent.lean` — `97c01116ca0aa0f614817b7e68780c2c2a06e51d4a0dab9e835ab82209c86602`.
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/reference_23_pair_model/source/ReferencePairModelTarget.lean` — `ae3fd738b72d03dac54e4a113b0772df7ae9eb998471047233f871598fc0f1d4`.
- `/Users/zeng/Lean4D-worktrees/codex/research/parallel_codex/proper_morse_handle_attachment/ClosedHandleRealization.lean` — `d27a02ff253f676757f3dfa0ab99d5c6f32769dd97705834d6465450f51912a8`.
