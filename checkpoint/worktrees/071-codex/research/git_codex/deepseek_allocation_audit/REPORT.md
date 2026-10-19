# DeepSeek allocation audit — bounded immutable snapshot

This is a read-only source/receipt/specification audit, not a new kernel or full independent semantic acceptance. The live DeepSeek worktree was not read, edited or executed. Git was used only to read committed blobs and ancestry. No Lean or model was run. The complete committed handoff/proposal and selected actual source declarations/proofs were checked; the earlier p309 primary-source reading is reused. Exact blob hashes are in snapshot.json.

## Snapshot and actual verification boundary

Locked agent/deepseek HEAD:49a99422803f09c660bb62cfbcb3fb8440207a27. Actual last mathematical-source commit:910b8426b8cc5bb9a688c83a4bae98669b68ea54. TubeAssembly.lean is3923lines, SHA49f9ad0a8e3d30f04e98b7a51548cbb1e0ed34c907d92044aa71c481f1734dfc. Old independently checked source is3f3d9628 (1762lines,143owned). Its independent acceptance does not extend automatically to the later source.

The latest committed author receipt20261018T113621Z has AUTHOR_KERNEL_PASS_PENDING_PEER,532owned and successful all-owned/standard-three-axiom/safety query. Its source SHA EXACTLY matches the locked Git blob. It records start/end HEAD69210cd2 because the author checked the subsequently committed working source; this is source-byte matching, not a claim that the receipt names proof commit910b8426. There are75 warnings in the recorded source run, so this is exit0, not zero diagnostics. The driver explicitly supplies NO inherited dependency-cache hash lock. Objects themselves were not read from the active worktree and no fresh gate is claimed here. The last proof commit is not an ancestor of integration HEAD ea3016c5c6f7b94c03d34f68ebee037d8ade1511 at this check. The handoff itself makes no MERGED claim. Concrete CLI model/settings require separate runtime metadata; Git authorship identifies DeepSeek ownership, not a uniquely inferred model.

## What changed mathematically after the old143 snapshot

1. Genuine bounded Euclidean geometry: separation of a point outside closedConvexHull(K), orthogonal splitting and an actual half-space coordinate, interior/frontier identities, and an actual single-tube datum avoiding K. The hypothesis is the STRONG p∉closedConvexHull(K), not merely p∉K. In singleTubeData the disc is the coordinate preimage of modelDisc, not an arbitrary preassigned disc. In particular the input p is not proved to lie in that disc: its axial coordinate is r, whereas modelDisc is centred at axial coordinate1. This does not produce the general anchored manifold tubes needed at the omitted points.
2. Genuine topological tool: exists_locallyFinite_open_superset turns a locally finite pairwise-disjoint CLOSED family into locally finite open supersets in a paracompact space. It does not output pairwise-disjoint open supersets or closed normal tubes. The heads/tails and exhaustion criteria are useful proved LF criteria but still require the stated actual containments.
3. Genuine conditional chart bridge: halfspaceCoordinateOfChart/TubeChart.ofChart prove the coordinate, interior and boundary matching from an ALREADY supplied open chart that maps an ALREADY supplied closed tube exactly to the half-space. These remove downstream matching proof work; they do not construct those charts or tubes from rays.
4. The various TubeChartProducer/ChartFamilyData/FlatChartFamily conversions, accessor laws, one/two-slab examples and wrapper end-to-end theorems mainly package or instantiate existing data. FlatChartFamily still INPUTS U_i,φ_i,T_i, original-M closedness, exact half-space coverage, tube disjointness and LF chart domains (source3804–3814). Its disc is then DEFINED from the coordinates (3836–3838). These structures do not close the existential general-position/tubular-neighborhood gap. They also do not record prescribed starts p_i or ensure generated discs contain those starts.
5. A genuine additional model calculation proves strict monotonicity/surjectivity and homeomorphism slices of a compactly supported bump push. This is a valid independent disc-displacement direction, but its disjointness theorem concerns bumpPush(image of modelDisc), not the range of the entire source. It cannot satisfy the p309 range-omission hypothesis and does not close the current tube producer.

Thus rapid source/commit growth demonstrates successful local Lean implementation and proof bookkeeping. Neither532declarations nor the many commits is a project completion measure. The critical general producer is STILL OPEN: original locally finite proper continuous paths must become actual proper locally-flat embedded disjoint rays with LF whole images, and those rays must get genuine controlled global normal/product neighborhoods with the correct omitted-point/disc anchor. No expected normal/tube chart may be input under a new certificate name. No global triangulation or smooth atlas may be added to the original topological4-manifold hypotheses.

## Corrections accepted

The locked handoff§4b explicitly accepts Codex's primary p309 correction: Lashof requires an isotopy INTO AN OPEN SUBSET missing discs. Surjectivity onto the whole M is incompatible with omission of a nonempty disc. The bump result is now explicitly separated from that consumer. This corrects an earlier route misreading; it is not a defect in the reviewed143-declaration push-off proof.

The latest commit also accepts the independent BoxShrink missing-positive-radius specification correction, limits its earlier no-defect review, and marks that review BLOCKED/spec_change_required. That is useful evidence of correction responsiveness; it is not a new DeepSeek-authored mathematical closure. The separate CX110/CX111 source reviews similarly should be credited as reviews, not author proofs or fresh opposite-engineer kernel gates.

## Two proposed separate tasks

### DS002 — actual disjoint locally-flat proper ray producer (hard critical target)

Use a NEW scope, never DS001's source. For the SAME original topological M with T2, second countable, connected, noncompact, actual Euclidean4 charted structure (or the explicit LC/LPC consequences), countableι, starts p:ι→M, locally finite singleton family and Function.Injective p, genuinely produce e_i:[0,∞)→M with e_i(0)=p_i, continuous topological embedding, IsProperMap IN ORIGINAL M, pairwise-disjoint WHOLE ranges, locally finite range family and local flatness at every ray point INCLUDING the endpoint. Local flatness must be the actual pointwise ambient-chart straightening of the image to a line/half-line; it must not contain a global tube, normal chart or desired disjointness as an input. The existing CX109 LF proper path producer is reusable input evidence, not a replacement for these outputs. Distinct starts are necessary: LF alone permits repeated starts, which cannot have disjoint ranges. No one-endedness, smooth atlas or arbitrary4D triangulation assumption is permitted.

Direct consumer: the general-position portion of Lashof printed308 item7 and the future normal-tube construction. Nonempty calibration: standard Euclidean rays in ℝ×ℝ³ based at distinct transverse points. The bounded searches found no existing native locally-flat/general-position producer; this is research-level and a20minute attempt is not a promise of closure. If it cannot be proved, return the smallest actual proved step or exact obstruction, not another FlatChartFamily interface.

### DS003 — actual controlled disjoint locally-finite neighborhood producer (bounded first normal-tube input)

This is the recommended20minute independent task because direct normal-tube existence currently has no located API. For ANY paracompact Hausdorff M, any indexι, a closed locally finite pairwise-disjoint family S_i and arbitrary original open W_i⊃S_i, produce U_i with:

```lean
∃ U : ι → Set M,
  (∀ i, IsOpen (U i)) ∧ (∀ i, S i ⊆ U i) ∧
  (∀ i, closure (U i) ⊆ W i) ∧
  (∀ i j, i ≠ j → Disjoint (closure (U i)) (closure (U j))) ∧
  LocallyFinite (fun i => closure (U i))
```

No preexisting disjoint open family or LF-neighborhood certificate is input. Original S_i are the later proper embedded ray images, closed in original M. W_i can include avoidance of a protected closed set. This strengthens DS001's actual L4-a output and directly supplies separate LF corridors in which closed normal tubes can be built. A plausible proof uses normal shrinking against the LF closed union of the other S_j, the existing LF open expansion, deletion of the other closed expansions, then a final normal shrinking. Bounded Mathlib Separation/Paracompact/LocallyFinite searches found normal shrinking and LF refinement tools but no ready-made exact theorem; reuse any actual matching native theorem found rather than duplicate it. Nonempty countable calibration: S_n={n} in ℝ with prescribed small open intervals.

This second task DOES NOT close global normal/product tubes. The next strict normal-tube contract, once real proper locally-flat rays exist, must take ONLY that actual local-flat embedding data and prescribed corridor(s), then construct U_i⊂W_i and φ_i:U_i≃ₜℝ×ℝ³ with T_i=φ_i inverse-image HalfSpace CLOSED IN ORIGINAL M, LF/disjoint family and φ_i(p_i)=(1,0), ensuring the generated omitted disc genuinely contains original p_i. A global product/tube chart must not be an input. That full task is independently meaningful but likely too large for the current20minute window; assigning only another structure/bridge would not close it.

DS002 and DS003 can start independently in different files/worktrees: one creates the rays, the other proves the topological corridor producer abstractly. Their outputs compose later without competing for DS001 files or overlapping the current disk/point/formal comparison work. Each new mathematical source should have its own official fresh/all-owned/strict-safety evidence, exact source/object provenance and distinct review; no counts or standalone example is a substitute for its claimed producer.
