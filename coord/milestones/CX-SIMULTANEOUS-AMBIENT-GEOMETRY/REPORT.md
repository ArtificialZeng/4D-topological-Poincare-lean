# Simultaneous ambient geometry — independent milestone review

**Recommendation: PASS for the exact scoped theorem contracts.**
This is an independent Codex review; the reviewer is not an author of these
21 candidate mathematical sources. Integration remains root's decision.
No final Poincare, DET or Whitney theorem is accepted by this report.

## Frozen scope and actual verification

| Candidate | Frozen proof commit | Math sources | Owned declarations | Result |
| --- | --- | ---: | ---: | --- |
| Actual whole-tube compact ambient family, Codex | `7478865e6aca70062a1ad0fd0305243d04fddae6` | 10 | 120 | PASS |
| Finite common Sard/transverse slices, external DeepSeek DS092 | `dc97edbe98c82878e4eb90918ad1611ce33effb6` | 2 | 3 | PASS |
| Simultaneous finite actual ambient family, Codex | `d226e1289f9b157e65f3df757350b41cbada05c4` | 9 | 128 | PASS |
| **Combined** | source manifests pin every file | **21** | **251** | **PASS** |

Every candidate was read from the exact immutable Git object, checked against
its current author's bytes, and copied into the review's private `snapshot/`.
All 21 proof bodies were read. They were compiled once, in dependency order,
with official Lean **4.35.0** into new private physical `objects/`. All candidate
object banks discovered in the author search path were excluded; their four
occurrences are recorded in `excluded_candidate_banks.json`. Every fresh
mathematical target and the independent audit exited **0**, with **0 warnings**.

All 251 declarations, including generated/private definitions, have transitive
axioms contained in `propext`, `Classical.choice`, `Quot.sound`. The independent
reflection gate rejects owned axioms, unsafe/partial declarations and
`implementedBy`; no exception was added for generated runtime helpers. Selected
exact terminal types and `#print axioms` are in `build/Audit-001.log`.
The current direct `List.rec` finite composite passes this strict gate.

The old normal-framing and ODE/reference sources were NOT rebuilt or counted as
new work. Existing dependencies, including the earlier accepted normal chain
and the eleven supplied reference ODE objects, were reused. This report does
not re-audit or hash the whole old library. Copies in `snapshot/` and this
review's code are evidence, not additional mathematical achievements.

## Interface/semantic audit

All paths below are relative to `snapshot/`; `source_manifest.json` provides
the full original worktree path, exact Git path, commit, ownership and SHA256.

| Interface actually checked | Exact principal declaration | Result and evidence |
| --- | --- | --- |
| Genuine compact normal-plane field and all-time dynamics | `Poincare4D.ActualTubeParallelAmbientIsotopy.compactPlaneFlow_domain_univ` | PASS. `NormalPlaneCutoff` defines a real smooth bump; `CompactNormalPlaneFlow` proves exterior stationarity by uniqueness, compact confinement in `insert x K`, then actual all-time existence from the existing escape theorem. No complete-flow input. |
| Correct whole original sphere track | `Poincare4D.ActualTubeParallelAmbientIsotopy.actualTubeAmbientDiffeomorph_zero_section` | PASS. Actual ODE plateau gives `t • a` for every old `u : CellBoundary 3` and all `t ∈ [0,1]`; old sphere and new parallel sphere are not identified. |
| True ambient extension through old tube edge | `Poincare4D.ActualTubeParallelAmbientIsotopy.extendCompactDiffeomorph` | PASS. Same old open `O`, compact core inside it, identity on the closed-core complement; the actual inverse is extended and its smoothness proved. No global boundarylessness of X. |
| One common normal value for all comparison maps | `Poincare4D.NormalTubeParallelTransversality.exists_small_common_regular_normal_value` | PASS. DS092 forms a finite union of actual Sard-null bad sets and picks ONE small `a` outside that union, then proves regularity for EVERY j. Empty finite index types are allowed without an invalid witness combination. |
| Common normal value gives transverse finite meetings | `Poincare4D.NormalTubeParallelTransversality.exists_small_common_finite_transverse_parallel_slice` | PASS. Same `a` is used for every j; actual source smoothness and existing normal frames remain genuine explicit inputs, while regular-value/transversality/finite-meeting conclusions are produced. |
| Smaller support retains original radius/domain/coordinates | `Poincare4D.SimultaneousFiniteAmbientTransversality.controlledNormalFlow_mem_old_ball` | PASS. Small-cutoff flow on E2 is proved to preserve the OLD larger normal ball using its real inverse and exterior stationarity. `controlledTubeAmbient_one_zero` still returns old `T_i(a_i,u)`, not a rescaled or substituted tube. |
| Original zero separation produces real support separation | `Poincare4D.SimultaneousFiniteAmbientTransversality.exists_separatedTubeSupports` | PASS. Actual finite tube-radius theorem is applied to original whole tubes and pairwise disjoint original zero ranges; the real smaller closed cores are contained in those original tubes and avoid original closed C. Expanded original tubes need not be disjoint. |
| Single composite acts correctly on every support | `Poincare4D.SimultaneousFiniteAmbientTransversality.finiteAmbientCompose_on_core` | PASS. `ambient_preserves_core` proves own-core invariance from bijectivity plus exterior identity. Other maps fix that whole core, including points after they move. Nodup `Finset.univ.toList` gives one actual finite composition. |
| Same global family moves all original spheres | `Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_endpoint` | PASS. Every original zero point is in its actual core; the SAME composite equals its local map there, and the whole-sphere endpoint is proved in unscaled original normal coordinates. Not `∀i, ∃` unrelated ambient maps. |
| All-pair transversality and moved-family separation | `Poincare4D.SimultaneousFiniteAmbientTransversality.exists_simultaneous_finite_ambient_transversality` | PASS. One produced `D` has `a_i` simultaneously transverse against all original j. The SAME global moved maps equal those slices, with correct dependent meeting-equality transport. Pairwise disjointness of moved spheres follows from the proved support cores. |
| Original protected set fixed pointwise | `Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousAmbient_protected` | PASS. Final producer starts from original zero avoidance of closed C and internally shrinks supports. Desired support separation/fixing is not a final input. |
| Joint inverse and actual space-time diffeomorphism | `Poincare4D.SimultaneousFiniteAmbientTransversality.simultaneousProductDiffeomorph` | PASS. Each real local inverse is negative time; inverse finite composite order is handled explicitly. Both directions on X × REAL time are jointly C∞ and time is unchanged. |
| Literal full level and both physical ends | `Poincare4D.SimultaneousFiniteAmbientTransversality.exists_actual_level_simultaneous_ambient_protecting_ends` | PASS. Uses canonical `bandLevelChartedSpace` on `FullLevel U g t`. The original physical-end set is proved closed from actual native boundary classification. Native-interior original zeros avoid it; the SAME simultaneous family fixes both ends pointwise for all real times. |
| Original index-two JointFamily tube avoids physical ends | `Poincare4D.ActualTubeParallelAmbientIsotopy.actualJointBandAmbientBelt_fixes_ends` | PASS. Real reindexing of the SAME actual chart plus `jointBeltTube_native_interior`, and the SAME regular-band maps, discharge the tube-interior requirement. An arbitrary input chart is not silently assumed interior. |

## Genuine remaining application inputs

| Downstream use | Status | Precise reason |
| --- | --- | --- |
| Applying this simultaneous family to arbitrary independently transported original Morse belts on one common level | **MISSING** | These theorems honestly require actual SAME-level whole tubes and pairwise disjoint OLD zero ranges. Disjointness of spheres originally at different energies does not imply disjointness after different transport maps or times. The new theorems do not supply that general original-Morse family. |
| Replacing the original handle attaching maps/framing using the level motion | **MISSING** | The actual isotopy must still be extended through a genuine original regular collar and connected to faithful original attaching/adjunction transport. No such conclusion is asserted merely from the level isotopy. |
| Signed cancellation, dual spheres, Whitney framing/disk/move, DET, 2/3 cancellation, proper product | **MISSING** | None is a conclusion of these 21 sources. Transverse finite intersections are not geometric cancellation or embedded Whitney disks. |

These missing downstream applications do not invalidate the accurately scoped
proved contracts. No substantive contradiction, extra hidden desired conclusion,
empty/vacuous target substitution, circular proof or false boundaryless-W premise
was found in the reviewed candidates.

## Cache event and engineering provenance

The first author's report explicitly records an earlier directory-alias build
incident: three previously absent reference caches (`EuclideanCk`,
`EuclideanLocalCk`, `LocalIntegralCurve`) were added through an old namespace
alias into an older cache. The author records no pre-existing source/object
overwrite; this independent milestone review does not fabricate a retrospective
whole-cache census. It does NOT claim that the older cache was untouched.

The corrected reference builder was read. It creates physical namespace
directories, physical owned output files, and reused leaf aliases. The current
11 required reference targets and their namespace ancestors were checked to be
physical, not writable directory aliases (`reference_reuse_topology.json`).
This peer invoked no reference builder and wrote only its new private evidence
scope. The historical additions were preserved, not deleted. All 21 candidate
proofs were nevertheless built independently into fresh private outputs.

## Acceptance boundary

Formal verification and this model's scoped semantic review: **PASS**.
Independent human expert semantic certification: **NOT PERFORMED**.
Git integration/MERGED: **ROOT ACTION, NOT CLAIMED HERE**.
Freedman 4D topological Poincare formalization: **NOT COMPLETE**.
