**PASS — bounded NONAUTHOR review of actual Casson009 ambient preprocessing and original filling extension.**

All seven frozen source bodies were read in full: 926 lines, comprising 896
mathematical and 30 auditor lines. No mathematical source defect was found.
Official Lean4.35.0 freshly compiled all seven whole sources into initially
absent independent objects, with zero diagnostics. Native ownership and recursive
axiom/safety queries pass for all182 owned declarations:176 mathematical and6
auditor, including76 generated/internal names and zero private names.

The proved result is an actual ambient homeomorphism of the SAME
`K=StandardDottedComplement.Space(1/2)`, with an actual extension using the SAME
original finite-radius filling comparison. It does **not** identify the original
corrected retained torus with the frozen independent correctedCandidate. The
source-to-mixedBand simultaneous placement and final reparameterization/framing
effect remain absent. ZeroFraming007 is already ROOT_ACCEPTED; it is not being
listed again as an unproved premise. Root acceptance and canonical integration
of this009 packet remain separate.

Reviewer: NONAUTHOR gpt-6.1-sol/max. Target: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009`. I read the complete HANDOFF,
MAP_AND_RESIDUAL, SPEC, verification, source-sha256, artifact manifest and
FREEZE_SCOPE, together with the seven actual source bodies and exact critical
reused consumers. The parent STEERING still describes the earlier005 assignment;
the current user instruction and resume006/RESUME govern this review. Neither
author sources nor stale status prose were edited.

| Whole source | Lines | All owned compiled | Generated/internal |
| --- | ---: | ---: | ---: |
| ClaspBandShear | 107 | 31 | 15 |
| ClaspShearBands | 96 | 14 | 5 |
| ClaspShearAmbient | 175 | 38 | 17 |
| ClaspShearConsumer | 146 | 23 | 9 |
| ClaspPeriodicShear | 210 | 39 | 13 |
| ClaspShearFilling | 162 | 31 | 12 |
| Audit009 | 30 | 6 | 5 |
| Total | 926 | 182 | 76 |

The 106 remaining names are public/noninternal/nonprivate (105 mathematical plus
the auditor main). All native safety flags are checked for every owned name,
not inferred from this classification. The exact source hashes, per-owner census,
and generated names are frozen in the JSON/TSV evidence.

1. **The full plane shear is constructed before it is localized.**
   [clip, slope and raw](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspBandShear.lean:13) defines
   `raw(a)(z)=z-i*a*clip(Re z)`, with inverse obtained by adding the same term.
   The real part is unchanged, so these are actual two-sided inverse formulas.
   Clipping gives `|clip|≤1`; for every closed cut time `|slope b t|≤2/3`, hence
   one uniform displacement bound on the WHOLE complex plane.

   The existing radial compactification is conjugated by `frame(w)=6(w-1/2)`.
   I read [RadialCompactification](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Homeomorph/RadialCompactification.lean:222):
   it is the actual compression conjugate inside norm2 and identity outside,
   with an explicit inverse and seam continuity from the bounded-displacement
   estimate. Its agreement theorem retains BOTH `‖input‖≤1` and `‖raw output‖≤1`.
   [plane](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspBandShear.lean:57) is therefore a full-plane homeomorphism fixed
   whenever `‖w-1/2‖≥1/3`, in both directions. The actual joint continuity theorems
   of ParametricRadialCompactification:16–106 supply forward and inverse continuity
   for this same uniformly bounded family, including the compactification seam.

2. **The whole frozen normal disks satisfy both agreement bounds.**
   In the SAME corrected band coordinates set `X=(1+Re v)Re q`,
   `Y=(1+Re v)Im q`, `s=0` or1 and `eps=+1` or-1 according to b. The actual
   reflected normal is

   ```text
   M = 1/2+Y/8 + i*(eps*X*Y-Im v)/8,
   t = s+3X/4.
   ```

   [actual_normal_formula](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearBands.lean:15) explicitly preserves the
   original normal reflection. The source's closed-disk estimates give
   `|XY|≤511/1000`, `|Re M-1/2|≤13/100`, `|Im M|≤7/100`, and for flatNormal
   the same real bound and imaginary bound9/100. Both original and flat frame
   norms are at most1 (`36*((13/100)^2+(9/100)^2)=9/10`). Thus the algebraic
   cancellation in raw_frame_actual:66 and the actual compactification agreement
   yield [plane_actual_band](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearBands.lean:80) for EVERY band parameter:

   ```text
   flatNormal = 1/2+Y/8 + i*(eps*(1/2-s)*Y/6-Im v/8).
   ```

   The inverse formula follows from this same homeomorphism's inverse law.
   No center restriction, open-disk replacement, lost rim, or missing image-norm
   assumption appears in this argument.

3. **The shear is extended over the actual sphere/cap and complete cut space.**
   [supportDisk_dome](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearAmbient.lean:21) puts the whole closed support
   disk of radius1/3 centered at1/2 strictly inside the actual dome:
   `‖w‖≤5/6` implies `(1/2)^2+‖w‖^2<1`. The actual complex dome chart is the one
   from CapDomeChart:175–202. It uses the SAME chosen capStraightening as
   radialBodyBall, with an exact dome-boundary formula. This is unrelated to an
   invented formula for the original chosen dumbbell straightening.

   [sphereMap](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearAmbient.lean:57) uses genuine compactly supported chart
   conjugation on the unit S2 in Euclidean E3. The native Conjugate and
   ConjugateFamily implementations were read: the compact support has closed
   inverse image in the sphere, and the family is uniformly identity outside
   that fixed closed set, so joint continuity also holds at the chart edge.
   Both the plane map and its inverse preserve the dome by injectivity and
   fixation outside the support.

   [continuous_radial_family](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearAmbient.lean:100) proves joint continuity
   of the actual radial extension. Away from zero it uses normalized direction
   and the joint sphere map. At zero it uses the exact identity
   `‖sphereRadialHomeomorph(f_t)(x)‖=‖x‖`, uniformly in t. The inverse family has
   the same argument. Conjugation through the actual radialBodyBall yields the
   complete `bodyMap b t : RBody ≃ₜ RBody` and both joint continuities. Finally
   cutHomeomorph:161 is the actual total homeomorphism
   `(t,p)↦(t,bodyMap b t p)` of `I×RBody`, with explicit inverse. Its foot formula
   at171 tracks `bodyMap b 0` and `bodyMap b 1` separately; it does not equate them.

   [radialBodyBall_domeBody and bodyMap_domeBody](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearConsumer.lean:25)
   proves the action on the literal spherical dome using the exact common cap
   map and the native extension's sphere restriction. It gives the entire
   targetBand image `straightBand` and inverse image at80–92. The original
   selected cap coordinates need not be prescribed in the interior.

4. **The first full cut shear really fails the ORIGINAL fold compatibility.**
   [full_cut_shear_not_fold_compatible](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearFilling.lean:110) supplies actual
   points: the two upper endpoint centers `q=+i,v=0`, in the false/true cut bands.
   Their original normals are both5/8 and their cut times are0 and1, so the
   original fold identifies them. Their new imaginary normals are respectively
   `eps/12` and `-eps/12`. The second complex coordinate of the folded images
   differs for both signs. This proves failure of descent for THIS first map,
   not an impossibility result for relative recognition. It is an expected
   negative theorem in the packet, not a falsely claimed successful descent.

5. **The repaired periodic family fixes BOTH complete feet and the whole generator.**
   [weight and retime](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspPeriodicShear.lean:14) uses
   `weight(t)=min(1,8*min(t,1-t))` in `[0,1]` and
   `retime(t)=1/2+(t-1/2)*weight(t)` in the SAME closed interval. Both endpoints
   retime to1/2. At this middle time the raw plane shear is identity, its actual
   compactification is identity, chart conjugation is identity, and the complete
   radial body map is identity, including its origin. These identities are
   proved on the ENTIRE respective spaces (PeriodicShear:41–81).

   periodicCut:98 instantiates its generic total-product helper with the
   already constructed bodyMap and both proved joint continuities. No wanted
   ambient-map certificate is an input to the final map. periodicCut_feet:101
   and periodicCut_symm_feet:111 quantify over EVERY `p:RBody` and both feet.
   They fix complete three-dimensional feet pointwise, not merely the two
   retained endpoint disks.

   The literal generator radius is
   `FiniteSingleCancellation.tubeRadius(oneSign b)`, unchanged and less than1/8.
   Every point of its closed normal disk satisfies
   `‖w-1/2‖≥1/2-‖w‖>3/8>1/3`, so the plane map fixes it for every time.
   [generatorDome and whole generator equations](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearConsumer.lean:94)
   transports this through the actual dome/body formula. periodicCut_generator:116
   proves fixation of the WHOLE actual lifted cylinder, including both attaching
   disks and all transverse rims.

6. **The complete repaired band formula is mixed; planarization has the stated strip.**
   [mixedNormal and its bounds](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspPeriodicShear.lean:132) is the explicit
   formula `(1-weight(t))*M+weight(t)*flatNormal`. Retiming scales the raw shear
   coefficient by weight, and the frame is affine with coefficients summing to1.
   Convexity of the closed unit disk proves the output frame norm bound in153;
   the original input frame bound is retained separately. The compactification
   agreement therefore applies to EVERY closed band parameter, giving
   periodicCut_targetBand:185 with the actual mixedDome/mixedBand values.

   The term `-Im(v)/8` and the real/radial dependence on v are retained in both
   normals. Weight0 at the two ends returns exactly the original end disks.
   The theorem periodicCut_central_band:195 asserts the flat formula only for
   `1/8≤bandTime≤7/8`, where weight1. It does not claim whole-band planarization
   for the repaired map. On the old two central crossing centers, the frozen
   `Re(q)=±2/3` coordinates give time1/2; this explains the central-crossing
   statement without changing the global strip qualification.

7. **The actual full fold fibers descend in both directions, giving a genuine K-homeomorphism.**
   [directionCut_fibers](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearFilling.lean:24) uses the COMPLETE
   StandardSliceCut.fold_eq_iff:100: equal body coordinate and equal times, or
   the two opposite closed endpoint times. Equal points are immediate. Endpoint
   pairs remain matching because both entire feet are fixed. This works for
   forward and inverse maps by the backward Bool. It therefore proves both
   preservation and reflection of the original full fibers, not just an
   endpoint check on selected bands.

   liftValue chooses an actual fold preimage using the proved surjectivity;
   liftValue_fold:41 makes the result independent of that choice. The original
   fold is a quotient map (actual compact cut space, Hausdorff K, continuous and
   surjective). Thus continuous_liftValue:46 proves continuity in both directions.
   ambient:55 supplies the two inverse laws by writing every x as fold(p) and
   using periodicCut's actual inverse. This is a constructed `K ≃ₜ K`, not a
   different region or a structure with the desired map assumed.

   ambient_generator:75 covers every loopCircle parameter by an actual closed
   interval lift and fixes the same full finite-radius reference tube after
   folding. ambient_targetBand:94 and ambient_correctedCandidate:100 prove the
   mixed image for every SAME frozen target parameter. The latter keeps
   `correctedParameter b a=bandParameters side p`, so the original marking twist
   is absorbed on the same side as in accepted008. mixedBand is a separately
   displayed intermediate coordinate formula; correctedCandidate remains the
   independent frozen003 definition, not an image redefinition.

8. **Both complete adjunction equations and the original filling restrictions are actual.**
   [fillingHomeomorph](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearFilling.lean:134) is an actual application of
   [adjunctionHomeomorph](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Attachment/Homeomorph.lean:38).
   Its seam equivalence and whole attached-handle homeomorphism are identities.
   The attachingInclusion equation is pointwise rfl on the WHOLE trace; the parent
   equation is the proved ambient_generator on EVERY complete tube parameter.
   The native constructor supplies the inverse seam equations, inverse laws and
   both continuity proofs on the actual quotient.

   [originalFilledHomeomorph](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/casson_whitehead_geometry/resume-009/ClaspShearFilling.lean:143) then postcomposes the
   SAME old SingleKinkCancellation.filledToReference:145–159 with this reference
   filling automorphism. Its literal type is

   ```lean
   SingleKinkCancellation.RestrictedFilled b
     (FiniteSingleCancellation.tubeRadius_le (oneSign b)) ≃ₜ RefFilled b
   ```

   This is the original single-kink representation at the SAME original finite
   generator radius, compared to the same reference filling. It is not claimed
   to be a new self-homeomorphism of the literal finite-attachment source type.
   The separate existing FiniteSingleCancellation.filledToSingle:166–188 is the
   unchanged transport from `FiniteSingleCancellation.Filled(oneSign b)` to this
   representation, with its own full parent/child formulas. No replacement
   filling or newly assumed cancellation/recognition certificate appears.

   The new full parent equation at149 is exactly
   `adjunctionLower(...)(ambient b(parentComparison b x))`. The full cell equation
   at154 is exactly `adjunctionCell(...)(diskShift p.1,p.2)`. These use the original
   diskShift/angleShift calibration and the entire unchanged closed normal disk,
   including its rim. Their definitional proofs are justified by the actual
   native constructor's parent/cell implementations and the old filledToReference,
   not by an assertion about an unnamed image.

The exact remaining distinction is between
`ambient b(correctedCandidate b a)`, whose mixedBand formula is proved, and
`ambient b(parentComparison b(originalMark b a))`, which remains the original
retained-source expression. No equality between them is proved. The original
chosen dumbbell homeomorphism is still used only through its original whole-ball,
foot and generator restrictions (DumbbellAmbientStraightening:31–79,
ActualStandardFold:15–68 and accepted008 originalFootCoordinates). There is no
invented outer-band formula for that choice. The missing simultaneous boundary
placement must match BOTH original signedSwap cross-sphere bands against BOTH
mixed bands, with one compatible complete-foot map and a whole generator action
that extends across the seam. Only after such placement/descent could composition
with ambient.symm recover the frozen correctedCandidate as final target. The
final retained-torus reparameterization's framing effect still requires proof.

The source read scope and mathematical proof clusters are recorded independently
of the shared mechanical gate. In particular all7 source bodies and the actual
30-line auditor were read. The auditor contributes main plus5 generated owned
declarations; all6 are queried by the independent stdin reader rather than
trusting the author's main. No public-only axiom printout substitutes for this
review.

Fresh verification used official Lean4.35.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, executable SHA-256
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
Each source was compiled directly under its real author module root into this
review's empty objects prefix. All7 compiler logs are empty, all7 objects were
initially absent, and all7 resulting object hashes equal the frozen author-final
bytes. The independent native census obtains exactly the author's182 names,
private/internal classifications and axiom sets. Every owned constant rejects
own axiom, unsafe, partial and implemented_by; only propext, Classical.choice and
Quot.sound occur transitively.

The author still labels008 pending and uses its exact author prefix. That status
is stale: proper_flow_review/resume-004/root-acceptance.json is ROOT_ACCEPTED,
binding verification `e25aae2e49c29161fe792c7ea88f379994ebdcd9c587adc0c5767be8ce222b8a`
and freeze `1fd4d0bf110b34ad45d18eda0ec413b61c8301dc1722a533998b0557b7862a75`.
The three imported008 math objects were independently compared against the
author-frozen source and object bytes, then selected physically from that
accepted peer's objects. No source edit was made. The older007/006/005/004/003
objects remain the same accepted peers selected in review004, with exact source,
physical object and byte comparisons recorded. The five older receipt chains
were also rechecked against the frozen008 review's receipts (18 file checks).

The total reused research prerequisite count is25:3 accepted008 objects plus22
older accepted peer objects. All author research/development target prefixes are
absent from LEAN_PATH. Native recursive real-source headers and actual header/
findOLean resolution agree exactly on **6,989** modules:7 new,25 research
prerequisites and6,957 original native modules. The closure includes the required
auditor and its native imports; no unrecorded audit-reader module is added.

Of those native modules,6,951 are exact pairs already in accepted008. Five more
match the ROOT_ACCEPTED parametric_compactification/resume-010 source/object and
captured companion hashes: Superposition, Alexander, Conjugate,
RadialCompactification, and ParametricRadialCompactification. That root receipt
binds verification `fd37d5a933fdfc3feded69150e458c53d2dda42871d4ad5688c77a017742ae97`
and freeze `bad230952ecc5f8b2473b2f13fea16089534e84776a2d13d7a7cf94ff950f18b`.

One additional original native module is **outside those selected prior
acceptance manifests**: DifferentialGeometry.Topology.Homeomorph.ConjugateFamily.
Its physical canonical source and supplied native object match the author's
frozen known pair, SHA-256 respectively
`89c6fb65502ddfe734923a21cf1b15fafe6f560e0bac50b401e1f0e7942881d9` and
`f1e81c9f6cf5cbfa41db167e324aaee3f3155e801bd1c3a698206084cebfcb55`.
I read the entire72-line source and checked the compact-support family argument
used here. Its exact source/object/family hashes are locked before/after and at
finalization. No prior root certification or fresh recompilation of that old
native module is claimed. It is neither an author target nor a development
fallback. This narrower provenance scope is explicit in
`additional-native-not-prior-certified.json`.

The gate mechanically reuses accepted proper-flow header parsing, cache-family
enumeration and exhaustive owner-query patterns. This shared infrastructure is
distinct from the independent mathematics above. No reference/library-wide
rebuild and no blanket old-declaration re-audit was performed. Presence of native
cache companions is recorded without claiming every companion was loaded.

All79 author-frozen artifacts, the50-artifact accepted008 review,42-artifact
parametric010 review,43-artifact intervening source-reparameterization review and
all captured source/object/tool/config/receipt inputs are unchanged. The primary
before/after comparison covers **66,248** hashes; finalization repeats it and the
supplemental older-receipt checks. Source/object manifests, complete fresh logs,
all-owned JSON/TSV, provenance, verification and final artifact freeze are stored
only in resume-006. No original source, old frozen evidence, canonical/reference
file, toolchain, configuration or acceptance receipt was written.

The bounded actual preprocessing and filling-extension result passes. The
original relative recognition, final framing effect, Casson standardness and
original topological4D Poincare formalization remain unproved by this packet.
