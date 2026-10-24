# TWO_LIFT_REVIEW — bounded semantic check (CL-TWO-LIFT-SEMANTIC-CHECK, integration `f2a2e3d67`)

Reviewer: Claude-Q (`agent/claude-q`). Read-only and bounded.
- Read: the NEW proof bodies and specifications of root commits `398996d62`, `b8a6b52f0` (freeze `b1f95f50a`) and
  `f05cfe05a` (freeze `00a664b57`), plus the definitions they depend on that the questions require:
  - `jointCap`, `turnedArgument` (`actual_incoming_native_compression_sphere_next_spec/source/JointCollarTarget.lean`);
  - the statements of `jointCap_plateau`/`jointCap_fixed` as used.
- Not done: recompiling anything, or reading the whole project.
- Receipts checked read-only. Every reviewed committed source hashes to an exit-0 receipt:
  - `TwoLiftCore` `d6919229…`, `TwoLiftGerms` `5603d5de…`, `TwoLiftSmooth` `129de643…`, `TwoLiftMarkings`
    `663b3336…`;
  - `TwoLiftCapSigns` `db385403…`, `TwoLiftImageMain` `087f85ba…`, `TwoLiftIncidence` `fad2beec…`,
    `TwoLiftAmbientMain` `a5dc8ec1…`;
  - `CompressionNullDiagnostic-002`: std3. `-001` contains `sorryAx`; it is retained and correctly not accepted.

**Independence / authorship.** I (Claude-Q) authored none of the reviewed files. Their imports (`ThreeStageMeridian`,
`ThreeStageSmoothAtlas`, `ControlledRounding`, the compression-sphere and cap libraries) are not mine. I did not audit
their transitive closure. This review is an independent read of the root bodies against the questions, not a
re-verification of upstream libraries.

## (1) Is the old-model nullity genuinely established from actual hypotheses? — PASS_WITH_SCOPE

`ActualCompressionWholeImage.single_phase_rounded_nullhomotopic`: the historical map is DEFINITIONALLY
`jointCap c d ε β ∘ φ`, with `φ p = (θ (sh p), ell (sh p) • sxy p) : ℝ × ℂ`. Both `change` steps typecheck, so the
factorization is literal.
- The homotopy is `jointCap ((1−s) • φ p)`: a straight-line contraction in the contractible `ℝ × ℂ`, composed with
  the globally continuous `jointCap`.
- Endpoints: `s = 0` is the map itself; `s = 1` is `jointCap (0,0)`.
- This is a correct null-homotopy of the `CellBoundary 3` sphere inside the ambient `X`.

`original_single_phase_producer_is_nullhomotopic`: every premise is discharged from the original producers:
- continuity of `θ`/`ell` and the markings from `controlledRoundedTarget_holds`;
- `jointCap` continuity from `jointCap_smooth`;
- the constant from `jointCap_initial`, which gives `d 0`.

Smoothness and rank of the historical map are co-stated, so compiled immersion facts do not certify a dual class.

Scope: correctly framed as a defect of OUR historical formula, not a statement about Freedman.

## (2) Correction: false overlap, global branch identification, missing premise, hidden input? — PASS_WITH_SCOPE (no defect found)

`twoLiftCompressionMap`: `θ` for `sh ≤ 0`, `θ − 2π` for `sh > 0`.

- **Overlap equality is local and proved.** `jointCap_lift_overlap` asserts `J(t−2π,z) = J(t,z)` ONLY for
  `|‖z‖−1| ≤ ε/4`, via `jointCap_plateau` and `phase_sub_two_pi`. `two_lift_lower_germ`/`two_lift_upper_germ` use
  it only on `0 < sh < b` and `−b < sh ≤ 0`. There the producer's own margin `hm` (an OUTPUT of
  `compressionProfilesTarget_holds`, via `profile_sphere_margin`) places the second argument on the plateau. Every
  point has `sh < b` or `sh > −b` (`b > 0`), so the germs cover the sphere.
- **The repair is not vacuous** (checked against the definition). `jointCap (t,z) = c (z, β · phase (t · phaseBump ε z))`
  for `|‖z‖−1| < ε`, and `d z` otherwise. Where `0 < phaseBump < 1`, `J(2π−δ, z) ≠ J(−δ, z)` in general. The
  corrected sphere therefore genuinely differs from the historical one, exactly in the upper cap's transition
  annulus.
  - The pair `p ↦ (θ̃, v)` now jumps by `2π` across `sh = 0`, so the historical factorization no longer applies.
  - No global equality of the two branches is asserted or used.
- **Smoothness and rank are transferred locally, with all premises internal.**
  - `twoLiftCompressionMap_smooth`/`_rank` use `ContMDiffAt.congr_of_eventuallyEq` and `EventuallyEq.mfderiv_eq`
    branchwise.
  - Both branch-rank hypotheses come from `hBranchRank k` (`TwoLiftCore`) for arbitrary shift `k`, via
    `roundedCompressionMap_rank_middle`/`_rank_cap`:
    - the clock derivative is unchanged by `deriv_sub_const`;
    - flatness and the outer value come from the profiles;
    - the cap derivative injectivity is `original_capCoord_derivative_injective`;
    - the `jointCap` rank at the cap phase comes from `hDrank`, a statement over all phases with only `z` in the
      rank region.

  No rank, framing or source premise is added to the final target.
- **The markings are honest.**
  - Lower cap `J(δ,·)` (`two_lift_lower_mark`).
  - Upper cap `J(−δ,·)` (`two_lift_upper_mark`): by `phaseClock_high`, `2π−δ−2π = −δ`, and
    `radialProfile_outer`.
  - Middle cylinder: the original chart sweep, via `two_lift_middle_eq`, which is again only plateau equality.
- **Producer.** ONE filling `d` from `actualIncomingImmersedCapTarget_holds`; collar width
  `ε = min (ε₀/2) (ρ/2)`; nothing replaced or assumed.

## (3) Are the stated conclusions faithful; what remains? — PASS_WITH_SCOPE, with OPEN obligations

- **Signed pairs on the SAME corrected witness.** `signed_pair_from_cap_markings` holds for arbitrary `tUpper`. This
  is legitimate because in the deep cap (`‖capCoord‖ ≤ 1−ε/2`) `jointCap_fixed` makes both caps equal `d`,
  independent of phase. `twoLiftControlledWholeImageTarget_holds` instantiates it with the producer's own `hlo`/`hup`
  and `tUpper = −δ`. No old/new witnesses are identified.
- `two_lift_chart_or_cap` applies the existing `whole_chart_or_cap` separately per branch at each point, via `split`.
  This is correct.
- `twoLiftAmbientImageTarget_holds` takes the radius from `original_annulus_in_ambient_neighborhood` for the given `U`.
- `two_lift_compact_opposing_piece_incidence_pairing`:
  - for a compact `f : Y → ieSet` DISJOINT from the original torus, all incidences pair under `capReflect`;
  - the fixed-point-free homeomorphic involution reuses `outsideIncidenceHomeomorph` with both source parameters;
  - the disjointness premise is explicit and necessary, as stated.
- **Scope note (not a defect).** In the incidence theorem the sphere witness (`d, ε, …`) is chosen AFTER `f`,
  because the radius comes from `U = (range f)ᶜ`. A consumer needing ONE sphere for several opposing pieces must
  apply it with the intersection of their complements, or restate it. The theorem does not provide a single sphere
  uniform in `f`.

**OPEN (exact; not supplied by these packets):**
1. Non-triviality or the intended class of the corrected sphere. It is not proved non-nullhomotopic, and its
   homology/homotopy class is not computed.
2. The distinguished incidence near the original torus. The actual opposing surface MEETS the torus, so the pairing
   theorem does not apply to it. Its central intersection, local sign and transversality there are unproved.
3. Relative transverse perturbation, finiteness of intersections, group-labelled (π₁) intersection data, and
   Whitney-loop nullity for Lemma 4.2's algebraic-dual claim.
4. Prescribed framing, embedded disks/DET, and everything downstream (4.3–5.1). The original theorem is OPEN.

**DEFECT:** none found in the reviewed bodies.

## Verdict table

| item | declarations | verdict |
|---|---|---|
| historical nullity | `single_phase_rounded_nullhomotopic`, `original_single_phase_producer_is_nullhomotopic` | PASS_WITH_SCOPE |
| two-lift construction | `twoLiftCompressionMap`, `jointCap_lift_overlap`, `two_lift_lower_germ`, `two_lift_upper_germ`, `twoLiftCompressionMap_smooth`, `twoLiftCompressionMap_rank`, `two_lift_middle_eq`, `two_lift_{lower,upper,cylinder}_mark`, `actualTwoLiftCompressionTarget_holds` | PASS_WITH_SCOPE |
| same-witness image/sign/incidence | `signed_pair_from_cap_markings`, `two_lift_chart_or_cap`, `twoLiftControlledWholeImageTarget_holds`, `twoLiftAmbientImageTarget_holds`, `two_lift_compact_opposing_piece_incidence_pairing` | PASS_WITH_SCOPE (witness chosen after `f`) |
| dual class / Whitney / distinguished incidence / DET | — | OPEN |
