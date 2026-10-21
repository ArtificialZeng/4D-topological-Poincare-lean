# Independent semantic review: whole actual boundary detector

**Decision: PASS for the exact six-module global circle-map construction.** No concrete semantic defect was found. For each Boolean sign, `wholeDetector` is a genuine continuous map on the original one-kink boundary with only the original outer attaching core deleted. Both complete original boundary port tori have pointwise compatible detector values; the map is pasted over an actual closed cover of the whole exterior.

## Fixed scope and reused evidence

- Fixed candidate supplied by root: `1ab1c108b21ea26018c5890e7304d01e8f528bf1`.
- Fixed first-four-module predecessor: `d57769cb7dc2b52d56779efe181d5724f9dd03ae`.
- Reviewed completely: `ActualPuncturedBoundary`, `ActualOutsideDetector`, `ActualLocalDetector`, `ActualDetectorSeam`, `ActualDetectorPortCompatibilityProof`, `ActualWholeDetector`.
- Every one of the six source hashes was checked against its selected author receipt **before reading** and checked again at finalization. All match; no frozen-source change was observed. The commit identities are root-supplied, not verified by a reviewer Git command.
- `build/READY.json` SHA256: `13d2f50295c60dd5a613e12ba1fb92f6ecbe2e7dfa6cfa92cc17af3ec5b24a26`.
- `build/READY_DETECTOR_DESCENT.json` SHA256: `f7c87f77937bffe489a69a3ce6b2ef8234612cbe0f846bcd3728e3c6779485c8`.

The two existing official Lean 4.35.0 author evidence sets were read and reused: first four mathematical modules/all110 owned declarations and last two/all69 owned declarations. Their gates include public/private/generated names, transitive standard-three axioms and rejection of owned axiom/unsafe/partial/implementedBy. These are two reused gates totaling 179 owned declarations; this reviewer did **not** run a new combined gate or any build. The old 181-declaration finite filling milestone and unchanged libraries were not rebuilt or re-audited. Active successor modules such as `ActualMeridianDetector` were not read or modified.

## Exact output and scope

In namespace `Poincare4D.PreferredFramingTraceObligation`:

```lean
wholeDetector : (s : Bool) → C(Exterior (oneSign s), Circle)
wholeDetector_outside : ∀ s p,
  wholeDetector s (outsideToExterior (oneSign s) p) = outsideDetector s p
wholeDetector_local : ∀ s q,
  wholeDetector s (localToExterior s q) = localDetector s q
actual_whole_detector_exists : ∀ s, ActualWholeDetectorQuestion s
```

The actual full signatures and target-definition expansions are in `exact-types.txt`. `oneSign s : Fin 1 → Bool` is the constant one-kink sign function. Thus the **global** producer covers both signs at **n=1**. Several preceding definitions and actual peripheral loops are general in finite `n`; the six modules do not claim a global detector for arbitrary finite kink count.

`Exterior s` is literally `{y : FiniteKinkBoundary.BoundarySpace s // y ∉ range (ActualFiniteRawBoundaryFilling.boundaryCore s)}`. It is not the four-dimensional complement of an immersed disk or an internally chosen replacement space. The word “detector” here identifies the constructed circle map and its exact piece formulas. No meridian evaluation, degree, infinite-order theorem or longitude relation is included in the reviewed milestone.

## Source-faithfulness and proof checks

1. **Original deleted-boundary carrier — PASS.** `outerCoreSet` is exactly the range of the original `boundaryCore s`, and `Exterior` is its complement inside the same `RawBoundary s` (`ActualPuncturedBoundary.lean:18–20`). The imported `RawBoundary s` is the existing `FiniteKinkBoundary.BoundarySpace s`; its actual quotient definition is `FiniteKinkBoundaryDefs.lean:26–30`. The original raw carrier remains `FiniteKinkPlumbing.Space s`, the signed local/outside adjunction (`FiniteKinkQuotient.lean:14–17,42`). No internal dummy carrier or alternative exterior is substituted.

2. **Only the original outer core is deleted — PASS.** `outerBoundary` is the original `outerMark`, factored into the real boundary using the actual boundary-membership proof (`ActualPuncturedBoundary.lean:22–25`). `outerBoundary_mem_core_iff` proves exactly that an outer marked point is deleted iff its normal coordinate is zero, using the original closed embedding and the surjective circle-coordinate homeomorphism (`:27–43`). Thus `outerPunctured` has all original angular points and every nonzero normal point in its actual codomain (`:45–56`).

3. **Actual meridian and longitude loops, common basepoint — PASS.** `positiveNormal` is the existing positive real normal-radius point, hence genuinely nonzero. `longitudeMap` varies the original outer angular coordinate at that fixed nonzero normal; `meridianMap` fixes the original outer angle at zero and rotates the same normal point once (`ActualPuncturedBoundary.lean:58–67`). Both land in `Exterior` via `outerPunctured`. `peripheralBase` is an actual exterior point; `meridianMap_zero` and the path casts make the loops share it (`:69–81`). The exact ambient original marking formulas are proved at `:83–92`. These definitions supply nonvacuous actual loops, without saying what a global map does to their homotopy classes.

4. **Whole outside preimage, not an assumed good subset — PASS.** `outsideExteriorSet` is the exact preimage condition that the original outside inclusion represent an actual exterior point (`ActualPuncturedBoundary.lean:94–100`). Its existential is a membership definition, not a geometric certificate assumed in the terminal. The proof `outside_normal_ne_zero` uses actual outside-boundary membership: a zero normal coordinate would force the base to the original outer sphere and hence the point into the deleted core (`:102–131`; original predicate `FiniteKinkBoundaryDefs.lean:48–60,93–97`). This justifies phase normalization on the entire actual outside preimage, including every allowed boundary representative.

5. **Continuous outside formula retains both actual port factors — PASS.** `basePortPhase a` is defined on the real punctured outside base because its distance from each removed center is nonzero (`ActualOutsideDetector.lean:18–33`). `outsideDetector s` multiplies the actual nonzero normal phase by the product of the two true port-center phases, raised to `signExponent s=±1` (`:35–58`). All operations are continuous normalization, multiplication and integer power; no global principal argument or unsupported local-to-global phase choice is used. `outsideToExterior` and `outerOutsideLift` preserve the literal original inclusions (`:60–99`).

6. **Actual entire local plumbing boundary — PASS.** `LocalBoundary s` is exactly `GlobalPlumbingBoundaryDefs.localBoundary s` (`ActualLocalDetector.lean:15`). The physical realization is the actual signed `LocalPatch s` realization, not a model assumed equivalent (`:17–21`). Actual local boundary and closed-cross predicates give both complex radii in `[normalRadius, portRadius]` (`:23–36`; original `FiniteKinkBoundaryDefs.lean:32–37`). Both coordinates are consequently nonzero; their phases and the continuous interval-valued clock are genuine whole-boundary functions (`ActualLocalDetector.lean:38–71`).

7. **Nowhere-zero bridge is proved over the whole local boundary — PASS.** The main bridge has norm exactly 2; its perturbation has norm at most `portRadius=1/4`, since the clock lies in `[0,1]` and both phases have unit norm (`ActualLocalDetector.lean:73–116`). Their sum is therefore nowhere zero, with an explicit contradiction proof, so its normalized circle phase is continuous (`:118–135`). `localDetector` is the actual product of these phases with the signed exponent on the complete local boundary (`:137–144`). No nowhere-zero or extension certificate is an input.

8. **Both entire boundary trace tori are the correct seams — PASS.** `PortRim` is `sphere portRadius × sphere normalRadius`; `rimParameter` includes it into the original port solid torus (`ActualDetectorSeam.lean:18–25`). Both `outsidePortRim` and `localPortRim` use the original signed port maps and are proved to lie in the actual boundary/exterior (`:27–61`). `actual_port_seam` is exactly the original quotient coherence equation (`:84–91`). “Whole port” in this boundary construction means the entire **T² boundary trace** of each port, not the interior of the 3-dimensional attaching solid torus in the 4-dimensional raw block. The original membership theorem identifies precisely this boundary trace (`FiniteKinkBoundaryDefs.lean:62–80,106–109`), so it is exactly the whole overlap needed here.

9. **The entire local piece avoids the deleted outer core — PASS.** `localBoundaryPoint_not_core` uses the actual disjointness of the entire outer marking and all local pieces (`ActualDetectorSeam.lean:63–82`; original `FiniteKinkQuotient.lean:98–104`). No part of the local boundary is silently deleted or restricted to force phase matching.

10. **Full detector-value equality, both signs and both ports — PASS.** The numerical proof evaluates the real signed local realization at the left and right port, obtaining `(z,w)` and the signed swapped pair. The clock is exactly 0 or 1; the phase formulas retain conjugation/inversion when `s=true` (`ActualDetectorPortCompatibilityProof.lean:33–88`). The bridge takes exactly `2+z` at the left port and `-2+z` at the right (`:101–143`), the two actual center displacements for centers `+1,-1` (`FiniteKinkPorts.lean:13–14,101–109`). Consequently its phase is the full other-port phase function, not merely a matching winding number (`ActualDetectorPortCompatibilityProof.lean:145–190`). Multiplying all factors gives the pointwise compatibility theorem for every `s`, every port bit and every `p : PortRim` (`:192–225`). The twice-applied signed exponent on the swapped normal cancels because each exponent is `±1`. There is no `ActualDetectorPortCompatibility` hypothesis left in the global producer.

11. **Actual closed pieces and continuous inverse coordinate readers — PASS.** `outsidePiece` and `localPiece` are preimages in the actual exterior of the original closed embedding images, so both are relatively closed (`ActualWholeDetector.lean:14–29`). `outsideRawRead` and `localRawRead` use the actual embedding-to-range homeomorphism inverses, composed with the genuine raw-coordinate map (`:31–58`). Thus their continuity is proved, rather than assumed from an arbitrary inverse choice. The read coordinates lie in the exact outside preimage or local boundary by the original inclusion-membership theorems (`:43–45,60–68`). Their maps back to `Exterior` are exactly the original point (`:70–80`).

12. **All overlaps are accounted for — PASS.** Given any outside/local representatives of the same exterior point, `detector_overlap` invokes the original quotient representative **iff**, not only one coherence direction (`ActualWholeDetector.lean:82–107`; `FiniteKinkRepresentatives.lean:12–15`). This produces an actual port trace. Because the represented local point is on the boundary, the normal coordinate has norm exactly `normalRadius`; hence the trace is the actual `PortRim`. The proof identifies both representatives with the corresponding entire rim maps, then applies the already proved pointwise detector compatibility. No unproved seam completeness or overlap certificate is hidden.

13. **Whole-space finite closed-cover pasting — PASS.** `detectorPiece_cover` comes directly from the original adjunction's local/outside `inclusions_cover`, with `Fin 1` having the single index zero (`ActualWholeDetector.lean:109–128`; original `FiniteKinkQuotient.lean:81–83`). This covers every point of the actual exterior. Closedness and both ordered compatibility cases are proved (`ActualWholeDetector.lean:130–144`), then `ContinuousMap.liftClosedCover` produces a real continuous map on the whole exterior, using finiteness of the Boolean index (`:146–151`). The noncompact punctured space causes no gap: finite closed-cover pasting applies to it without compactness. No auxiliary quotient is used as the final domain.

14. **Exact restrictions and terminal have no certificate inputs — PASS.** `wholeDetector_on_piece` is the real pasting restriction theorem; `wholeDetector_outside` / `wholeDetector_local` recover the exact candidate formulas using the original embeddings' injectivity (`ActualWholeDetector.lean:153–177`). `actual_whole_detector_exists s` supplies this actual `wholeDetector s` and both restrictions, discharging the earlier OPEN `ActualWholeDetectorQuestion` (`:179–180`; target definition in `ActualDetectorSeam.lean:98–103`). All compatibility, coverage and continuity arguments are internally produced. The only terminal parameter is `s : Bool`.

## Acceptance boundary

The six modules establish the genuine global circle map, its actual peripheral loops and its exact full-piece restrictions for the original one-kink deleted-outer-core boundary, for both signs. This is a substantive global descent result, not a local/outside map relabeled as global.

The reviewed package does **not** prove an evaluation/degree statement on the meridian, meridian infinite order, a longitude-to-meridian relation, preferred zero-framing recognition, the raw self-extension no-go, a Kirby/Whitehead pair comparison, or Freedman's theorem. None of those claims is inferred merely from the existence of a continuous map to the circle. Future successor modules must establish their own exact statements. The original theorem remains **incomplete and unsubmitted**.

Independent internal AI semantic review: **PASS**. Human-expert review: **NOT_REVIEWED**. Existing author compilation/std3/safety receipts are reused; final integration is the root's separate action.

Absolute source roots: the six new modules are under `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/preferred_framing_trace_obligation/source/`; the pointed original quotient/ports/boundary definitions are under `/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/`.
