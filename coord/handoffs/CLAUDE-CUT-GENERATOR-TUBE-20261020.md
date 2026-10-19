# Handoff — CL-ACTUAL-CUT-GENERATOR-TUBE complete (Claude, receipt 43)

- Proof SHA: `c0b93cde3` on `agent/claude`. ACK: `4f49f1c3f`. Dispatch `911eca168`, reuse correction `ecdb8c24a`.
- File: `research/git_claude/shrinking/ActualCutGeneratorBallTube.lean` (301 lines). Receipt:
  `actual-signed-coface-build/RECEIPT-43.md`.
  - Official Lean 4.35.0, exit 0, with no warnings.
  - The full `collectAxioms` audit covers 40 owned and generated declarations: all standard (`nonstandard=0`).
  - The two-claim control (extra local `signedSwap`; outside normal `= w`) is rejected with `sorryAx`.
- **Status of the library before this packet.** No existing source had the unconditional whole formula.
  - `CutTubeBoundary.ballTube_boundary_formula` is the tautological normalized `cutCrossHomeomorph (cutTube p)`.
  - `CutTubeSeamRead.cutTube_end_physical` and `sphereTube_end_chart` cover only the end quarter `τ < 1/4`, under
    the `ha`/`hy` domain.
  - Both are reused (`ballTube_mem_sphere`, `cutFamily_first/last_quarter`), not reproved. Only the private middle
    readings were re-exposed.
- **Result.** For every `(t, w)`, both signs, the whole closed disk:
  `ballTube negative (t, w) = radialMap normalRadius 1 (tubeCross negative t w)` (`ballTube_explicit`).
  - `tubeCross` is built from the arithmetic `collarTime` (radial inverse), `hubDir`, the original outside points
    (physical times `1/2 − 2t` and `5/2 − 2t`, normal `normalRadius • exp(normalAngle …)`), and
    `polarMap ∘ localCoordinates negative` with no extra swap.
  - Unit norm (`norm_explicitTubePoint`).
  - The whole endpoint disks are step 1b's `ballPoint negative false/true` at `tubeCutDisk w`
    (`explicitTubePoint_zero/one`).
  - The folded phase is `3/4 + t` (`ballFold_explicitTubePoint`).
  - It is a closed embedding.
- **Proposed next consumer: the explicit filled boundary (for root's choice; nothing started).** Write
  `RF := SingleKinkCancellation.RestrictedFilled negative hle` and `r := FiniteSingleCancellation.tubeRadius sign`.
  Let `∂RF` be the intrinsic boundary, i.e. the preimage of the bidisk boundary under
  `SingleKinkCancellation.cancellation`, which is independent of the homeomorphism by IOD.
  1. Parent part:
     `adjunctionLower (CutParentBall.ballFold negative x) ∈ ∂RF ↔ ‖x‖ = 1 ∧ (∀ b p, ↑x = ballCocore negative b p →
     p ∈ CocoreBall.boundarySet) ∧ (∀ t w, ‖w‖ < r → ↑x ≠ explicitTubePoint negative t w)`.
  2. Child part: `adjunctionCell (z, w) ∈ ∂RF ↔ ‖w‖ = r`, i.e. the child coface together with the corner circle
     pieces.
  3. Criterion: `FramedFaceStatement (actualCoface s) T` follows from a homeomorphism
     `ψ : (finitePair ⁻¹' boundarySet 1) ≃ₜ BoundarySphere 1` with `ψ (outerIn a) = parentOuter a` and
     `ψ (childPoint 0 (cofaceParam 0 a)) = T a`. Take `H := ψ ∘ (finitePair|∂)⁻¹`; no 4D extension is needed.

  With receipts 41–43, items 1–2 give the explicit "dumbbell surgery" description of ∂Filled in cut-ball sphere
  coordinates: `ballPoint` roofs, feet folded, `explicitTubePoint` tube removed, child coface glued. That is the
  input to the remaining explicit S³ identification (P standard, coface = zero-framed `tubeChart`).
- Not claimed: the filled boundary, cancellation, framing, linking, DET or CP2.
