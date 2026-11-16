# GPL proof DAG — continuation 3, 2026-11-16

Claude leads. Original theorem INCOMPLETE. No complete row-4 leaf is closed.
GPLRegular is accepted by AcceptGPLRegular and was not changed in this run.
GPLSupported-001 exit 0 proves the two exact original frozen targets below.
Names are in Poincare4D.GPL; freeze is source/GPLStatements.lean.

```text
Existing GP-a: dimH bad difference union ≤3, one small good vector
    └─ translationAvoidanceTarget_holds [previous compiled delivery]
         └─ freeLoopAvoidanceTarget_holds [previous compiled delivery]

Mathlib equal-dimension Sard (Jacobian)
    └─ GPLRegular [ACCEPTED]
         ├─ exists_small_transverse_translations
         ├─ r34_transverseAt_of_sheet (same-chart derivative identifications)
         └─ IFT + compactness → finite_regular_fiber
              └─ exists_small_finite_transverse

Mathlib approximates-identity homeomorphism + implicit smooth inverse
    └─ native_supported_isotopy [COMPILED]
         ├─ explicit norm(v)<1/(L+1), L a proved Lipschitz constant of ψ
         ├─ joint smoothness BOTH ways, initial identity, terminal stationarity
         ├─ fixed_off_bump, terminal_translation_of_near_one
         └─ exists_neighbourhood_cutoff [COMPILED]
              (ψ=1 on neighbourhoods of the entire closed core ball)

Existing finite compact shell-separation + GP-a + native_supported_isotopy
    └─ supportedAvoidanceTarget_holds [COMPILED, EXACT FROZEN TARGET]
         └─ loopAvoidanceTarget_holds [COMPILED, EXACT FROZEN TARGET]
              ├─ all-time fixed base point and fixed open neighbourhood of F
              └─ terminal loop avoids finite smooth parameter-piece union

Native stage chart/subdivision producers and overlap control [OPEN]
    └─ original-loop complement-surjectivity application [OPEN]
Relative disk smoothing/immersion, boundary-normal data [OPEN]
Selective relative disk transversality near a protected set [OPEN]
    └─ frozen diskTransversalityTarget [OPEN]
```

## What each row-4 consumer can now use

| Consumer | Proved input now available | Exact remaining application obligations |
|---|---|---|
| A9.4 a9Target | Accepted finite transverse chart incidences; supported perturbations equal translation near a compact piece, away from protected surgery data; arc/surface avoidance | Actual cap/seam chart pieces; place the moved compact piece inside the translation core and protect the attaching circles; preserve the paired-cap/sign/group-label construction. The arbitrary relative disk target is not yet proved. |
| B4a lemma31MovesTarget | Compactly supported arc clearing with fixed protected neighbourhood; based loop avoidance; chart-level finite transverse intersections | A smooth immersed Whitney disk with prescribed normal boundary collar; its actual chart onto the move model; framing, clearing moves and diagonal duals. |
| B4b geometricDualNegligibleTarget | Exact based-relative loop avoidance for finite compact differentiable pieces in one 4-chart; this removes the local GP step for complement surjectivity | Native loop/spine chart parametrizations, continuous-loop smoothing/subdivision and multi-chart assembly; injectivity still needs relative disks, meridian generation and tubing into duals. No global π₁ assertion is proved here. |
| B8c collarCorrectionTarget | The same local supported perturbations and based loop avoidance while fixing neighbourhoods of all pieces outside the support ball | Choose support balls and piece producers inside the SAME original collars, disjoint from BOTH end collars/previous protected geometry; retain diagonal dual incidences. |
| B9 triangularStageTarget | Supported Norman-arc avoidance in a chart and accepted disk-sheet finite transversality, with a genuine all-time isotopy | Gluing/smoothing the actual disks, admissible charts and null-homotopy inputs; framing/Euler class, word cancellations, Norman operation and neighbourhood assembly remain open. |
| B10 addendumFiveTarget, B10′ addendumSevenTarget | Reusable local relative arc/loop avoidance and supported coordinate perturbations in the specified exterior | Native Theorem 3.2/Addendum induction, support localization inside V−C₁ or T₆−nbd(C₁₋₂), finite-chart assembly and negligibility transfer. |

“Available” means the local theorem is proved for its stated input data. It does
not mean original stage geometry has been supplied or a consumer is closed.

## Sizes and bounded-prover suitability

GPLSupported uses native Mathlib and already compatible GP-a/compact-shell
suppliers. Its largest proof is the supported family construction. These are
bounded Mathlib tasks, now proved: constructing the homeomorphism from an
approximation to the identity; smoothness of the parameterized inverse via the
implicit function theorem; support/smallness extraction; based-loop restriction.
All are under 400 lines as individual proofs. Exact source line counts and hashes
are in VERIFICATION2.json. No GP-b module, object copy or environment repair was
used. Source provenance for the adapted inverse argument is in REPORT.md.

Good bounded successors, if assigned by the lead: use terminal equality near a
compact piece to transfer accepted chart transversality to the supported image;
construct the actual finite chart-piece inputs for a single native loop/spine.
Finite-cover globalization must retain quantitative margins and the protected
collars. Arbitrary continuous-to-immersed disk production and the frozen fully
relative disk target remain separate, open tasks.

Historical initial DAG is preserved as PROOF_DAG.initial.md. Its claim that a
regular-value theorem was missing was corrected by the lead and GPLRegular.
