# GPL continuation 3 report — 2026-11-16

Claude leads. This run resumes the interrupted 2026-11-14 work; it does not
replace accepted GPLRegular or change any frozen statement. The original
theorem is INCOMPLETE. No complete row-4 consumer leaf is closed.

## Completed supported layer

Module GPLSupported, namespace Poincare4D.GPL:

- `native_supported_isotopy`: for a genuine smooth compact cutoff ψ with
  values in [0,1], and ANY proved global Lipschitz constant L≥0 for ψ, the
  explicit size bound is `‖v‖ < 1 / (L + 1)`. It implies `L*‖v‖ < 1`.
  The resulting homeomorphism family has the literal formula
  `H(t,x) = x + ψ(x) • (smoothTransition(t) • v)`. Both the forward family
  and its inverse are jointly C∞. Thus each H(t) is an actual smooth
  diffeomorphism, represented here as a homeomorphism plus the two smoothness
  proofs. It is identity for every t≤0, stationary for every t≥1, and has
  forward AND inverse displacement at most ‖v‖ for every real t.
- `fixed_off_bump`: both H(t) and its inverse fix the complement of the
  LITERAL `tsupport ψ`; the closure of the forward moved set lies inside it.
  `Cutoff` supplies compactness of that same support and containment in the
  chart ball. No successful ambient move is assumed.
- `exists_neighbourhood_cutoff`: given 0<r<R, constructs ψ with compact
  support in ball(c,R) and ψ=1 on a neighbourhood of EVERY point of
  closedBall(c,r), including its boundary. It uses the larger translation
  core of radius (r+R)/2 to leave a positive collar. It also supplies L.
- `terminal_translation_of_near_one`: H(1) agrees with translation by v
  on a neighbourhood of any point where ψ is locally one. Together these
  results supply the requested one-chart supported translation near any
  compact piece contained in the closed core ball.
- `terminal_translation_near`: the corresponding direct interior-core form.

The proof of the native supported isotopy uses Mathlib's homeomorphism for
a globally small Lipschitz perturbation of the identity. The inverse
smoothness proof uses Mathlib's parameterized implicit function theorem
and proves the partial derivative invertible from its operator-norm bound.
No inverse smoothness or successful diffeomorphism is an input hypothesis.

## Exact frozen targets discharged

`GPLSupported-001` (exit 0) proves, without extra hypotheses:

1. `supportedAvoidanceTarget_holds : supportedAvoidanceTarget`. For the
   original finite compact differentiable arc/surface parameter pieces,
   localization of all original intersections in ball(c,r) produces a common
   supported smooth ambient isotopy. The terminal moved arc union avoids
   the entire obstacle union. Compactness supplies a positive shell margin δ;
   GP-a supplies ONE translation with
   `‖v‖ < min (1/(L+1)) (min δ ε)`. The cutoff transition region cannot create
   an intersection because its displacement is smaller than δ. The same
   closedBall(c,R) is a compact common support bound at all real times.
   A protected set F disjoint from this ball has the fixed open neighbourhood
   `closedBall(c,R)ᶜ`. All-time forward/inverse displacement is strictly <ε.
2. `loopAvoidanceTarget_holds : loopAvoidanceTarget`. This specializes the
   preceding construction to the literal closed interval [0,1]. The original
   base point outside closedBall(c,R) is fixed for EVERY real time, the endpoints
   agree at all times, and the family is jointly continuous on ℝ×[0,1].
   A neighbourhood of F is fixed, and the terminal loop avoids the obstacle
   union. Intermediate loops are allowed to meet the obstacles, as stated
   in the unchanged frozen target.

The statement freeze SHA is unchanged. Translation/free-loop targets from the
first delivery remain proved. The only remaining OPEN frozen GPL target is
`diskTransversalityTarget`; this run assumes no such target.

## Nonvacuous sanity

`GPLSupportedSanity-001` (exit 0) uses the smooth loop
`a(s)=(0,2−8s(1−s))` in ℂ×ℂ and the nonempty flat surface disk
`(u,v) ↦ (u+iv,0)` on the closed unit parameter disk.
The loop has endpoints (0,2), outside the unit support ball, and it meets
the obstacle at the origin when s=1/2. All original intersections are in
the radius-1/2 ball, verified directly. The exact frozen producer gives a
terminal avoiding loop with an all-time fixed base point and a fixed OPEN
neighbourhood of that base point. This tests actual collision removal,
not merely an initially disjoint or empty-domain example.

## Reuse, provenance and boundaries

GPLRegular and its official object remain exactly as accepted by the lead's
`AcceptGPLRegular` gate. It supplies countable equal-dimension regular values,
finite transverse compact incidences, and the R34.TransverseAt bridge with
explicit SAME-chart derivative identifications. Its results are imported and
audited here, not reauthored or rebuilt.

Compatible earlier suppliers reused by GPLSupported are `ArcAnnulusBadDifference`,
`SupportedTranslationCore.push_approximates`,
`ActualCompactSupportedAvoidance.compactShellTarget_holds` and
`exists_normed_ball_cutoff`, through `CompactAvoidanceMain`. Their already
compiled objects are used in place. There is NO import of `CutoffIsotopyMain`,
`CutoffIsotopyRaw` or `CutoffIsotopyTarget`; the audit rejects any of those
module names in the complete imported-module header. No dependency objects
were copied or rebuilt and no DifferentialGeometry environment was repaired.

The inverse-family argument is adapted, with attribution, from the read-only
source at
`codex-desk/research/git_codex/actual_supported_cutoff_isotopy/vendor/`
`DifferentialGeometry/Topology/Diffeomorph/Perturbation.lean`,
`contDiff_addLipschitz_symm`. It is restated against native Mathlib homeomorphisms
and the implicit function theorem in `inverse_family_smooth`; no vendor or
GP-b module is imported. This is reuse of known mathematics, not a novelty claim.

All writes stayed inside the authorized scope. All Lean execution used only
the supplied probe and official build wrappers, with 240-second/8-GiB caps.
No network, agents, Git mutations, installs or environment edits were used.
PROMPT2.md was absent locally; the current continuation request and its earlier
conversation text supplied items 2–3. No clarification was needed.

## Remaining original obligations

The current PROOF_DAG.md maps the supported statements to each consumer
A9.4, B4a, B4b, B8c, B9 and B10/B10′. In particular the local supported
arc-clearing and based-loop-avoidance steps now have proofs. Their original
stage applications still need actual native chart pieces, support balls
disjoint from fixed attaching collars, and finite-cover assembly preserving
previously established avoidance. There is no new global complement π₁ result.

The fully relative frozen disk target is still OPEN: translating an entire
compact sheet inside one core does not prove a perturbation relative to an
arbitrary protected closed set meeting that sheet. A selective relative
construction must preserve already transverse incidences near that set.
Relative smoothing/immersion of null homotopies, Whitney boundary-normal data,
paired caps/signs/group labels, framing/Euler classes, Norman moves and the
original row-4 assembly are not supplied by this coordinate result.

The initial report and DAG are preserved in REPORT.initial.md and
PROOF_DAG.initial.md. Historical claims there that regular values or supported
proofs were unavailable are superseded by the lead's correction, accepted
GPLRegular, and this run.

## Verification

| Module | Official receipt | Exit | New failed official attempts |
|---|---|---|---|
| GPLRegular (accepted, unchanged; not rebuilt) | build/GPLRegular-001.json | 0 | — |
| GPLSupported | build/GPLSupported-001.json | 0 | 0 |
| GPLSupportedSanity | build/GPLSupportedSanity-001.json | 0 | 0 |
| GPLAudit2 | build/GPLAudit2-001.json | 0 | 0 |

Successful probes preceded every new official build: 021 (supported),
022 (sanity) and 023 (audit). Probe 019 found a missing argument to
isClosed_tsupport in the new support-closure lemma; 020 passed after correction.
Probe 021 also checks the added neighbourhood-translation helper. No official
strike was used for debugging. No warnings or watchdog kills occurred.

GPLAudit2 checks all four exact proved frozen targets without added hypotheses.
It includes GPLStatements, GPLAvoidance, GPLSanity, accepted GPLRegular,
GPLSupported and GPLSupportedSanity, covering all private/generated names as
well as public declarations. It rejects owned axioms, forbidden safety modes
and implementation overrides; it follows types, opaque proof values, inductive
constructors and recursor rules transitively and throws on a forbidden axiom.
The gate passed for **85 owned declarations**, **48,818 closure constants**,
with only **propext, Quot.sound, Classical.choice**. It additionally throws
if any forbidden GP-b module is present in the complete import header, and
marks the fully relative disk target OPEN. This is a kernel/constant-closure
self-audit, not an independent mathematical acceptance gate.

Current hashes, receipts, source snapshots, objects and logs agree, as recorded
in VERIFICATION2.json. The original statement freeze, accepted GPLRegular source
and object, environment file and both wrapper scripts are unchanged.
GPLSupported is 225 lines, its nonvacuous sanity is 68, and GPLAudit2 is 82;
this run adds 375 source lines. The proof/construction module fits the original
bounded-proof budget. No source in another scope was edited.

All requested continuation-3 local deliverables are complete and ready for the
lead's review. No further work is running. The explicit remaining original
mathematical obligations listed above are not claimed solved.
