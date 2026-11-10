# LEAD-CX-ANNULAR-PROOF (follow-up from the lead, 2026-11-11): prove `annularMajorantTarget` by layer pasting

You froze `annularMajorantTarget` and `idealTheorem81ReductionR2Target` in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_annular_majorant` (committed, hashes unchanged). A separate
session reviews the two statements in parallel. Your new task is the PROOF of `annularMajorantTarget`. The lead has
replaced the route of your `SPEC.md` (variable-depth re-run of the shrinking constructions, a noncompact Bing limit)
by a shorter one that needs NO new shrinking theory. Read this whole brief before writing Lean.

## Boundaries (no sandbox; binding)
- Write ONLY inside the NEW scope `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_annular_majorant_proof`
  (prepared and tested by the lead). Everything else is read-only. No Git state changes, no installs, no config or
  environment edits, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there). First run
  `python3 dev/probe/run.py dev/probe/Imp.lean` (it passes: the frozen targets, `idealStepThree_holds`, the Ambient
  statements, `annularSaturation_holds`, `majorantTransport_holds`, `NullStarLikeRel`, `IdealStepTwo`, `IdealHoles`,
  `IdealStages` are importable together). Caps 240 s / 8 GiB: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. The frozen target must not change.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module and
  write the last error and your diagnosis in `HANDOFF.md`.
- The statements of the plan below are GUIDANCE: you may weaken, split or restate any intermediate lemma. The frozen
  target `Poincare4D.IdealHandleModel.annularMajorantTarget` may not be touched. If a sentence of this brief is false,
  say so in `HANDOFF.md`, repair the plan and continue; do not stop at it.
- The original theorem stays INCOMPLETE.

## The idea
The annular quotient is a composite of three quotients (Wh classes, then disk images, then hole images). No
hypersurface of singleton fibres of the COMPOSITE separates heights (over a point of a Whitehead continuum the whole
vertical segment lies in nondegenerate classes). For each of the three STEPS separately such walls exist:
- Step 1: the stage pieces `piece4 e p`. The frontier of a piece of depth `m` misses `stage4 P (m+1)`.
- Steps 2 and 3: only COUNTABLY many nondegenerate fibres. So for any continuous real function `G` on the quotient,
  all but countably many level sets `G = a` consist of images of singleton fibres.
Between two walls the layer is a COMPACT metric space, and the existing compact relative theorems apply to the layer
itself, relative to its walls. Pasting the layer homeomorphisms along the walls gives a homeomorphism of the open
domain; choosing the constant error of each layer below the minimum of the majorant on that layer gives the majorant
control. No approximating homeomorphism of the whole core is ever restricted.

## Plan (four generic lemmas, one application)

**G1 (pasting along a locally finite closed cover).** `X`, `Y` metric (or topological), `q : X → Y`, index type `ι`,
closed sets `R i ⊆ X` covering `X`, locally finite; closed sets `S i ⊆ Y` covering `Y`, locally finite;
homeomorphisms `e i : ↥(R i) ≃ₜ ↥(S i)` such that for `x ∈ R i ∩ R j` the values agree, and such that
`e i x ∈ S j → x ∈ R j` (injectivity across layers). Then there is `H : X ≃ₜ Y` with `H x = e i x` on `R i`.
(Continuity both ways from the locally finite closed covers, `LocallyFinite.continuous` or the closed-cover form.)

**G2 (open localization of a countable-null star-like decomposition).** Standing hypotheses of
`Poincare4D.BingShrinking.nearHomeomorphismRel_of_countableNull_of_starLike` (`shrinking/NullStarLikeRel.lean`):
`X`, `Y` compact metric, `π : X → Y` continuous surjective, `hnull`, `hstar`. Further `V ⊆ Y` open, `U = π ⁻¹' V`,
`A ⊆ X` closed and disjoint from every nontrivial fibre. Conclusion:
`MajorantNearHomeomorphismRel (the restriction ↥U → ↥V of π) (Subtype.val ⁻¹' A)`.
Proof: (a) the set `N` of values with nontrivial fibre is countable (union over `n` of `LargeFiberValues π (1/(n+1))`).
(b) `G y := Metric.infDist y Vᶜ` (constant `1` if `Vᶜ = ∅`) is continuous and positive exactly on `V`.
(c) Choose a strictly decreasing sequence `a k > 0` with `a k → 0`, `a 0 > sup G`, and `a k ∉ G '' N` for all `k`
(a countable set has dense complement in `ℝ`; pick one value in each `Ioo (1/(k+2)) (1/(k+1))`).
(d) Layers `S k = {y | a (k+1) ≤ G y ∧ G y ≤ a k}` (compact, inside `V`, locally finite in `V`, cover `V`),
`R k = π ⁻¹' S k`. Fibres over the walls `G = a k` are singletons, and `π` maps the wall bijectively to its image.
(e) Apply the compact theorem to `π` restricted `↥(R k) → ↥(S k)` with relative set
`walls ∪ A`. The star-like chart of a nontrivial fibre inside the subtype `↥(R k)` comes from
`Poincare4D.StarLikeSubtype.starLikeSubtype_holds` (first clause: `T ⊆ U' ⊆ K`, `U'` open; take
`U' = π ⁻¹' {y | a (k+1) < G y ∧ G y < a k}`, `K = R k`). Nullity is inherited.
(f) For a majorant `η` take `ε k := ` the minimum of `η` on the compact `R k`; get `e k`, equal to `π` on walls and `A`.
(g) Paste by G1. `e k` maps a wall onto its `π`-image and nothing else onto it (it is a bijection `R k → S k` that
equals `π` on the wall, and `π` is injective on walls).

**G3 (pasting over disjoint compact pieces).** `X`, `Y` metric, `π : X → Y` continuous surjective and closed (or
proper), `T j` a locally finite family of pairwise disjoint compact sets with `π ⁻¹' (π '' T j) = T j`, `π` injective
off `⋃ j, interior (T j)`, and for every `j` and `ε > 0` a homeomorphism `↥(T j) ≃ₜ ↥(π '' T j)` within `ε` of `π`
and equal to `π` on `frontier (T j)`. Then `MajorantNearHomeomorphismRel π (⋃ j, interior (T j))ᶜ`.

**G4 (composition).** `r₁ : X → X₁`, `r₂ : X₁ → X₂` continuous, metric spaces, `X` locally compact.
`MajorantNearHomeomorphismRel r₁ A` and `MajorantNearHomeomorphismRel r₂ (r₁ '' A)` imply
`MajorantNearHomeomorphismRel (r₂ ∘ r₁) A`. Order of choices: first a majorant `η₁` on `X` with
`dist y (r₁ x) < η₁ x → dist (r₂ y) (r₂ (r₁ x)) < η x / 2` (continuity of `r₂`; a positive continuous minorant of a
lower semicontinuous positive function, as in your `MajorantTransport.lean` of
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_handle_majorant_gluing`), then `h₁`, then
`η₂ := (η / 2) ∘ h₁.symm` on `X₁`, then `h₂`.

**Application.** Fix `P`, `θ`, `AdmissibleDesign P θ`, a metric realization `qa` with `IsAmbientMinusQuotient P θ qa`.
Unpack the design data. Take `π`, `α₂`, `α₃` as in `idealAmbientLocalization_holds` / `IdealAmbientCore.lean` /
`QuotientComparison.lean` (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model_proofs/source/`),
which already compare the core composite `α₃ ∘ α₂ ∘ restrictPiece π coreK` with `qa`.
Put `D = annularDomain`, `D_K = D ∩ coreK = {0 < t < 1, ‖w‖ ≤ 3}` (relatively open in `coreK`).
1. *Step 1 on `D_K`.* Pieces: for `m ≥ 2` the depth-`m` pieces `piece4 e p`, `p ∈ P e`, with
   `e = false^(m-1) ++ [true]` or `e = true^(m-1) ++ [false]` (the cells of depth `m` that contain neither `0` nor `1`
   and whose parent does). Their padded cells lie in `(0,1)`, are pairwise disjoint, tend to `0` and `1`, and contain
   every Cantor level except `0` and `1`; so the family is locally finite in `D_K`, and `π` is injective on `D_K` off
   their interiors. The homeomorphism of one piece: `idealStepTwo_holds` (first clause) gives, for depth `m+1`,
   approximants of `restrictPiece π coreK` that equal it off `stage4 P (m+1)`, hence on the frontier of every depth-`m`
   piece; with error below half the least distance between the images of the finitely many depth-`m` pieces, such an
   approximant maps each depth-`m` piece onto its image (it is a bijection, it equals `π` off the pieces, and it
   cannot move a point of one piece into the neighbourhood of another). G3 gives the majorant statement for
   `π : D_K → π '' D_K` relative to the complement of the open pieces (this contains `D_K \ coreU`).
2. *Step 2.* G2 for `α₂` on the compact `↥(π '' coreK)` with `V = α₂ '' (π '' D_K)` (open: `D_K` is saturated for the
   full relation by `annularSaturation_holds`, hence for each step) and `A` the image of `coreK \ coreU`
   (closed and disjoint from the disk images: last clauses of `idealStepTwo_holds`). Nullity and flatness of the disk
   images: the inputs of the existing Step 2 proof (`IdealDiskNull`, `IdealLemma81`); flat 2-cells give star-like
   charts by `IsFlatTwoCell.nonempty_starLikeChart`.
3. *Step 3.* G2 for `α₃` on `X₂` with the hole images: nullity and disjointness from `idealHoles_holds`, star-like
   charts from `idealStepThree_holds` (the hypothesis `idealStepThreeTarget` of the target), `A` the image of
   `coreK \ coreU` (last clause of `idealHoles_holds`).
4. *Compose* by G4 (twice), identify the composite on `D_K` with `imageRestriction qa annularDomain` restricted to
   `D_K` through the existing quotient comparison (transport by `majorantTransport_holds` or directly), and extend by
   `qa` over `D \ coreU = {3 ≤ ‖w‖ < 4}` (all fibres singletons there; the two pieces agree on `‖w‖ = 3`; G1 with two
   closed pieces). The relative set of the target is exactly `Subtype.val ⁻¹' coreUᶜ`.

If the existing statements do not export a fact you need (for example the frontier of a depth-`m` piece misses
`stage4 P (m+1)`, or the countability of the disks), prove it from the definitions (`cellPad`, `cellN`, `piece4`,
`closedHole`, the finiteness clause of `idealStages_holds`) inside your scope.

## Deliverables
1. `PLAN.md` first (one page): the exact Lean statements of G1–G4 and of the three step lemmas as you will prove
   them, and any deviation from this brief with the reason.
2. Modules, each officially compiled before the next; `HANDOFF.md` updated after each.
3. `annularMajorant_holds : annularMajorantTarget` in namespace `Poincare4D.IdealHandleModel`, module
   `AnnularMajorant`.
4. An audit module that THROWS unless `annularMajorant_holds` has type exactly
   `mkConst ``Poincare4D.IdealHandleModel.annularMajorantTarget`, the target comes from module `AnnularMajorantTarget`,
   and every constant of your modules is safe and on the three standard axioms.
5. `REPORT.md` (what is proved, receipts with exit codes, failures, line counts) and `HANDOFF.md` (status
   DONE / PARTIAL / BLOCKED, sha256 of every file, failed-build counts, and under "leaf lemmas for a weak prover" any
   plainly Mathlib-level statement you want proved by someone else, stated exactly).
Continue until the audit passes. Do not end the run at a good-looking intermediate point: G1–G4 without the
application is PARTIAL. Stop early only on three strikes or on a concrete mathematical obstruction (then give the
counterexample or the exact missing statement, and finish everything that does not depend on it).
Final message: status, exit codes, the path of `HANDOFF.md`.
