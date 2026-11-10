# CL-ACTUAL-TYPE-II-RAMIFIED-FIRST-NORMAL-INVERSE: author report

Claude (LEAD-011; lead since 2026-11-10), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_ramified_first_normal_inverse/`.

| step | commit |
|---|---|
| Dispatch (Codex root) | `integration 65f300267`; specification review `1cf1d886c` |
| ACK, freeze of raw and full literal | `fe3c9f02f` |
| Review request | `23c68394d` |
| Leadership change | `integration b22d0634e` (2026-11-10) |
| Independent raw review PASS_WITH_NOTES, Core authorized by the lead | `80ff29f6e` (`RAW_REVIEW.md`) |

As the TASK required, no proof was compiled before the raw review. Probes 001–003 compiled only the two targets and
their `Iff.rfl` check. Every proof compile (probes 004 onwards and all official proof builds) came after `80ff29f6e`.

## Result

The frozen raw and its full literal are proved with official Lean 4.35.0. The axioms are only `propext`,
`Classical.choice` and `Quot.sound`.

| frozen target | proof |
|---|---|
| `originalRamifiedFirstNormalInverseTarget` | `ramifiedFirstNormal_holds` |
| `originalRamifiedFirstNormalInverseFullLiteralTarget` | `ramifiedFirstNormalFullLiteral_holds` |

**The situation.** The actual `T, D, w, L, h, v₀` and the SAME first-port eligibility as the parent,
`phaseBudget k < 1 ∨ T.kinkCount (D + 1) w ≤ 9`. There is no unary assumption and no success input. The theorem
returns the ENTIRE parent tuple of `originalRamifiedComponentDescendantTraceTarget` with the SAME `P`, and adds:

4. **The phase on the two first source disks.**
   - `|phaseLift sign k (v b ξ)| ≤ phaseBudget k / 30` and `1 < α b ξ`, for every `b` and every `ξ` in the closed
     ball `B` of radius 2.
   - `|α b ξ − α b ξ′| ≤ (1/32) dist ξ ξ′`.
5. **The native normal coordinate is a homeomorphism of the whole ball.** There is `N : Bool → (B ≃ₜ B)` with
   - `N b ξ = c b ξ = (P b ξ).2` and `‖N b ξ‖ = ‖ξ‖`;
   - `(31/32) dist ξ ξ′ ≤ dist (N b ξ) (N b ξ′) ≤ (33/32) dist ξ ξ′`;
   - `(N b).symm` is `32/31`-Lipschitz.
6. **The exact inverse identity and the angle lift.** For `Z ∈ B`, `ξ = (N b).symm Z` and
   `θ = secondInputAngle h b + sigmaOf b (hatchAlpha h) − σ b ξ`:
   - `ξ = frameMap (if b then AIII (α b ξ) else AI (α b ξ)) b (e(σ b ξ)² · C_s Z)`, and `‖ξ‖ = ‖Z‖`;
   - `toPair (P b ξ) = (θ, Z)`;
   - `|θ − secondInputAngle h b| ≤ phaseBudget k / 120`;
   - the accepted read `sourceRead (G b ξ) = toPair (stdPath T (D + 2) v₀.val (P b ξ))`;
   - `θ` is `1/124`-Lipschitz in `Z`.
7. **The second-port guard in the normal coordinate.** For `u : Desc T D w 1` routed through `v₀`, and every
   `Z ∈ B`: `G b ((N b).symm Z)` lies in the depth-one piece iff the original guard holds at `(θ, Z)` for the second
   signed phase `childPhase sign′ k′`.

So on an eligible ramified first port, each of the two first source disks carries a bi-Lipschitz normal coordinate
defined on the whole ball, and the second-port guard is expressed in it with a slowly varying angle.

## Proof

1. **`TypeIIRamifiedNormalPhaseBounds`.** Write `c_ℓ = 7 / (32 (k − ℓ))` and `B_ℓ = 238 / (2048 |k − ℓ| − 119)`.
   - `coef_le_two_budget`: `|c_ℓ| ≤ 2 B_ℓ`.
   - `arctan_lip`: `arctan` is 1-Lipschitz (`lipschitzWith_of_nnnorm_deriv_le`, `Real.deriv_arctan`).
   - `ratio_lip`: on `‖v‖ ≤ 17/64` with `|c| ≤ 7/32`, `c Im v / (1 + c Re v)` is `2|c|`-Lipschitz.
   - `term_lip`, `term_small`, then `phaseLift_lip` (`8 phaseBudget`-Lipschitz) and `phaseLift_small`
     (`≤ phaseBudget / 30` when `|Im v| ≤ 1/128`, using the project's `abs_arctan_le`).
   - `signed_disk`: `v = C_m (±lq + wtr ξ)` has `‖v‖ ≤ 33/128` and `|Im v| ≤ 1/128`.
2. **`TypeIIRamifiedNormalInverse`.** The input is abstract: a constant frame angle `F`, the bits `cj`, `s`, and a
   real angle `σ : B → ℝ` with `|σ ξ − σ ξ′| ≤ dist ξ ξ′ / 128`.
   - `sqUnit_dist`: `‖e(σ)² − e(σ′)²‖ ≤ 2 |σ − σ′|` (`Real.norm_exp_I_mul_ofReal_sub_one_le`).
   - `normalMap_bilip`: `N ξ = C_s (e(σ ξ)⁻² · frameInv F cj ξ)` is `31/32`–`33/32` bi-Lipschitz.
   - `frozen_contract`: for each `Z ∈ B`, `ξ ↦ J_{σ ξ} Z` is a `1/32`-contraction of `B`.
   - `normal_homeo`: injective by the lower bound; surjective by the fixed point of that contraction
     (`ContractingWith.fixedPoint`) and the pointwise `N_σ ∘ J_σ = id` of the accepted second-port `N_J`; a continuous
     bijection of the compact ball is a homeomorphism (`Continuous.homeoOfEquivCompactToT2`). The exact inverse
     identity is the accepted `J_N`.
3. **`TypeIIRamifiedFirstNormalCore`.**
   - ONE `componentDescendant_holds`, at the SAME eligibility; `budget_lt_one` gives `phaseBudget k < 1`.
   - `1 < α` from `hatchAlpha h > 3/2`, so `AI α = 0` and `AIII α = π` (`AI_of_ge`): the parent's `c b` is the generic
     `normalMap (if b then π else 0) b (sign k) (σ b)`.
   - `σ b` is `1/128`-Lipschitz, since `sigmaOf` has slope `±1/4` and `α` is `1/32`-Lipschitz.
   - `choose` over the two tags of `normal_homeo` gives `N`.
   - `θ ≡ −σ` by the accepted `angle_secondInput`; `|θ − θ₀| = |phaseLift| / 4`.
   - The guard is the parent's depth-one guard rewritten by `toPair (P b ξ) = (θ, Z)`.
4. **`TypeIIRamifiedFirstNormalLiteral`** is the same proof term at the full literal.

## Receipts

All receipts come from official `environment/build.py`, exit 0 on the first attempt, under environment sha256
`55227e72…`. The reused Mathlib overlay has certificate `1a17cfdf…` and is not committed. Every log is empty except
the audit's, which contains only gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIIRamifiedFirstNormalTarget (frozen) | `-001` | `5ec09a6a…` | 3.82 GB | 6 s |
| TypeIIRamifiedFirstNormalFullLiteralTarget (frozen) | `-001` | `3657235e…` | 3.82 GB | 6 s |
| TypeIIRamifiedNormalPhaseBounds | `-001` | `df9ca4fa…` | 3.88 GB | 6 s |
| TypeIIRamifiedNormalInverse | `-001` | `29dde25b…` | 3.84 GB | 5 s |
| TypeIIRamifiedFirstNormalCore | `-001` | `a105d4af…` | 3.84 GB | 5 s |
| TypeIIRamifiedFirstNormalLiteral | `-001` | `50f6ee2e…` | 3.81 GB | 5 s |
| AuditTypeIIRamifiedFirstNormal | `-001` | `812f0dc5…` | 4.58 GB | 11 s |

**Source binding.** In every receipt `source_sha256` before and after compilation are equal. The target hashes equal
`TARGET_FREEZE.sha256`. Every official proof source is byte-identical to its last probe. MANIFEST lists every
committed file.

**Development probe.** All 11 probe runs are archived, failures included. They are not evidence.

| run | outcome |
|---|---|
| 004 | Phase bounds: compiled on the first run. |
| 005 | **Ordinary failure.** The chord lemma lives in namespace `Real`, not `Complex`. Fixed in 006. |
| 007 | **Ordinary failure.** Two `linarith` side goals were elaborated before their implicit points were known. Named hypotheses in 008. |
| 008 | Compiled, but `abel` printed a `Try this: abel_nf` suggestion. Replaced by an exact rewrite in 009 for an empty log. |
| 010, 011 | Literal and audit: compiled on the first run. |

One draft line was changed before any compile, from a source search only: the completeness of the closed ball is
`isClosed_closedBall.isComplete.completeSpace_coe`.

## Audit (`AuditTypeIIRamifiedFirstNormal-001`)

- **Origin of names.** 56 declarations are pinned to their true modules: the two frozen targets and `B`; the parent
  target and `componentDescendant_holds`; the second-port `J_N`, `N_J`, `norm_J`, `angle_secondInput`,
  `frameInv_if`, the distance lemmas; the ramified phase lemmas including `abs_arctan_le` and `budget_lt_one`; the
  frames, `AI_of_ge`, the tube constants, and the open-chart names.
- **std3 and safety.** All 67 owned declarations, private and generated ones included, pass std3 with no
  unsafe/partial/implementedBy. They are enumerated from the six owned modules' own constant tables.
- **Exact types.** Both proofs have exactly the frozen types.
- **Direct consumption.** 45 pairs are checked, following auxiliary proofs.
- **One actual parent use.** `componentDescendant_holds` occurs exactly ONCE in `ramifiedFirstNormal_holds` and its
  auxiliary proofs, and in no other owned declaration. The literal uses the main proof exactly once.
- **Raw ↔ full literal** holds by `Iff.rfl`, in the official audit.
- **Owned supplier frontier.** 22 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** 87626 names and 1020 project modules. It reports the same three inherited internal
  closure modules as the accepted predecessors' audits (`BoxShrink`, `CellularShrinking`, `ActualOuterShrink`). No
  owned declaration consumes them directly.

## Review status

- The raw statement had an independent fresh-context review (`RAW_REVIEW.md`), with no Lean run.
- The proof is an author compile with the author's own audit. It has had no independent proof review and no
  independent rebuild.

## Not claimed; next

This task does not claim any of the following:
- the variable-angle second-port components, or any classification of second-port hooks;
- ineligible first ports (`phaseBudget k ≥ 1` with more than nine kinks);
- any all-valence or all-depth statement;
- physical diameter decay, survival, singletons, shrinking, Casson standardness, DET or Poincaré.

**A risk found while planning the successor (lead note, 2026-11-10; not yet a theorem).** The incoming angle of the
next port is produced from the previous one by `α ↦ −sigmaOf b α` reduced into `(0, 2π)`. `slice_generic` needs the
angle in `(15/128 + 33/4096, 2π − 15/128 − 33/4096)`. On a unary tree, starting from `hatchAlpha false = π/2 + 3/16`
and taking the tags `true, false, true`, the exact angles are

`15π/8 + 15/64 ≈ 6.1249`, then `25π/32 + 33/256 ≈ 2.5833`, then `−7π/128 + 225/1024 ≈ 0.0479`.

The last one is inside the clasp sector, where a constant-angle slice of the next tube is not two meridian disks. If
that is confirmed in Lean, the hatch trace is not clean at every depth with the present parametrization, and the
all-depth successor needs a design decision before more leaves are written. A formal certificate of this angle
computation is the next step of the lane; see the lead's plan.

The original 4D topological Poincaré theorem remains INCOMPLETE.
