# DS-191 author report — actual middle-carrier characterization

**Task:** `DS-191-NATIVE-MIDDLE-CARRIER-CHARACTERIZATION`
**Author:** DeepSeek (DSH deepseek-4 worktree)
**Worktree:** `/Users/zeng/Lean4D-worktrees/deepseek-4`
**Scope:** `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-191-native-middle-carrier-characterization`
**Status:** **FULL** — exact frozen target proved, public producer proved, Audit gates all
module-owned declarations (`std3` only) and passes.
**Human expert:** NOT_REVIEWED. **Original theorem:** NOT_COMPLETE.

## What was proved

On the ACTUAL oriented tube of an ACTUAL middle field, the EXISTING closed flow
carrier is exactly the closed height slab together with the closed ζ-normal ball.
Both directions use `≤`; the endpoint `‖c.ζ x‖ = c.δ'` belongs to the carrier.

Public API (module `NativeMiddleCarrierCharacterization`, namespace
`Poincare4D.NativeRelativeCriticalSwap.NativeMiddleCarrierCharacterization`):

```lean
theorem mem_carrier_iff_of_mem_orientedTube [_instT2 : T2Space P]
    {crit : Finset (CappedCylinder (U:Set P))}
    (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (c : Parameters D F hq) (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (x : CappedCylinder (U:Set P)) (hx : x∈c.orientedTube) :
    (x∈c.carrier ↔
      g x∈Icc (c.c₁-c.η/2) (c.c₂+c.η/2) ∧ ‖c.ζ x‖≤c.δ')
```

Exact frozen target (module `NativeMiddleCarrierCharacterizationTarget`, namespace
`...NativeMiddleCarrierCharacterizationTargets`):

```lean
theorem nativeMiddleCarrierCharacterizationTarget_proof [T2Space P] :
    nativeMiddleCarrierCharacterizationTarget (P := P) (U := U) (g := g) (a := a) (b := b)
```

proved by the public producer under the explicit `[T2Space P]` binder; its only
inputs are the original raw `c.Parameters` numerical/regular-domain fields, the
actual `D`/`F`/`hq`/`c`/`hg`/`x` and `hx : x∈c.orientedTube`.  No successful
member, ζ-nonzero, compactness or lower-bound input is used, and no new `S`
field is introduced.  The frozen target file was not modified (hash below equals
`ROOT_PREP_READY.json:new_target_sha256`).

### Proof structure (as requested: CP1/CP2/CP3)

* `morseNorm_sq_coordinates` (**CP1**, private).  With
  `w = nativeTransverseCoordinates F hq c.c₂ x`, from
  `TransverseField.normSq_negPart_w` (the honest level equation
  `‖negPart w‖² = ‖posPart w‖² + 2ν`) and
  `morseNorm_sq_eq_negPart_add_posPart`, derives on the original `D`/`F` and the
  actual quotient chart
  `morseNorm 5 w^2 = 2*‖c.ζ x‖^2 + 2*c.ν`.  No assumed normal equality.
* `norm_ζ_le_of_mem_carrier` (**CP2**, private).  Unfolds the existing
  `c.carrier = CancelMiddleTube.closedFlowTube …`, opens its witness
  `y ∈ qTubeCoordinates`, gets `morseNorm y < D.rm` from `c.hwidth` via
  `morseNorm_lt_rm_of_mem_qTubeCoordinates`, identifies `y = w` through the chart
  left inverse `(D.chart q hq).χ.left_inv` with `(D.chart q hq).hsrc`, converts the
  quadratic coordinate bound through CP1, and concludes
  `‖c.ζ x‖ ≤ c.δ'` by `Real.sqrt_le_sqrt` (closed `≤`, exact endpoint allowed).
* `mem_carrier_of_bounds` (**CP3**, private).  Uses the actual chart witness `w`,
  `TransverseField.tube_w_spec` for `χ w = F.π c.c₂ x` and its radius bound, the
  signed orientation `0 < c.σ*uq …` from `hx.2`, squares the given closed norm
  bound with `pow_le_pow_left₀` and CP1 to get
  `morseNorm 5 w^2 ≤ 2*c.δ'^2 + 2*c.ν`, then pairs with the closed height
  membership to rebuild the EXISTING `c.carrier`.
* `mem_carrier_iff_of_mem_orientedTube`: the two directions above.
* `nativeMiddleCarrierCharacterizationTarget_proof`: exact frozen target.

Only the three `private` helpers above were added; the public surface is exactly
the producer plus the target proof.  No qChartZ calculus, axis/nonaxis/p-ball
nonzero, new-field support, compactness, mζ or Good-selection material was
reopened.

## Sources and hashes (sha256)

| File | sha256 |
|---|---|
| `source/NativeMiddleCarrierCharacterization.lean` | `f3dddb8e5a672d3d4e055c801a19f758e398c83d640ccd8aaf9ea88c13baaf92` |
| `source/NativeMiddleCarrierCharacterizationTarget.lean` (frozen, untouched) | `3623945cbaff20c9db3cf3692d18f3b52528311101abfa2e5c71dae74026c599` |
| `source/Audit.lean` (copy of `environment/Audit.lean.txt`, unchanged) | `84d5dad0209710ac449751bbb12593b6730d074f800809412127eba965ffe820` |

## Official build receipts (preserved, every failure kept)

All builds use `python3 environment/build.py <Module>`
(`lean -DautoImplicit=false -DmaxHeartbeats=8000000 --root=…/source …`).

1. `build/NativeMiddleCarrierCharacterizationTarget-001.json` — prep receipt,
   `exit_code = 0`, source `3623945c…`, olean `195671f3…`.
2. `build/NativeMiddleCarrierCharacterization-001.json` — **FAILED, exit_code = 1**
   (source `02656fb0…`, snapshot preserved).  Two real elaboration errors:
   * `line 75:74`: wrong explicit-argument order for
     `CancelMiddleTube.morseNorm_lt_rm_of_mem_qTubeCoordinates`; the lemma takes
     no `F` argument (`hq hk hrad hy`), not `F hq hk …`.
   * `line 135:40`: missing local-instance attribute block in the
     `NativeMiddleCarrierCharacterizationTargets` namespace, so
     `ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) ↑(CappedCylinder ↑U)`
     could not be synthesized for the duplicated private `fiveIsManifold`.
   Both were real source repairs only; the target statement, the closed `≤` and
   the raw `c.Parameters` binder were **never weakened**.
3. `build/NativeMiddleCarrierCharacterization-002.json` — **SUCCESS, exit_code = 0**,
   source `f3dddb8e…`, olean `7150fcd3…`, log empty
   (`e3b0c442…`, no error/warning/sorry/timeout).
4. `build/Audit-001.json` — **SUCCESS, exit_code = 0**, source `84d5dad0…`
   (identical to `environment/Audit.lean.txt`; no syntax repair was needed),
   olean `12e1533d…`.  Audit log markers:
   `DS191_ALL_OWNED_STD3_SAFETY_PASS`, `COUNT 11`, `MODULE … 7`,
   `MODULE … 4`, `DS191_EXACT_CARRIER_CHARACTERIZATION_PROOF`, and
   `#print axioms …nativeMiddleCarrierCharacterizationTarget_proof` =
   `[propext, Classical.choice, Quot.sound]`.

Audit coverage by module index includes private/generated declarations
(`_private.…fiveIsManifold`, `_private.…morseNorm_sq_coordinates`,
`_private.…norm_ζ_le_of_mem_carrier`, `_private.…mem_carrier_of_bounds`, and the
frozen target def's generated `_proof_1`/`_proof_2`).  Every owned declaration has
axioms ⊆ `{propext, Classical.choice, Quot.sound}`; none is unsafe/partial/
`implementedBy`; no owned axiom was declared; no textual namespace rejection was
added.

## Honest limits

* This supplies the literal two-way closed-carrier boundary characterization only.
  It proves **no** positive ζ lower bound, no compact annulus/axis positivity or
  minimum (that stays with the consuming Claude task), no field escape, no
  cancellation.
* No model launch, GUI operation, Git/task-state change, old-scope edit or old-bank
  rebuild was performed.
* One pre-compilation planning scaffold of the main file (with placeholder `sorry`
  bodies, never submitted to the official compiler) was replaced before the first
  official build; it has no build receipt.  The first attempted build
  (`…-001`) is preserved in full and is the failure recorded above.

Generated by `environment/finalize.py` only after the exact target and Audit
actually compiled; `READY_FOR_COMMIT.json` is the handoff.
