# DS-202 native q hi₁-face sign — REPORT

## Deliverable

- New file: `source/NativeQHiFaceSign.lean` (first line `import NativeQHiFaceSignTarget`).
- Theorem proved (exact audit name):
  `Poincare4D.NativeRelativeCriticalSwap.NativeQHiFaceSign.nativeQHiFaceSignTarget_proof`
  with statement
  `NativeQHiFaceSignTargets.nativeQHiFaceSignTarget (P:=P) (U:=U) (g:=g) (a:=a) (b:=b)`
  under `[T2Space P]`.
- Frozen target `source/NativeQHiFaceSignTarget.lean` was not edited; the Audit,
  `environment/`, Git and everything outside this scope were not touched.

## Proof route (exactly as TASK.md)

1. `intro p q D F hp hq hg ε hε hchart hlt C K G; dsimp only`, then
   `let k := GoodCancelConsts.parameters C K hg hε hchart hlt`.
2. `hUBsq` copied VERBATIM from
   `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_qregion_first_face/source/NativeQRegionFirstFace.lean`
   (`CancellationBufferTargets.nativeCancellationBuffers`, `.eta_pos`, `C.nu_eq`),
   giving `k.uB^2 = 2*C.data.ν + bufferEta D hp hq ε/2`.
3. `C.nu_eq` plus unfolding `upperEps` gives `ε < k.uB^2`, hence
   `(2*K.δ)^2 = 4*K.δ^2 < ε < k.uB^2` from `K.hδsq`, and `2*K.δ ≤ uB` with
   `k.uB` a genuine `Real.sqrt` (`0 < uB`); `pow_lt_pow_iff_left₀` yields
   `2*K.δ < k.uB` from `K.hδ`.
4. `hRle` and `hheight` copied VERBATIM from the same LEAD-002 file
   (`(D.chart q hq).hnorm`, `morseNormalForm_split`,
   `CancelModel.norm_negPart_sq (D.chart q hq).hk C.data.hkq`); `hhi : rfl`.
5. The actual q geometry producer
   `NativeQRegionGeometryRecovery.nativeQRegionGeometryTarget_proof D F hp hq hg hε hchart hlt C K G`
   supplies only `norm_sq_lt : morseNorm 5 y^2 < 3*ε` for the literal coordinate
   region (no height/face/sign certificate is an input).
6. On `g ((D.chart q hq).χ y) = k.middle.hi₁`, the height formula and `hhi`
   give `uq y^2 = k.uB^2 + ‖posPart y‖^2`, hence `k.uB^2 ≤ uq y^2`.
   With `C.sigma_cases` (`σ^2 = 1`) this gives `(σ*uq y)^2 ≥ uB^2`.
   The literal region field `hy.1 : -(2*K.δ) ≤ σ*uq y` together with
   `2*K.δ < uB` gives `σ*uq y + uB > 0`, so
   `(σ*uq y - uB)(σ*uq y + uB) ≥ 0` forces `(σ*uq y - uB) ≥ 0`, i.e.
   `k.uB ≤ C.σ*uq y`. (No case split on the sign of `σ*uq` is needed; the
   product argument is `mul_neg_of_neg_of_pos` on the negation.)

All numeric/geometric facts consumed are existing owned theorems; no statement
of this scope is assumed.

## Build receipts (every attempt kept)

| attempt | receipt | exit_code |
|---|---|---|
| main #1 (passed, warning only) | `build/NativeQHiFaceSign-001.json` | 0 |
| main #2 (final, warning removed) | `build/NativeQHiFaceSign-002.json` | 0 |
| audit | `build/AuditQHiFaceSign-001.json` | 0 |

- Final main receipt: `build/NativeQHiFaceSign-002.json`
  - log: `build/NativeQHiFaceSign-002.log`
  - source snapshot: `build/NativeQHiFaceSign-002.source.lean.txt`
  - source sha256: `ef78dbb305d1ab1a3ec2634fddeebe30db3b400f8fff531665a55aa658549a7c`
  - olean: `objects/NativeQHiFaceSign.olean`
- Audit receipt: `build/AuditQHiFaceSign-001.json`
  - log: `build/AuditQHiFaceSign-001.log`
  - source snapshot: `build/AuditQHiFaceSign-001.source.lean.txt`
  - olean: `objects/AuditQHiFaceSign.olean`

The only edit between attempts #1 and #2 was replacing the deprecated
`push_neg` with `push Not`; the proof term and all names are otherwise identical.

## Audit confirmation

`python3 environment/build.py AuditQHiFaceSign` printed, with `exit_code=0`:

```
DS202_QHI_FACE_SIGN_ALL_OWNED_STD3_SAFETY_PASS
DS202_QHI_FACE_SIGN_EXACT_CONSUMER_PASS
```

`COUNT 9`, `MODULE NativeQHiFaceSignTarget 7`, `MODULE NativeQHiFaceSign 2`.
The audited theorem depends only on `[propext, Classical.choice, Quot.sound]`;
the owned modules contain no axiom, `unsafe`, `partial` or `implemented_by`
declarations, and `source/NativeQHiFaceSign.lean` contains no
`sorry`/`admit`/`axiom`/`unsafe`/`native_decide`.

## Honest scope

- This proves the POINTWISE frozen statement only: the scalar `2*K.δ < k.uB`
  and, for each `y` in the literal `qCoordinateRegion` satisfying the literal
  `g ((D.chart q hq).χ y) = k.middle.hi₁`, the one-point sign
  `k.uB ≤ C.σ*CancelModel.uq ... y`.
- It does NOT prove survival/stay of the flow, a first hit, face
  classification, a positive-region face lemma, compactness or any tube/flow
  existence statement; those remain the separately assigned consumer
  (CancelFlowQ2 211–247) and are not claimed here.
- `C`, `K`, `G` are fixed inputs exactly as in the frozen target; this file
  does not construct them, and consumes the q geometry producer only for the
  `morseNorm² < 3ε` chart-radius bound. It does not assert any new mathematical
  result beyond the frozen specification, and it is a bounded lemma on the way
  to the 4D topological Poincaré program — not a completion or submission of
  the original problem.
