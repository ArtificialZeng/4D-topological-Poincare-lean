# DS194 — arbitrarily small actual FULL cancellation constants

Actual author report. Scope:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-194-native-small-full-consts`.
No Git/Engine/UI action was taken; root owns queue/launch/commit/review.

## Result

**The exact frozen target is PROVED and compiled.**

Terminal theorem (exact requested name):

```
Poincare4D.NativeRelativeCriticalSwap.NativeSmallFullCancelConstsTargets.nativeSmallFullCancelConstsTarget_proof
  : NativeSmallFullCancelConstsTargets.nativeSmallFullCancelConstsTarget
```

with the explicit `[T2Space P]` binder retained (checked in the Audit output, which prints
`[inst_3 : T2Space P]` in the theorem type). For every `R > 0` the theorem returns a literal
`K : NativeFullCancelConsts C.data C.σ ε` with `K.δ' < R`, on the **same supplied**
`C : CanonicalBufferCone D F hp hq ε`. It does not choose a different canonical cone and it does
not consume a success certificate.

## Why this is the genuinely missing producer

The old public producers
(`FullCancelConsts.nativeFullCancelConstsTarget_holds` and the canonical
`exists_canonical_full_cancel_consts`) only return `Nonempty` with their own width choices
`δ' = min (δ₀/2) (√ε/2)`, or pick a fresh canonical `C`. Neither lets a later consumer place
`δ'` below an independently produced DS192 sheet radius, DS193 tube-basin width, or Good-G6
ceiling. This source proves the missing arbitrary-ceiling version without any of those later
objects (and `grep` of the imports shows no DS193 module is imported):

```
import NativeSmallFullCancelConstsTarget
import NativeFullCancelConsts
```

## Actual route (all raw, no desired conclusion is an input)

For arbitrary raw `D`, `F`, `hg`, `hp`, `hq`, `ε > 0`, the original `r₀² < 2ε` /
`8ε < rm²` bounds, `g p + 2ε < g q`, and the **supplied** `C`, and for arbitrary `R > 0`:

1. **Raw canonical specialization, keeping C.**
   `CancellationBufferTargets.nativeCancellationBuffers D F hg hp hq hε hchart hlt` is called
   (the same raw specialization as
   `native_canonical_cancel_consts/source/NativeCanonicalCancelConsts.lean:45–52`). From it:
   `lowerEps D hp ε < ε` (`buf.eps_left.2.1`), `0 < bufferEta ...`, `c₁ < c₂`
   (`buf.c_lt`), the strip bounds (`buf.strip_left/right`), the lower level
   `g p + r₀²/2 < c₁ - η` (`buf.level_left`), and the tube flow-domain containment
   (`buf.tube_flow_domain`). Using `C.gamma_eq`, `C.lo_eq`, `C.hi_eq`, `C.nu_eq`, these give the
   raw `2*C.data.γ < 3*ε`, `3*ε < D.rm p hp^2`, `g p + r₀²/2 < C.data.lo`, the whole open
   `C.data.lo/C.data.hi` band inside `F.regularFlowDomain (g q - C.data.ν)`, and
   `g q - C.data.ν ∈ Ioo a b`, `g q - C.data.ν < C.data.hi`. The supplied `C` is retained.
2. **The actual hdB.** From `C.data`'s `AxisData` fields (`base_bounds`, `heights`, `levels`,
   `lo_bound`, `hkp`, `hkq`, `hν`, `hγ`, `u_mem`, `u_pure`, `u_sq`, `y_mem`, `y_sq`, `entry`)
   the existing `CancelHdB.native_cancel_hdB` is called. It returns a real `δ₀ > 0` and the
   whole oriented-p-ball differential inequality `hdB`. hdB/transition geometry is not reproved.
3. **The small width.** For the arbitrary `R > 0`,
   `δ' := min (δ₀/2) (min (√ε/2) (R/2))`. Honest arithmetic gives
   `0 < δ'`, `δ' < δ₀`, `δ'² < ε`, and `δ' < R`. No successful-radius premise is used:
   `ε` and `R` are the arbitrary input reals.
4. **A NEW normalized cone at exactly that width.**
   `CancelNormalizedCone.exists_nativeCancelConeConsts C.data hg C.sigma_cases C.sigma_forward hδ'pos hε`
   is called at this `δ'` (not at the old width). It produces its actual `δ`, `τ`, all numeric
   bounds, and the strict normalized `hcone` whose conclusion is `‖ζ‖ < δ'`.
5. **Assembly on the same C.** The literal `NativeFullCancelConsts C.data C.σ ε` record is built
   with `δ/τ` from that cone, `δ'` from step 3, `hδδ'` from the cone's `hδδPrime`, `hδ'ε` from
   step 3, `hτ1`/`hδsq` from the cone, `hdB` restricted through
   `ζ < δ' < δ₀`, and `hcone := K.hcone` (the cone computed at this exact width).
   The final `hδ'R` is the actual `δ' < R`.

The old proof lines 85–96 of
`claude/research/git_claude/native_full_cancel_consts/source/NativeFullCancelConsts.lean` were
the assembly pattern; the new ingredient is the outer `min` with `R/2` and computing the cone at
the resulting width. No general shrink lemma was added, and no arbitrary existing `K` was mutated
(which would have invalidated its `hcone`).

## Compiler receipts (actual, preserved)

All through `python3 environment/build.py ...`; nothing was rebuilt from dependencies; the frozen
target object was inherited and the exact target source was not edited (sha256 matches the root
prep value `06b8669b...`).

| module | receipt | exit | source sha256 | olean sha256 | log |
|---|---|---|---|---|---|
| `NativeSmallFullCancelConstsTarget` | `build/NativeSmallFullCancelConstsTarget-001.json` | 0 | `06b8669b5148815fb06da75f95665f08ac3e3e9f4f1cde90cb3ad4768601054f` | `94026303434ad8458784f8f675fb3921323fd29e6faa8aa7395339200e38c084` | 1300 bytes (pre-existing root prep) |
| `NativeSmallFullCancelConsts` | `build/NativeSmallFullCancelConsts-001.json` | 0 | `85b669cea348d1973d854ca52702c61a0c0e710526a7beb8e68a8bd866dde1df` | `87c8c21506adcbf6d1c83e5e509f81f345d69ee514e180257433dff9bfcbc799` | empty (0 bytes), 16:06:57–16:07:08Z |
| `Audit` | `build/Audit-001.json` | 0 | `de0a4ffd5cb03610012084d67b66de55ac7457f482ea01dbf244dec6c68600ad` | `0b542a959783f2a0ae45f293da3322bcba289e5600530d129a93e9f0c17301a9` | 2375 bytes, all gates |

Main and Audit each succeeded on their **first actual compiler invocation**. No failed compiler
attempt exists for this task: there is no preserved failed Lean snapshot because none occurred.
(One administrative pre-run `check_scaffold.py` invocation from the wrong working directory failed
to find its script; it was not a Lean/proof attempt and changed nothing. The scaffold check was
then rerun in the scope and printed `ROOT_PREP_SCAFFOLD_CHECK_PASS`.)

### Audit evidence

`build/Audit-001.log` contains:

```
AUDIT	NativeSmallFullCancelConsts	...nativeSmallFullCancelConstsTarget_proof	false	false	#[propext, Classical.choice, Quot.sound]
AUDIT	NativeSmallFullCancelConstsTarget	...nativeSmallFullCancelConstsTarget	false	false	#[propext, Classical.choice, Quot.sound]
MODULE	NativeSmallFullCancelConsts	2
MODULE	NativeSmallFullCancelConstsTarget	5
COUNT	7
DS194_ALL_OWNED_STD3_SAFETY_PASS
'...nativeSmallFullCancelConstsTarget_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
EXACT_EXAMPLE_STD3_SAFETY	Poincare4D.NativeRelativeCriticalSwap.exact_small_full_consts_example	#[propext, Classical.choice, Quot.sound]
DS194_EXACT_SMALL_FULL_CONSTS_PROOF
```

The strict module-index gate audited every declaration in both owned modules, including the two
private generated `fiveIsManifold` instances and target proof internals; none is an owned axiom,
`sorryAx`, `unsafe`, `partial`, or `implementedBy`, and every axiom set is contained in
`{propext, Classical.choice, Quot.sound}`. The named exact raw example is separately axiom- and
safety-checked and confirms the complete target.

## Honest limits

- Human expert: **NOT_REVIEWED**.
- Independent peer: **PENDING**.
- Original theorem: **NOT_COMPLETE**.
- This proves arbitrarily small **FULL cancellation constants** (numeric fields, real hdB, and a
  real strict normalized hcone at the selected width). It does **not** prove Good, the whole
  modified-field escape, cancellation, DET, a product, or CH standardness.
