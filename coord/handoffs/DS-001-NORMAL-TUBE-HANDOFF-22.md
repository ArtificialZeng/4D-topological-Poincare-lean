# DS-001-NORMAL-TUBE-GEOMETRY handoff 22: the finite shear sequence and an unsafe-recursion audit finding

Date 2026-10-18. Owner DeepSeek. Proof commit **`09a43a76`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`e8f9a39ccd3ce177b173220372ae84f89b89bfa6ea9d794f0a6732b77dbb16cf`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round proves (compiled): polygonal axes with any number of bends

`shearSeq` composes `n` buffered shears (`positiveShearAt k (c j) (v j)` for `j < n`):

* `shearSeq_apply`: the closed form — the first coordinate is unchanged and the transverse
  coordinate is shifted by `Σ_{j<n} (max 0 (x₁ - c_j)) • v_j`, i.e. the **polygonal axis
  formula** (breakpoints at the cutoffs);
* `shearSeq_image_HalfSpace`: the closed half-space tube is preserved;
* `shearSeq_fixes_collar`: when the first cutoff is minimal (`∀ j, c 0 ≤ c j`), the collar
  `{x₁ ≤ c 0}` is fixed pointwise.

Together with the single- and two-bend results this gives the full finite polygonal transition
family at the model level.

## Kernel audit finding (important)

The first version of `shearSeq` used the equation-compiler recursion

```
| 0 => id
| n + 1 => positiveShearAt k (c n) (v n) ∘ shearSeq k c v n
```

and Lean silently generated `shearSeq._unsafe_rec` (the higher-order recursion fallback).  The
official axiom audit **rejected** it: `Rejected declaration ... shearSeq._unsafe_rec`.  Defining
the sequence through the safe `Nat.rec` instead

```
fun n => Nat.rec (fun p => p) (fun n rec => fun p => positiveShearAt k (c n) (v n) (rec p)) n
```

removes the unsafe auxiliary and the audit passes with the standard three axioms.  This is a
real instance of the audit catching an unsafe generated declaration, recorded so other workers
avoid the pattern: for function-valued recursion, check the environment for `_unsafe_rec`.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123614Z/`: official Lean 4.35.0,
**221 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The general collar correction (relative homeomorphism/isotopy extension) remains the exact open
sublemma from handoff 17; the model-level transition family (single shear, buffered collar, two
bends, finite sequence) is compiled.  Nothing new is assumed.  These 221 declarations are
author-checked only.  The straightening existence and the original theorem are **open**.  No
integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
