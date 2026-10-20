# DS105 — actual full linear frame for the prescribed corner plane

## Deliverable

`MixedCornerFrame.lean` (namespace `Poincare4D.MixedCornerFrame`) uses the actual
`E2 = EuclideanSpace ℝ (Fin 2)` and defines the fixed continuous linear map

```lean
def quarterTurn : E2 →L[ℝ] E2
```

with the true coordinate formulas

```lean
theorem quarterTurn_apply_zero (a : E2) : (quarterTurn a) 0 = -a 1
theorem quarterTurn_apply_one  (a : E2) : (quarterTurn a) 1 =  a 0
```

It then produces an actual continuous linear equivalence with exactly the
requested formula:

```lean
theorem exists_mixed_frame_equiv (a b : E2) (ha : a ≠ 0) (hb : b ≠ 0) :
  ∃ L : ((ℝ × ℝ) × (ℝ × ℝ)) ≃L[ℝ] (E2 × E2),
    ∀ s t u v : ℝ,
      L ((s, t), (u, v)) =
        (t • b + u • quarterTurn b,
          s • a + v • quarterTurn a)
```

No basis, derivative, orientation, normal-frame or manifold hypothesis is added.

## Mathematical construction

* `quarterTurn` is defined by `WithLp.toLp 2` with coordinate function
  `i ↦ if i = 0 then -a 1 else a 0`. Its two coordinate formulas are proved by
  finite case analysis.
* For nonzero `a`, `frameMap a (s,v) = s • a + v • quarterTurn a` has the explicit
  inverse

  ```lean
  frameInvMap a x =
    (((x 0 * a 0 + x 1 * a 1) / (a 0 ^ 2 + a 1 ^ 2)),
     ((-a 1 * x 0 + a 0 * x 1) / (a 0 ^ 2 + a 1 ^ 2)))
  ```

  The denominator is `a 0 ^ 2 + a 1 ^ 2`, the coordinate determinant of the pair
  `(a, quarterTurn a)`. For `a ≠ 0` it is positive and hence nonzero. The two
  inverse identities `frameMap_frameInvMap` and `frameInvMap_frameMap` are proved
  by the displayed coordinate formulas, `field_simp`, and `ring`.
* `mixedFrameMap` is the exact four-dimensional forward map

  ```lean
  ((s,t),(u,v)) ↦
    (t • b + u • quarterTurn b, s • a + v • quarterTurn a)
  ```

  with explicit inverse `mixedFrameInvMap`, assembled from the two coordinate
  inverses with the required permutation of `(s,t),(u,v)`.
* `LinearEquiv.ofLinearMap` converts the mutually inverse linear maps into a
  linear equivalence, and `LinearEquiv.toContinuousLinearEquiv` supplies
  continuity in finite dimension. The theorem's final formula is definitional
  for this equivalence.

The four source basis vectors map to `(0,a)`, `(b,0)`,
`(quarterTurn b,0)`, and `(0,quarterTurn a)`, respectively. This is the actual
linear frame requested by the consumer; it is not a derivative or basis
certificate.

## Audit

`Audit.lean` enumerates every declaration owned by module `MixedCornerFrame`,
including private and generated `extraConstNames` (51 declarations), and rejects
own axioms, unsafe/partial/opaque declarations, `implementedBy` attachments, and
any axiom outside `{propext, Classical.choice, Quot.sound}`. The successful run
reports the actual collected allowed axioms

```text
[propext, Classical.choice, Quot.sound]
```

for every audited declaration. The audit receipt and log are source-bound and
were produced after the final math source was fixed.

## Final receipts

* `build/MixedCornerFrame-007.json` / `.log` — primary successful math compile,
  exit 0, empty log, `source_stable: true`.
* `build/Audit-001.json` / `.log` — all-owned audit, exit 0,
  `source_stable: true`, 51 owned declarations, actual allowed axiom list above.

Exact compiler argv, working directory, timestamps, source SHA-256 before/after,
log SHA-256, environment SHA-256, olean SHA-256 and receipt SHA-256 values are in
`verification.json` and `READY_FOR_COMMIT.json`.

## Environment

The official Lean 4.35.0 compiler inherited from the DS104 environment is used.
`environment.json` prepends only this task's `objects` directory to the inherited
`LEAN_PATH`; all 383 DS104 entries remain in their inherited order (384 total
entries). There are no reference, package, toolchain, atlas or dependency
rebuilds.

Fixed prerequisite: DS104 host commit
`d4420df43580279a2a9910f42484578c8958cb29`, source
`12875efcd5cb65fde3f1bf8059b5b713f9442fbbeb2d2c72f4b34efef4477438`.

## Scope limits

This is only the actual local patch linear frame. It does not prove the Codex
consumer in
`codex/research/git_codex/actual_prescribed_corner_normal_frame/`, does not read
or edit that active scope, and does not establish extension of a canonical
Whitney boundary framing over a global disk. It claims no actual original
manifold theorem, no orientation or determinant statement about spheres, and no
DET, cancellation, product, or Poincaré result. No continuous choice of `L` as
`a,b` vary is asserted. Root integration and semantic acceptance are not claimed
by this author handoff.
