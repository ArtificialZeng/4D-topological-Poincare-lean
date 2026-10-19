# DS-034 handoff — point-neighbourhood ambient realization (bounded attempt)

**Source**: `research/git_deepseek/DS-034-point-ambient/DS034PointAmbientExtension.lean`
(namespace `DS034`, the checkpoint `141b40bd` draft with the namespace renamed only).
**Environment**: the checkpoint's recorded `environment.json` LEAN_PATH plus the compiled
`build-uniform/objects` for `UniformPointEmbedding` (read-only); official 4.35.
**Compile attempts used**: 4 within the bound; the attempt window (30 min) is reached.

## State: the two original errors are reproduced, with their fix directions

Literal errors of the copied draft (byte-for-byte content, namespace renamed):

```
DS034PointAmbientExtension.lean:36:6: error(lean.unknownIdentifier):
  Unknown constant `IsLocalHomeomorph.fiber_of_prod`
DS034PointAmbientExtension.lean:87:55: error: Application type mismatch:
  the argument Eq.symm hyx has type  ↑x = ↑y
```

### Fix 1 (the slice local homeomorphism)

`LashofRegularTimePasting.localHomeomorph_parameterPullback` has the exact signature

```
{f : P × M → Q} (hf : IsLocalHomeomorph (fun z => (z.1, f z))) (r : C(P',P)) :
  IsLocalHomeomorph (fun z : P' × M => (z.1, f (r z.1, z.2)))
```

so with `P' := Unit` and `r := fun _ => (0,0)` it gives the **pair-valued** local homeomorphism
`(z : Unit × U) ↦ (z.1, g.eval ((0,0), z.2))`.  The remaining two steps are (a) the **second
projection** of that pair-valued local homeomorphism, and (b) the composition with the
`Unit × U ≃ₜ U` homeomorphism and with the open embedding `hj : W → U`.  In this Mathlib version
`IsLocalHomeomorph.snd` is **not** a field/projection and the unit-product homeomorphism name was not
located within the window; that API selection is the concrete residual of fix 1.  (The
`fiber_of_prod` route cannot be replaced by a bare constant-product open embedding either: the image
`{(0,0)} × U` is not open in the cube product, as noted in the guidance.)

### Fix 2 (the final `convert`)

`hyx : x.val = y.val` is a **point** equality; the final `convert he using 1 <;> congr 2 <;>
exact Subtype.ext hyx.symm` feeds it where an equality of `g.eval`-values is expected.  The fix is to
package it first, e.g.

```lean
have hx_eq : (⟨x.val, hWU x.property⟩ : U) = ⟨y.val, hWU y.property⟩ := Subtype.ext hyx.symm
```

and then rewrite the two `g.eval` values with `hx_eq` (`rw [hx_eq]` at the appropriate hypothesis or
in the goal), keeping the arbitrary `p` and the original `W`.

## Limits

No Theorem C reproof, no fibration/S2 expansion, no Codex worktree modification, no duplicate
worker, no Goal-limit or account/permission change, no library rebuild/census.  The draft is
preserved byte-for-byte in its original location and the `DS034` copy only renames the namespace.
No terminal axiom claim (the producer is not yet proved); the exact residual is above.
