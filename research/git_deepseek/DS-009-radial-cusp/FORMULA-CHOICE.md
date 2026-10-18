# DS-009 formula choice (recorded before the attempt)

The task offers two concrete radial formulas and requires recording the choice before the attempt.
**Choice: the square-root version**, reusing Mathlib's existing `Homeomorph.unitBall`
(`Mathlib/Analysis/Normed/Module/Ball/Homeomorph.lean`, in the frozen peer bank):

```lean
def cusp (c λ : ℝ) (w : ℝ → ℝ) (x : ℝ × E3) : ℝ × E3 :=
  (height c λ x, w (height c λ x) • ((Homeomorph.unitBall x.2 : E3)))
```

`Homeomorph.unitBall x = (√(1 + ‖x‖²))⁻¹ • x`, i.e. the task's alternative denominator
`Real.sqrt (1 + ‖x.2‖ ^ 2)`; so `cusp x.2` is `(w(t) * (√(1+‖z‖²))⁻¹) • z` with `t = height x`.
All four conclusions will be proved for this same formula; the rational `(1 + ‖z‖)` formula is
**not** used and the two radial functions are not identified.
