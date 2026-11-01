# The same local branch is the global actual phase root

Task `CX-CURVED-PHASE-GLOBAL-ROOT-20261101`.
Import `CurvedGlobalMain`; open `Poincare4D.ActualCurvedPhaseGlobalRoot`.

`actual_curved_phase_global_for_local` accepts unit beta with real part zero
and any same `PhaseLocalRootData beta`. It constructs `0<delta<L.delta`.
For every signed epsilon with `abs epsilon<delta`, the same `L.branch epsilon`
has coordinates in `(pi/4,3pi/4) × (1/4,3/4)`, retains its actual C1 and
invertible-Frechet-derivative properties, and gives the entire zero set on
`Circle × [0,2]`:

```
phaseReduced beta epsilon z v = (0,0)
  iff z = Circle.exp (L.branch epsilon).1
      and v = (L.branch epsilon).2.
```

`actual_curved_phase_global_root` is the primitive entry. It accepts only beta,
its unit norm and its zero real part; it internally supplies the actual root
local-IFT producer and returns that same local data plus the global output.
There is no chosen-root or successful-exclusion input. Delta contains no
integer-frequency parameter.

The proof uses the genuine open map `(t,v) -> (Circle.exp t,v)` and the image
of the actual local root ball. Compact control places all global phase zeros
in that open image. Image membership gives a real lift in the actual ball,
where the same local data's uniqueness applies. This does not require a global
exponential inverse. The reverse direction uses the actual local root field.

Raw `fa21210617ef4cc98e21af1ff56759c9ad234c57` has ten immutable files,
including the historical pre-Core raw manifest. See `REPORT.md`,
`VERIFICATION.json`, `HANDOFF.md` and `STATUS.json` for current evidence and
release status. Independent semantic acceptance remains separate from author
compilation and mechanical checking.

This packet classifies independent circle-phase zeros. It does not count
integer-frequency/source roots, establish whole-cap torus clearance, prove an
independent Whitney framing, integer zero, DET/Casson or the original theorem.
