# Actual cut-seam radial coordinates

One source, `CutSeamRadialCoordinates.lean`, with 31 public declarations. It uses only canonical `Poincare4D.CutPlaneRoof` and its existing dependencies. Canonical/reference/configuration and all earlier frozen proof sources remain unchanged.

Let `R = GlobalSelfPlumbing.portRadius = 1/4`. The literal open source is

```
source = {z : Complex | z.re < 1 and R < norm (1-z)}.
```

The batch constructs the global homeomorphism

```
homeomorph : source ≃ₜ (Real × Ioi R).
```

For `a=1-Re z`, `Y=Im z`, `rho=norm(1-z)`, `y=Y/a`, `D=sqrt(1+y^2)`, its actual forward coordinates are

```
(y, L),       L = R + (1-R)*(rho-R)/(D-R).
```

For every `y : Real` and `L>R`, its actual inverse is

```
rho = R + (L-R)/(1-R)*(D-R),
a = rho/D,
z = (1-a) + I*(a*y).
```

The proof establishes `D>=1>R`, all positive/nonzero denominators, `rho>R`, `a>0`, and the exact norm identity `norm(1-z)=rho`. Both inverse identities and both continuous maps are genuine proofs. No local-inverse or coordinate-recognition premise is supplied.

The homeomorphism is factored into `polarHomeomorph` (the entire source to slope/radius) and `lengthHomeomorph` (a positive affine change in the radial fiber). `homeomorph_apply` and `homeomorph_symm_apply` preserve the exact formulas.

The geometric bridge is exact:

```
longLength (slope z) (norm (1-z))
 = R + (1-R)*a*(rho-R)/(rho-R*a).
```

`longLength_eq_halfInverse` identifies this with `R*(1+3*time)` of the existing actual `halfCollarHomeomorph.symm`, on either port. It uses the literal base-vector identity and `abs(y)<=3` required by the already proved cut-plane roof. These are geometric coordinates of an actual half-outside point; no desired roof or inverse equality is an input. The global homeomorphism itself has no such slope bound.

This is a radial coordinate bridge for a subsequent three-dimensional seam chart. It does not identify the entire actual tube germ, prove whole-union neighborhood membership, local flatness, marked-pair standardness or Kirby-zero framing.

Run the official fresh author gate from the project root:

```
python3 research/cut_seam_radial_coordinates/verify.py
```

`source-freeze.json` locks the proof source. `evidence/verification.json` records whole-source official Lean 4.35.0 compilation into fresh objects, every public axiom query, forbidden-token/unresolved-import checks and actual transitive import-header/configuration hash stability. Independent mathematical review remains separate.
