# DS-174 report — actual common epsilon and initial stage setup

## Delivered

`source/NativeCommonEpsilonSetup.lean` proves

```
Poincare4D.NativeCommonEpsilonSetup.exists_common_epsilon_setup
```

from the actual original data `D : GradientLikeStrip fiveModel g a b crit`, smoothness
`hg`, original end tangency `htan`, original full-chart interiority `hint`, critical-value
injectivity `hinj`, and the original chart-index/height order `hidx`.  It returns an
actual `eps > 0`, an actual shrunk `E : GradientLikeStrip fiveModel g a b crit`, and an
actual `FE : RelativeGradientFlow E` with:

1. every ordered critical-value gap has margin `40*eps`;
2. both endpoint margins are `40*eps`;
3. `2*eps <= R(E,p)^2`, `r0(E,p)^2 < eps/2`, and `65*eps < rm(E,p)^2`;
4. chart, index, `R`, `R'` equal the original data, `rm` unchanged, and each new
   `r0` is at most the original `r0`;
5. end tangency transfers to `E`, the raw field satisfies `E.V = D.V` on both actual
   physical ends, and the original full-chart interiority hint transfers;
6. the middle index-one property for
   `crit.filter (fun q => morseIndex fiveModel g q = 1)`, derived from `hidx` and the
   chart's `hkidx` (no `hmid` input), while retaining `Set.InjOn g crit`.

The scalar is chosen internally as
`eps = min (min ra rg) (min rR rmv) / 160`, where the four finite positive minima come
from endpoint gaps, ordered critical-value gaps, chart `R^2`, and actual `rm^2`.  The
finite-minimum lemma is the short one validated in `RootValidatedAPI.lean`, copied with
credit.  Empty `crit` is handled by that lemma.

## Reuse and honesty

The shrink and relative flow are produced by DS-172's compiled
`NativeFiniteShrinkAll.exists_uniform_shrink_native` with `lambda := eps/2`.  The
physical-end identity is proved from the returned support law, the original interiority
hint, and `GradientLikeStrip.half_r₀_ball_subset`; no inverse-derivative reasoning is
used.  There is no `sorry`/`admit`/custom axiom/unsafe/partial/implementedBy declaration,
no setup certificate, no desired-`E` input, and no optional negative control or library
build.

## Evidence

- main compile: `build/NativeCommonEpsilonSetup-004.json`, exit 0
- all-owned standard-3 audit: `build/Audit-001.json`, exit 0
  - `MODULE NativeCommonEpsilonSetup 5`
  - `COUNT 5`
  - `STD3 #[propext, Classical.choice, Quot.sound]`
  - terminal `#print axioms`: `[propext, Classical.choice, Quot.sound]`

The audit covers every owned constant of the module, including the private local
manifold instance and the private finite-minimum lemma.
