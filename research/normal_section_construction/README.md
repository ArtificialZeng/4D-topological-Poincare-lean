# Explicit bounded normal-section construction

`NormalSectionConstruction.lean` is frozen by `source-freeze.json`, SHA `e3948c35d2c38b17d93f9ce058c74603188beacbadf25305ecf1bd3418dd1241`, with 43 public declarations. This is the author record; independent review is separate. No frozen or canonical proof was changed.

## Literal definitions

All scalar cutoffs and complex fields are defined on the entire complex plane, with the actual two source-hole centers:

- `alpha z = min 1 (max 0 (4*‖z‖-7))`;
- `beta b z = min 1 (max 0 (4-8*dist z (center b)))`;
- `weight z = beta false z + beta true z`;
- `polynomial z = (z^2 + (9/4)*(1-alpha z))/9`, with the real alpha explicitly cast to the complex plane;
- `field z = (1-weight z)*polynomial z + weight z`.

The construction has no field, norm-bound, zero-set, framing, or geometric conclusion supplied as an input.

## Proved cutoffs and bounds

All five maps are continuous. Alpha and each beta are in [0,1]. Alpha is exactly zero for norm≤7/4 and one for norm≥2. Beta is exactly one on the closed distance-3/8 hole neighborhood and zero at distance≥1/2. Its positive support is precisely distance<1/2, and `support_beta_subset_ball` places its function support there. The actual hole centers are distance two apart, so `disjoint_support_beta` proves that the two function supports are disjoint. `beta_other_eq_zero` and hence the genuine inequality `0≤weight≤1` follow.

`field_hole_constant` gives field=1 on each entire closed distance-3/8 neighborhood. `field_outer_band` gives exactly field=z²/9 for every norm≥2. The latter uses the actual triangle inequality to show that both hole cutoffs vanish on that whole band.

The norm bound is proved, not assumed. Inside norm≤2, the polynomial numerator is bounded by `4+9/4`, giving norm polynomial≤25/36≤1. Outside norm≥2 the cutoff is one, so polynomial=z²/9; norm≤1 then follows from the actual source-disk bound norm≤3. Convex interpolation with weight in [0,1] yields `norm_field_le_one` for every point of the actual `GlobalPlumbingCore.SourceDisk`. No norm≤1 claim is made for arbitrary points beyond this source disk.

## Actual closed-normal-disk section

For each actual plumbing sign and every complex parameter `w : GlobalPlumbingPushOff.NormalDisk`,

`normalSection negative w : C(SourceDisk,NormalDisk)`

has the literal value

`w * KinkyPlumbing.planeTwist (!negative) (field x)`.

The proved field norm bound, norm preservation by the actual conjugation/identity map, and the original norm bound on w prove that every value lies in the original closed normal disk. The continuous-map constructor includes this proof and actual continuity. `continuous_normalSection_joint` additionally proves joint continuity in source and the entire closed disk of w values, including zero and its boundary.

`normalSection_hole_constant` is the exact equality to w on each distance-3/8 hole neighborhood. `normalSection_outer_band` retains the full complex value `w*planeTwist(!negative)(x²/9)` on the whole outer band. The parameter w need not be positive or real; no unnecessary restriction is introduced. For a positive kink the field is conjugated, while for a negative kink it is not, exactly as defined by the existing actual planeTwist and the Boolean negation.

## Scope and separate consumers

The separate `normal_section_zeros` branch owns exact zeros and polynomial germs; the separate `normal_section_local_indices` branch owns derivative and index calculations. This construction proves neither result by storing it in a field. It asserts no global signed intersection invariant, relative Euler/linking number, preferred longitude, zero-framing interpretation, parent generator peripheral comparison, or final Casson/Poincare conclusion. The exact section and bounds provide actual inputs for later composition with the existing joint global push-off.

## Reproduction

Run `python3 research/normal_section_construction/verify.py` from the workspace root. Official Lean 4.35.0 freshly compiles the complete source into `objects/` and checks all 43 public axiom dependencies. The gate requires empty source diagnostics, zero warnings, only the standard three axioms, no forbidden proof tokens or unresolved imports, frozen SHA matching, and unchanged recursive actual source-header / all-package configuration / manifest / checker hashes. Final evidence is `evidence/verification.json`; the exact public list, command logs, environment, and before/after manifests are retained beside it.
