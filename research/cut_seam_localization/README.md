# Actual cut-seam localization

This batch constructs a genuine open neighborhood in the **same actual S3** at either tube endpoint and proves the complete dumbbell membership formula in it. It adds no coordinate, local-flatness, bicollar, or ambient-standardness assumption. Canonical sources remain unchanged.

The source is `CutSeamLocalization.lean`, namespace `Poincare4D.CutSeamLocalization`, importing only canonical `Poincare4D.DumbbellBall`. It has 13 public declarations; all required canonical geometric interfaces were already present by canonical469.

For an arbitrary open subset `U` of the actual cylinder `I × CutGeneratorLift.NormalDisk negative` containing `(if b then 1 else 0,w)`, the explicitly defined neighborhood is

```
V = (sphereTube negative '' Uᶜ)ᶜ ∩
    (range (sphereCocore negative (!b)))ᶜ.
```

The first removed set is closed because the **actual** sphereTube is a closed embedding and `Uᶜ` is closed in the entire cylinder. The second removed set is the closed image of the complete other co-core. Tube injectivity and the genuine endpoint identity put the selected endpoint in the first complement; disjointness of the two actual co-cores puts it in the second.

The terminal theorem is:

```
exists_endpoint_neighborhood negative b w U hU hw
```

It returns an actual set `V : Set S3` with:

- `IsOpen V` and the actual endpoint in `V`;
- `sphereTube negative ⁻¹' V ⊆ U`;
- `Disjoint V (range (sphereCocore negative (!b)))`;
- for every `x∈V`,
  `x ∈ range (sphereBall negative) ↔
   x ∈ range (sphereCocore negative b) ∨ x ∈ sphereTube negative '' U`.

`mem_range_sphereInclusion_iff` derives the complete tube-plus-two-feet decomposition from surjectivity of the **actual joining quotient** and the pointwise inclusion formulas. `mem_range_sphereBall_iff` transfers it through the already proved real range equality for the actual ball parameterization. Neither decomposition is a new input. `neighborhood_inter_sphereBall` supplies the corresponding whole set equality.

All statements quantify over both signs, both endpoint copies, and the **entire closed complex normal disk**, including its boundary. `U` is relatively open in this actual closed cylinder; no disk-interior restriction is introduced.

## Verification

```
python3 research/cut_seam_localization/verify.py
```

The author gate regenerates a fresh own object, compiles the entire source with official Lean 4.35.0, independently scans every public declaration, prints all transitive axioms, checks forbidden tokens/unresolved imports, and compares the actual recursive import-header and project configuration hashes before and after. Exact commands, environment, declarations, and logs are under `evidence/`; `source-freeze.json` fixes the source hash. Author verification is separate from later independent peer review.

## Remaining obligations

This localization supplies exclusion and a precise whole-image membership reduction. It does not construct a spatial coordinate chart, identify a local half-space predicate, prove local flatness, or produce a global bicollar. In particular it places no restriction on how different local chart neighborhoods are later patched.
