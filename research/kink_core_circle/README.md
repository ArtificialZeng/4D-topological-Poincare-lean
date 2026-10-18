# The actual one-double-point core retracts to its marked circle

`formal435/Poincare4D/KinkCoreCircle.lean` proves the actual homotopy-circle model for `ActualKinkLoop.CoreData.Image` and uses it to kill **all** old-core fundamental-group classes after the actual child adjunction. It changes no earlier module or aggregate.

The input `d : ActualKinkLoop.CoreData` is the actual continuous closed-disk map into Euclidean four-space, with exactly one unordered pair of distinct preimages, supplied by `ExplicitKinkCore`. The shared `ActualKinkLoop.model` is an actual instance. No homotopy type, fundamental-group generation, nullhomotopy, or four-manifold recognition property is a field assumed by this new module.

## Explicit geometry and quotient descent

`exists_connector_parameter d` chooses a coordinate where the two actual source points differ. It constructs

`theta(x) = projIcc 0 1 ((x_i - a_i) / (b_i - a_i))`.

The denominator is proved nonzero. Direct affine arithmetic shows that `theta(d.connector t) = t`, including both endpoints. This constructs a genuine continuous retraction of the disk onto the actual straight connector.

The actual image-core map is a quotient map because its source disk is compact, its image in Euclidean four-space is Hausdorff, and it is a continuous surjection onto that image. Composing `theta` with the quotient-circle map identifies its endpoint values 0 and 1, so exact fiber classification makes it descend to a continuous `r : d.Image → loopCircle`. This `r` is a left inverse of the actual `d.circleLoop`: `r(d.circleLoop z) = z`.

The source homotopy is the actual straight line from `x` to `d.connector(theta x)`. Convexity keeps it in the disk. It fixes both preimages `a,b`, so the exact fiber relation proves that its image under `d.map` is constant on every fiber. The product quotient-continuity theorem `continuous_lift_prod_right` descends this jointly continuous homotopy to `I × d.Image`. Its endpoints are proved to be the identity and `d.circleLoop.comp r`.

`exists_circle_strong_retraction` additionally proves that this actual homotopy fixes every point of the marked circle at every time. It returns, exactly:

```lean
∃ r : C(d.Image, loopCircle),
  (∀ z, r (d.circleLoop z) = z) ∧
  ∃ H : (ContinuousMap.id d.Image).Homotopy (d.circleLoop.comp r),
    ∀ t z, H (t, d.circleLoop z) = d.circleLoop z
```

`homotopyEquivCircle d : d.Image ≃ₕ loopCircle` is therefore an actual homotopy equivalence. Its inverse map is **exactly `d.circleLoop`**, retaining the marking needed to connect the child disk filling. The proof does not merely recognize the image as some abstract space with the homotopy type of a circle. Applying this definition to `ActualKinkLoop.model` gives the explicit polynomial-core instance.

## From one marked filling to all old-core loops

`nullhomotopic_of_circle_comp d F` proves a map-level generation criterion: for any target topological space and actual continuous map `F : d.Image → Y`, nullhomotopy of `F.comp d.circleLoop` implies nullhomotopy of `F` itself. It uses the constructed circle retraction and homotopy, not an assumed fundamental-group generation property.

The actual child filling from `ActualKinkLoop` nullhomotopes `d.oldInclusion.comp d.boundaryLoop`. Precomposition with the inverse of the explicit boundary-circle homeomorphism gives nullhomotopy of `d.oldInclusion.comp d.circleLoop`. Thus `oldInclusion_nullhomotopic d` proves that the **entire actual old core inclusion** into `d.Next` is nullhomotopic.

Finally, `next_kills_all_classes d x g` proves

```lean
FundamentalGroup.map d.oldInclusion x g = 1
```

for every actual old-core basepoint `x` and every fundamental-group element `g`. This closes the earlier core-level gap between killing one displayed attaching-circle class and killing all old-core classes. No choice of an unrelated abstract group homomorphism is involved.

## Scope still required for Casson handles

The objects here are compact singular two-dimensional core images and their actual adjunction spaces. They are not asserted to be four-dimensional kinky-handle regular neighborhoods, framed attaching pairs, or open-manifold tower stages. In particular, their stage inclusions are not supplied as open embeddings and cannot be fed directly into `TowerLimitConnectivity` as though that hypothesis had been proved. A four-dimensional application still needs actual thickenings, compatible framed attaching geometry, and an actual open-interior sequential system (or an independently proved appropriate compact-factorization theorem for a different colimit model). This module does not prove Casson-handle standardness or the four-dimensional Poincare benchmark.

## Verification

The full source built under Lean 4.35.0-rc3 with 3409 jobs, no warnings and no errors. `build.json`/`build.log` preserve a repeat cached build of the frozen source and the hashes of its three immediate project dependencies. `AxiomAudit.lean`, `axioms.json`, and `axioms.log` check all seven public declarations and report only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or additional axiom. The recorded sources remained unchanged during verification.
