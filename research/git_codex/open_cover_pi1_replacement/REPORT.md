# Open-cover fundamental-group replacement — author compiled

The requested bijection is proved for the actual inclusion maps. The separate reverse path-connectedness obligation is also proved, so the strongest terminal does not assume path connectedness of the left patch. This is a generic supplier for the native attaching-circle cover; no original middle-level simple connectivity or surgery-cover geometry is asserted here.

## Exact terminals

Namespace `Poincare4D.OpenCoverPi1Replacement`; `X : Type u` is any topological space. All sets below are literal subtypes. The inclusion ContinuousMaps are the existing DG `interToRight U V : C(↑(U ∩ V), V)` and `subsetToAmbient U : C(U, X)`, with basepoint images definitionally equal to the literal points.

`OpenCoverPi1Replacement.lean:52` proves:

```lean
openCover_left_bijective
  (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
  (hcover : U ∪ V = univ) (y : ↑(U ∩ V))
  [PathConnectedSpace U] [PathConnectedSpace V]
  [PathConnectedSpace (↑(U ∩ V))]
  (hinter : Function.Bijective (FundamentalGroup.map (interToRight U V) y))
  (x : U) :
  Function.Bijective (FundamentalGroup.map (subsetToAmbient U) x)
```

Only ONE overlap basepoint is needed. The theorem returns both injectivity and surjectivity at EVERY original left-patch basepoint. The based categorical version is at line 21; the literal overlap-point version is at line 33.

`OpenCoverPi1Replacement.lean:75` independently proves the needed topology:

```lean
pathConnectedSpace_left_of_open_cover
  [PathConnectedSpace X] (U V : Set X)
  (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
  (hover : IsPathConnected (U ∩ V)) : PathConnectedSpace U
```

This theorem does not need path connectedness of V, local path connectedness, a manifold assumption, or any fundamental-group hypothesis. `IsPathConnected` includes genuine nonemptiness, which supplies a point of U.

`OpenCoverPi1Replacement.lean:117` combines these producers:

```lean
openCover_left_bijective_of_pathConnected_ambient
  [PathConnectedSpace X] (U V : Set X)
  (hU : IsOpen U) (hV : IsOpen V) (hcover : U ∪ V = univ)
  [PathConnectedSpace V] [PathConnectedSpace (↑(U ∩ V))]
  (y : ↑(U ∩ V))
  (hinter : Function.Bijective (FundamentalGroup.map (interToRight U V) y))
  (x : U) :
  Function.Bijective (FundamentalGroup.map (subsetToAmbient U) x)
```

No `PathConnectedSpace U` is a final input. The `SimplyConnectedSpace X` corollary at line 132 has the same true open-cover/right-map conditions and concludes `SimplyConnectedSpace U`; it internally derives left path connectedness and uses the proved injection to make every left loop nullhomotopic. The general bijection does not assume ambient simple connectivity.

## Proof and minimal dependencies

`PushoutPi1Replacement.lean:14` consumes the existing `Poincare4D.ComplementMeridians.pushout_surjective_and_kernel`, not a new Van Kampen theorem. That result gives surjectivity of j and its full kernel `normalClosure (f '' ker g)`. Injectivity of g makes every element of that generating image equal to one; consequently ker j is bottom. Specialization uses DG `fundamentalGroup_isPushout` and its three explicit path-connectedness instances. The real `mapOfEq`/`map` identities and existing path-based basepoint transport give the literal ContinuousMap statements.

For reverse path connectedness, the private `pathComponentFunctor` sends `FundamentalGroupoid U` to `Discrete (ZerothHomotopy U)`. The right-patch functor is constant at a chosen actual overlap component. Overlap path connectedness proves compatibility. The existing DG `LocalFunctorData.extension` then sends any actual ambient path between two left points to a discrete morphism, hence equality of their actual U path components. This is an application of the existing full-groupoid Van Kampen extension; no path-subdivision proof or parallel Van Kampen framework was introduced.

The optional mathlib `Groupoid.Discrete.olean` is absent from the inherited bank. The proof locally supplies its standard one-line inverse structure on the already imported discrete category. No reference object was rebuilt. All local/generated structure proofs are included in the owned-declaration audit.

Direct own imports are `VanKampenKernel`, `PushoutPi1Replacement`, `FiniteNormalChartKernel`. Existing `FiniteNormalChartKernel` and `FiniteNormalChartSurjectivity` supply honest basepoint transport. The inherited core objects were reused without modification. Exact source/object hashes and DG direct proof-source hashes are in `source-manifest.json`; core source bytes were checked equal to their Codex worktree counterparts.

## Actual verification

Official Lean 4.35.0 from the pinned environment, own objects prepended to the unchanged `core_complement_meridians/development-environment.json` path bank. Only owned modules and owned Audit were compiled. Successful final receipts:

- `build/PushoutPi1Replacement-001.json` / `.log`: exit 0.
- `build/OpenCoverPi1Replacement-007.json` / `.log`: exit 0, zero warnings, including reverse path connectedness and both combined terminals.
- `build/Audit-001.json` / `.log`: exit 0, all 13 owned declarations (1 + 12), including private/generated declarations; transitive axioms only `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe, partial, or implementedBy declaration.

Each final receipt records actual process start/completion UTC, exact command/cwd, source before/after hash, environment hash, log hash and elapsed time. Current source hashes were matched to the successful final receipts. Earlier bounded diagnostic logs are retained, including an absent optional reference-object diagnostic. No earlier failed attempt is counted as final verification. No unchanged dependency was rebuilt. No Git/index/state operation was performed.

## Remaining original mathematical obligations

Root must instantiate the literal actual tube/core cover: prove its opens cover the SAME canonical full level; identify the actual tube and punctured-tube overlap with their genuine models; derive the right-inclusion fundamental-group bijection and its path-connectedness/nonempty witnesses. DS109 owns the punctured-three-ball model. The generic theorem has no hidden target bijection/left path-connectedness input beyond these explicitly stated geometric model suppliers.

This result supplies the actual cover replacement step once those inputs exist. It does not derive π₁(level) from π₁(W), assert only-index-2/3 working levels, dual spheres, global framed immersed/embedded Whitney disks, DET, handle cancellation, a proper product, or the original four-dimensional topological Poincare theorem. Those global conclusions remain open in the project.

Status: author-compiled and all-owned audited; independent semantic milestone review is separate.
