# Actual smooth native normal frame on an open neighbourhood

**Author result: PASS for the complete frozen raw target.** `actualSmoothNormalFrameTarget_holds` and its fully expanded original-input consumer compile with official Lean 4.35.0. The final gate checks all 22 authored declarations in 7 mathematical modules, including private/generated declarations, and separately checks the 1 declaration in the exact missing upstream pullback module compiled for this task. Standard three axioms and declaration safety pass; the 8 accepted author/gate logs and the 1 accepted upstream build log have zero warnings.

Independent peer review was not performed by this proof author. Human semantic certification of the full original Freedman theorem remains `NOT_REVIEWED`.

## Raw statement and result

Inputs are the same native `X` with `[ChartedSpace (EuclideanHalfSpace 4) X]`, `[IsManifold JFour ∞ X]`, and `[T2Space X]`; the same globally smooth `d : ℂ → X`; a compact `S : Set ℂ` with `[ContractibleSpace S]`; and actual injectivity of `mfderiv IPlane JFour d z` and native interiority at every `z ∈ S`.

The conclusion produces an **open** `Ω ⊃ S`, with actual derivative injectivity and native interiority on all of `Ω`, together with two sections

```text
v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z).
```

Each literal native total-space map `z ↦ ⟨d z,v i z⟩ : TangentBundle JFour X` is `C∞` on `Ω`. For **every** `z ∈ Ω`, its two literal quotient classes form a real basis of

```text
TangentSpace JFour (d z) ⧸ (mfderiv IPlane JFour d z).range.
```

There is no smooth frame, approximation certificate, successful transport, global tangent trivialization, or globally continuous Euclidean tangent norm among the raw inputs. The intermediate construction actually produces native sections smooth on all of `ℂ`; only their quotient-basis property requires restriction to `Ω`.

[SmoothNormalFrameTarget.lean](source/SmoothNormalFrameTarget.lean) was compiled before the proof and frozen. Its unchanged SHA256 is `2982d10e40261595327bb8ee95c804ad4cc78bdcae2374f692be83fbcc4ab40f`.

## Existing APIs and the base-point issue

The narrow source check found that `Mathlib/Geometry/Manifold/SmoothApprox.lean` lists general section approximation as a TODO. Its ordinary map approximation is insufficient by itself to preserve a section's base point. However, `Mathlib/Geometry/Manifold/PartitionOfUnity.lean:593` already proves `exists_contMDiffSection_forall_mem_convex_of_local`, whose output is a genuine smooth vector-bundle section satisfying prescribed fibrewise convex constraints. `DifferentialGeometry/Bundle/Section.lean:358` proves `ContMDiffSection.exists_eq_at`. The existing `ContMDiffVectorBundle.pullback` supplies the actual smooth structure on `d*TX`.

The pullback theorem's source existed but its object did not resolve in the C4 supplier environment. Exactly that unchanged mathlib module was compiled into this scope, with source snapshot and receipt. The namespace overlay retains the existing C4 modules through recorded symlinks; no broad dependency rebuild or foreign write was performed.

## Actual proof

1. **Genuine section approximation.** [ConvexSectionApproximation.lean](source/ConvexSectionApproximation.lean) proves `exists_smooth_section_coordinate_approx`. On a closed subset of `ℂ`, continuous surjective fibrewise linear coordinates and continuous target coordinate data can be approximated by a true smooth section. At each point of the closed set, surjectivity chooses a vector and the existing point-interpolation theorem produces a smooth section attaining it. Coordinate continuity yields the required local error bound. Outside the closed set the zero section works. The existing smooth partition-of-unity theorem then preserves the convex coordinate balls. This generic intermediate lemma's coordinate continuity and surjectivity are proved internally for the actual normal coordinates in the next step.

2. **Faithful native geometry.** [NativePullbackSmooth.lean](source/NativePullbackSmooth.lean) defines the actual pullback by the bundled original smooth `d`. `native_smooth_of_pullback_section` proves that a smooth pullback section gives the literal smooth native map `z ↦ ⟨d z,s z⟩`. Its proof compares the native trivialization and its genuine pullback; their fibre coordinate functions are definitionally the same. `native_restricted_section_continuous` retains the original native pullback topology over an arbitrary subset. No raw `E4` coordinate continuity is substituted for native tangent-bundle continuity.

3. **Consume the proved ordinary continuous free frame.** [NativeFrameOnCompact.lean](source/NativeFrameOnCompact.lean) calls C4's actual `globalNativeNormalFrameTarget_holds` internally. Its genuine global linear quotient trivialization gives coordinate maps

   ```text
   L_z = (e.linearEquivAt ℝ z).toLinearMap ∘ (mfderiv IPlane JFour d z).range.mkQ.
   ```

   The original quotient map is continuous in the coinduced quotient topology and surjective; the trivialization is continuous and fibrewise linear. These establish the approximation lemma's hypotheses for actual smooth native sections. Approximation controls the quotient coordinates, not a fictitious global tangent norm. The target coordinate vectors are `Complex.basisOneI`. Openness of linear independence yields one positive tolerance for the pair; approximating each column within that tolerance gives a basis in every literal quotient over `S`.

4. **Whole open neighbourhood.** [BundleFrameOpenness.lean](source/BundleFrameOpenness.lean) proves openness of linear independence for finitely many continuous sections in an arbitrary genuine vector bundle, using a local trivialization at each point. [SmoothNormalFrameFinal.lean](source/SmoothNormalFrameFinal.lean) reuses C3's `regularRoom_of_native_rank` to obtain an open rank/interior room `U` around `S` and the already proved canonical topological quotient bundle over `U`. The two smoothed native sections descend continuously to this quotient bundle. The set of `z : U` where their quotient classes are independent is open and contains `S`; its image in `ℂ` is the required `Ω`. Each fibre's actual linear trivialization identifies its real dimension with that of `ℂ`, so independence of two vectors gives an actual basis throughout `Ω`.

This uses C3's regular-room and canonical topological quotient suppliers. It does not reimplement C3's smooth quotient atlas, and it does not require that newer smooth mixin to close this target.

## Source-bound evidence

Accepted receipts are `SmoothNormalFrameTarget-002`, `ConvexSectionApproximation-002`, `NativePullbackSmooth-003`, `NativeFrameOnCompact-003`, `BundleFrameOpenness-001`, `SmoothNormalFrameFinal-002`, `SmoothNormalFrameConsumer-001`, and `AuditSmoothNativeFrame-001`. The narrow upstream receipt is `Mathlib_Geometry_Manifold_VectorBundle_Pullback-001`.

The final gate receipt SHA256 is `eea55d06ec7e0837a751fcdadb5b88f2c2be5091155509566ce225cc5fb4d686`. [VERIFICATION.json](VERIFICATION.json) binds current sources, build snapshots, objects, logs, and per-build environment snapshots. The final all-owned audit checks `collectAxioms`, owned axiom declarations, `isUnsafe`, `isPartial`, and `implementedBy` across all authored declarations and generated details. Only `propext`, `Classical.choice`, and `Quot.sound` occur.

[SUPPLIER_PINS.json](SUPPLIER_PINS.json) checks 10 named C4/C3 source/object/receipt bindings, including the seven C4 dependency modules against `CP3.json`, C3 `SmoothNormalTarget-003` and `OpenRegularRoom-003`, and `NormalBundleConsumers-003`. It also separately pins the inherited mathlib/DG APIs; no new source-to-object claim is made for those separately pinned APIs. [HOST_MANIFEST.json](HOST_MANIFEST.json) retains all attempts and the exact namespace links. Five failed attempts and both earlier warning-bearing successful attempts remain preserved.

## Remaining scope

This is an ordinary smooth free normal frame. Prescribed Whitney boundary/corner compatibility and relative extension, injectivity of a native tubular-neighbourhood map, DET, and the full original Freedman theorem remain separate obligations. No Git operations or new model launches were performed. All writes stayed inside this new author scope.
