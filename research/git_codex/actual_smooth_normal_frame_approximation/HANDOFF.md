# Actual smooth normal-frame consumer handoff

Status: **complete frozen raw theorem and expanded consumer, compiled and sealed**. Official Lean 4.35.0; `AuditSmoothNativeFrame-001` verifies ALL22 authored declarations / 7 mathematical modules, plus 1 exact upstream declaration. Standard three axioms and safety pass, with zero warnings in accepted builds. No Lean source changes remain in progress.

Import `SmoothNormalFrameConsumer`. Namespace `Poincare4D.ActualSmoothNormalFrameApproximation`.

## Main interface

`actualSmoothNormalFrameTarget_holds` and `original_smooth_native_frame_consumer` take only:

- Native `X`, its original `EuclideanHalfSpace 4` atlas, smooth manifold structure, and Hausdorff topology.
- The same `d : ℂ → X` and `hd : ContMDiff IPlane JFour ∞ d`.
- Compact `S` and `[ContractibleSpace S]`.
- Original derivative injectivity and native interiority on `S`.

They return an open `Ω ⊃ S`, derivative injectivity and native interiority throughout `Ω`, and `v : Fin 2 → ∀ z : ℂ, TangentSpace JFour (d z)`. The literal native total maps `z ↦ ⟨d z,v i z⟩` are `ContMDiffOn` on `Ω`. At every `z ∈ Ω`, an actual `Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z)` equals the literal quotient classes of `v i z`.

The intermediate `smooth_native_frame_on_compact` supplies sections smooth on all of `ℂ`, with the basis property on `S`. `isOpen_linearIndependent_sections` is the generic topology lemma used to extend the basis property. `native_smooth_of_pullback_section` is the actual smooth pullback-to-native bridge; it preserves the base point exactly.

## Suppliers and reuse

C4 `GlobalNativeCore-001` supplies the ordinary continuous free frame and global linear quotient coordinates. The proof approximates the quotient coordinates of those basis vectors by genuine smooth sections of `d*TX`; it does not assume native tangent coordinates are globally continuous in a fixed `E4` norm. C3 `OpenRegularRoom-003` supplies the actual open rank/interior room, and `NormalBundleConsumers-003` supplies the canonical quotient bundle over that room. The smooth quotient atlas remains C3's independent implementation and was not duplicated here.

The exact environment is in `environment/environment.json`. This scope's `objects` and `dependency_objects` must precede inherited objects. `dependency_objects` records a narrow namespace overlay: existing C4 mathlib content is linked, and only the previously missing unchanged `Mathlib.Geometry.Manifold.VectorBundle.Pullback` module was built here. Its source, object, and official compiler receipt are pinned.

## Evidence and boundary

Use `VERIFICATION.json` for all accepted local source/object/receipt bindings; `SUPPLIER_PINS.json` for the checked C4/C3 bindings and the separate inherited API pins; `HOST_MANIFEST.json` for failed attempts, compiler/environment data, and dependency links; and `MANIFEST.json` for this exclusive scope's inventory. The raw target SHA256 is `2982d10e40261595327bb8ee95c804ad4cc78bdcae2374f692be83fbcc4ab40f` and its bytes remain unchanged.

The parent owns review and Git recording. Prescribed Whitney boundary framing or relative extension, a native tubular map's injectivity, DET, and full Freedman completion are not supplied by this theorem. The frame is free, and the output basis property holds on all of the produced open neighbourhood.
