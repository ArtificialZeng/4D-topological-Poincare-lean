# LEAD-CL-BETA-CUTS report

**Result: the capped-layer producer is PROVED, conditionally. Its inputs are B8 sphere control,
`InteriorConditions` and the metric model equation. The original `poincare_4d_topological`
is still INCOMPLETE.**

## What is proved (namespace `Poincare4D.BetaCappedLayers`, all officially compiled)

* `cappedLayers_holds : cappedLayersTarget` (frozen in `CappedLayersTarget.lean`, sha256
  `86451ee8…2c20`). For EVERY actual `ActualBetaDesign.BetaPresentation D`, metric realization
  `r : B.Space ≃ₜ Y`, metric model `m : X ≃ₜ D.Retained` and `q` with
  `q x = realizedBetaMap B r (m x)`, the theorem takes `InteriorConditions q (m⁻¹' B.Interior)` and
  `betaSphereControlTarget B` and gives
  `Nonempty (InteriorLayers q (m ⁻¹' B.Interior) (m ⁻¹' range B.collar))`.
  This is exactly the input that `actualBetaRecognition_of_layers` consumes.
* `actualBetaRecognitionFromControl_holds : actualBetaRecognitionFromControlTarget`. Under the
  same three inputs, the literal frozen `ActualBetaDesign.actualBetaRecognitionTarget B r` holds.
  The open capped-layer/marked-cut hypothesis of the general localization package is now
  **discharged**. The remaining named hypotheses are:
  1. `betaSphereControlTarget B` (B8: sphere identifications s, t; finite-large-fiber control;
     nowhere density; regular closed C ∋ ∞ and collar images). This is still OPEN for actual β.
  2. `InteriorConditions q (m⁻¹' B.Interior)` (properness, surjectivity, openness, saturation,
     singleton fibres off the interior). These are still OPEN, unchanged from the adapter.
  3. The metric model m and the equation `model_eq`.
  No actual `BetaPresentation` is certified as Φ(S(T)). Nothing here is unconditional.

## How the actual handle supplies the field (and a deliberate change of cuts)

The plan did not cut at Freedman's stage boundaries or along `ArbitraryTree.actualRegions`.
No theorem makes those regions β-saturated or makes their frontiers regular values, and they are
not identified with the `BetaPresentation` design (see PLAN.md §2). Instead the cuts are made in
the TARGET:
1. **Decompactification** (the whole-pair step that B8 left unstated). `interiorMap q U` is a
   quotient map: proper ⇒ closed; restriction to the open saturated image. F = `betaSphereMap B s t`
   restricted to S⁴∖{s∞} → S⁴∖{p} is also a quotient map (compact→T2 closed;
   `sphere_infty_singleton` gives F⁻¹{p}={s∞}). U ≃ₜ S⁴∖{s∞} via m, the `OnePoint` coe and s.
   The two maps have the same fibres (`sphereQ_coe_eq`: the sphere relation on finite points
   is the β relation). `quotient_homeomorph` then gives q''U ≃ₜ S⁴∖{p} commuting with F.
2. **Cofinal cuts.** p = F(s∞) is put at infinity of stereographic coordinates `stereographic' 4 p`.
   The walls are round spheres ‖v‖=ρₙ with ρₙ ∈ (n+1,n+2), chosen off the countable set
   ‖φ(SingularValues F)‖ (`exists_radius`, `Set.Countable.dense_compl`). `roundCover` is
   compact, closed and locally finite, covers ℝ⁴ and overlaps only on walls. `LayerCover.comap`
   pulls it back to q''U.
3. **Exact regular caps and seams** (`pieces_layer`, `stereo_band_layer`). The accepted relative
   sphere theorem (`sphereUniform_holds`) is applied to F, fixing C ∪ K, where K is the walls ∪ {p}.
   ε is taken below the inradius of the three open pieces (ball, shell, exterior). The pieces are
   preconnected (`isPreconnected_shell`/`outer` via S³×interval). `piece_stable` gives
   F⁻¹(L)=H⁻¹(L), which yields a `BandMarking`. Its seam is H=F on frontier ⊆ F⁻¹K, and the
   boundary is regular because L∖int L ⊆ K. The existing `cappedLayer_of_marking` builds the capped map.
   The collar and walls are protected through F⁻¹(C ∪ K).
4. `capTransport` moves each sphere `CappedLayer` to the layer of `interiorMap q U`.

No field of `InteriorLayers`/`CappedLayer` turned out false for this construction, so no corrected
field is proposed. This formalizes the "radial walls + relative shrinking + connected regions"
route that the general-localization report named but left unformalized. It does NOT show that
scalar walls alone suffice: the walls used are round stereographic spheres.

## Verification

Official receipts (Lean 4.35.0, build.py, ≤240 s/8 GiB), all exit 0:
CappedLayersTarget-001, RoundBands-001, BandPreservation-001, CapTransport-001 (superseded, see
below), BetaCutCapTransport-001, BetaCutCappedLayersProof-001, AuditBetaCutCappedLayers-001.
Failed official builds: 0.

Audit `AuditBetaCutCappedLayers` (official exit 0) checks the following:
* 100 owned constants: no axioms or unsafe/partial/implemented_by.
* `collectAxioms` reports only propext, Classical.choice and Quot.sound.
* Both proofs have exactly the frozen types, and those types originate in `CappedLayersTarget`.
* The frozen defs reference `InteriorLayers`, `InteriorConditions`, `betaSphereControlTarget` and
  `actualBetaRecognitionTarget`.
* The proofs actually use `sphereUniform_holds`, `cappedLayer_of_marking` and
  `actualBetaRecognition_of_layers`.
* An explicit type+value closure walk follows inductive, constructor and recursor rules and THROWS
  on unknown constants. The union closure is 45,713 constants. Per-root sizes: `cappedLayers_holds`
  45,669, `actualBetaRecognitionFromControl_holds` 45,702. An unknown-sentinel negative control is
  rejected.
* Source and object sha256 values and object paths match for all five modules, and the freeze
  file is checked.
* The audit confirms that no `CapTransport` object resolves into this scope.

## Incident: module-name collision (fixed)

The first transport module was named `CapTransport`. The union environment already has a module
with that name, imported inside `PlacementGeometry`'s closure. Because this scope's `objects/` is
first on LEAN_PATH, my `CapTransport.olean` shadowed theirs. Every probe importing
`PlacementGeometry` then exceeded 8 GiB (runs 011–028, including the baseline `Imp`).
Fix: I moved the object and source to `build/shadowed_name_collision/` (outside LEAN_PATH) and
renamed the module `BetaCutCapTransport` (identical content). The baseline returned to 4.1 GB.
Receipt CapTransport-001 is kept as history; its object is no longer on the path.

Probe failures (no-receipt diagnostics), by file name:
* Ordinary elaboration fixes: Api 1, Api2 2, RoundBands 1, BandPreservation 1, CapTransport 2,
  BetaCutCappedLayersProof 2.
* Collision watchdog kills: CappedLayersProof 2, ImpCT 1, ImpBP 1, Imp 4,
  Bis_PlacementGeometry 2, Bis_CommonQuotientTarget 1.
* Bis_Mathlib 1: a bogus `import Mathlib` path.

No module reached the strike limits. There were no writes outside this scope, no Git state changes,
no network, no installs and no sub-agents.
