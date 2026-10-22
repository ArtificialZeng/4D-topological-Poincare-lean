# Actual native regular-level orientation: immediately executable producer

Source audit only; no Lean edited or compiled. This follows the same-G sign task dispatched as `06cc3aca` and is independent of that author's scope. Recommended new owned scope: an actual-level-orientation producer, importing existing suppliers unchanged.

## Decisive reuse: singleton slab, no new metric library

`Poincare4D.ActualNativeRegularSlabProducts.exists_actual_native_regular_slab_field`, integration file `research/git_codex/actual_native_regular_slab_products/ActualStaticSlabField.lean:27`, has this exact existing signature under the original smooth P/native W instances:

```lean
theorem exists_actual_native_regular_slab_field
    (g : CappedCylinder (U : Set P) → ℝ) (f₀ : P → ℝ) (f₁ : U → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ c : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ c})
    (hbottom : ∀ x : P, g (bottom (U : Set P) x) = f₀ x)
    (htop : ∀ x : U, g (top (U : Set P) x) = f₁ x)
    (a b : ℝ)
    (hreg : ∀ x, g x ∈ Icc a b → ¬IsCriticalPointAt nativeModel g x)
    (hBreg : ∀ x, f₀ x ∈ Icc a b →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₀ x)
    (hTreg : ∀ x, f₁ x ∈ Icc a b →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) f₁ x) :
    RegularSlabFields.HasNativeRegularSlabField U g a b
```

There is **no `a < b` assumption**. Set `a := c`, `b := c`. Set the two end functions to the literal restrictions of g, making `hbottom`/`htop` reflexive. `g x ∈ Icc c c` is exactly `g x = c`; no regularity on a new interval or a new chosen critical-value gap is needed.

`HasNativeRegularSlabField` is defined in `research/terminal_codex_wave_20261018/proper_joint_handles/CompactRegularSlabField.lean:189`. It produces a genuine native field V with:

- a globally C∞ **tangent-bundle section** `x ↦ ⟨x,V x⟩`;
- compact support;
- `NormedSpace.fromTangentSpace (g x) (mfderiv nativeModel 𝓘(ℝ,ℝ) g x (V x)) = -1` on the entire same singleton level;
- physical-end tangency (not needed merely for orienting the level, but retained).

This already contains the normalized local end fields and constrained partition of unity. Reusing it removes the missing-continuous-normal-field issue from the previous note. Do not replace V with an arbitrary pointwise choice, nor build a Riemannian metric just for this task.

The hypothesis `hsub` is not an assumed desired geometric conclusion: it is existing original raw data, `CountableMorseSupplier.OriginalMorseData.sublevels` at `ActualMorseInputs.lean:26`. The generic atlas theorem did not require hsub; therefore the new theorem should honestly be called the **actual proper-Morse consumer**, not a proof of a more general hsub-free regular-level-orientability statement. The original project application already supplies hsub. No extra hypothesis is added to that application.

## Raw target and native atlas identity

Proposed target, to be frozen and compiled by the owner (not yet a declaration from this audit):

```lean
-- In the same existing namespaces and original P/native W instances.
-- P remains the original smooth puncture, U its actual open cap.
theorem exists_actual_full_level_orientation
    (oP : DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,Euclidean4) P 4)
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ t : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ t})
    (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p)=c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : U => g (top (U : Set P) x)) p) :
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    Nonempty (DifferentialGeometry.ManifoldOrientation
      (𝓡∂ 4) (FullLevel U g c) 4)
```

Ordinary original instances: `[TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]`. Use the exact local `cappedChartedSpace` and `isManifold_capped` instances. Do not rebuild a different atlas on X and hand its orientation to the same-G theorem. Optionally return the constructed `SmoothOrientation` as the primary output and convert to the displayed terminal.

An immediate raw-input wrapper replaces `oP` by `[SimplyConnectedSpace P]`, constructing `oP` with the existing theorem below. A final actual-original wrapper must use the established puncture instance/actual selected smooth atlas; it must not introduce a `[SimplyConnectedSpace X]` assumption.

## Exact implementation DAG

### O-P — original puncture orientation

DG `DifferentialGeometry.Topology.Manifold.exists_manifoldOrientation_of_simply_connected`, `Topology/Manifold/Orientation.lean:436`:

```lean
[SimplyConnectedSpace P] →
  (Module.finrank ℝ Euclidean4 = 4) →
  Nonempty (DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,Euclidean4) P 4)
```

Use the actual puncture's known contractibility/simply-connectedness. No inference about X's fundamental group occurs.

### O-W — actual capped cylinder orientation

The existing W atlas is literally the open-subtype atlas of `P × unitInterval`:
`CappedBoundary.cappedOpen`, `.cappedChartedSpace`, `.isManifold_capped` at `research/parallel_codex/capped_cobordism_boundary/CappedBoundary.lean:20,24,32`.

1. Obtain the interval's orientation by pulling the usual Euclidean orientation of ℝ back through `Subtype.val : unitInterval → ℝ`. DG `DifferentialGeometry.Manifold.Interval.tangentCoordinateIcc` at `Topology/Manifold/Interval/Tangent.lean:14` is the actual derivative as a continuous linear equivalence; `.tangentCoordinateIcc_apply` at line39 identifies it. `contMDiff_subtypeVal_Icc` supplies smoothness. `pullbackSmoothOrientation` supports the differing E1/ℝ models.
2. Convert interval SmoothOrientation to ManifoldOrientation using `exists_manifoldOrientation_eq_of_smoothOrientation`; normalize `finrank E1 = 1`.
3. DG `DifferentialGeometry.productOrientation` at `Topology/Manifold/ProductOrientation.lean:282` applied to `oP` and interval orientation gives the original product model orientation, dimension `4+1`.
4. Convert via `smoothOrientationOfManifoldOrientation`, then `restrictSmoothOrientation nativeModel (CappedBoundary.cappedOpen U)`.

This gives `SmoothOrientation nativeModel W` without a claim that W is homeomorphic/diffeomorphic to the full cylinder, and without using any desired handle cancellation result.

A valid alternative if simpler in the owner environment: the actual W already has `OriginalRealization.simply_connected` (`OriginalCountableMorseDecomposition.lean:30`). DG `VectorBundle.exists_compatible_orientation_of_simply_connected` (`Bundle/Orientation/Section.lean:69`) works for arbitrary vector bundle cores, and `Topology.Manifold.exists_manifoldOrientation_eq_of_compatibleOrientation` (`SmoothOrientationCompatible.lean:17`) works for general boundary models. Apply these to `tangentBundleCore nativeModel W`, furnishing genuine `LocallyPathConnectedSpace W` from the existing open product. This does **not** infer the level is simply connected. Implement one route; do not duplicate both orientation producers unless required by an actual consumer.

### O-N — actual native transverse normal on the same level

Use `actualFullLevel_native_derivative_ne_zero U g hg c hrI hrB hrT w` (`actual_regular_level_tangent/ActualLevelTangent.lean:76`) to supply `hreg` for the singleton-slab field theorem. For a W point x with g x=c, instantiate w:=⟨x,hx⟩. This theorem already handles physical boundary points using hrB/hrT; no boundaryless W assumption is allowed.

Extract V from the singleton-slab producer. Write `ι := Subtype.val : FullLevel U g c → W`. Define the actual linear normal by

```lean
ν w a = (-a) • V (ι w)
```

for each real a (package as `ℝ →L[ℝ] TangentSpace nativeModel (ι w)`). Then prove the exact native equation:

```lean
NormedSpace.fromTangentSpace (g (ι w))
  (mfderiv nativeModel 𝓘(ℝ,ℝ) g (ι w) (ν w a)) = a
```

Do not drop the canonical real tangent identification until reduced by a justified definitional equality. For each a, continuity of `w ↦ ⟨ι w,ν w a⟩` follows from V's genuine smooth bundle section, the existing smooth actual inclusion and scalar multiplication. This is what `ambientSplitSmoothOrientation` requires; no smooth choice of arbitrary right inverses is necessary.

### O-X — split tangent space and orient the existing actual level

Existing project facts, all on exactly `actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT`:

- `ActualRegularMiddleLevelSmooth.actualFullLevel_isManifold` — `ActualFullLevelSmoothStructure.lean:67`.
- `.actualFullLevel_native_inclusion_smooth` — same file:73.
- `ActualRegularLevelTangent.actualFullLevel_inclusion_derivative_injective` — `ActualLevelTangent.lean:30`.
- `.actualFullLevel_derivative_comp_inclusion` — same file:41.
- `.actualFullLevel_inclusion_range_eq_ker` — `ActualLevelTangentIdentification.lean:29`.

The split map `(a,v) ↦ ν w a + mfderiv (𝓡∂4) nativeModel ι w v` is bijective: applying dg gives a, then injection of dι gives v; equal finite dimension `1+4=5` gives surjectivity. Alternatively use the range=ker equality. This is an elementary finite-dimensional finishing obligation, not a new Whitney/DET input.

DG `DifferentialGeometry.Topology.Manifold.ambientSplitSmoothOrientation`, `Topology/Manifold/AmbientSplitOrientation.lean:217` has the actual general boundary-model signature:

```lean
def ambientSplitSmoothOrientation (bF : Basis ιF ℝ F)
    (σ : ιF ⊕ Fin (finrank ℝ E') ≃ Fin (finrank ℝ E))
    (f : S → M) (hf : ContMDiff I' I 1 f)
    (ν : ∀ x, F →L[ℝ] TangentSpace I (f x))
    (hν : ∀ a : F, Continuous (fun x => (⟨f x, ν x a⟩ : TangentBundle I M)))
    (h : ∀ x, Bijective (ambientSplitFrame I I' f ν x))
    (o : SmoothOrientation I M) : SmoothOrientation I' S
```

Instantiate `I:=nativeModel`, `I':=𝓡∂4`, `M:=W`, `S:=FullLevel U g c`, `F:=ℝ`, `f:=ι`. Choose the standard one-vector real basis and `Fin 1 ⊕ Fin 4 ≃ Fin 5`. All dimension casts must be explicit and belong to the proof, not new assumptions. Convert its output with `exists_manifoldOrientation_eq_of_smoothOrientation` to deliver the exact `ManifoldOrientation JFour X 4` consumed by the same-G signs theorem.

## Acceptance and honest limits

The bounded owner task can genuinely close O-P/O-W/O-X for the original proper Morse g; no large new metric infrastructure is needed. Freeze targets first, compile the actual native consumer, and audit all owned declarations for the standard three axioms. The singleton-slab specialization and model/atlas identity are the highest-value semantic checks. Raw hsub-free orientability, arbitrary-G standard finite plumbing pair, retained outer-boundary matching, Whitney framing, DET and final product recognition are **not** claimed by this task.

Compilation environment evidence: `actual_native_regular_slab_products/environment.json` points to the existing actual supplier environment; `ActualStaticSlabField.lean` is already used by `actual_regular_level_smooth_transport/NativeSmoothRegularFlow.lean:71`. Source hashes below pin the audited bytes, not a newly executed compilation.
