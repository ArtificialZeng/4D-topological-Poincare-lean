# CX-ACTUAL-REGULAR-MIDDLE-LEVEL-BOUNDARY

Owner: Codex. Exclusive scope `research/git_codex/actual_regular_middle_level_boundary/`.
Specification recorded before proof. The previous 17c3f9838 interior scope is frozen.

## Literal point set and first exact outputs

```lean
abbrev FullLevel (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ) :=
  {w : CappedCylinder (U : Set P) // g w = c}
```

Actual first bottom target (top mirrors it with p:U and top):

```lean
theorem exists_bottom_level_halfspace_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (p : P) (hc : g (bottom (U : Set P) p) = c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => g (bottom (U : Set P) x)) p) :
    ∃ e : OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4),
      (⟨bottom (U : Set P) p,hc⟩ : FullLevel U g c) ∈ e.source ∧
      ∀ w ∈ e.source, ((e w).val 0 = 0 ↔
        w.val ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P)))
```

The first output genuinely covers an original boundary point and reads its physical boundary. It does not hide an assumed halfspace chart or a boundary-extension certificate.

Global actual target: with original g smooth and all three literal level-regularity conditions,

```
hrI : ∀ w, g w=c → nativeModel.IsInteriorPoint w → ¬IsCriticalPointAt nativeModel g w
hrB : ∀ p, g (bottom _ p)=c → ¬IsCriticalPointAt E4 (fun x=>g(bottom _ x)) p
hrT : ∀ p, g (top _ p)=c → ¬IsCriticalPointAt E4 (fun x=>g(top _ x)) p
```

construct `ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g c)`, compatible `IsManifold (𝓡∂ 4) ∞`, smooth literal inclusion into native W, and the exact boundary identity

```
(𝓡∂ 4).IsBoundaryPoint w ↔ w.val ∈ range(bottom _) ∪ range(top _)
```

The input can equivalently use f₀/f₁ noncriticality only when accompanied by their actual original baseline identities. The direct restriction version above avoids adding an unidentified endpoint function.

## Targeted existing source/API findings

- NativeEndHorizontalSeed / ActualBoundaryLocalFields already produce actual g-horizontal end-tangent fields, but do not themselves produce a level halfspace chart.
- `RegularLevel.exists_sliceChart_of_zero` and the generic `HalfSpaceSlice` atlas/factor/boundary machinery are actual proved reference APIs. The former applies at an INTERIOR point of a boundaryless ambient, not directly to a codimension-one level meeting the native boundary of W. Its ambient-boundary branch handles only codimension zero and cannot be silently substituted.
- A real smooth-extension theorem DOES exist: `DifferentialGeometry.Topology.exists_contMDiffOn_extension_across_product_boundary`, based on the already compiled `DifferentialGeometry.Analysis.exists_contDiffOn_extension_across_halfSpace_boundary` / parametric Borel extension. No unproved Seeley/extension hypothesis is needed.

## Necessary concrete bridge / route

1. At an original bottom point, use the actual P×I native product germ, compose its height variable with projIcc on `0≤t<1/2`, and apply the existing product-boundary extension theorem. Top uses U×I and inward depth 1−height. This must return a genuine smooth boundaryless ambient extension G near (p,0), agreeing with the SAME g on the literal positive-half neighborhood. No g collar-constant formula is assumed.
2. The original endpoint derivative proves surjectivity of `d(G−c,depth)` at (p,0). This is the actual tangent-boundary transversality bridge; original ambient noncriticality alone would not suffice.
3. Reuse the reference pair-submersion coordinates and halfspace-slice machinery, retaining the actual depth coordinate in the strengthened output (the existing `exists_sliceChart_of_zero` signature discards the exact depth formula needed for literal boundary identification).
4. Transfer the resulting original-level local chart through the actual native product germ and assemble with the frozen interior charts. Prove compatible smooth transitions/inclusion, not merely existence of unrelated topological charts.

These are known mathematical formalization obligations, not open problems. The first genuinely unsupplied implementation bridge is step 1 plus its exact agreement/derivative transport; the necessary classical extension theorem itself is already proved in the reference library.

## Boundaries / validation

No whole-W Boundaryless assumption; no redefining FullLevel to remove endpoints; no assumed extension/chart/submersion/flow/homeomorphism certificate in final producers. No π₁, geometric dual, disk family, DET, cancellation or proper-product claim. Actual Lean4.35 source compilation and all-owned standard-three-axiom gate required at a real checkpoint; reuse frozen dependencies and compile only missing reference objects. Shared C index coordinated before proof/handoff commits.

## Author checkpoint scope (2026-10-20)

CP1–CP2 actually implemented: produced smooth native-boundary extensions,
original endpoint noncriticality to actual rank-two transversality, exact
depth-preserving halfspace charts on the literal complete original level,
and a full TOPOLOGICAL halfspace atlas with exact physical-boundary identity.
Concrete coordinate-level residents instantiate both actual end producers.

CP3 remains: compatible C∞ full-level atlas and C∞ literal native inclusion.
Do not claim that the topological-only witness choice automatically has
smooth transitions. Future selected chart data must retain the genuine
ambient slice construction/smooth certificates. No missing theorem is
replaced by a new hypothesis or axiom. No W02 smooth completion, π₁, dual,
Whitney disk, DET, cancellation or product completion claim.
