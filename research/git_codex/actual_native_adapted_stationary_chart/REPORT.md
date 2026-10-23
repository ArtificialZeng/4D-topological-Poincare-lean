# Native adapted stationary chart on actual ambient target domains

Task `CX-ACTUAL-NATIVE-ADAPTED-STATIONARY-CHART`, contract `d5a5c1901`.
Author Codex `/root/local_stationary_chart`; only the assigned scope is modified.

## Proved native interface

`Poincare4D.ActualNativeAdaptedStationaryChart.actual_native_adapted_stationary_chart`
is the expanded raw theorem for the frozen `nativeAdaptedStationaryChartTarget`.
Its output is a genuine D0 in the original native X/JFour, with literal source
model IPlane.prod IPlane. No successful adapted native chart is an input.
The input ambient chart Φ, actual δ/σ, their open domains Uδ/Uσ, ContMDiffOn
there, MapsTo Φ.target, closed-arc containment, native arc injection and actual
clean columns are all explicit.

The resulting representative is exactly

```lean
Φ ∘ stationaryBoundaryMap (Φ.symm ∘ δ) (Φ.symm ∘ σ)
```

The source-local zero and sheet guards match the native cleaner a0429d551:

```lean
∀ z, (z,0) ∈ D0.source → D0 (z,0) = δ (UpperArc.radial z)
∀ t v, ((t : Plane),(v : Plane)*Complex.I) ∈ D0.source →
  σ (t : Plane) = δ (UpperArc.circle t) →
  D0 ((t : Plane),(v : Plane)*Complex.I) = σ (⟨t,v⟩ : Plane)
```

A single positive epsilon contains the entire closed coordinate box over every
t in [-1,1], after all source restrictions. No ambient global chart or smooth
extension is asserted. This uniform room supplies the cleaner's central source
membership at v=0,w=0; the explicit Complex ext equality between `(t,0)` as
complex components and `(t : Plane)` is used in Core to avoid coercion ambiguity.

## Actual construction and inverse-law provenance

First, the true MapsTo assumptions permit composing Φ.symm.contMDiffOn with δ
and σ only on their real domains. Product-manifold component smoothness gives
the ordinary ContDiffOn premises of source-domain Euclidean chart b1bf78e20.
Native arc injectivity is transferred using Φ.symm.injOn on Φ.target, with
membership supplied by MapsTo and the closed-arc domain inclusions.

The source-domain theorem constructs E with the unchanged stationaryBoundaryMap.
The explicit `productModelChart` reuses both E maps and both E domains while
converting its self model to IPlane.prod IPlane. The proof uses the library's
modelWithCornersSelf_prod AND chartedSpaceSelf_prod equalities; it does not
silently identify the two charted-space instances.

Let A = (productModelChart E).trans Φ. Its source is then restricted further by

```lean
UpperArc.radial p.1 ∈ Uδ ∧ stationaryRead p ∈ Uσ
```

using the previously proved generic targetWindow on A.symm, followed by symm.
Both restrictions remain true on every closed-axis point. All chart maps are
retained. Compactness of that complete axis gives a fresh positive room inside
the fully restricted native chart.

For the zero equation, source membership gives radial z ∈ Uδ, hence
δ(radial z) ∈ Φ.target by hδtarget; only then is Φ.right_inv applied.
For the sheet equation, source membership gives stationaryRead(t,vI) ∈ Uσ,
which is the actual parameter t+iv. Thus σ(t+iv) ∈ Φ.target by hσtarget, and
Φ.right_inv is valid. The shared-axis equality is transported by congrArg Φ.symm.
No step infers y ∈ Φ.target merely from Φ.symm y ∈ Φ.source.

## Real consumer and remaining original assembly

This output is precisely a D0 producer for the source-local native cleaning
result a0429d551. Root still supplies the original ambient Φ, original disk and
cleared-source parametrizations, their true domains/target inclusion, native
arc injection and actual clean3 from the independently assigned original
producers. This helper does not promote any of those facts to assumptions of
the original Poincaré theorem. It closes the native adaptation step conditional
on those explicit original data, without requiring global smoothness of Φ.symm
compositions.

The cleaner still needs its original closed map, full central fibers, source
chart formula, extended common arc and source-target containment; later full
moving/stationary band assembly needs its corner compatibility. These are not
claimed by this native adapted-chart theorem. No embedded Whitney disk, DET,
infinite Casson standardness, actual cancellation or same-W product is inferred.
The original topological Poincaré theorem remains incomplete and unsubmitted.

## Verification and preserved failure

Target-001 compiled and froze before Models/Core. Models-001 verifies explicit
model conversion and true-domain coordinate smoothness. Core-001 failed at
three explicit Complex constructor/ofReal and δE expression identifications;
Core-002 supplies extensional equalities and unfolds the actual composition.
The failed source/log/receipt remain intact; no premise or conclusion changed.

The official Lean4.35 inherited wrapper uses owned source/object directories,
unchanged 240-second / 5-GiB watchdog and frozen existing dependency objects.
Raw and final audit verify exact frozen/Main/raw equality, all owned generated
and private declarations, transitive standard axioms and safety. See
VERIFICATION.json for final results. No dependency bank rebuild or independent
semantic acceptance is claimed.

Final audit PASS: ALL11 (5 generated, 0 private), standard three axioms only,
safety PASS, exact Target/Main/raw equality PASS, zero final warnings. Current
source/object/environment/wrapper hashes match final receipts. Author verified;
independent semantic acceptance remains separate.
