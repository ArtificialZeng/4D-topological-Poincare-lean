# Actual original stationary open domains

Task `CX-ACTUAL-ORIGINAL-STATIONARY-OPEN-DOMAINS`, integration contract
`23335bab0143f2fea59513cced680d1930f403fc`. Owner `/root/local_stationary_chart`.
Only the assigned scope is modified; shared Git staging is coordinator-controlled.

## Exact result

`Poincare4D.ActualOriginalStationaryOpenDomains.actual_original_stationary_open_domains`
expands the exact frozen target. Its Core version is
`originalStationaryOpenDomainsTarget_holds` in `OriginalStationaryOpenDomainsCore`.
All four original witnesses are fixed inputs: the protected disk B, cleared
sphere map, chosen source chart c and ambient chart Φ. None is replaced.

For the literal maps

```lean
δ = globalHalfDiskMap B.beta
σ = cleared ∘ c.symm
```

the result proves injectivity of `t ↦ δ (UpperArc.circle t)` on `[-1,1]`, and
constructs actual open Uδ/Uσ containing the entire circle/real images of that
closed interval. On these domains the corresponding maps are ContMDiffOn ∞
and MapsTo Φ.target. Uσ additionally stays in c.target and retains equality
with `originalSphereMap O T a ∘ c.symm`.

No successful open domain, clean-three-column assertion, global smoothness of
an ambient inverse composition, or already adapted chart is assumed.

## Proof

The smooth extension's exact semicircle formula gives

```lean
δ (UpperArc.circle t) = B.beta (planeCoordinates.symm (diam ((t+1)/2)))
```

for every t in the closed interval, including both endpoints. These literal
coordinates belong to the original lens frontier and lens. B.boundary_clean
therefore forces equal circle values to have equal diameter coordinates;
the affine clock is injective. This does not depend on a new injectivity input.

The same frontier membership places `(z,0)` in Φ.source, and the original
zero formula identifies Φ(z,0) with the original disk value. Φ.map_source
then gives genuine Φ.target membership along the entire semicircle.

The existing source-germ theorem constructs one open V containing the entire
real closed arc, with V⊆c.target and σ equal to the original smooth sphere map
composed with c.symm. It uses an open equality region; it does not infer that
pointwise C∞ regularity is open. Define

```lean
Uδ := δ ⁻¹' Φ.target
Uσ := V ∩ σ ⁻¹' Φ.target
```

Actual disk smoothness follows from B.smooth through the already proved global
halfdisk extension. Actual sphere smoothness is restricted from V. Continuity
makes both domains open. The unchanged shared-axis equality gives the real
arc target inclusion. There is no use of an inverse identity outside Φ.target,
and no inference from Φ.symm y∈Φ.source to y∈Φ.target.

## Remaining original inputs and consumer

The fixed Φ must retain the original whole-frontier source and lens zero
facts. The fixed c must retain closed-axis target membership; the fixed
cleared map must have the same closed-axis disk values and genuine original
sphere-map source germs. These are the existing original boundary/source
facts, not new success assumptions on the original Poincaré theorem. Exact
supplier revisions and matching source hashes are recorded in SUPPLIERS.json.

The original adapted-chart assembly can now use this result with its SAME
native-clean-column c, root's native-to-coordinate column transport, and the
previously proved a09a9ae2a native chart construction. This package supplies
the previously missing actual-domain and native arc-injectivity premises.
It does not itself reconstruct the original B/cleared/c/Φ producers or claim
the full assembled adapted/clean chart. The author responsible for the full
original assembly can consume the compiled Core immediately.

This result does not establish embedded Whitney disks, DET, infinite Casson
standardness, actual cancellation, or the same-W product. The original
four-dimensional topological Poincaré theorem remains incomplete.

## Verification

Target-001 compiled before Core and is frozen unchanged. Core-001 failed at
one unreduced lambda in the injection equality; Core-002 explicitly changes
the equality to the actual two circle values. Its failed source/log/receipt
are preserved. No hypotheses or conclusions changed.

The inherited official Lean 4.35 wrapper uses the same 240-second and 5-GiB
watchdog and existing supplier objects; no dependency was rebuilt. Raw is an
expanded literal theorem. The final audit compares Target/Main/raw types and
checks every owned declaration, including generated/private constants, for
transitive standard axioms and safety. Exact final results appear in
VERIFICATION.json. This is an author verification; independent semantic
acceptance is a separate milestone.

Final gate: ALL7, including 2 generated and 0 private declarations; standard
three axioms only, safety PASS, exact Target/Main/raw type equality PASS,
zero final warnings. Current source, object, log, wrapper and environment
hashes match the final bounded receipts.
