# The genuine regular closed-set producer and its next original consumer

This note records the new regular lifting construction. It supersedes only the *unimplemented regular-lifting step* of `THEOREM_A_CONSUMER_DIAGRAM.md`; it does not upgrade its original horn/collar data to a theorem.

## What the three new sources actually construct

All Lean declarations below are in namespace `PunctureSmoothing.Microbundle`.

1. `RegularPathLocalChart.lean` / `exists_local_regular_constantFamily_raise` uses one actual original ζ.localChart and compactness of I to construct a constant-family equivalence on a whole nearby strip. At every actual raising-source point, equality of old and raised H-images implies equality of original ζ physical total-space points.
2. `RegularIntervalLift.lean` / `exists_regular_fixedFace_intervalLift` constructs supported local stages for the literal H-pullback. Centres in closed Z use this same-original-chart producer; other neighbourhoods are genuinely shrunk into A\Z. Each stage therefore preserves the original ζ point over Z. Finite-word induction retains all true intermediate sources, and actual locally finite pasting plus a second common-section restriction yields a global lift covering time one, fixed on its actual time-one source and physically regular over Z.
3. `RegularInitialTransport.lean` / `exists_regular_initialFace_transport` reverses time literally, then uses controlled6.4 and the actual inverse graph to obtain the initial-family equivalence. It preserves original ζ physical points on the actual initial face and on the actual source above Z. The final `exists_closed_stationary_homotopyLift` consumes the **given F₀**, using its genuine square pullback and actual pullback projection. It constructs F covering the **same H**, with complete initial-source agreement, a common whole-section open W contained in F₀.source, and F=F₀ on every actual source point over Z, all times. Every physical input point of F.source lies in F₀.source.

The input is only actual constancy H(a,t)=H(a,0) for a in closed Z. No open neighbourhood of stationarity is assumed or inferred. In particular, the earlier obstruction to thickening the stationary horn has not been bypassed by strengthening the hypotheses. A changed pullback time tag is not falsely called a fixed point.

## How both spatial collar and closed horn can enter one lift

If an actual deformation is fixed on a closed horn set Z and is also fixed on an actual open spatial neighbourhood V containing closed C, one may first construct open U with C⊂U⊂closure U⊂V. Apply the new terminal to the **closed union** Z∪closure U. Its one output is stationary on the entire closed horn and on U. This is a real use of the new regularity result, not an assertion that stationarity on the horn extends to any open horn neighbourhood.

## What still has to be constructed for the original Theorem A

The original Aarhus pp295–296 input is compatible formal-map data on the parameter horn and on an open spatial neighbourhood of the full-dimensional collared closed submanifold. The actual finite-parameter deformation into their union, the compatible source/target pullback representatives on that union, and their genuine common section neighbourhood have not been produced by these three sources. They must be built from the original geometric data and exact compatibility of germs; a desired retraction/lift/extension may not be installed as an unexplained certificate.

Because the deformation also moves the spatial source, both the source microbundle and target microbundle pullbacks must be tracked. The new regular transport supplies that missing *homotopy-lifting regularity ingredient* for actual microbundles, but it is not a replacement for the horn/spatial-neighbourhood assembly itself. No semisimplicial/Kan-fibration conclusion, immersion Theorem B, or open smoothing S2 is claimed here.
