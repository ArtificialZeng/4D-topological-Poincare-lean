# Mixed boundary-band and boundary-disjoint family capture

FINAL AUTHOR PASS. New frozen source `FamilyBoundaryCapture.lean` has two public theorems. The previously frozen `FamilyPreClearingCapture.lean` is unchanged.

`exists_boundary_disjoint_capture` takes a closed map `f` on any topological source, a continuous prescribed boundary extension σ whose image of the entire actual `halfBoundary` is disjoint from `range f`, and a filling d equal to σ on an actual open neighborhood `Jd` of that boundary. It constructs `B = Jd ∩ σ⁻¹' (range f)ᶜ`, which is genuinely open and contains the entire boundary, then `K = closedHalfDisk \ B`. The latter is compact, lies in the strict half disk, and contains every interior parameter at which d meets f. Capture is a conclusion; continuity of d is unnecessary for this initial localization.

`exists_family_boundary_capture` permits a finite family on a common charted source/model. Every member is closed and satisfies the precise alternative

`Nonempty (PreClearingBandData I (f i) σ) ∨ Disjoint (σ '' halfBoundary) (range (f i))`.

The first branch actually invokes the raw boundary-band capture theorem; the second invokes the new boundary-disjoint construction. A finite union of the resulting compact sets gives one compact `K₀ ⊆ openHalfDisk`, with the full parameter conclusion `∀ i z, z ∈ openHalfDisk → ∀ u, d z = f i u → z ∈ K₀`. Empty families are included. Neither a desired capture nor a new perturbation/clearing conclusion occurs among the inputs.

The alternative is a real restriction: stationary surfaces can carry the prescribed upper arc, while additional obstacles must avoid the entire boundary. This does not cover arbitrary boundary-intersecting obstacles. The theorem constructs only the initial capture; uniform stability and final ordinary position are separate established consumers.

## Verification

- Official Lean 4.35.0 fresh own source, zero diagnostic bytes and no warnings.
- All 2 public theorems queried; only `propext`, `Classical.choice`, `Quot.sound`.
- SHA `986c50370e0cee2a39753db516be59d53c0ff4ef164c16680e3edf91b45b1abd`.
- `family-boundary-capture-evidence/verification.json`: PASS; 27 explicitly recorded source/object/config hashes unchanged.
- `FamilyBoundaryCapture-source-freeze.json`: final inventory and hash.
- The frozen raw-family object and independently checked old boundary capture caches are explicitly reused. This short author check is not an independent review or a recursive dependency rebuild. Author normal fallback for the new module is excluded.

No canonical, reference or earlier frozen Lean source was modified.
