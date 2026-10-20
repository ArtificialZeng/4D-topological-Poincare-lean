# CX-LOCAL-RELATIVE-COLLAR-PATCH — author verified

## Actual result

For arbitrary locally compact Hausdorff `Y`, an original `φ : OpenPartialHomeomorph (ℝ × Y) W`, a whole-source formula `φ y ∈ A ↔ y.1 ≤ 0`, a zero-source point `(0,p)`, and an arbitrary open ambient `O` containing its actual image, the proof internally selects `ε > 0` and an open `V ⊆ Y` containing `p` such that `closure V` is compact and **the entire closed band** `Icc (-ε) ε × closure V` lies in the original source and its image lies in `O`. No source-safety or embedding certificate is an extra premise.

`ControlledBand.collar` is literally `c(z,t) = φ(t,z)` on `V × Ioo (-ε) ε`. Its map into the original ambient `W` is an open embedding. The source closure also stays safe. The image of the closed band is compact; if `W` is Hausdorff, `closure (range c)` itself is compact and lies in `O`. No compactness of `A` is assumed.

The independently implemented `LocalCutFrontierSlices.mem_frontier_iff` and `sliceHomeomorph` are consumed rather than reproved. They make the actual zero slice an **open embedding into the actual `frontier A`**, with center exactly `φ(0,p)`. The whole collar satisfies `c(z,t) ∈ frontier A ↔ t=0` and `c(z,t) ∈ A ↔ t≤0`. An additional at-frontier consumer uses the existing actual inverse-source lemma to take any `x ∈ φ.target ∩ frontier A` as the unchanged center.

If a physical subset has the true original whole-source law `φ(t,z) ∈ E ↔ z∈D`, the literal collar preserves exactly that law on its entire domain, on both sides of the frontier. This includes the intended halfline-zero physical face after the actual boundary model is reassociated from `(ℝ × ℝ³) × Ici 0` to `ℝ × (ℝ³ × Ici 0)`. This packet does not silently change that model.

## Modules and key interfaces

- `ControlledProductBands`: `exists_controlled_product_band`, the faithful data record `ControlledBand`, and `exists_controlledBand`. The data record is internally inhabited by the theorem; its desired properties are not assumed in the existence conclusion.
- `LocalControlledCollar`: same-map coordinates, actual source inclusion, actual open embedding, closed support compactness/control, zero point, cut/frontier and relative physical laws.
- `LocalRelativeCollarPatch`: actual frontier-valued zero map and its open embedding, compact ambient closure of the collar image, and the three final existence consumers.

Namespace: `Poincare4D.LocalRelativeCollarPatch`. Final statements: `exists_local_relative_collar_patch`, `exists_local_relative_collar_patch_preserving`, `exists_local_relative_collar_patch_at_frontier`.

## Proof provenance and checking

The product supplier uses open product neighbourhoods, the existing locally compact regular-space compact-closure shrinking theorem, and a real interval whose closed endpoints lie strictly inside the selected real neighbourhood. Open embedding is a real composition of open subtype embeddings, factor swapping, and the same original chart source embedding. The frontier-valued zero embedding restricts the separate actual zero-slice homeomorphism to `V`, followed by the genuine relatively open chart target inside `frontier A`.

Official Lean 4.35.0: successful final math receipts `ControlledProductBands-001`, `LocalControlledCollar-001`, `LocalRelativeCollarPatch-004`; all three logs empty. Exactly one final all-owned transitive axiom/safety audit, `Audit-001`: 53 declarations (25/20/8, including structure-generated machinery), all standard `propext/Classical.choice/Quot.sound`, no owned axioms, unsafe/partial/implementedBy. Eleven explicit critical `#print axioms` checks also passed. No dependency or original mathematical source was recompiled or modified.

## Scope boundary

This is a **single-chart local controlled relative bicollar patch**, not a globally glued collar or a proof of `IsBicollared`. No compatibility on overlaps, global collar gluing, Brown theorem, smooth rounding, framing, relative handle exchange, levelwise π₀ isomorphism, DET, product structure or original Poincaré theorem is proved here. Next obligation remains actual local-to-global compatibility/gluing under true control.

The separate generic cut/slice source is fixed at `20b9002591553ce2194ca9e5c3828abaa27226bb`. Its construction and authorship remain separate. No Git/index/Engine operation was performed in this scope.
