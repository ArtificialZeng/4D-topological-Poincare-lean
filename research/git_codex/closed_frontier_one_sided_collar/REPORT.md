# CX-CLOSED-FRONTIER-ONE-SIDED-COLLAR — author verified

## Precise result

For arbitrary locally compact Hausdorff `Y`, Hausdorff ambient `W`, **closed** `A : Set W`, a true original `φ : OpenPartialHomeomorph (ℝ × Y) W` whose entire source satisfies `φ(t,z)∈A ↔ t≤0`, an original source point `(0,p)`, and arbitrary ambient open control `O` containing `φ(0,p)`, the proof internally produces a `ClosedCollarPatch`. It contains:

- `K : Set (frontier A)`, genuinely compact in the actual frontier;
- `U : Set (frontier A)`, genuinely open, containing **the original** `φ(0,p)` as a frontier point, with `U ⊆ K`;
- `h : C(K × Icc (0:ℝ) 1, A)`, a true **closed embedding** into the literal side `A`;
- `h(k,0)` is the literal inclusion of the same actual frontier point `k` into `A`, using `A` closed;
- `h(k,t)∈frontier A ↔ t=0` and the entire image lies in `O`;
- `h '' {(k,t) | k.val∈U ∧ t<1}` is actually **open in A** and contains the original center.

The final `exists_closed_frontier_one_sided_collar` takes only those original chart/closed-side/control hypotheses. No desired collar, embedding, compact-patch or openness certificate is assumed. The output structure is faithful data with proved fields, not a replacement input hypothesis.

If the original source also has `φ(t,z)∈E ↔ z∈D`, the preserving existence theorem proves on every output fibre `h(k,t)∈E ↔ k.val∈E`. This is setwise preservation; no pointwise fixation of E is claimed.

## Actual construction and nontrivial openness

The earlier fixed controlled-band supplier internally chooses `ε>0`, open V containing p, compact `closure V`, and a safe entire closed band within the same original source and ambient O. Here `zeroClosed : closure V → frontier A` is literally `z↦φ(0,z)`. Its continuous injection from compact domain to the actual Hausdorff frontier is a closed embedding. `K` is its true range, `U` is the existing zero-frontier embedding's true range on V, and the inverse of the actual range homeomorphism supplies `z(k)`. There is no assumed inverse-coordinate certificate.

The map is exactly `h(k,t)=φ(-(ε/2)*t,z(k))`. Its closed embedding follows from real continuous injectivity on compact `K×I`, with target the actual Hausdorff subspace A. Whole-source cut and frontier laws show membership in A and exact departure from the frontier. The zero formula traces the true inverse range coordinate back to the same original point.

Crucially, closed embedding is **not** used to infer the open-image requirement. `openCollarPart_image` proves the exact set identity

`h '' {q | q.1.val∈U ∧ q.2<1} = Subtype.val ⁻¹' (φ '' (Ioo (-ε/2) (ε/2) × V))`.

The backward inclusion explicitly recovers `t=(-s)/(ε/2)` from the true source height s. The actual A membership gives s≤0 by hcut, and the strict lower strip bound gives t<1. The strip is open and entirely source-safe, so its actual φ-image is open in W, and the displayed subspace preimage is open in A. Thus the openness premise required by the subsequent finite-patch Connelly consumer is truly supplied.

## Sources and fixed dependencies

Namespace `Poincare4D.ClosedFrontierOneSidedCollar`. Four math modules:

1. `ClosedFrontierPatch`: actual compact/open frontier patches, exact original center, actual compact range homeomorphism and its inverse coordinates.
2. `ClosedOneSidedCollar`: literal one-sided continuous map, injectivity/closed embedding, zero/frontier/control/physical laws.
3. `OneSidedCollarOpenImage`: actual ambient open strip, exact image identity, relative openness and center inclusion.
4. `ClosedFrontierOneSidedCollar`: faithful output record and internally supplied existence / preserving existence.

Dependencies: generic actual cut/frontier/slice source `20b9002591553ce2194ca9e5c3828abaa27226bb`; controlled local relative collar `4c63a8f69c8aa9d06e8d0f6c98900e48a2aea26f`. Neither dependency was edited or recompiled.

## Validation and remaining scope

Official Lean 4.35.0 final receipts 002/002/002/001 all exit0. First three have only routine style/unused-section/tactic lint; final math source has an empty log. Exactly one final `Audit-001` checks **all 93 owned declarations** (23/22/15/33, including generated output-record and tactic-proof machinery), all transitive dependencies restricted to `propext`, `Classical.choice`, `Quot.sound`; owned axiom/unsafe/partial/implementedBy checks pass. Fourteen explicit critical `#print axioms` queries also pass.

This closes the single-chart **closed one-sided** local patch with actual relative-open image. Mapping-cylinder extension, finite-patch absorption/composition, global collar gluing, `IsBicollared`, smooth rounding, relative exchange, global π₀ assertions, DET, product structure and the original Poincaré theorem are not claimed. No Git/index/Engine operation or other author's source mutation was performed.
