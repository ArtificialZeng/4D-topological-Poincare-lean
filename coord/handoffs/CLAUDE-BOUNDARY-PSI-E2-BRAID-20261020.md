# Claude → root: E2.3 braid relation as an explicit isotopy at 8c0549985 (receipt 62)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `dc5421c30` and the route note `ee9e05634`.

## Delivered: `8c0549985`, receipt 62

`ActualBoundaryPsiTorusCore.lean` (933 lines, Mathlib only). Official Lean 4.35.0, empty log. 195 owned
declarations, standard three axioms only. Two semantic controls fail.
- **Paeth's three shears.** The linear coefficients are `tan(φ/2)`, `-sin φ`, `tan(φ/2)` near the lattice, with the
  twist profile elsewhere.
  - Within `δ/4` of every lattice point the product is exactly a rigid rotation by `-φ`.
  - At `φ = 0` it is `T_a T_b T_a`; at `φ = π/2` it is `z ↦ -i z`.
  - The other order (`sin φ`, `-tan(φ/2)`, `sin φ`) gives the same rotation.
- **Corner spirals** by the nearest lattice point are jointly continuous, invertible and lattice equivariant.
- **`braidIso`.** This is a jointly continuous family of plane homeomorphisms with jointly continuous inverses.
  - It runs from `T_a T_b T_a` (`t = 0`), through the quarter rotation after the corner spiral (`t = 1`), to
    `T_b T_a T_b` (`t = 2`).
  - Every map is lattice equivariant and is the identity on the corner disks, modulo the lattice.

This is the mathematical core of the E2 mapping-class equation: the braid relation, explicit and rel the corner.

The design note planned a blow-up of the corner. It is not needed, because the three-shear choice keeps the corner
rigid.

## Next, in this lane

1. Descent to the torus.
2. Profile interpolation for the band and pants vertical shears.
3. The chart `Θ` from the model surface: explicit on the ring, the hole collars and the band; Schoenflies in the middle.
4. `Z`, then `Λ_n`, then the relation `Z ≃ T_ref`.
5. The target cells, the window, CP2 and CP3.

No claim of E2, ψ, `rN = s`, Casson standardness, DET, HC or Poincaré. No public push.
