# Compile and axiom receipt 62 — E2.3: the torus core and the braid relation as an explicit isotopy

- Same task, CL-ACTUAL-BOUNDARY-PSI. Builds on receipts 53–61. Implements step 1 of the route in `E2-TORUS-ROUTE.md`
  (`ee9e05634`).
- One deviation from the design note: no blow-up of the corner is needed. Choose the three shear coefficients
  `tan(φ/2), -sin φ, tan(φ/2)`; this is Paeth's rotation by three shears. Then the product is a rigid rotation near the
  corner for every `φ`.
- Source: `research/git_claude/shrinking/ActualBoundaryPsiTorusCore.lean`, 933 lines, sha256
  `5cdecdc8cc55651dc10b74e0c1aef7fe7c2a240c688194dc1e69bb84119f0f4a`. Imports only Mathlib modules.
- Official Lean 4.35.0 via `compile-small2.sh`: exit 0, empty log (`compile-psi-e2c.txt`).
- Owned audit (`AuditTorusCore.lean.txt`, prefix `Poincare4D.ActualBoundaryPsi.TorusCore`):
  `AUDIT-TORUSCORE owned declarations=195 nonstandard=0` (`audit-psi-e2c.txt`).
  - Only `propext`, `Classical.choice`, `Quot.sound` are used. There is no `sorry`, `admit` or `axiom` in the file.
- Controls (`ControlPsi-e2c.lean.txt`, `control-psi-e2c.txt`; exit 1). Both fail semantically:
  1. the three shears claimed to be a rotation by `+φ` near the lattice. The goal left is
     `cos φ - sin φ i = cos φ + sin φ i`.
  2. the braid isotopy claimed to be the identity on the whole spiral disk of radius `R`, instead of the corner disk of
     radius `ε`. This is a type mismatch at `‖v‖ ≤ ε`.

## Proved (plane level; `ℂ` is the universal cover of the torus, lattice `ℤ + ℤ i` = lifts of the corner)

- **Twist profile.** `stair δ` is continuous, satisfies `stair_add_int` and equals `n` on `[n - δ, n + δ]`
  (`stair_of_near`).
- **Shears.** `hShear g z = z + g (Im z)` and `vShear h z = z + i h (Re z)`.
  - Their inverses are the shears by `-g` and `-h`.
  - They are jointly continuous in families.
  - Lattice equivariance: `hShear_add_lat` and `vShear_add_lat`.
- **The three-shear rotation.** `paeth δ φ` is `hShear ∘ vShear ∘ hShear`. Near the integers its profiles have linear
  coefficients `tan(φ/2)`, `-sin φ`, `tan(φ/2)`; away from them, the twist profile.
  - `paeth_near`: within `δ/4` of every lattice point it is exactly `m + n i + v ↦ n - m i + e^{-iφ} v`.
  - `paeth_zero`: at `φ = 0` it is `T_a T_b T_a`.
  - `paeth_pi_div_two`: at `φ = π/2` it is `z ↦ -i z`.
  - `paeth'` is the other order, with coefficients `sin φ`, `-tan(φ/2)`, `sin φ`. It has the same near formula, with
    `T_b T_a T_b` at `0` and `-i z` at `π/2`.
- **Corner spirals.** `spiral β` rotates the circle of radius `r` about the nearest lattice point by `β r`. Here
  `β = 0` from `R < 1/8` on.
  - `continuous_spiral_family` gives joint continuity in a parameter.
  - `spiral_neg_spiral` gives the inverse, and `spiral_add` the lattice equivariance.
  - `norm_sub_nearLat_le`: `nearLat` is a nearest lattice point.
- **The isotopy families.**
  - `J t = paeth (ang t) ∘ spiral (ang t · cut)` and `J'`, with explicit inverses. Both are jointly continuous with
    their inverses.
  - `J_near`: on the corner disk of radius `ε ≤ δ/4`, `J t (m + n i + v) = n - m i + v`. This is the identity on the
    torus.
  - `J_zero`: `J 0` is `T_a T_b T_a`. `J_one`: `J 1` is `z ↦ -i · spiral(π/2 · cut) z`. And `J 1 = J' 1`.
- **The braid relation.** `braidIso : PlaneIso` is a jointly continuous family of plane homeomorphisms with jointly
  continuous inverses.
  - `braidIso_zero`: at `t = 0` it is `T_a T_b T_a`. `braidIso_two`: at `t = 2` it is `T_b T_a T_b`.
  - `braidIso_one`: at `t = 1` it is the quarter rotation after the corner spiral.
  - `braidIso_near`: every map is the identity on the corner disks, modulo the lattice.
  - `braidIso_add_lat`: lattice equivariance.

## Not claimed

The descent to the torus `ℂ / (ℤ + ℤ i)`, the chart from the model surface, `Z`, the normalized pants map, the window
map, E2, ψ.
