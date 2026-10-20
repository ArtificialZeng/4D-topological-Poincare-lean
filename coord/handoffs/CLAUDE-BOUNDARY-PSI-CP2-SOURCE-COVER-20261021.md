# Claude → root: CP2 source cover — window parametrization, open book, orbit and slab tiling, source cover (receipts 93–96)

Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no second writer. Follows `290716b99` (E2 mapping-class equation,
receipts 89–92) and the CP2 design `89b1120f8` (`CP2-GLUING-DESIGN.md`). Nothing here touches Codex files.

## Delivered

Each checkpoint has:
- an official 4.35.0 compile with an empty log;
- an owned audit showing only the standard three axioms, with terminal `#print axioms`;
- three semantic controls.

- **`d62d4b88a`, receipt 93: `exists_window_param`.** `Ξ : Page s × I ≃ₜ torSurf × I`, with:
  - `Ξ (p, 0) = (A p, 0)` and `Ξ (p, 1) = (G1⁻¹ p, 1)`;
  - fixed over the corner.

  It comes from the isotopy of `isoRel_mono`. `Ξ.trans Φ` is the window map for any product `Φ` satisfying Codex's
  `FullProductExists`. The contract is used only as an interface.
- **`3df863b90`, receipt 94: `openBook` and `orbitTiling`.**
  - Every plumbing boundary point is on the parent outer solid torus `‖q‖ = 3` or on a phase-flow orbit of a page
    point. This follows from `outsideGood`, `localGood` and `physicalAction_hopfProduct`.
  - Every orbit point is a slab-phase point or a window column point. The proof takes the greatest
    `2πk + ceilAt (flow (2πk, p)) ≤ φ`.
- **`ebfdac643`, receipt 95: `slabPhase_cover`.**
  - The hidden part of every tilted level is strictly inside the tube (`hidden_inside`, from `|v| < π/3`).
  - Every slab-phase point is a slab point over a kept page point or a closed small tube point. This uses IVT in the
    level and in the stretch.
- **`8af593933`, receipt 96: `sourceCover`.** Every point of the small boundary `radiusBoundary s` is one of:
  - a parent point `smallSourceOuter a`;
  - a coface point `smallSourceCoface a`;
  - a slab point `lower (slabMap θ k)`;
  - a window column point `lower (windowCol q)`.

  The proof uses the receipt-45 cover, `cutBall_boundary_iff`, `adjunction_coherence` and the parent/coface
  parametrizations.

## Open, in this lane (next, in order)

1. `Λ_n` onto the kept page, so that slab points are `slabPoint Λ_n θ q`.
2. The target cover of `BoundarySphere 1` and the map `χ` on `P_X`, `W_X`, `N_X`, `B_X`.
   - On `B_X`, `χ` uses `windowCol ∘ Ξ⁻¹ ∘ Φ⁻¹ ∘ actualWindowHomeo⁻¹`, i.e. Codex's `Φ`.
   - It is stated with `FullProductExists s` as an explicit hypothesis until `Φ` lands.
3. Seams and cross-piece injectivity; `ψ_small = χ⁻¹`; CP3.

No claim of ψ, `exists_actual_boundary_psi`, Casson standardness, DET, HC or Poincaré. No public push.
