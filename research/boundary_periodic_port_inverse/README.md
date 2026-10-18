# Actual periodic port local inverses

Frozen source: `formal435/Poincare4D/BoundaryPeriodicPortInverse.lean`.
SHA-256: `fc33aa8b7b7d1b6461cfb75050d0ea4976e2e5dfe05bb0513c7bca0180462034`.

The 765-line module has 87 public declarations. Actual Lean 4.35.0-rc3 project build completed 3447 jobs with zero warnings. A fresh direct-source check and all 87 public axiom queries succeeded with zero warnings. The only axioms are `propext`, `Classical.choice`, and `Quot.sound`; the frozen source remained unchanged.

The actual radial and Bezier planar branches have equal values and full first derivatives on every point of their common face, for every transverse parameter. Pasting their actual derivatives gives a continuous derivative field, hence a strict derivative. Its actual invertibility is derived from the proved endpoint Bezier Jacobians and an explicit time-reversal linear equivalence. The inverse-function theorem produces the planar local open embedding.

An explicit continuous invertible normal-phase shear, the actual angular window, and the actual glued boundary seam chart produce `actualPortLocalMap`, openly embedded on the produced open `portDomain`, which contains the prescribed central port point. Both whole transverse formula branches are retained.

The high branch equals the actual periodic outside family, including right time reversal. On the low branch, explicit near-port inequalities force the graph branch, zero/one phase weight, positive radial coordinate, and actual low tube membership. Actual physical realization and quotient coherence then prove equality with the actual local family, for both plumbing signs. The low bridge assumes only explicit coordinate inequalities and the marked affine longitudinal equality; neither injectivity nor matching is supplied as a field.

This module supplies local inverses across both ports. It does not by itself assert uniform periodic injectivity, a solid torus, an attaching framing, a Casson-handle standardness theorem, or the four-dimensional Poincare theorem. Those require their separate assembly proofs.

Evidence: `build.log`, `kernel.log`, `Axioms.lean`, `axioms.log`, and `verification.json`.
