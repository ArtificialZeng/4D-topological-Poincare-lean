# Bounded existing IOD/boundary producer for CL-ACTUAL-SIGNED-COFACE

The opaque arbitraryRadiusMarkedPair choice need not be evaluated numerically. Existing canonical source already proves intrinsic ambient boundary preservation, not an assumed boundary label:

- `Poincare4D/Freedman/Casson/FiniteCancellation/GeneratorCompressionBoundary.lean`: `not_mem_interior_range_of_zero_chart` (line24) and `physical_boundary_not_interior` (line74); the former uses `isOpen_range_of_isOpen_of_continuous_injective (𝓡 4)` from DifferentialGeometry.Topology.FixedPoint.Brouwer.
- `GeneratorCompressionSphere.lean`: `bidiskBall_mem_sphere_iff` (line53), with both directions using the existing `mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint (𝓡 4)`; exact criterion is base-norm=2 or normal-norm=r.

This is a reuse pointer, not a proof of actualCoface parent-boundary. The remaining task is transport through the actual finite cancellation/marked-pair equations, using actual child normal preservation; no cap-embedding-to-parent-boundary inference or desired boundary axiom is authorized. Keep the contract's literal cap and all parameters.
