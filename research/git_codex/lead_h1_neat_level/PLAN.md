# LEAD-CX-H1-NEAT plan

Frozen target: `Poincare4D.H1.neatLevelTarget U`, exactly as imported from H1NeatPiece.
Use fields `NeatFrontier.ρ`, `.c`, `.eq`, `.regular`, `.bottom_regular`, `.top_regular`; the supplied `.frontier_subset` uses `.smooth`.

For the reverse inclusion take x with ρ x = c. Membership in A follows from `.eq`. If x is not on the frontier, membership in A forces x into the interior of A, so ρ has a local minimum at x. Prove a generic chart lemma: a local minimum at an interior manifold point has zero mfderiv, using Fermat's theorem in the extended chart and the interior condition on its model range.

Split the actual capped cylinder by `nativeModel.isInteriorPoint_or_isBoundaryPoint`. Interior: contradict `.regular`. Boundary: `CappedBoundary.boundary_eq_ends` identifies bottom or top. Pull the local minimum back along the continuous bottom/top inclusion and contradict `.bottom_regular` or `.top_regular`. These fields give nonzero derivatives of the restrictions to the boundary strata, hence tangential directions; no inward-direction assertion is needed.

Iterate in dev/probe first; caps 240 s / 8 GiB / 8M heartbeats, at most 15 failed probes and 3 failed official builds per module. Then official H1NeatLevel and throwing H1NeatAudit with exact type, owned safety, std3 axioms, and explicit dependency closure checking. The original Poincare theorem remains incomplete.

## Outcome

Completed exactly the local-minimum proof above. Both official modules passed on attempt 001; exact-type/safety/std3/unknown-constant closure checks passed. See REPORT.md and HANDOFF.md. No original-theorem completion claim.
