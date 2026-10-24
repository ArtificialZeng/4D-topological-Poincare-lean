# Actual finite boundary coordinate dimension invariance

Task CX-ACTUAL-FINITE-BOUNDARY-DIMENSION; AUTHOR_VERIFIED. Frozen Target/Raw3a9d0709b unchanged.

`Poincare4D.ActualFiniteBoundaryDimension.coordChange_dimH_eq` proves, for EVERY subset S of the actual original overlap C D, `dimH (coordChange C D '' S) = dimH S`. Includes non-convex, nonmeasurable sets and original boundary/crease points. No local-Lipschitz, dimension-success, or global smoothness hypothesis is added. The frozen final target also includes the full actual chart coverage and transition theorem1b90d576c.

Proof: intersect S with each finite actual smooth refinement. Differentiability within each follows from `refinement_smooth`. The pinned current Mathlib `DifferentiableOn.dimH_image_le` works on arbitrary sets, so the finite union has dimension at most dimH S. Use the actual reverse chart change and its proved inverse law for the opposite inequality. No deprecated convex-only ContDiffOn result is used.

Official435 four final builds, zero warnings/errors, all7 owned/std3/safety/exactRaw, transitive closure39323. VERIFICATION.json lists exact source-bound receipts. All attempts first-pass successful. No unchanged dependency rebuild or new model call.

Consumer: dimension bounds for actual arc/annular representatives are invariant under the proved original coordinate transitions (Freedman1982 p389). This alone does not build the actual arcs, solve the 1+2<4 bad-difference avoidance problem, provide a compactly supported ambient move, or prove whole StagePS/GP/prescribed framing/DET/infiniteCasson/cancellation/product/the original theorem. Those remain separate obligations. Claude assembly reviewf237892df/f5d7234bc applies to suppliers1b90d576c/2c4d9ba5d/0790df73e, not to this newly written proof; upstream-authorship limits remain.
