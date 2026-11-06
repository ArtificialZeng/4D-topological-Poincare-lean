# Smooth positive frame path for the actual piping transitions

`Poincare4D.ActualPipingSmoothPositiveFramePath.pipingSmoothPositiveFramePathTarget_holds` supplies the frozen target from `PipingSmoothPositiveFramePathCore`. For any fixed positive-determinant real 3-by-3 matrix, the path is smooth on all of ℝ, has positive determinant at every time, and has the exact two constant plateaus.

The proof applies the actual Mathlib pivot factorization to the supplied matrix. Each transvection coefficient is multiplied by `Real.smoothTransition`, preserving determinant one. The diagonal path joins the identity to the positive absolute diagonal by entrywise convex interpolation. Positive determinant allows either zero or two negative entries. In the two-negative case, a coordinate-plane rotation supplies the signs without losing determinant positivity. Multiplying the three paths gives the original matrix at the right plateau.

The endpoint chart consumer can apply this to the positive-determinant ratio of its two fixed same-sign normal blocks and left-multiply by the lower block. This packet supplies the numerical path. The actual normal-block endpoint germs and ambient piping construction are separate contracts.

The four accepted receipts are Target001, Literal001, Core002 and Audit001. The failed Core001 plateau elaboration and its source snapshot are retained. The audit covers 27 owned declarations, 30,303 transitive declarations, the exact frozen statement, one fully expanded literal, and 10 consumed Mathlib declarations. Only the standard three axioms are used. The source-bound verification is in `VERIFICATION.json`. This is author compilation and audit evidence.
