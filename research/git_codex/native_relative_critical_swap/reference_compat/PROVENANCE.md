# Isolated reference compatibility

The only changed reference source is a local copy of `DifferentialGeometry.Topology.Morse.Strip.Foundations.ModelField` from the frozen reference tree. The original is read-only and was not changed. Lean4.35 changed `contDiff_apply` from a constant codomain argument to an indexed family argument. Exactly two occurrences of `contDiff_apply ℝ ℝ i` are replaced with `contDiff_apply ℝ (fun _ : Fin n => ℝ) i`. See exact patch. No mathematical statement, definition or proof premise changes.

CriticalFinite and GradientLike were compiled from their unchanged original sources into this scope's isolated dependency cache. The local compatibility ModelField and unchanged GradientLike both compile successfully. These reference sources are not counted as new mathematical contributions. All new actual terminals are transitively checked for axioms by owned Audit.

Original ModelField SHA256: `4f4941450326b92bbffe55f9fc1ca8341eb73f40453a36c60eb9c20d78c09e2c`.
Compatible copy SHA256: `25027bb092665980f5daedc28fe4d990c50c9e103e3ea6f1b32a49382d58c6d4`.
