# Actual half-outside radial collars

This batch has three frozen sources and 55 public declarations (16 + 21 + 18), with entirely canonical 427 dependencies.

`HalfRoofGeometry.lean` treats the literal translated convex half-disk

`shiftedHalf b = closedBall (-center b) 3 ∩ {v | sideCondition b (center b + v)}`.

It proves that this set is convex and closed, contains the closed unit ball, and lies in the radius-four ball. Its actual Minkowski functional is therefore positive away from zero and continuous. On the original port circle, `roof b z = (gauge (shiftedHalf b) z)⁻¹ > 1`, and the exact ray test is `a • z ∈ shiftedHalf b ↔ a ≤ roof b z` for `a ≥ 0`. No radial extent or convexity is supplied as a field or hypothesis.

`HalfRadialShell.lean` constructs a real homeomorphism from `sphere 0 portRadius × I` onto the actual shell `shiftedHalf b ∩ {v | portRadius ≤ norm v}`. Its forward formula is `(1 + t*(roof b z - 1)) • z`. The inverse first reads the actual norm, recovers the original port direction `portRadius/norm v • v`, and then recovers `t` by the displayed scalar ratio. Both inverse identities are proved. Compactness-to-Hausdorff gives inverse continuity after these explicit identities, rather than assuming any collar theorem.

`HalfOutsideCollar.lean` translates the actual shell by `center b`, proving explicitly that the other deleted disk is avoided using the half-plane condition. It then gives

`halfCollarHomeomorph b : (GlobalSelfPlumbing.Torus × I) ≃ₜ ActualParentKirbyBridge.halfOutside b`.

The **entire** actual normal disk, including its boundary, remains unchanged for every time and original port angle. At time zero, `halfCollarHomeomorph_zero_sigma` is precisely `cutOutsidePorts a`, with the complete original `(angle, normal)` parameter and original Bool label. There is no hidden angular reversal or normal conjugation. The endpoint at time one is the actual radial roof; the complete normal, direction, and time inverse readings are public.

This supplies the actual two collar pieces needed to absorb the cut-open parent into an extended physical cross. It does not identify that cross or CutSpace with a four-ball, compare the full tube to an independent dotted-slice-complement model, or establish Kirby zero/preferred framing. Those comparisons remain separate geometry.

Final author evidence is `evidence/verification.json`; independent review is separate. The author gate fresh-compiles all three complete sources and all 55 public axiom queries, checks exact locks and the complete import-header/configuration hash closure, and rejects forbidden proof tokens or unresolved imports.
