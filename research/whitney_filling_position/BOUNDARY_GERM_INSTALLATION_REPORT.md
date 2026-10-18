# Boundary germ installation — author result

FINAL author PASS under official Lean 4.35.0. Source: `BoundaryGermInstallation.lean`, SHA256 `486d2298dc7f279305179cbebc56c25d68114f92e86d4c0cb318e8d6679dbb0f`. The whole source compiles with an empty diagnostic log, and both public declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Thirteen explicit source/object/config/checker/query hashes are unchanged. Existing prerequisite caches were reused; this is not a full import-closure rebuild or an independent review.

Namespace: `Poincare4D.WhitneyFillingPosition.BoundaryGermInstallation`.

`exists_boundary_germ_installation` allows an arbitrary real normed target `F`. Its inputs are a continuous whole-plane map `δ`, a globally smooth `σ`, a compact `S`, an open `U`, and only `EqOn δ σ (S \ U)`. Given `ε > 0`, it constructs a continuous `d`, arbitrarily close to `δ` **on `S`**, and an actual compact `N ⊆ U`. Outside `N`, the whole germ of `d` equals `σ`; consequently `d` is smooth on `Nᶜ` and still has the original values on `S \ U`. No smoothness or rank assumption on the original filling is used.

The cutoff is constructed from the actual compact set `S ∩ {z | ε ≤ ‖σ z - δ z‖}`, whose containment in `U` follows from the original boundary value equality. The literal formula is `σ + ρ • (δ - σ)`. It equals the original map on that large-error set and remains within `ε` elsewhere on `S`.

`exists_immersed_filling_with_boundary_germ` specializes the target to `ℂ × ℂ`. It adds only injectivity of `Dσ` on `S \ U`. It calls the existing relative continuous smoothing theorem, then the existing relative immersion construction. The result is one globally smooth `g`, immersed on all of `S`, arbitrarily close to the original `δ` on `S`, and an explicitly constructed open `J ⊇ S \ U` with `EqOn g σ J`. It also returns a jointly continuous `H : C(ℝ × ℂ, ℂ × ℂ)` that starts at `δ` for `t ≤ 0`, ends at `g` for `t ≥ 1`, is small on `S` at every time, and fixes every original boundary value on `S \ U` throughout.

Neither theorem needs `U ⊆ S`. No original open boundary germ or immersed collar is assumed. No claim is made that the original arbitrary boundary germs are preserved, that the homotopy is regular at its merely continuous initial map, or that the change to the original whole-plane map has compact support. Outside the compact support the installed map equals `σ`, which may differ from `δ` outside the working source set. Finite intersections, whole-fiber control and general-position conditions are not conclusions of this source.

This is applicable to the actual closed half-disk with its strict interior as `U`. It supplies the new continuous filling and open boundary-germ agreement required by the existing actual boundary consumer. Positioning can be done on the globally smooth half-disk map before composing with the cornered source map `phi`; no globally smooth `d ∘ phi` is asserted.

Evidence: `boundary-germ-evidence/verification.json`. Freeze: `BoundaryGermInstallation-freeze.json`. Reproduction: `python3 research/whitney_filling_position/verify_boundary_germ.py` from the project root. Only this new research source and its own metadata were written; no frozen or canonical proof was modified.
