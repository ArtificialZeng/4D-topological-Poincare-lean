# Relative normal-height calibration — author ready

The exact scalar-plus-normal producer is proved in `RelativeNormalHeightCalibration.lean`:

```lean
Poincare4D.RelativeNormalHeightCalibration.exists_relative_normal_height_calibration
  {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ) (hd : deriv h c ≠ 0)
```

It internally constructs a genuine `C∞` `PartialDiffeomorph` on the normed self model `𝓘(ℝ, ℝ × ℝ)`, with:

- `(c,0)` in its actual source;
- unchanged second coordinate everywhere in that source;
- exact identity `h((Ψ z).1) + (Ψ z).2 = h(z.1)`;
- one produced `ε>0` for the complete rectangle `|t-c|<ε`, `|ν|≤ε` inside the source;
- `Ψ(t,0)=(t,0)` throughout the produced axis interval.

The proof constructs the scalar local inverse of the **given h** with the existing actual IFT theorem, then the smooth product `H=(h,id)` and the explicit global shear `A(u,ν)=(u+ν,ν)`. With `F=H.trans A`, it constructs `Ψ=H.trans F.symm`. Source membership and inverse uniqueness prove the identities. A ball in `Ψ.source ∩ F.source` produces the rectangle and justifies the fixed-axis use of `F.left_inv`.

No inverse, desired calibration, source rectangle, fixed-axis certificate, global monotonicity or global diffeomorphism is an input. The given `h` is unchanged. No matrix IFT was reproved, and no actual manifold/trace collar was assumed or constructed.

Official Lean 4.35.0 compile: **exit 0, empty log**, `build/RelativeNormalHeightCalibration-002.json`.

One scoped audit: `build/Audit-001.json` verifies **ALL15 owned declarations**, including private helpers and generated proofs, using only `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe/partial declaration or `implementedBy`. The terminal theorem has an explicit transitive axiom print and exact signature print.

`COMPILATION_BINDINGS.json` records actual commands, stable source hashes and successful objects/logs. `SOURCE_BINDINGS.json` records the five direct imported source/object bindings. Existing objects are reused; no unchanged library was rebuilt.

`host-files.txt` is the exact root Git manifest. Root owns Git/Engine; the candidate commit is unset until a real host commit.

The NativeW/actual-R collar realization, later global splice, complete relative 5D trace, HC and original topological goal remain outside this scalar checkpoint and OPEN.
