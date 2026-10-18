# Actual alpha rectangle geometry

`AlphaRectangles.lean` is one new source in `EdwardsKirbyPeriodization`. It defines exactly the three specified coordinate functions:

- `alphaLeft t`: `(t-6)/3` for `t≤-3`, then `t` for `t≤3`, then `(t+15)/6`.
- `alphaRight t = 15/4-t/24`.
- `alphaHeight t = 7/2-t/12`.

All are continuous on the entire real line. The left function is strictly increasing, and the other two are strictly decreasing. `alphaRectangle_bounds` proves `-4<left<right<4` and `3<height<4` for every `-6<t<6`. `alphaLeft_eq_self_of_abs_le` proves exact central-band identity for `|t|≤3`.

`RectBoundary t z` is the literal conjunction of all four closed edge inequalities and membership in one of those four edges, for `z:ℝ×ℝ`. `rectBoundary_strictly_inside` proves that every boundary point at a later parameter is strictly inside all four earlier edges. The resulting `RectBoundary.parameter_eq` recovers the actual parameter from any common boundary point; it holds for all real parameters, without needing the interval restriction. `rectBoundary_disjoint` packages disjointness at distinct parameters. `RectBoundary.mem_openBox` proves that every actual interval-parameter boundary point lies in the open original square.

The continuity proof pastes the actual affine formulas at their matching breakpoints. Strict monotonicity is checked on all piece combinations. Boundary uniqueness uses all four strict inequalities from the same explicit functions, not an assumed nested-rectangle certificate.

This is the coordinate producer for the actual planar alpha construction. It does not yet define its phase parametrization, quotient descent, open embedding, higher-dimensional alpha or the supported Euclidean deformation. All old frozen proof sources and canonical files were kept read-only.

Source body frozen at SHA256 `29c198602dcd8b0b838f63b9a9b831c8d275739a519dc617342a01eca9021f65` (113 lines). Official Lean435 full development compilation session95440 exited0 with an empty log. Final fresh author verification **62981 DONE0 PASS** is recorded under `alpha-rectangle-evidence/verification.json`. One complete frozen source was built from a genuinely empty objects directory with zero diagnostics. All **24** compiled constants, including the eight generated constants, were enumerated and checked; the **16** public declarations are four concrete definitions and twelve proved lemmas. Only `propext`, `Classical.choice` and `Quot.sound` occur transitively.

The actual loader had **4,783** module headers, including this fresh target and **4,782** pre-existing native dependency objects. All **49,131** tracked source/cache/control hashes remained unchanged. Actual loader paths matched the recursively resolved source headers, and no old author/development target object was available on the search path. Existing Mathlib/package/toolchain caches were reused read-only, not rebuilt or independently reviewed here. This is an author verification; non-author semantic acceptance remains separate.

The exact runner, environment, empty source log, native declaration inventory, selected loader/cache provenance and before/after hashes are preserved in `alpha-rectangle-evidence/`. Source and gate artifacts are finally frozen by its `FINAL_FREEZE.json`.
