# Independent review — VerticalMorse

**FINAL PASS.** Independently reviewed the complete frozen source, including its six private helpers, and rebuilt it using official Lean 4.35.0 in a new, initially empty object directory. No author source or object was edited or reused for this new module.

Source: `proper_vertical_morse/VerticalMorse.lean`  
SHA-256: `cd8197379465f2ac0e1055f13baedde1b6d6c3bec30cd517f160160c446cc3c2`.

## Mathematical review

The affine interval calculation uses the native `mfderiv_subtypeVal_Icc_one`. At the upper interval face its tangent is not replaced with a fixed chart-coordinate vector. The generic argument composes the actual smooth function with an actual smooth interval curve and evaluates the genuine chain rule on this native tangent; a nonzero affine slope contradicts a zero derivative.

The product theorem holds on the entire product, including both interval faces. In the capped theorem, the test curve through `(p,t)` is `(p,(t+u)/2)`. This is a genuine global curve in the literal capped cylinder: if `t<1`, its height stays below one; if the base lies in `U`, every interval height is admissible. Its value at `u=t` is exactly the original point. Smoothness is proved via the actual inherited open-subtype atlas.

For the bottom germ this curve gives slope `1/2`. For the top germ it gives slope `-1/2`, with the actual hypothesis `p∈U` making the top function defined along the whole test curve. No smoothness of the bare end functions is needed here, because the base stays fixed and the whole tested function is smooth. There is no supplied noncriticality premise.

Final elaboration changes since the preliminary read were imports, explicit smoothness orders/interval bounds, dependent tangent substitution, and current API names. The final source was reread in full. No mathematical blocker or repair request remains.

## Independent kernel and provenance checks

- Fresh complete source: exit 0, zero diagnostic bytes, no warnings.
- Compiled module ownership census: exactly three public declarations; all three were queried, not merely selected terminal names.
- All public declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.
- 4,996 actual recursive import headers, including implicit `Init`, were hashed before and after.
- 41,611 selected existing cache/loader artifacts and 44 control files were hashed before and after; all were unchanged.
- The author's development and fresh `VerticalMorse` objects were excluded. Accepted earlier independently reviewed research caches and pinned normal library caches were reused read-only; they were not rebuilt or claimed as newly reviewed here.
- No new library build, source fallback, forbidden proof token, or source modification occurred.

Authoritative records: `evidence/verification.json`, `evidence/runs.json`, `evidence/compiled-declarations.json`, `evidence/all-public-axioms.log`, and before/after header, artifact, and control hash maps. The completed independent execution was session 72781 (exit 0).

## Scope

The new source proves native noncriticality of nonzero-slope product functions, and of actual bottom/top product germs on the same capped cylinder. It does not itself supply a global Morse approximation, a proper function, a smoothing of an arbitrary puncture, a handle decomposition, a product cobordism, or the original Poincare theorem.

The root's two same-W integration sources were separately read as candidates; they are not included in this one-source kernel verdict.
