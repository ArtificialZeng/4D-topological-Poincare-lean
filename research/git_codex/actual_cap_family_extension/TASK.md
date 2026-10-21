# Simultaneous original finite-cap relative extension

For original `n`, `sign : Fin n → Bool`, arbitrary per-port counts `m : Fin n → ℕ`, and `h k : CompactHandle (m k) ≃ₜ CompactHandle (m k)`, the only relative hypotheses are `∀ k, ActualCapRelativeExtension.FixesOuter (h k)`. They fix every original child attaching solid-torus point, with its whole closed normal disk and rim.

Construct `extendFamily sign m h hh : CompactHandle n ≃ₜ CompactHandle n`, using the original filled quotient and original `finitePair`, with whole-child action at **every** port, entire original parent block and outer torus fixed, outside the union of all selected whole cap ranges fixed, and actual inverse equal to the same construction applied to the family `h k |>.symm`.

Provide the actual original cap/block uniqueness principle needed to assemble maps by finite depth; prove identity and pointwise family composition laws. If practical, prove distinct original single-port extensions commute or finite-list permutation independence using the already proved single-cap support formulas. No desired ambient extension or all-depth compatibility may be assumed.

Small direct lookup: old `actual_finite_framed_assembly/source/{ActualFiniteFramedAssembly,ActualWholeFiniteFramedHandle}.lean` only gives one prescribed simultaneous boundary/coface comparison, and its whole-handle extension. It does not quantify over an arbitrary family of relative whole-child self-homeomorphisms, so it does not already solve this task.

Reuse `ActualCapRelativeExtension` fixed commit `7b91b99448632907241bfd272ba0c14aa4e9a8bb`, especially whole-child coordinate actions and seam proof. On the **original** children sigma-space act at each k by `zeroChildAction (m k) (h k)`; instantiate the original `adjunctionHomeomorph` with trace identity and original parent identity. Both continuity directions and genuine inverse come from the actual component family and original quotient universal property. Conjugate by the original `finitePair sign`.

This is a consumer-ready foundation for original full-four-dimensional finite-tree depth assembly. All free real/interior child coordinates remain present. No standard model is defined to make a comparison tautological; no wholeG/cap/parent topology is changed. This does not claim full stages identified, shrinking, infinite conjugacy, CH or DET. `n=0` must yield identity on the original parent handle from the original block cover; child counts may be zero.

Only this new exclusive scope is writable. No Claude/native/DS or old mathematical source edits, no Git mutations, no dependency rebuild or library scan. Official435 compilation of new mathematics, one all-owned/std3/safety audit, and bounded source semantics check; root owns Git.
