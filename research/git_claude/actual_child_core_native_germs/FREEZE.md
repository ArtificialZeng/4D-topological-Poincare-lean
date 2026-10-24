# Freeze — CL-ACTUAL-CHILD-CORE-NATIVE-GERMS

- `source/ChildCoreGermTarget.lean`: built by `environment/build.py` into `build/ChildCoreGermTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `003`. Committed BEFORE any proof.
- Frozen: `Poincare4D.ActualChildCoreNativeGerms.childCoreNativeGermTarget`, with its raw consumer `childCoreNativeGermExactRaw`.
- **Notation adjustments only** (no substantive change to the contract's raw type):
  1. The contract writes `Metric.mem_closedBall_zero_iff`. That name does not exist in this Mathlib (probe `001`: unknown identifier). The actual lemma is the root-level `mem_closedBall_zero_iff`, which the original `FiniteKinkCore` also uses. The proof term is irrelevant to the statement.
  2. The binder `hT` is renamed `_hT`. It is unused in the body, and the unused-variable linter warned (probe `002`). The type is alpha-equivalent.
- Everything else is the contract text: the SAME `ieFamily` instances; every `x` with `‖x‖ < outerRadius m`; `ContMDiffAt IPlane JFour ∞ g x`; injective `mfderiv`; an eventual germ equality with the LITERAL `truncC3Map T w (Sum.inl y)`.
