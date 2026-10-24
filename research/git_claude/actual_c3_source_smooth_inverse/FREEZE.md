# Freeze — CL-RESUME-C3-SOURCE-SMOOTH-INVERSE

- `source/SmoothInverseTarget.lean`: built into `build/SmoothInverseTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`. Committed BEFORE any proof.
- Frozen: `sourceSmoothInverseTarget`, with its raw consumer `sourceSmoothInverseExactRaw`. It is the contract's statement verbatim:
  - global `ContDiff ℝ ∞ (originalSourceCollar m sign)`;
  - for every `m`, `sign` and `x` with `-1 < x.1`, an `e : OpenPartialHomeomorph (ℝ × ℝ) ℂ` with `x ∈ e.source`, `e y = originalSourceCollar m sign y` on `e.source`, `ContDiffOn ℝ ∞ e e.source` and `ContDiffOn ℝ ∞ e.symm e.target`.
- `originalSourceCollar` is root's ORIGINAL definition (`actual_original_c3_transverse_assembly`), unmodified.
