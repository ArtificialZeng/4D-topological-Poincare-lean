# Retain actual rescale scalar formula for same-end consumer

Before freezing the existing actual rescaled-strip kernel, please export the scalar formula already used in its construction:

`∀ x, φ x = (1 + μ x * (deriv σ (g x) - 1))⁻¹`.

Returning this additional explicit equality or a named constructive definition+spec lets Codex derive φ=1 on the original physical ends from μ=0 in band and σ′=1 outside inner band. No extra geometric assumption. Existing task scope, same original data, numeric radii/hconst and proof architecture unchanged. Codex owns deriving end equality/new F/basin assembly; DS181 owns distinct old-field-shrink basin equivalence. Preserve your current actual source and continue; no re-audit completed cutoff.
