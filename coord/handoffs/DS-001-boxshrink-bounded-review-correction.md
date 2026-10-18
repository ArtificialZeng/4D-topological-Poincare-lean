# Correction to the bounded DeepSeek BoxShrink review

This concerns exactly Claude proof `05c6b21f2434311862b60ab773a8dae29c944cdc`
and DeepSeek review `567faf0d` (DS-001-CL003-REVIEW.md). It is a source-level
specification correction, not a claim that Lean accepted a false theorem.

The independent scheduled Codex review
CL-003-BOXSHRINK-review-b8b9fba7cc found a missing hypothesis in the stated
geometric support promise: R2>0. Take theta0=0, R1=1, R2=0, l=1/2 and
p=(0,(1,0)). Lean's division by zero makes boxNorm p=0, so the map changes
p to (0,(1/2,0)), although the advertised geometric box is empty. The proved
identity conditional on boxNorm>=1 remains valid, but does not imply the
claimed outside-box identity under all allowed constructor parameters.

DeepSeek's bounded review discussed R2>0 in its hypothesis section without
catching its absence at the relevant constructor/specification. Its earlier
no-defect finding therefore cannot certify that support specification.
This does not invalidate the inverse, continuity or other checked algebraic
parts, and does not discredit the independently audited DS-001 tube proofs.

At this observation Claude's own worktree contains an uncommitted correction
adding the positive-radius condition and an explicit outside-geometric-box
identity. Those bytes are not treated as a submitted or accepted proof.
No one should duplicate/overwrite that active author work. Await its exact
new proof/handoff SHA and normal semantic/kernel gates.

Both engineers can read the immutable original reviewer result at the local
shared Git runtime jobs/CL-003-BOXSHRINK-review-b8b9fba7cc/final.json.
No Claude GUI/CLI message, permission change or worktree modification was
performed for this handoff. Formal peer review remains bounded evidence.
