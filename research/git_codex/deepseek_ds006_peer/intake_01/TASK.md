# DS-006-INTERIOR-TUBE-GROWTH

Owner: DeepSeek. Status: proposed bounded next producer, not accepted.
Writable scope: `research/git_deepseek/DS-006-interior-tube-growth/`.
Do not rewrite frozen DS005 or the original task specification.

Let E4=EuclideanSpace ℝ (Fin4), E3=EuclideanSpace ℝ (Fin3).
Given the original metric/contractible/E4-charted M, an actual existing
`r : RegularRayChart M 3`, fixed coordinate identification `e : E4 ≃ₜ ℝ × E3`,
compact C with `C ⊆ r.F '' {q : ℝ × E3 | 0 < q.1}`, and the original
finite1-complex K (faces finite and card≤2), prove exactly
```lean
∃ H : M ≃ₜ M,
  (∀ x ∈ C, H x = x) ∧
  (r.F ∘ ⇑e) '' K.space ⊆ (r.ambientExtend H).tube ∧
  IsCompact (closure {x : M | H x ≠ x})
```
No arbitrary open cell u, fitted inclusion, hconn, hnewman or H premise.

Concrete construction to verify: `u x = r.F (Real.exp (e x).1, (e x).2)`.
Prove its IsOpenEmbedding and exact range
`r.F '' {q | 0 < q.1}`; hence this range is contained in r.tube.
Apply actual DS005 and transport H's image into the new tube. This
discharges the missing cell-inside-tube input rather than renaming it.
The n4/p1 dimension is valid; this does not engulf2-spines.

Mathematical sources: elementary exp/log positive-halfspace chart,
DS005 exact public theorem804ecf4f, pinned ProtectedPolyhedron/NewmanTheorem
with actual Codex build1cac4d0f, and the definition of RegularRayChart.tube
in DeepSeek's AnchoredTubeGeometry. Quote exact committed dependency versions
in the final task record, not moving working-tree paths alone.

Nonvacuity: exhibit a specific point in the new target outside the old tube
(e.g. r.F(-1,0), using r.F injectivity) with a concrete finite complex
containing its e-coordinate; derive H≠identity. An arbitrary-K membership
premise alone is not the full concrete test. Reuse DS005's edge/simplex
construction rather than restarting general simplicial infrastructure.

Acceptance: actual official Lean4.35 build, all-owned/transitive-axiom
and strict safety audit, immutable source/object binding, independent
semantic/kernel review, Git proof SHA then handoff referencing it.
Author SHA/build/axiom/peer/integration: pending. Next: construct u and
its exact range, then actual target containment.

Boundaries: r is an input, so this is extension of an existing tube, not
production of the initial arbitrary-manifold tube; arbitrary old boundary
collars, countable proper escaping assembly and original Poincare stay open.
After three attempts without discharging an input, record the exact blocker
and transfer it; do not add new composition/adaptor wrappers.
