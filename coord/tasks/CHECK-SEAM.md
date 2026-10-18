# CHECK-SEAM

Owner: Codex. Read-only diagnostic; no mathematical acceptance.

Parent: PRE-CX001-SEAM

Independently read the complete SeamGoodPosition proof against its exact contract and actual original full front/inner annulus seam. Check mixed-coordinate regularity, compact support and union local-homeomorphism argument, not merely slice continuity. Identify whether proof code or only fresh/source-bound non-author evidence is missing. Existing helpers and old proofs are read-only. Do not repeat time-pasting or local-germ work already in progress. No edits, no acceptance or milestone.

Exact parent statement:
```lean
theorem exists_extension_of_seam_avoidance
    {P Q : Type*} [TopologicalSpace P] [CompactSpace P] [TopologicalSpace Q]
    (f : RegularFamily P M₁ Q) (h : RegularFamily P innerAnnulus collar)
    (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (hfactor : ∀ p (x : innerAnnulus),
      f.eval (p,⟨x.val,x.property.2⟩) = τ (h.eval (p,x)))
    (H : (P × collar) ≃ₜ (P × collar))
    (hH : ∀ p (x : innerAnnulus), h.eval (p,x) =
      (H (p,⟨x.val,innerAnnulus_subset_collar x.property⟩)).2)
    (K : ((P × unitInterval) × collar) ≃ₜ ((P × unitInterval) × collar))
    (hp : ∀ z, (K z).1 = z.1) (D : Set collar) (hD : IsCompact D)
    (hfix : ∀ (q : P × unitInterval) x, x ∉ D → (K (q,x)).2 = x)
    (hseam : ∀ p (x : collar), |x.val 0| = 3 / 4 →
      ‖transverse x.val‖ ≤ 5 / 4 → (H (p,x)).2 ∉ D) :
    ∃ F : RegularFamily (P × unitInterval) M₁ Q,
      (∀ p x, F.eval ((p,0),x) = f.eval (p,x)) ∧
      (∀ q (x : innerAnnulus), F.eval (q,⟨x.val,x.property.2⟩) =
        τ (LashofGoodPosition.adjustment K hp q (h.eval (q.1,x))))
```

No new assumptions, source edits, duplicate proof or automatic retry is authorized by this diagnostic. Supply exact immutable paths/hashes and a bounded next action. This does not substitute for the existing opposite-engineer review and kernel gates.
