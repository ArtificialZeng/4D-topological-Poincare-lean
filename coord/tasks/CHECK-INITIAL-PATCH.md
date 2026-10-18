# CHECK-INITIAL-PATCH

Owner: Codex. Read-only diagnostic; no mathematical acceptance.

Parent: PRE-CX001-INITIAL-PATCH

Read the exact InitialCollarPatch theorem and existing non-author initial_patch018 review/root records; identify whether any mathematical premise or complete native gate is missing. Distinguish real existing non-author evidence from author reproduction. Do not re-prove or change the theorem. Return exact source/receipt paths and hashes and the minimum sound next acceptance action. No edits, no acceptance or milestone.

Exact parent statement:
```lean
theorem exists_initial_collar_patch {Q : Type*} [TopologicalSpace Q] (k : ℕ)
    (W : TopologicalSpace.Opens Euclidean4) (hW : W ≤ collar)
    (hclW : closure (D₂ : Set Euclidean4) ⊆ W)
    (f : RegularFamily (Cube k) M₁ Q) (τ : collar → Q) (hτ : IsLocalHomeomorph τ)
    (h : C(((Cube k × unitInterval) × W), Euclidean4))
    (hinj : ∀ u, Injective (fun x : W => h (u,x)))
    (hland : ∀ u (x : W), h (u,x) ∈ collar)
    (hzero : ∀ x : W, h ((0,0),x) = x.val)
    (hfactor : ∀ p (x : W) (hx : x.val ∈ M₁),
      f.eval (p,⟨x.val,hx⟩) = τ ⟨h ((p,0),x),hland (p,0) x⟩)
    (K : Set collar) (hK : IsCompact K) :
    ∃ ε : unitInterval, (0 : ℝ) < ε ∧ (ε : ℝ) ≤ 1 ∧
      ∃ N : TopologicalSpace.Opens Euclidean4, attaching ⊆ N ∧
        ∃ hNM : N ≤ M₁, ∃ hNW : N ≤ W,
          (∀ x : N, 13 / 16 < |x.val 0|) ∧
          ∃ F : RegularFamily (Cube k × unitInterval) M₁ Q,
            ∃ H : (Cube k × collar) ≃ₜ (Cube k × collar),
              (∀ z, (H z).1 = z.1) ∧
              ∃ hnew : RegularFamily (Cube k) innerAnnulus collar,
                (∀ p (x : innerAnnulus), hnew.eval (p,x) =
                  (H (p,⟨x.val,innerAnnulus_subset_collar x.property⟩)).2) ∧
                (∀ p (x : M₁), F.eval ((p,0),x) = f.eval (p,x)) ∧
                (∀ p (x : innerAnnulus),
                  F.eval ((p,1),⟨x.val,x.property.2⟩) = τ (hnew.eval (p,x))) ∧
                (∀ p t (x : N), F.eval ((p,t),⟨x.val,hNM x.property⟩) =
                  τ ⟨h ((p,ε*t),⟨x.val,hNW x.property⟩),
                    hland (p,ε*t) ⟨x.val,hNW x.property⟩⟩) ∧
                (∀ p (x : N), (H (p,⟨x.val,hW (hNW x.property)⟩)).2 =
                  ⟨h ((p,ε),⟨x.val,hNW x.property⟩),
                    hland (p,ε) ⟨x.val,hNW x.property⟩⟩) ∧
                (∀ p (x : collar), |x.val 0| = 3 / 4 →
                  ‖transverse x.val‖ ≤ 5 / 4 → (H (p,x)).2 ∉ K)
```

No new assumptions, source edits, duplicate proof or automatic retry is authorized by this diagnostic. Supply exact immutable paths/hashes and a bounded next action. This does not substitute for the existing opposite-engineer review and kernel gates.
