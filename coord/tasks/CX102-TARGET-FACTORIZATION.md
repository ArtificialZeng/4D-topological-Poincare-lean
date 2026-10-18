# CX102-TARGET-FACTORIZATION

Owner: Codex. Exact scope: arbitrary Hausdorff target, unchanged actual source-ambient factorization for a four-dimensional normed real source, plus compact-parameter finite cover of those actual fixed charts. This is an independent producer for genuine index2/3 handle assembly, not a proof of B/S2. Mathematical reference: Lashof, Aarhus1970 printed pp313–314 case2 local factorization; existing actual nearby regular immersion theorem and accepted local source-ambient extension.

Implement in new namespace LashofGenericRegularAmbient, preserving existing RegularFamily, g and physical source. Exact first theorem:

```lean
variable {P E Q : Type*} [TopologicalSpace P] [T2Space P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E] [TopologicalSpace Q] [T2Space Q]
theorem exists_local_regular_ambient_factorization
    (h4 : Module.finrank ℝ E = 4) (U : TopologicalSpace.Opens E)
    (g : LashofHandleContract.RegularFamily P U Q) (p₀ : P)
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) :
    ∃ V : TopologicalSpace.Opens P, ∃ hp₀ : p₀ ∈ V,
      ∃ S : Set U, IsCompact S ∧
        ∃ R : V → U ≃ₜ U,
          Continuous (fun z : V × U => R z.1 z.2) ∧
          Continuous (fun z : V × U => (R z.1).symm z.2) ∧
          R ⟨p₀, hp₀⟩ = Homeomorph.refl U ∧
          (∀ p (x : U), x ∉ S → R p x = x ∧ (R p).symm x = x) ∧
          ∃ N : TopologicalSpace.Opens E, C ⊆ N ∧
            ∃ hNU : (N : Set E) ⊆ U,
              ∀ (p : V) (x : N),
                g.eval (p₀, R p ⟨x.val, hNU x.property⟩) =
                  g.eval (p.val, ⟨x.val, hNU x.property⟩)
```

Use the source-preserving actual proof in research/terminal_codex_wave_20261018/parametric_compactification/resume-017/LocalRegularAmbientFactorization.lean: target E is unnecessary for its nearby inverse-branch factorization. The newly defined FixedChart (g : RegularFamily P U Q) C must contain precisely the existential output, actual center, whole original U self-homeomorphisms and compact support; do not put the requested theorem in an input record. Prove exists_centered_chart, then [CompactSpace P] finite fixed cover with finite s:Finset P, c:s→FixedChart g C, same center and actual coverage of P. The fixed C and original g precede any later front or germ. This is generic in source E, open U and target Q; do NOT add a physical collar/window input or an injectivity premise for g. Finite cover pattern is in exact tracked producer commit2d8abc9b1c63e889fbca6ce9317aebfaa63825f7 research/git_codex/finite_fixed_factorization_cover/FiniteFixedFactorizationCover.lean, only first100lines. Cite reuse, avoid recopying p1 geometry.

Nonvacuity: specialize Q=E, U=univ, g original inclusion, nonempty C={0}, P=unitInterval or Unit. Include a compiled specialization/signature witness without sorry; do not mistake it for the general proof. This change is target generality required by full B, not the missing physical p2 geometry itself.

Write only research/git_codex/generic_regular_factorization/, coord/milestones/CX102-TARGET-FACTORIZATION/, coord/handoffs/CX102-TARGET-FACTORIZATION/. No existing math/core files. Keep two mathematical source basenames GenericLocalRegularFactorization and GenericFiniteFactorizationCover; any committed audit reader must be uniquely named and included in ordered_sources. No GUI, external model, public push or other worktree modification.

Actual official435 fresh source build, all-owned/private/generated/std3/safety audit mandatory. Reuse read-only baseline environment from /Users/zeng/Lean4D-worktrees/codex/research/git_codex/finite_fixed_factorization_cover/evidence/environment.json; remove its old target prefix and the old LocalRegularAmbientFactorization prefix if no longer directly imported; derive minimal accepted closure from actual imports. Direct prior accepted receipts in original legacy research/parallel_codex/local_regular_ambient_factorization_review/root-acceptance.json and its PREREQUISITES.json. The generic theorem must use the real NearbyRegularImmersion and LocalAmbientExtensionInOpen producers, not call the old restricted theorem with an invented target embedding. Fresh actual loader/source/object SHA locks; accurately disclose inherited proof acceptance. tools/lean_check.py author gate plus provenance locking, compact frozen receipt, clean scoped proof commit then handoff with SHA. No second mathematical acceptance inferred from author PASS.

Status: READY. Dependencies: existing root-accepted source producers, provenance must be rechecked. Git SHA, compilation and audit: pending. Next: p2 actual local stage consumer after reciprocal review.
