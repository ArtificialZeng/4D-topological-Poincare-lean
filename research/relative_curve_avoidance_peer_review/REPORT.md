# Independent review: RelativeCurveAvoidance

Reviewer: `cell_stretching`, 2026-10-17. **FINAL PASS**.

Reviewed frozen complete source `research/whitney_filling_position/RelativeCurveAvoidance.lean` (58 lines), SHA `e997e908d0ce1892df522e69176aa9ec5e5b9488d65855501e7f36011d1a30b7`. There is one public theorem, `Poincare4D.CoreReembedding.RelativeCurveAvoidance.exists_relative_avoiding_curves`, and no private declarations. The entire proof and the direct used `CountableImageAvoidance` / `DoubleCutoffPerturbation` interfaces were read. No mathematical defect or hidden desired-output hypothesis was found.

## Kernel and evidence

Independent fresh complete-source 4.35 compilation: exit 0, empty diagnostics. The sole public axiom query: exit 0, only `propext`, `Classical.choice`, `Quot.sound`. The author's `RelativeCurveAvoidance.olean` was excluded; the new object is under `evidence/objects`. Nine explicit source/object/config/checker hashes were unchanged. Forbidden proof tokens: none. Actual session 96387 completed with exit 0.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, full source/query logs, before/after hashes, exact command and environment. Reproduce with `python3 research/relative_curve_avoidance_peer_review/verify.py`. Scope is explicitly a fresh own-source review using cached prior direct dependencies, not a claim to rebuild the complete old geometry import closure.

## Mathematical contract checked

The inputs are a globally smooth filling δ, a compact core K inside an open allowed modification set W, W⊆S, immersion of δ on S, a **countable** family of whole globally differentiable curves γᵢ:ℝ→ℂ×ℂ, and ε>0. S need not be compact or convex. No initial curve avoidance or already-good final translation is assumed.

1. Lines 27–33 construct a genuine smooth cutoff ρ with compact topological support inside W and an actual germ plateau ρ=1 near all K. The existing uniform two-cutoff theorem, specialized to (ρ,0), supplies a positive parameter bound preserving immersion on all S, global C0/C1 error, and all germs off the support.
2. Lines 34–40 use the literal maps `(z,t)↦δ z−γᵢ t`, not parameterized local subarcs. The source is ℂ×ℝ of real dimension 3; the target Ambient=ℂ×ℂ has real dimension 4. Differentiability follows on the **whole source** from the stated global differentiability inputs. The actual countable lower-dimensional image avoidance theorem gives one sufficiently small v missing the range of every one of these maps. There is no improper use of equal-dimensional regular-value reasoning or replacement of whole curves by a compact sampling.
3. Lines 43–53 set g=δ−ρv. For z∈K the plateau makes g z=δ z−v. A purported equality g z=γᵢ t implies δ z−γᵢ t=v, contradicting the actual selected avoidance. This proves avoidance for every real t and every family index, not just a germ or finite interval.
4. Lines 54–56 retain the entire old map germ outside C=tsupportρ. Compactness and C⊆W come from the constructed cutoff. The proof preserves the original map on protected boundary neighborhoods whenever those neighborhoods miss C; it does not silently move protected points.

The conclusion only avoids these curves on K. It does not assert curve avoidance on all S or outside K, produce a Whitney boundary collar, identify a particular boundary as an already supplied countable curve family, or discharge the original initial-filling existence obligation. Those downstream geometric identifications remain separate actual consumers. No frozen source or original environment was modified.
