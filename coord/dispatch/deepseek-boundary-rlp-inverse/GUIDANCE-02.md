# DS031 second bounded continuation: a concrete two-copy simplicial set

The actual section 051a1150 is useful and resolves the first reported obstruction. Preserve it. Finish the endpoint mono/cylinder now; do not rewrite the section or repeat old audits.

If categorical coproduct representation is the sole obstacle, avoid it: define a concrete simplicial set `TwoCopies X` with objects `X.obj n ⊕ X.obj n`, maps `Sum.map (X.map f) (X.map f)`, and functor laws by cases. Define `left` and `right` inclusions using Sum.inl/inr. Define `j : TwoCopies X ⟶ X ⊗ Δ[1]` degreewise by the actual SSet.ι₀ on inl and SSet.ι₁ on inr; naturality is endpoint naturality in each case. Prove Mono via degreewise injectivity: equal-side cases follow by first coordinate; opposite cases are impossible by evaluating the second coordinate at 0. Exact pinned helpers in Monoidal.lean:189–214 are `SSet.ι₀_app_fst`, `SSet.ι₁_app_fst`, `SSet.ι₀_app_snd_apply`, `SSet.ι₁_app_snd_apply` (last two give 0 and 1). No universal property or isomorphism to categorical coproduct is needed because hf lifts against EVERY mono.

Define the top `TwoCopies X ⟶ X` by f≫r on inl, identity on inr. Bottom cylinder map is fst≫f. Check the square by cases using r≫f=id. The actual lift's composites with left/right are the required homotopy endpoints. Rel field for empty relative subcomplex is False.elim as in existing homotopies. This route closes the exact contract and introduces no mathematical premise.

One ordinary continuation, up to eight new compiles; preserve configured Goal limit, no duplicate writer or all-owned census. If exact API fails, keep literal goal/error and new source snapshot. Separate proof and handoff commits, terminal transitive axioms only.
