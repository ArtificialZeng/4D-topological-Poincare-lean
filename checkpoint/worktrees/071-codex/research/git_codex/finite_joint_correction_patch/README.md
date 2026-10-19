# Finite joint correction patch

Task CX-FINITE-JOINT-CORRECTION-PATCH. Author Codex. This is the finite assembly consumer of root's `actual_end_rounding_finite_patch`, not a replacement for its geometric producers.

The model with corners `I`, original charted space `X`, and actual global scalar functions are unchanged throughout. `patch g C (x,s) = g x + sum_i C_i(x,s)` uses exactly the supplied finite corrections, with no extra cutoff. The index type is Fintype (including the empty case); no parameter compactness assumption is used.

## Proved interfaces

`joint_contMDiff_of_spatial_support` uses the existing Mathlib `contMDiff_of_tsupport`: a joint function smooth on V times R and zero outside a closed spatial K contained in V is globally jointly smooth. `joint_contMDiff_of_compact_spatial_support` obtains closedness from compactness on a T2 space. `joint_tsupport_subset` gives the actual product support containment.

`contMDiff_patch_of_compact_spatial_support` consumes the given original smooth baseline g and each actual local correction's open V, compact K, local joint smoothness and uniform vanishing. Existing Mathlib finite-sum smoothness supplies the last step. `patch_at_one` restores the same original g when all corrections vanish at one. `patch_eq_baseline_off_union` and `patch_correction_tsupport_subset` preserve exact off-support equality. At every fixed parameter the total correction has compact support; joint compact support on X times R is neither needed nor asserted.

`patch_eventually_selected_uniform` provides a single spatial neighborhood on which the patch equals g+C_i for **every** real parameter, whenever the center avoids all other closed supports. `patch_eventually_selected_of_pairwise` obtains this from pairwise disjoint K and x in K_i, including boundary points of K_i. `exists_open_selected_neighborhood` presents the same result as an actual open set. No claim is made for every point of arbitrary V_i; pairwise disjoint K_i alone would not justify it.

`patch_mfderiv_eq_selected`, `patch_noncritical_of_selected`, and `patch_noncritical_on_disjoint_support` transfer the actual original-model differential/noncriticality. `patch_mfderiv_eq_baseline` and `patch_noncritical_off_support` do the complementary off-support step. No differentiability premise is silently inserted into the germ-equality argument; eventual equality itself determines the manifold differential.

## Actual HC consumption and remaining work

Root must construct C_i and K_i inside the relative interiors of the original bottom/top half-boxes, prove the original B/T.value compatibility near those compact kernels, and supply pairwise separation and each local profile's actual regularity. This packet supplies none of those facts as conclusions. It then consumes them without changing the native Icc atlas. It imposes no matching of g with the local product formula throughout a larger unrelated chart neighborhood, and no entire-old-lower pointwise fixing.

The proof does not yield an HC product or the final Poincare statement by itself. No actual geometry is re-credited to this finite-sum layer.

## Verification

`python3 compile.py SpatialSupportExtension FiniteJointPatch FinitePatchLocality Audit`

All final own sources compiled with official Lean 4.35.0, zero warnings. Audit checks all 22 owned declarations and finds only propext, Classical.choice, Quot.sound. Exact final source hashes and successful logs are in verification.json. Old producer objects were reused without recompiling them. This is author validation; no independent milestone acceptance is asserted.
