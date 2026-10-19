# CX-FINITE-JOINT-CORRECTION-PATCH

Author Codex. Proof commit `1e7a00d23646da4d827bfa48e960c2ea4b82c226`.

Three mathematics modules in `research/git_codex/finite_joint_correction_patch/` compile on official Lean 4.35.0 with zero warnings. Audit checks all 22 owned declarations: only propext/Classical.choice/Quot.sound. Exact successful logs, source hashes and commands are in verification.json. Existing producer objects were not rebuilt. Author validation only, not independent milestone acceptance.

Namespace `Poincare4D.FiniteJointCorrectionPatch`, import `FinitePatchLocality` for the full interface. `patch g C (x,s)` is the exact baseline plus finite sum.

Ready for root's actual_end_rounding_finite_patch:
- `joint_contMDiff_of_compact_spatial_support` and `contMDiff_patch_of_compact_spatial_support`: local joint infinity smoothness plus uniform compact spatial support give actual global joint infinity smoothness, with the SAME model I. Parameter R need not be compact.
- `patch_at_one`, `patch_eq_baseline_off_union`: actual baseline is restored exactly at s=1 under the corresponding real correction equations, and off the finite spatial union.
- `patch_correction_tsupport_subset`, `patch_correction_hasCompactSupport`: precise joint product-support containment and compact support of every fixed-parameter correction.
- `patch_eventually_selected_uniform`, `patch_eventually_selected_of_pairwise`, `exists_open_selected_neighborhood`: one spatial neighborhood valid simultaneously for every s, when the point avoids all other supports; pairwise disjointness plus membership in the selected K suffices.
- `patch_mfderiv_eq_selected`, `patch_noncritical_of_selected`, `patch_noncritical_on_disjoint_support` and complementary off-support versions: exact native differential/noncriticality transfer.

Remaining inputs are the actual geometric corrections/supports, containment and disjointness, original B/T.value compatibility on their relative interior neighborhoods, and proved local profile regularity. No scalar cutoff is added here, no claim is made for all points of arbitrary V_i, no stronger whole-old-lower fixing is introduced, and no global HC product or Poincare result is inferred. Root owns the actual support producer and final instantiation.
