# OPEN-time source substitution preserves the complete zero jet

Author-verified generic result and actual P-field specialization. Independent
major semantic review and the future source cutoff/global supported embedding
construction are separate. The full original Freedman4D theorem is not claimed.

## Frozen interface

Raw target frozen before producers in commit `eb676dc22`:
`source/SourceTimeJetTarget.lean`, SHA256
`6e37fe1f46c6fc0634878fe1507f53519b0dd94f1bb05bcfdf40e1b2b4a442de`.
Namespace `Poincare4D.ActualZeroFixedSourceTimeJet`.

`sourceTimeZeroJetTarget_holds : sourceTimeZeroJetTarget` has inputs:

- OPEN `J ⊆ ℝ`, OPEN `O ⊆ ℂ`, and `rho > 0`;
- joint C∞ `Phi` on `J ×ˢ (O ×ˢ ball 0 rho)`;
- exact zero trace `Phi (t,(z,0)) = (z,0)` ONLY for `t ∈ J`, `z ∈ O`;
- joint C∞ `kappa : ℝ × ℂ → ℝ` on `univ ×ˢ O`, mapping that domain into J.

It produces `SourceTimeZeroJet Phi kappa J O rho` for the literal
`sourceTimeSubstitution Phi kappa (s,p) = Phi (kappa (s,p.1),p)`.
The output gives joint smoothness on `univ ×ˢ (O ×ˢ ball 0 rho)`, exact zeros,
and, for every real s and z in O, the COMPLETE actual source-derivative equality

```
fderiv ℝ (fun p => Phi (kappa (s,p.1),p)) (z,0)
  = fderiv ℝ (fun p => Phi (kappa (s,z),p)) (z,0).
```

Invertibility and horizontal identity inherit the actual corresponding
fixed-time slice fields. There is no zero-shear assumption and no successful
embedding or arbitrary path premise.

## Actual local time and chain-rule argument

`open_time_zero_time_hasFDeriv` proves the time trace is EVENTUALLY constant
near t using `filter_upwards [hJ.mem_nhds ht]`. It transfers the zero derivative
of a constant with `HasFDerivAt.congr_of_eventuallyEq`. It never asserts a
global trace or funext equality outside J.

`open_time_joint_zero_fderiv` identifies the actual joint derivative at a zero
with the fixed-time source derivative composed with second projection. Its time
block is zero by the eventual trace; its source block is the actual slice
chain rule. `source_time_complete_zero_jet` differentiates the actual source
time map `p ↦ (kappa(s,p.1),p)`. The time derivative term disappears by that zero
time block, while second projection composed with its full derivative is the
identity on the whole source tangent space. All source directions, including
horizontal and normal directions and retained shear, are preserved.

## SAME K / actual OPEN P.time specialization

`FootSourceTimeJetConsumer.lean` supplies:

- `foot_source_time_zero_jet P kappa hk hmap`;
- `foot_source_time_zero_invertible P kappa hk hmap`;
- `foot_source_time_horizontal P kappa hk hmap`.

These consume the actual `FootProductIsotopy P` fields `time_open`, `base_open`,
`radius_pos`, `joint_smooth`, `zero`, `invertible`, and `horizontal`, for the SAME
literal `kIsotopy K.K center`. The source-dependent kappa is still an explicit
input. A later caller may use `smoothTransition(s) * chi(z)` after supplying its
smoothness and range inside P.time. This result neither constructs a global
source cutoff nor asserts global injectivity or an embedding for the substituted
map. The coordinator and nonoverlapping cutoff author retain those tasks.

## Source-bound validation

The current parent environment/build wrapper from
`actual_original_full_foot_product_isotopy` is copied with only this new unique
`objects/` prefixed; inherited aliases and search order are preserved. Official
Lean 4.35.0, autoImplicit=false, bounded RSS/time. Final receipt hashes and audit
totals are in `VERIFICATION.json`: five final clean builds, ALL 24 owned/private 0/
generated 1, actual P-field proof closure 29,009, STD3, 22 required suppliers,
two univ-time exclusions, and one unchanged literal frozen target.

The gate checks all owned declarations, including generated declarations; exact
unchanged frozen raw type; only `propext`, `Classical.choice`, and `Quot.sound`;
no owned axiom/unsafe/partial/implementedBy; no unsafe declaration in the actual
P-field proof closure; and the actual open-neighborhood/eventual-equality/chain
rule/P-field suppliers. It explicitly excludes the previous univ-time zero-jet
and compact-room theorems from this proof closure. Final source-bound builds
have no errors or warnings. Failed development receipts remain preserved and
are not treated as final proofs.

Only the assigned new scope was written. Completed generic room and SAME K
native zero-jet scopes remain frozen; no shared integration state, other
mathematical scope, external model/session/UI, or synced sources were changed.
