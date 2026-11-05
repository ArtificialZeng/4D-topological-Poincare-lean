# Actual real-two complex open-domain inverse — complete

The unchanged frozen `complexTwoOpenInverseTarget` is supplied. For arbitrary `F : ℂ→ℂ`, open `V`, arbitrary `x∈V`, real `ContDiffOn ℝ ∞ F V` and invertible actual real derivative `fderiv ℝ F x`, it produces

```lean
∃ P : PartialDiffeomorph IPlane IPlane ℂ ℂ ∞,
  x∈P.source ∧ P.source⊆V ∧ (∀ z,P z=F z)
```

The public direct consumer is:

```lean
import ComplexTwoOpenInverseMain
Poincare4D.ActualComplexTwoOpenInverse.actual_complex_two_open_inverse
  : Poincare4D.ActualComplexTwoOpenInverse.complexTwoOpenInverseTarget
```

`actual_complex_two_open_inverse_literal` writes the entire frozen raw interface and full output. `IPlane` is the actual existing `Poincare4D.ManifoldRelativeImmersion.IPlane := 𝓘(ℝ,ℂ)`, not the ambient ℂ×ℂ model. `PartialDiffeomorph` structurally supplies open source and target, both genuine inverse identities on those domains, forward smoothness on the whole source and inverse smoothness on the whole target. No successful inverse, chosen chart or smooth inverse is a caller premise. The real derivative permits general real-smooth complex-plane functions; no complex-analytic hypothesis is introduced.

## Actual proof

The proof adapts the preserved earlier project template while using the already loaded genuine mathlib normed inverse theorem directly in ℂ at arbitrary x.

1. Actual open-domain smoothness gives `ContDiffAt ℝ ∞ F x` and the actual derivative at x. The invertibility input supplies its real continuous linear equivalence A.
2. Continuity of the actual derivative and the real open neighborhood of invertible continuous linear maps provide an open U about x where every derivative is actually invertible.
3. The genuine `ContDiffAt.toOpenPartialHomeomorph` yields E with forward function F and x in its source. Restricting to `V∩U` gives R with x in R.source and R.source⊆V.
4. Forward smoothness is the restriction of the original hF. For EVERY z in R.target, `R.map_target` puts R.symm z in R.source⊆V∩U. The actual derivative B there and actual smoothness of F there allow `R.contDiffAt_symm`. Thus inverse smoothness is proved throughout the open target, not merely at F(x).
5. R is assembled into the actual `PartialDiffeomorph IPlane IPlane ℂ ℂ ∞`. Its underlying forward function is F globally, so the full point formula is reflexive. Source containment is explicitly returned.

The existing Ambient4D-only `SmoothInverse.smooth_inverse_on_open` at 0 is not instantiated, changed or shadowed. The final actual dependency closure explicitly rejects a reference to `Poincare4D.ActualDoublePointNormalForm.smooth_inverse_on_open`. Its original source and first object remain pinned as template context only. No new provider is appended and no inverse-function mathematics is reproved.

## Official validation and source binding

Three mathematical modules and one strict gate are accepted; all are actual exit0 with zero warnings and standard axioms only.

| Module | Actual selected receipt | Source SHA-256 |
|---|---|---|
| `ComplexTwoOpenInverseTarget` | `ComplexTwoOpenInverseTarget-001` | `3111b6e29e1ace9589890aa35aa0c32fb1075e9538291bfdecacbb453c875e7c` |
| `ComplexTwoOpenInverseCore` | `ComplexTwoOpenInverseCore-001` | `a7966ddea1a17bff82932ae15a30bf1b5472cd91919b865588077175ae170ba0` |
| `ComplexTwoOpenInverseMain` | `ComplexTwoOpenInverseMain-001` | `b7f64c1529246752660c108d8f649dd24b65b3de0e5272b0a6f0506f96a0aedb` |
| `AuditComplexTwoOpenInverse` | `AuditComplexTwoOpenInverse-001` | `2002c154d54ff681bef97fa6628eb5ae3baec5ee78f904e125331d1576c751c3` |

Main001 source `b7f64c1529246752660c108d8f649dd24b65b3de0e5272b0a6f0506f96a0aedb`, object `0664fc2df5577d15e18c2d1a32af966127e0db31bd9795da33b800176aa593e0`, receipt SHA `7f77b4133cefca3fcca37d3ecfc0222ad550d1fce641a3dbafe227a8339e87d4`. Final gate source `2002c154d54ff681bef97fa6628eb5ae3baec5ee78f904e125331d1576c751c3`, object `ab766939a0e1fec5a2a865ce5ef44812088d2efe8264764fe0d788b25c8e5a05`, receipt SHA `7e8466a444c64767209e1dfd5c019ea7751fee9da12985b6fa92f45136e0b2a3`.

The gate checks ALL 5 owned declarations (0 private, 0 generated), actual closure 29348, 9 actual suppliers, one exact raw and one complete literal. Allowed axioms are precisely `propext`, `Classical.choice`, `Quot.sound`. Own axioms/unsafe/partial/implemented-by replacement are rejected. The whole closure rejects unsafe/partial/nonstandard axioms and mathematical implemented-by replacement, permitting only the five named inherited core runtime entries with actual mappings logged. Normed inverse/source-membership/restriction/whole-target inverse-smoothness/linear-equivalence-neighborhood/derivative-continuity suppliers are actual closure members, as are the actual IPlane and PartialDiffeomorph definitions.

All 4 actual official compiler calls passed: 0 failures, 0 watchdog hits and 0 heartbeat-limited attempts. No attempt or counter is reset. No sorry/admit/new axiom/unsafe substitute/hidden inverse-success hypothesis is used.

`environment/verify_source_bindings.py` passes. `VERIFICATION.json` SHA `b78b54646cc0110c637906fe01c9e4ec18376b0ae11c78dcf9e511b271424674`; binder SHA `48f16957ae61536bf43dc2e0654fa3fd5306098c7138df962c1855aabc26afd8`. It binds exact current sources/objects and all successful receipt/log/snapshot/environment/driver data, compares the complete literal to the frozen raw modulo whitespace only, verifies arbitrary x/real ℂ/source⊆V/global F/all-target proof hooks, and pins the true inverse/model providers. The IPlane primary source and actual first object match the preserved successful `ManifoldRelativeTarget-003` source/object receipt. Current primary library sources and actual inherited first objects are independently pinned; no fresh library rebuild or undocumented historical source/object identity is claimed. This is author compilation/computational source validation, not independent mathematical review.

## Immutable parent and scope boundary

Root froze exact raw source `3111b6e29e1ace9589890aa35aa0c32fb1075e9538291bfdecacbb453c875e7c` at proof `d15b8906af5d51eeee07f575d60bc57bc4d078cc` / source `509726c4901133be10618c792cf5aff5396f430a`. Raw bytes and object remain unchanged. The initial checkpoint and later exact freeze ACK are both retained.

Root-created environment is exact own2 + the ENTIRE pinned `actual_original_protected_field_euler` parent: 1293 parent paths, 1295 total. Parent environment SHA `ced72375aa2e783982ebf91b82715ec4e61829ec7aa5d01e46f47e3915ee42c1`; own environment SHA `41c4e74ffabb9c7026b388a7f5a65ddbb0b05bc0b772c2f1b1a64cf98bf247e8`. Official driver `cc8227c4866850cc34fb638246c831ed4f67434ffff170114c96ed60c1aca557` remains unchanged, preserving Lean4.35 / 240 s / 8-GiB live-RSS fail-closed / 8M-heartbeat protections. No parent, environment, library/cache, provider, global alias, old SmoothInverse or other scope was changed. No Git, network or new model was used. Parent legacy NativeInteriorCharts alias metadata is retained as inherited context, not relabeled as a new source-bound build; no ancestor counts are merged.

Public math/audit sources and objects are fixed and this writer is released to Root. The direct SAME cap/g/G/Q mixed-hit continuation is a separate Root consumer. This leaf establishes no global ambient inverse, mixed-hit theorem or original topological theorem; the original full theorem remains unproved.
