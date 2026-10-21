# Arbitrary original finite-cap family extension — PASS

`Poincare4D.ActualCapFamilyExtension.extendFamily` constructs one self-homeomorphism of the **same original** `CompactHandle n`, for arbitrary original signs, dependent per-port counts `m k`, and arbitrary whole-child self-homeomorphisms `h k`. Its only relative hypotheses are `∀ k, FixesOuter (h k)`: each given homeomorphism fixes its entire original attaching solid torus, including the closed normal disk and rim.

A small direct lookup of the old `ActualFiniteFramedAssembly` and `ActualWholeFiniteFramedHandle` modules found only prescribed simultaneous coface/boundary comparison and whole-handle extension. Those theorems do not quantify over arbitrary relative whole-child families. This new result therefore fills the requested simultaneous-family step.

## Construction and consumer laws

`familyChildrenAction` acts by the existing original `zeroChildAction (m k) (h k)` at every original Sigma component. It constructs both inverse and continuity fields on the entire original child spaces. `familyChildrenAction_mark` consumes the frozen single-cap full-trace theorem at every k; there is no new seam assumption. `filledFamilyExtension` directly invokes the original `adjunctionHomeomorph` with the same original corrected child mark and attaching map, trace identity and parent identity. `extendFamily` conjugates by the same original `finitePair sign`.

The mathematical terminals are:

| Declaration | Proved behavior |
|---|---|
| `extendFamily_cap` | Simultaneously for every original k and **every whole-child point**, `E (cap sign k (m k) x) = cap sign k (m k) (h k x)` |
| `extendFamily_block` | Entire original parent kinky block fixed pointwise |
| `extendFamily_outer` | Entire original parent attaching solid torus fixed pointwise |
| `extendFamily_outside` | Every point outside the union of all original cap ranges fixed |
| `extendFamily_symm` | The true inverse equals the same family construction using every `(h k).symm` |
| `homeomorph_ext` | Two original parent homeomorphisms agreeing on the entire original block and each entire original cap are equal, by the existing original cover |
| `extendFamily_trans` | Composition of the parent extensions equals extension of the actual pointwise child compositions; `h.trans g` applies h first and then g |
| `extendFamily_refl` | Identity child family gives identity parent |
| `extendFamily_zero` | Every empty original `Fin 0` family gives identity parent, derived from the actual original cover |
| `extendFamily_range` | Every original whole cap range is invariant |
| `extendCap_commute` | At distinct original ports, the frozen single-cap ambient actions commute; counts m and q may differ |

The commutation theorem uses the existing single-cap whole-child, other-port and outside-support formulas. It gives an actual two-port transposition law. This scope does not add or claim a separate finite-list fold/`List.Perm` API. Every child count may be zero. No free real or interior child coordinate is projected away.

## Verification

Official Lean 4.35.0 compiled the core family module successfully on attempt 001. After adding cap-range invariance and the actual two-port commutation theorem, final attempt **003** passed with an empty log. Attempt 002 contained one redundant rewrite in the optional commutation proof; its snapshot/log is preserved and is not a mathematical counterexample.

The sole assembled **Audit-001** passed **ALL25** owned declarations, including generated/internal declarations, with only `propext`, `Classical.choice`, `Quot.sound`. It rejects every owned axiom/unsafe/partial/implementedBy declaration, prints twenty terminal types and fourteen explicit terminal axiom inventories. No dependency was rebuilt or gate replayed.

A bounded author source/type semantics check passed: dependent port counts and homeomorphisms retained; only full-outer hypotheses; original quotient legs; actual inverses/continuities; full original cover; precise composition direction; original support-based commutation; truthful empty-family identity. A separate independent peer/human expert check was **not** performed for this new scope; the existing peer remained on root's unrelated native audit. This is not an integration L2 or human expert certificate.

The sole direct imported module is frozen `ActualCapRelativeExtension` at **7b91b99448632907241bfd272ba0c14aa4e9a8bb**. `direct-imports.json` records its exact source and first resolved existing object; the original transitive source bindings remain in that fixed predecessor package. No recursive source/object census was performed.

## Exact remaining boundary

This is a consumer-ready simultaneous local ambient extension for original full-four-dimensional finite-tree assembly by depth and carrier seam charts. Unlike a theorem merely wrapping an assumed extension, the map, inverse, both continuities and whole-child formulas are constructed using the original closed adjunction.

The actual tree-depth induction, ancestor stage identities, transfer of the old prototype shrinking theorem, recognition of a preexisting standard four-dimensional model, infinite conjugacy/ambient limit, shrinking, CH and DET remain outside this result. WholeG, original caps, parent topology, Claude/native/DS mathematics and all old sources are unchanged. Root owns Git.
