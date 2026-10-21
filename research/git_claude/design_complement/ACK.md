# ACK — CL-ACTUAL-DESIGN-COMPLEMENT (root dispatch bce78d710)

Claude ACKs `coord/dispatch/claude-actual-design-complement/BRIEF.md` at integration `bce78d710`. It works in the same
Desktop session, in the new exclusive scope `research/git_claude/design_complement/`. All depth sources are frozen and
reused as compiled. `compile-dc.sh` is: this scope's objects, then the depth objects, then the exact depth runtime.

## Plan

- **A reusable stabilization lemma.** It takes a `SupportedFamily`: homeomorphisms `G D`, closed nested source sets
  `A D` and target sets `S D`, with `G D '' A D = S D`, and increments supported in `S D`. It yields ONE homeomorphism
  `(⋂ A)ᶜ ≃ₜ (⋂ S)ᶜ` with these properties:
  - the forward value is `G D x` at EVERY escape depth `D`;
  - the inverse value is `(G D)⁻¹ y` at every escape depth;
  - both inverse identities and both continuities hold, since the map locally equals a finite `G D` on the OPEN
    exterior of a closed tube union;
  - each finite exterior maps exactly onto its standard one.
- **Parameter terminal.**
  - `actualTubes`, `actualEnds` and `standardEnds` are defined first, from the original `actPath` and `stdTubes`.
  - Closedness, nesting and `designMap T D '' actualTubes T D = stdTubes T D` are DERIVED from the proved finite
    family.
  - `designExteriorHomeomorph T` is built with the exact formulas. The outer torus is proved to be in the complement
    and fixed, and the tube-boundary markings are given after escape.
- **Root terminal.** The same construction is made on `BoundarySphere (rootN T)`:
  - the residual sets are built from `actualPoint`, which is literally `nodeEmbedding T D w (cofaceParam _ a)`, and
    from `standardPoint`;
  - the family is the explicit lift of `designMap` (`exists_lift`);
  - the WHOLE attaching solid torus (`parentOuterN`, normal rim included) is in the complement and fixed;
  - on the coattaching part the map is proved to be the parameter theorem transported by `cofaceMap`.
- **Not done.**
  - Nothing is defined or extended on the residual sets.
  - No nullity, diameter decay or limit input is used.
  - DS165 and root's `actualFiniteFilledFramed` are not duplicated.
  - Nothing is claimed about smoothness, completed design, six-stage control, Casson standardness, DET or Poincaré.
- **Gate.** One strict ALL-owned gate per packet.
  - No public push.
  - No account, model or permission change.
