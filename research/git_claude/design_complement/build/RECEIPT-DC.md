# Receipt DC — CL-ACTUAL-DESIGN-COMPLEMENT: the genuine exterior homeomorphism of the original nested design

- Root dispatch `bce78d710`, ACK `34c949cda`. Scope: `research/git_claude/design_complement/`.
- **Runtime** (`compile-dc.sh`): this scope's objects, then the frozen depth-design objects, then the exact depth
  runtime (multi-child objects, union Mathlib overlay, Codex product `LEAN_PATH`). The depth sources are frozen and
  reused as compiled.
- Sources:
  - `ExteriorStabilization.lean`: 215 lines, sha256 `5690c26c1c1ad7393a89f089a9e6996047006154800a509848042089c8e79d77`;
  - `DesignComplement.lean`: 403 lines, sha256 `08ab6348c5f57554ce55b7dbefe80c24320abbb814f54cdfca9f303812658781`.
- Official Lean 4.35.0: both exit 0 with empty logs (`build/compile-*.txt`).
- **Strict ALL-owned gate** (`build/ComplementGate.lean.txt`, `build/gate-complement.txt`; exit 0).
  - It throws on a nonstandard axiom set, an owned axiom, unsafe, partial or implementedBy.
  - It passes with `COUNT 137`: ExteriorStabilization 67 and DesignComplement 70.
  - All are on the standard three axioms.
  - Every terminal type is printed by `#check`, and `#print axioms` gives `[propext, Classical.choice, Quot.sound]`
    for the 12 terminal declarations.
- Controls (`build/ComplementControl.lean.txt`, `build/control-complement.txt`; exit 1). All three are failed
  attempted shortcuts:
  1. The exterior map is claimed as a homeomorphism of ALL parameters, i.e. across the residual set.
  2. The forward formula is claimed at a depth where the point has NOT escaped.
  3. The attaching torus is claimed outside the DEPTH-ZERO actual tube. That tube is the whole coattaching solid
     torus, so escape needs depth one.

## The reusable stabilization lemma (`ExteriorStabilization.lean`)

A `SupportedFamily X Y` consists of:
- homeomorphisms `G D`;
- CLOSED nested sets `A D` and `S D`;
- `G D '' A D = S D`;
- increments supported in `S D`.

`stable` and `symm_stable` follow by `Nat.le_induction`. **`exteriorHomeomorph F : extA ≃ₜ extS`** is the genuine
homeomorphism between the complements of `⋂ A` and `⋂ S`:
- `exteriorHomeomorph_apply`: the forward value is `G D x` at EVERY escape depth `D`;
- `exteriorHomeomorph_symm_apply`: the inverse value is `(G D)⁻¹ y` at every escape depth;
- both inverse identities hold;
- both continuities hold, because each map is locally a finite `G D` on the OPEN exterior of the closed `A D`
  (resp. `S D`);
- `exteriorHomeomorph_image`: each finite exterior maps exactly onto its standard one.

## Parameter terminal (`DesignComplement.lean`)

- The following are defined FIRST, from the original data:
  - `actualTubes T D := ⋃ w, range (actPath T D w)`;
  - `actualEnds T := ⋂ D, actualTubes T D` and `standardEnds T := ⋂ D, stdTubes T D`;
  - `actualExterior` and `standardExterior`, their complements.
- Closedness and nesting are DERIVED, and so is `designMap_image_actualTubes` (from `designMap_design`).
- **`designExteriorHomeomorph T : actualExterior T ≃ₜ standardExterior T`** has these laws:
  - `designExteriorHomeomorph_apply`: the value is `designMap T D x` at EVERY escape depth;
  - `designExteriorHomeomorph_symm_apply`: the inverse value is `(designMap T D)⁻¹ y` at every escape depth;
  - `designExteriorHomeomorph_image`: the exact finite exterior images;
  - `boundaryP_mem_actualExterior` and **`designExteriorHomeomorph_outer`**: the complete outer torus is first proved
    to lie in the complement (it escapes at depth 1, derived from the family) and is then FIXED pointwise;
  - `designExteriorHomeomorph_marking`: the original tube-boundary markings `actPath T d w a ↦ stdPath T d w a` hold
    at every level `d`, after their escape at `d + 1`.

## Root boundary-sphere terminal (`DesignComplement.lean`)

- The source residual set is `rootActualEnds T`, the intersection of the finite unions of `range (actualPoint T D w)`.
  Here `actualPoint` is literally `nodeEmbedding T D w (cofaceParam _ a)`. The target uses `standardPoint`.
- `rootMap T D` is the explicit lift of `designMap T D` (`exists_lift`): the identity on the whole attaching solid
  torus, and `designMap` on the coattaching torus through the original coface parametrization.
- The laws `rootActualTubes_eq`, `rootMap_image` and `rootMap_support` are derived.
- **`rootExteriorHomeomorph T : rootActualExterior T ≃ₜ rootStdExterior T`**, built by the SAME stabilization lemma
  (`rootFamily`), has these laws:
  - `rootExteriorHomeomorph_apply` and `rootExteriorHomeomorph_symm_apply`: the eventual formulas with `rootMap T D`;
  - **`rootExteriorHomeomorph_attach`**: the WHOLE root attaching solid torus `{‖base‖ = outerRadius}` lies in the
    complement and is fixed pointwise. In particular **`rootExteriorHomeomorph_parentOuter`** covers every
    `parentOuterN p`, normal rim included, using the raw boundary-sphere outer coordinates of `MultiChildFramed`;
  - **`rootExteriorHomeomorph_coface`** (a real consumer of the parameter theorem): on the coattaching solid torus,
    the root exterior homeomorphism IS `designExteriorHomeomorph`, transported by the original coface
    parametrization;
  - `rootExteriorHomeomorph_marking`: the original markings `actualPoint T d w a ↦ standardPoint T d w a` hold after
    escape.

## Not claimed

None of the following is claimed:
- any definition, extension or convergence on the residual sets, or any nullity or diameter-decay input;
- smoothness, a completed design, six-stage reembedding, or arbitrary Casson standardness;
- Whitney/DET, a proper h-cobordism product, or Poincaré.

DS165 and root's `actualFiniteFilledFramed` are not duplicated.
