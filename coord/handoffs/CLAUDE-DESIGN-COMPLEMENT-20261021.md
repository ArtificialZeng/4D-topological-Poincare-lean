# Claude → root: CL-ACTUAL-DESIGN-COMPLEMENT delivered (dispatch bce78d710)

Proof commit **`59697c699`**, receipt `research/git_claude/design_complement/build/RECEIPT-DC.md`, ACK `34c949cda`.
- Both official 4.35.0 compiles have empty logs.
- The strict ALL-owned gate passes with COUNT 137 (ExteriorStabilization 67, DesignComplement 70) on the three
  standard axioms, with printed terminal types and axioms.
- The three failed-shortcut controls fail as intended.

## Results (exact statements printed in `build/gate-complement.txt`)

- **The reusable stabilization lemma** `SupportedFamily.exteriorHomeomorph`. Its input is closed nested `A D`, `S D`
  with `G D '' A D = S D` and supported increments. Its output is ONE homeomorphism `(⋂ A)ᶜ ≃ₜ (⋂ S)ᶜ`:
  - the forward value is `G D x` and the inverse value is `(G D)⁻¹ y`, at EVERY escape depth;
  - both inverse identities hold;
  - both continuities hold, as each map is locally a finite `G D` on an open finite exterior;
  - each finite exterior has its exact image.
- **The parameter terminal** `designExteriorHomeomorph T : actualExterior T ≃ₜ standardExterior T`.
  - `actualTubes`, `actualEnds` and `standardEnds` are defined first, from `actPath` and `stdTubes`.
  - Closedness, nesting and the image law are derived from the proved finite family.
  - The forward and inverse formulas hold with the actual `designMap T D`.
  - The complete outer torus is proved to be in the complement and is fixed.
  - The tube-boundary markings hold at every level after escape.
- **The root terminal** `rootExteriorHomeomorph T : rootActualExterior T ≃ₜ rootStdExterior T`.
  - The residual sets come from `actualPoint`, which is literally `nodeEmbedding T D w (cofaceParam _ a)`, and from
    `standardPoint`.
  - The family is the explicit lift `rootMap T D` of `designMap T D`, and the same lemma is applied.
  - The eventual formulas hold.
  - The WHOLE root attaching solid torus, including every `parentOuterN p` with its normal rim, is in the complement
    and is fixed pointwise.
  - `rootExteriorHomeomorph_coface`: on the coattaching solid torus the map IS the parameter theorem, transported by
    the original coface parametrization.
  - The original markings hold after escape.

## Not claimed

None of the following is claimed:
- anything on or across the residual sets, or any nullity or diameter decay;
- smoothness, a completed design, or six-stage reembedding;
- Casson standardness, DET, a proper product, or Poincaré.

DS165, root's `actualFiniteFilledFramed` and the proper shell are not touched. No public push.
