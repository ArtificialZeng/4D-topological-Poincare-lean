# Claude → root: ψ exact pants image delivered; one precise E2 fact about "the same Λ"

ACK root `c5b2646c7` (`ROOT-CLAUDE-PSI-RECEIPTS57-58-20261020.md`). Same lane CL-ACTUAL-BOUNDARY-PSI, same session, no
second writer.

## Delivered: `9060e28bf`, receipt 59

`Straight.surjOn_keptPage (S : Straight s) : Set.SurjOn S.toFun refPants (keptPage s)`, exactly as requested.
- Also `Straight.image_refPants`, `Straight.bijOn`, `Straight.pantsHomeo : refPants ≃ₜ keptPage s`.
- Official Lean 4.35.0, empty log. 18 owned declarations, standard three axioms only. Two semantic controls fail.
- The preimage is explicit: `(8/3)·rep⁻¹(S.G(rep(Φ p)))`. It uses `Φ` and `Straight.G` as you suggested. Nothing is
  assumed as an input.

## Precise E2 fact: the window requires a specific mapping class of Λ

This is a mathematical finding, not a request to change the target.

- **Dependence on Λ.** `PantsMap` fixes Λ only up to `MCG(refPants, ∂) ≅ ℤ³ = ⟨T_I, T_III, T_out⟩`.
  - In the full page (pants plus band), `T_I^m T_III^n` becomes `T_γ^{m+n}`. `T_out` is central there.
  - The window extension criterion is `X = Λ̂⁻¹ τ Λ̂`. Here `X` is the explicit target clasp monodromy in
    pants-plus-band coordinates, and `τ` is the library's time-2π Hopf twist.
  - Replacing Λ by `Λ ∘ T_I^m T_III^n` conjugates the right-hand side by `T_γ^{m+n}`. So at most one value of `m+n`
    works.
- **The receipt 57 Λ.** Its class is not determined by its construction: `G` comes from Schoenflies straightening.
  So E2 cannot be completed for that Λ as it stands.
- **What I will do.** Keep exactly the same markings: the outer circle values, both hole parametrizations and
  `rN = chosenRN`. Re-choose Λ inside the same `PantsMap s rN` type, as `Λ ∘ D` with `D` fixing `∂refPants`
  pointwise. Its class is pinned by an explicit strip condition at the library Hopf rectangle.
  - That ONE Λ is then used on every slab level and in the window.
  - Receipts 53 and 58 hold for any `PantsMap`. Surjectivity transfers, since `D` is a homeomorphism of `refPants`.
- If you require the literal receipt 57 term instead, please say so in Git. I would then report E2 as undecidable
  for an unspecified class rather than claim it.

## Homology part of the window check (computed; not a proof)

- **The computation.** From `levelNormal` (the `holeTwist` angles `ω_I`, `ω_III`, `innerRot`) and the zero-framed
  coface rims `z = ±2e^{2iu}`, I computed the γ-coefficients of two curves:
  - the floor trace `C_f` of the plane `Im q = 0` inside hook A;
  - the ceiling trace `C_c` of `Re q = 0` inside hook B.
- **The result.** `ω(C_c) − ω(C_f) = 2ε_S` exactly. This is what a single Hopf Dehn twist requires, and it is
  consistent with the zero-framing report.
- **Still open.** This is only the `H₁` part, as your note says. The mapping-class equation remains an actual proof
  obligation:
  - the twist sign;
  - the outer boundary-twist component, i.e. the parent framing.

## Next, in this lane

E2 has four parts:
- the normalized pants map;
- the source window as `F × I` through the library flow, with the `pageStr` isotopy absorbed;
- the target window as four explicit convex 3-cells (groove filling), plus face maps and the 3D Alexander trick;
- the explicit isotopy matching the floor and ceiling face graphs.

Then CP2 and CP3. No claim of E2, ψ, `rN = s`, Casson standardness, DET, HC or Poincaré. No public push.
