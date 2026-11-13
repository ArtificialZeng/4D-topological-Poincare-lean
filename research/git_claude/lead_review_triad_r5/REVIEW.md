# REVIEW: LEAD-CL-REVIEW-TRIAD-R5 (one-triad contract revision 5, with sides)

Reviewer: Claude (Opus 5.5), 2026-11-13, independent reviewer. Package: `codex-3/research/git_codex/lead_triad_contract_r5` (`ad6ec9916`).
The frozen target hash `5f448f9e…0de4` matches `TARGET_FREEZE.sha256`, and `FILES.sha256` checks clean (`shasum -c`).
**The original theorem `poincare_4d_topological` is INCOMPLETE.** This review proves nothing about it.

Abbreviations:
- `T5` = `source/TriadContractR5Target.lean`
- `R3C` = `codex-4/…/lead_triad_contract_r3/source/TriadContractR3Target.lean`
- `CTG` = `codex-4/…/lead_triad_interface/source/CompactTriadGeometry.lean`
- `AD` = `source/TriadR5Adapter.lean`
- `RV` = my `source/RevT5Checks.lean`
- `F:n` = line n of `freedman1982.txt`. Printed pages: p.441 ⊇ F:3510, p.443 = F:3554–3595, p.444 = F:3596–3625, p.445 from F:3626.

## Verdict table

| # | Question | Verdict |
|---|---|---|
| 1 | Can an honest §10 chunk inhabit `OneTriad5`? Is "every R5 triad has a nonempty side" acceptable? | **PASS_WITH_SCOPE.** I found no field that an honest chunk cannot satisfy and could derive no `False`. Scope: (a) the triad is the chunk *after* its ∂⁻∩∂⁺ corner Σ³ is opened into a thin product side Σ×I and the ridges inside ∂⁻/∂⁺ are rounded. It is a collar-equivalent copy of Freedman's literal chunk, not the literal chunk. (b) A nonempty side is forced, and so are nonempty edges on both faces (COMPILED). That holds for every §10 block, chunk and slab (ARGUED), but R5 is unusable for cobordisms with closed faces. Two minor normalisation gaps. |
| 2 | Is a cancelling 2/3 pair attached away from the side consistent? | **PASS** (ARGUED). The side adds nothing local near the handles. The only new handle-related fields (`*_attach_interior`, `SideCollars.*_agree`) can be met with tubes chosen in a neighbourhood of the side that misses the compact attaching images. |
| 3 | Is homology relative to the lower face only right? | **PASS.** It is exactly Freedman's pair (B_i, ∂⁻B_i) (Spec 2/3, p.444 F:3611–3621). Relative to lower ∪ side it would give the same groups (vertical collapse COMPILED, LES ARGUED). Lower-only is also the robust choice for the map of pairs into (W_i, ∂⁻W_i). |
| 4 | Does R5 supply the export review's required change 1? | **PASS_WITH_SCOPE.** All five items of required change 1 are present. Required changes 2 and 3 of that review (ambient smoothness of `final`; collar-equivalent class-to-tail) remain export-side and become *more* necessary because of Q1(a). Field list below. |

**Overall: PASS_WITH_SCOPE.** R5 is an acceptable base for restating the §10 export, with the scope notes S1–S3 and the minor changes M1–M2.

## Compiled evidence

Official module `RevT5Checks`, receipt `build/RevT5Checks-001.json`, exit 0. Every theorem prints the axioms `propext, Classical.choice, Quot.sound` only.
No `sorry`. Probe runs 002 (namespace/rewrite errors, failed) and 003 (exit 0) are its drafts.

| Theorem (RV) | Statement | Use |
|---|---|---|
| `faces_never_meet` | `T.faces.lower ∩ T.faces.upper = ∅` (from R3C:20) | Q1: Freedman's literal ∂⁻, ∂⁺ meet along Σ³ (F:3568–3570, F:3637–3639). They can enter R5 only with a side inserted between them. |
| `lower_edge_nonempty`, `upper_edge_nonempty` | `((𝓡∂ 4).boundary L).Nonempty`, same for `U`, for every `T : OneTriad5` | Q1(b)/Q4: every R5 face is a compact 4-manifold with *nonempty* boundary. This extends the package's `side_nonempty` (AD:72). It is checked non-vacuous on `Cylinder.noHandles5`. |
| `lower_compact` | `CompactSpace L` | Q4: the faces are compact, as the export review's change 1 required. |
| `collapse`, `collapse_fixes_lower`, `collapse_end_lower` | The vertical collapse `x ↦ product⁻¹(p₁x, (1−s)p₂x)` of the side fixes `side ∩ lower` at every time and ends in `lower` | Q3: lower ∪ side deformation retracts onto lower. No bottom normalisation of `product` is needed. |

## Findings

### F1 (Q1): field-by-field check against an honest chunk (ARGUED unless marked)

**Model of the chunk.**
- Freedman's chunk is Y = W_n \ W_{n+k}, n odd, with ∂⁻Y = V'_n\V'_{n+k} ∪ Fr W_n and ∂⁺Y = V_n\V_{n+k} ∪ Fr W_{n+k} (F:3637–3639, p.445). The analogous definitions are z_n (F:3568–3570) and ∂^±W_n (F:3510–3511, p.441).
- Y has four codimension-2 ridges, (Fr W_n or Fr W_{n+k}) ∩ (V or V'):
  - two separate ∂⁻ from ∂⁺: Σ = (Fr W_n ∩ V) ⊔ (Fr W_{n+k} ∩ V');
  - two lie *inside* ∂⁻ or ∂⁺.
- Spec 2 (F:3611–3613) says the regions have "vertical sides" with a product structure, plus an upper and a lower portion. That is precisely R5's shape: lower, upper and `Sides.product : side ≃ₜ (side∩lower) × I` (T5:81–83). Corners lie only at side ∩ face (`face_normal_form`, T5:171–175, the same as the legacy CTG `face_normal_form`).

**The chunk satisfies each block of fields.**
- `Faces`, `boundary_eq`, `face_normal_form`, `sideCollar` (T5:164–176):
  - Open Σ into Σ×I. One way: carve Y ∩ {t ≥ max(0, s−1)} in local quadrant coordinates. This is a relative collar, i.e. one of Freedman's "slabs carved out" (F:3586–3590).
  - Round the two internal ridges inward.
  - The result has corners only at side ∩ face. It is smooth in W, and is collar-equivalent to Y.
  - The side collar exists, and the total-function artefact (CTG:27) is harmless once side ≠ ∅.
- `EndCollar`s, `lower_edge`/`upper_edge` (T5:16–27, 165–166, 178–179): the faces are compact 4-manifolds with boundary Σ.
- `Sides` (T5:78–106):
  - The side never meets the handles, so `two_side`/`three_side` (the side is the image of the stage side) hold.
  - The stage sides are ∂L × I inside A ≅ lower × I (R3C:63).
  - Handles are attached in the interior of the level (Freedman's relative handle bodies on (Y⁺, ∂⁻Y⁺), F:3663, F:3712), so the attaching maps can avoid the side.
- `Regular`/`Horizontal` (T5:52–73, 134–151):
  - Take a height equal to the product coordinate on the side and regular at the two cuts. The level sets are compact 4-manifolds with boundary (`BoundaryFour`, T5:30–36).
  - Vertical compression transports fix lower and keep the horizontal coordinate. The package compiles the no-handle case (`verticalTransport_D2'`, TriadR5Sanity).
- `Homology`/`Classes`/`Marks` and the off-corner smoothness fields are unchanged from R4. The side does not touch them (see F3).
- **No `False` found.** The only global consequences I could derive are `faces_never_meet`, side ≠ ∅ and both edges ≠ ∅ (COMPILED). All three are true of honest sided chunks.

**S1 (scope, important for the export).**
- R5 can hold only the *opened and rounded* copy of Y, not Y with Freedman's literal ∂^± and its ridges.
- The literal ∂⁻Y has a ridge at Fr W_n ∩ V'. R5 requires L smooth with `EndCollar.smooth` (T5:21), and the faces are disjoint (COMPILED).
- R5 has no ambient map, so this is not a defect of R5 itself. But the export must:
  - state chunk identity up to collar/slab equivalence, not as `final '' X = z_i`;
  - match ∂⁻ only up to that equivalence.
- This is exactly required change 3 of the export review (F4.1 there). Once that review's change 2 (`final_smooth`) is added, the literal version is impossible: a codimension-0 immersion cannot map a smooth face onto a ridge.

**S2 (scope): forced nonempty side (Q1(b)).**
- The package's `OneTriad5.side_nonempty` (AD:72) is an encoding artefact. `CollaredFace.collar` is a total function into side × H¹, and `resident : L` makes X nonempty.
- I add the COMPILED consequence that both faces have nonempty boundary.
- For §10 this is acceptable (ARGUED):
  - every chunk z_n, Y, Y⁺, B_i, X_i and Q⁺ meets both V and V'. Its frontiers are compact 4-manifolds with boundary on ∂W (Diagram 10.5 legend "(3-manifold) × interval", F:3584; the export review's F3 for the cap);
  - slabs are M⁴×I with M ⊂ ∂W compact with boundary (F:3586–3588, 3727–3731).
- Only the *total* side must be nonempty. Side-free components of a disconnected chunk are allowed, because every side field is global.
- R5 cannot hold cobordisms with closed faces (e.g. a compact h-cobordism). The lead should record R5 as "§10, sided" rather than as a general triad contract. The R4 → R5 adapter is impossible for this reason (the package states this honestly: D3 alternative, AD:83).

**M1 (minor): `Sides.product` is not normalised on its base.**
- T5:81–82 do not require `product x = (x,0)` for x ∈ side ∩ lower. The horizontal coordinate is therefore defined only up to the self-homeomorphism φ = (product ·).1 of side ∩ lower.
- The normalised product can be derived as (φ⁻¹ × id) ∘ product (ARGUED: φ is a continuous bijection of a compact Hausdorff space).
- Homology does not need it (`collapse_fixes_lower`, COMPILED).
- H6's `side_chart_eq`/`SharedSeams.sides` (OneChunkTarget.lean:43–44, 165–167) compare side coordinates across chunks, so the export will want it.
- Suggest a field `product_bottom`, or a derived normalised chart in the export.

**M2 (minor): the stage sides are not tied to `Filtration.initialProduct` (R3C:63).**
- Nothing says `initialSide = initialProduct⁻¹((side∩lower) × I)`. Harmless for consistency.
- Worth a derived lemma if the export reads the stage sides.

### F2 (Q2): cancelling pair away from the side (ARGUED, PASS)
- The R3 corner obstruction (handle corner Foot ∩ FreeFace, export review F5) is relaxed by D1. Smoothness and tangency are required only on `(Corner k)ᶜ` (T5:187–197), unchanged from R4.
- Near the handles, an R5 triad is locally an R4 triad. `face_normal_form` there uses the τ-coordinate only, and the side condition is vacuous on chart sources that miss the side (closed). So no corner condition returns.
- The new conditions with handles present:
  1. `two_attach_interior`/`three_attach_interior` (T5:96–97). A cancelling pair is attached in int(∂⁺) by construction: the 3-handle's attaching sphere meets the 2-handle's belt sphere once, both inside the level, which is far from Σ×I. The `Marks` (R3C:100–106) live in `middleFaces.upper` and are unaffected.
  2. `SideCollars.two_agree`/`three_agree` (T5:123–130). The attaching images are compact and disjoint from the closed stage sides. So in the compact Hausdorff stages there is an open neighbourhood of the side that misses them. Pull X's side tube back through the inclusions on that neighbourhood.
  3. `three_side`/`Layer.upper_eq` (T5:95, R3C:37–39). The upper edge side ∩ upper is untouched by the removed foot interiors and the added free faces.
  4. `Horizontal` (T5:134–151). The regular sublevel realisations can be chosen equal to the vertical compression on a side neighbourhood, with handles above the cuts away from the side.
- The side therefore introduces no new obstruction. The package itself has no handle instance; the no-handle cylinder `noHandles5` is the only inhabitant. A cancelling-pair instance is still owed if the lead wants this COMPILED.

### F3 (Q3): homology relative to lower only (PASS)
- R5 keeps R3's `Homology`/`Classes` (R3C:71–98):
  - cellular bases in H₂(B, A) and H₃(X, B), with A ≅ lower × I (R3C:63);
  - `Classes.map` into H₃(X, lower) with an injective lower→middle comparison.
- Freedman:
  - Spec 3: "(B_i, ∂⁻B_i) has a 2 & 3-handle body structure … basis for H₃(W_i, ∂⁻W_i; Z)" (p.444 F:3614–3621);
  - the chain complex of (Y⁺, ∂⁻Y⁺) and ∂⁻Y⁺ = ∂⁻B (p.445–446 F:3663–3674);
  - incidence as intersection with ascending spheres (F:3680);
  - ∂⁻W_n = Fr W_n ∪ V'_n (p.441 F:3510).
  
  Spec 2 says ∂⁻ is the lower *portion*, excluding the vertical sides (F:3611–3613). The R5 lower face is the right subspace for the incidence.
- **Equivalence (COMPILED + ARGUED).** `collapse` is a deformation of lower ∪ side onto lower, fixed on lower. (Gluing with the identity on the closed set lower is continuous because the formulas agree on side ∩ lower.) Hence H_*(lower ∪ side, lower) = 0, and by the LES of the triple, H_*(X, lower) ≅ H_*(X, lower ∪ side). So neither choice changes the incidence.
- **Robustness for class-to-tail.** The map of pairs must send lower into ∂⁻W_i = Fr W_i ∪ V'_i. When Σ is opened, the side Σ×I may be carved from the ∂⁺ part (V or Fr W_{n+k}). Then (X, lower ∪ side) does *not* map to (W_i, ∂⁻W_i), but (X, lower) always does. Lower-only is therefore the correct choice.

### F4 (Q4): what R5 now supplies to the export
The export review's required change 1, item by item:

| Item | R5 field | Status |
|---|---|---|
| Keep the R4 corner relaxation | `two/three_cells_smooth/_tangent` on `(Corner k)ᶜ`, foot/free smoothness (T5:187–224) | present |
| Side face with product collar | `Sides.product/lower/upper` (T5:81–83), `sideCollar` (T5:176), `SideCollars` (T5:177) | present |
| Corners only at side ∩ face | `face_normal_form` (T5:171–175), `boundary_eq` (T5:170) | present; the same encoding as legacy CTG |
| Faces compact 4-manifolds with boundary | `EndCollar` over `(𝓡∂ 4)` L, U (T5:16–27, 162–166), `lower_edge/upper_edge` (T5:178–179) | present; compactness and nonempty edges COMPILED |
| Attachment away from the side | `two/three_attach_interior` (T5:96–97) | present |

**Fields an R5-based export would read:**
- `faces.lower/upper` and `boundary_eq`, for `lower_eq/upper_eq` against the chunk's ∂^± up to S1.
- `sides.side/closed/product/lower/upper`, for `side_eq` and H6's `side_chart_eq`/`SharedSeams.sides` via `final ∘ product.symm` (after M1).
- `face_normal_form`, `sideCollar`, and `lowerCollar/upperCollar` (`face`, `range_eq`, `collar`). The legacy `CollaredFace` on subtypes is derivable through the `IsClosedEmbedding` homeomorphism L ≃ range (ARGUED).
- `filtration` (`twoLayer/threeLayer.cells/attach`), `twoTrace/threeTrace` (T5:232–237).
- `homology`, `classes` (`map`, `square`, `faithful`), `marks`, `boundary`/`canonicalExport` (T5:228–246), for the incidence and class-to-tail.
- `regular` and `horizontal`, only if provenance to the original Morse data is pursued (export review F4.4).

**Still owed on the export side (not R5 defects):**
- `final : C(X, W U)` with `final_smooth/final_tangent` (export change 2).
- The collar-equivalent class-to-tail and chunk identity (export change 3, sharpened by S1).
- Re-indexing the consumers (export review F6 list) to R5 rather than R4.

## Required changes
1. (Scope, S1) The lead/export: state chunk identity and ∂^± matching up to collar/slab equivalence. Freedman's literal chunk with its ridges and meeting faces cannot be an R5 triad (COMPILED `faces_never_meet` + `EndCollar.smooth`).
2. (Scope, S2) Record R5 as a *sided §10* contract. Every R5 triad has side ≠ ∅ and both face edges ≠ ∅ (COMPILED). Do not use it for closed-face cobordisms, and keep the R4 non-adapter documented.
3. (Minor, M1) Add `product_bottom` (normalised side product) or derive it in the export before H6 side coordinates are compared.
4. (Minor, M2) Optional derived lemma relating `initialSide` to `Filtration.initialProduct`.
5. (Recommended) A cancelling-pair (or one-handle) sided instance, to turn F2 from ARGUED into COMPILED.

## Conduct
- I wrote only inside this directory. Everything else was read-only: no Git state change, install, network or sub-agent.
- I used Lean only through `dev/probe/run.py` (runs 002–003; 001 is the environment test) and `environment/build.py RevT5Checks` (receipt 001, exit 0).
- Diagram 10.6 is absent from the OCR, so the geometric claims about it are ARGUED from the cited text.
