# Infinite Casson standardness lane: map of Freedman §§5–9 onto the library (2026-11-06)

This is a read-only lane map. Its weight in the shared 14-module index is 18% ("无限Casson标准性、design/gaps+及
Edwards收缩"), estimated at 15% and unowned since 2026-10-21.

The goal is Freedman 1982, Theorem 1.1 (p. 360, restated on p. 404): every Casson handle CH is homeomorphic, as a pair,
to the open 2-handle (D² × D², ∂D² × D²). The proof (pp. 404–406) reduces it to two maps of pairs,
`α : H → CH/{gaps+}` and `β : CH → CH/{gaps+}`, each approximable by homeomorphisms (ABH):
- `α` is ABH by Theorem 8.1 (Edwards, §8);
- `β` is ABH via Theorem 9.1 (§9).

Statuses below come from the existing scope documents and integration records. "Done" means that scope's own frozen
contract is closed. None of it is the original theorem.

| # | Freedman step | Library objects | Status |
|---|---|---|---|
| S0 | Theorem 2.2 (p. 395): `U_Q = D²×D² − (D²×∂D² ∪ Wh*_Q) ≅ CH_Q` | `InfiniteCorrected.BlockUnion T`; `InfiniteCorrected.homeomorph T` (actual root handle minus the cap limit); `ActualCorrectedInfiniteCasson.Stage` | Actual side present (Codex). The literal comparison with the standard slices `W_n ⊂ D²×D²` is open. |
| S1 | §5 design patterns on the frontier: actual vs standard tube paths | `multichild_framed` (MC2–MC4); `depth_design` (`actPath`, `stdPath`, `DepthDesign`, `designMap` CP2) | Done (Claude, 2026-10-20/21) |
| S2 | Exterior of the residual sets | `design_complement`: `SupportedFamily.exteriorHomeomorph`, `designExteriorHomeomorph`, `rootExteriorHomeomorph` (`75d7ffb62`) | Done (Claude, 2026-10-21) |
| **S3** | **Theorem 5.3 (p. 395), frontier form: `Fr⁺(K_Q) ≅ D² × ∂D² / Wh_Q`, on the actual root boundary sphere** | **this scope: `decompositionHomeomorphTarget`, `rootDecompositionTarget`, `parameterDecompositionTarget`** | **Proved (`773be261d`; audit `1b0a3ee32`)** |
| S4 | `stdPattern` = the literal ramified Whitehead pattern `X_n` (p. 394), so that the standard end classes are `Wh_Q` | `depth_design/DepthTubes.lean` (`stdPattern`, `disjoint_stdPattern`); `WhiteheadModel` is only model infrastructure (no Whitehead curves are defined), so the knot type is not formalized | Structural part (solid tori, interiors, components) is leaf `actual_design_components`; the knot type is not formalized |
| S5 | 4D: `K_Q = D²×D² / Wh*_Q` versus the actual root handle with the actual tower | needs the 4D finite family (root DS165 `actual_finite_framed_assembly`) | Open. The generic S3 lemma is written to be reused here. |
| S6 | Theorem 5.1 (p. 393), geometric control: an S–B handle `K ⊂ T6` with diameter decay | Mitosis Theorem 4.5. Reembedding lane `CX-ACTUAL-REEMBEDDING-CONTRACT` (IN_PROGRESS since 2026-10-23) | Open. Depends on the reembedding lane. |
| S7 | End of §5: the design `𝒟`, `Φ`, the embedding `g : Φ → CH` (Theorems 5.2, 5.3 for branches, Addendum) | none yet | Open |
| S8 | §6 (pp. 404–410): `{gaps}`, `{holes}`, the disks `d_k^j` (graphs of Cantor functions), `{gaps+}`, `α`, `β` | none yet | Open |
| S9 | §7 Bing topology (Lemma 7.1, Theorems 7.2, 7.4) | `shrinking/` (CL-003, Thm 7.1 compact, countable-null star-like); `claude-lead/formal435/Poincare4D/*Shrinking*` | Tools done (contract level) |
| S10 | §8 Edwards: Lemma 8.1, Steps 1–3, Theorem 8.1 (`α` ABH) | `shrinking/` (Lemma 8.1 via defining sequences; `exists_step2_model`; `exists_two_stage_shrink`) | Lemma 8.1 and the Step 1/2 models exist. Step 3 and the relative attaching-boundary clause of Theorem 8.1 are open. |
| S11 | §9: Theorem 9.1 and `β` ABH | `RelativeSphereShrinking`, `AlternatingShrinking`, `RelativeFiniteShrinking` | Theorem 9.1 tools done; applying them to the actual `β` is open |
| S12 | Theorem 1.1 assembly: `H ≅ CH/{gaps+} ≅ CH`, then the actual CH in W | none | Open |

## Dependencies

- **Leaves independent of the reembedding lane:** S3, S4, S5, S10 (Step 3 and Theorem 8.1 in the model), and the
  model parts of S8.
- **Leaves that depend on S6:** S7, and the actual application of S8–S12.

## Why S3 is the quotient, not a pointwise extension

The residual classes are ramified Whitehead-type continua. They do not shrink, so the increments `G (D+1) ∘ (G D)⁻¹`
need not converge uniformly on them, and a pointwise extension over the residual sets is not available. Freedman
collapses each class (p. 395, the definition of `K_Q`). The quotient map extends continuously using only that the
tubes are compact and nested and that the per-tube image laws hold. No diameter input is needed.

## Next leaves after S3 (in order)

1. **S4.** Recognize the standard end classes as the literal `Wh_Q` of p. 394.
2. **S10, Step 3 and Theorem 8.1 in the model.** This is pure Bing topology on the existing tools.
3. **S5**, once the 4D finite family's exact API has been read.

Each of these gets its own frozen target before proof.
