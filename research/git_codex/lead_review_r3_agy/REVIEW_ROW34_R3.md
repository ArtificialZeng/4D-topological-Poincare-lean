# Independent Review of Row 3–4 Contract R3 ("Inward")

**Scope reviewed:** `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3` (`source/{R3CStatements.lean, R3CRow3.lean, R3CGraft.lean, R3CCollars.lean, R3CB4Charts.lean, R3CAssembly.lean, R3CInhabit.lean, R3CGraftInhabit.lean, R3CInwardWitness.lean, R3CCollarPushWitness.lean, R3CBoundaryDome.lean, R3CB4StageInterior.lean, R3CB4Moves.lean, R3CB4Model.lean, R3CB5Neighbourhood.lean, R3CB4B5Pipeline.lean, R3CAudit.lean, R3CAudit2.lean}`, `CHANGES_R3.md`, `LEAVES_R3.md`, `REVIEW_NOTE_R3.md`), plus upstream `A9AGlobalWindows.lean` (`codex-desk/.../lead_row4_a9_r16_agy/source/`).
**Freeze & audit check:** `STATEMENT_FREEZE_R3.sha256` and `STATEMENT_FREEZE_B4_B5.sha256` pass `shasum -a 256 -c`; `R3CAudit` (566 owned, 89,525 closure) and `R3CAudit2` (372 owned, 87,937 closure) pass with axioms strictly `[Quot.sound, Classical.choice, propext]`.
**Compiled independent probes:** `probe_row34/dev/probe/ReviewRow34Counter.lean` (run 007, exit 0, 13 s, zero `sorry`, zero warnings).

---

## 1. Verdict

**`ACCEPT WITH CHANGES`** — the repaired core records (`Row3Geometry`, `MovedCores`, `ChildCollar`, `CompressedUpper`, `CorrectedAnnulus`, `ImmersedCleanCollar`, `PortCollar`, `CollarChain`, `RestrictedTower`, `TriangularStage`) and the Theorem 4.1–4.4 / Theorem 5.1 assembly (`row4_of_leaves`) are faithful to Freedman and the lead's decisions (and B4b `geometricDualNegligibleTarget`, B7a `subTowerTarget`, B8a `restrictTowerTarget` are already proved). **However, three universal leaves are FALSE as stated and two more are unprovable/over-quantified over degenerate inputs** — do NOT dispatch universal A9 bridge/cap, B4a, B7b, or B7c before applying the exact edits in §5.

---

## 2. Faithfulness, Minimality, and the Two Author-Flagged Points (+ One New Refutation)

### 2.1 What R3 got right
- **Inward Row 3 (`R3CRow3.lean:25-33`):** Aliases `A9A.Row3GeometryInward` (`torus_radius ∈ Ioo (2/3) 1`), resolving `VAX.row3Geometry_isEmpty_of_port`.
- **B4 (`R3CRow3.lean:53-71`):** Adds `MovedCores.off_boundary`, ruling out the half-box boundary dome (`R3CBoundaryDome.no_boundary_dome`). Even better, `R3CB4StageInterior.not_mem_levelSet_three_of_not_mem_physicalBoundary` + `R3CB4b` actually **proved** `SimplePointChartsTarget`, `DualPointChartsTarget`, `DoublePointChartsTarget`, and `geometricDualNegligibleTarget` unconditionally on R3!
- **B7 graft edits (`R3CGraft.lean:25-46`):** Applies both mandatory edits from our earlier `REVIEW_ROW4.md` — `ChildCollar.spine_axis` (`CoreAxis` on all child lower spines) and `CompressedUpper.upper_eq` (`=`, not `⊆`).
- **B8 collars & restriction (`R3CCollars.lean:24-185`):** `annulusInterior` (`Ioo 0 1`), `CollarTorusPush` (inhabited unconditionally by `actualCollarTorusPush`), and wedge-free `RestrictedTower` (`restrictTowerTarget_holds` proved) cleanly eliminate the R2 collar/restriction vacuities. Note minor stale doc-comment at `R3CCollars.lean:41-42` (still mentions tangent planes at the boundary circles, whereas `regular` correctly uses `Ioo 0 1`).
- **Row 4 / Theorem 5.1 boundary (`R3CAssembly.lean:168-181`):** Preserves the exact R2 types of `theorem41Target`–`theorem44Target` and `embeddedShadowTarget`, changing only the sixth conjunct to `Row34R3.cleanCollarTarget`.

### 2.2 Author-flagged point 1 — Chart-domain scope of A9 cap/bridge targets (REFUTED as stated)
- `CapInteriorSmoothingTarget` (`A9AGlobalWindows.lean:205-210`, re-exported at `R3CRow3.lean:33`) and `torusCompressionBridgeTarget` (`R3CRow3.lean:31`, `A9AGlobalWindows.lean:145-147`) quantify over **arbitrary** `E : Row3Geometry Q`.
- `Row3Geometry` (`A9AGlobalWindows.lean:81-98`) imposes **no lower bound** on `E.charts.regular : Set (Handle Q)` beyond containing `range (E.core b)` and `range (E.torus b)`.
- **Compiled counter-instance (`ReviewRow34Counter.lean`):**
  - `restrictRow3Geometry` restricts `E.charts` to **any** open subset `U ⊆ E.charts.regular` covering `⋃ b, Subtype.val '' (range (E.core b) ∪ range (E.torus b))`, yielding a 100% valid `E' : Row3Geometry Q` with `E'.charts.regular = U`.
  - Taking `U` to be a small open regular neighborhood of `K = ⋃ b (range (E.core b) ∪ range (E.torus b))` (each component homotopy equivalent to `T² ∨ ⋁_k S¹`, which is an aspherical `K(π, 1)` with `π₂(U) = 0`), every regular immersed sphere in `coreAmbient E'` has `range f ⊆ U` and is therefore nullhomotopic in `Complement Q`, contradicting homotopy to the essential `(R.compression a.1 a.2).sphere` (whose algebraic intersection with `E.core a` is `1 ≠ 0`).
  - `not_capInteriorSmoothing_of_aspherical_nbhd` and `not_torusCompressionBridge_of_aspherical_nbhd` formalize both refutations cleanly.
- **Same defect in `ParallelCapWhitneyPairingTarget` (`A9AGlobalWindows.lean:213-218`) and `lemma31MovesTarget` (`R3CRow3.lean:90-94`):** Neither requires `RootChartsCompatible` or full interior coverage `interior (Stage Q 2) ⊆ E.charts.regular`. In `lemma31MovesTarget`, restricting `E.charts.regular` to a small neighborhood `U` of `E.core ∪ E.torus ∪ A.sphere` that omits the nullhomotopy disks of excess Whitney circles traps `M.core` and `M.dual` inside `U`, where the excess pairs cannot be cancelled (making `lemma31MovesTarget` false/unprovable for arbitrary `E`).
- **Resolution:** Do **not** quantify `CapInteriorSmoothingTarget`, `ParallelCapWhitneyPairingTarget`, `torusCompressionBridgeTarget`, or `lemma31MovesTarget` over arbitrary `E : Row3Geometry Q`. Either require `RootChartsCompatible G.smoothStage E.charts` (or `interior (Stage Q 2) ⊆ Subtype.val ⁻¹' E.charts.regular`) or dispatch the A9 cap leaves exclusively on the chosen compatible geometry from `CompatibleInwardGeometryTarget`.

### 2.3 NEW CRITICAL REFUTATION — Universal `graftTarget` (B7b, `R3CGraft.lean:49-53`) is FALSE as stated!
- D1 (`R3CGraft.lean:20`) replaced `Row4Design.SubTower` with `Row4Design.TopologicalSubTower`, which carries **zero smoothness** on `P.into` — not even on block interiors.
- Simultaneously, our R3 edit (`R3CGraft.lean:40`) restored exact equality `CompressedUpper.upper_eq : I.into '' upperPart T (m+1) = ⋃ a, range ((collars a).childMap (J a))`, while `W.whole.smooth` still requires `W.whole.into` to be a `SmoothEmbedding4` (`ContMDiff ∞` with injective `mfderiv`).
- **Compiled counter-instance (`ReviewRow34Counter.lean`):**
  1. `reparametrizeSubTower` proves that composing any `P : SubTower G a` with **any** homeomorphism `h : Stage P.tree m ≃ₜ Stage P.tree m` preserving `lowerSpine P.tower.spines j` and `range (rootMark P.tree m)` setwise produces a valid `P_wild : SubTower G a`.
  2. For `m ≥ 1` (e.g., `m = 2`, the Theorem 4.2 case) and any thinned smooth child reembedding `J a`, pick a small 4-ball `B⁴` in the interior of a level-`m` block of `P` crossing `∂⁺(range (J a))` cleanly as `{x₃ ≤ 0}`, disjoint from `lowerSpine`, `rootMark`, and the depth-0 seam collar. Choose `h` supported in `B⁴` to be `(x₀, x₁, x₂, x₃ + φ(r)|x₀|)`, mapping `{x₃ ≤ 0}` to the V-crease `{x₃ ≤ |x₀|}`.
  3. Because `B⁴` is disjoint from every depth-0 seam collar, `B7BPastedBranch.pasted_off_strip` (`B7BPastedBranch.lean:161-163`) makes `B7BBranch.pasted` **identically the identity** on `B⁴` for **every** choice of `collars a : ChildCollar (P_wild a)`.
  4. Therefore `upper_eq` forces `W.whole.into '' upperPart T (m+1)` to coincide with `{x₃ ≤ |x₀|}` in `B⁴`, which is **impossible** for any `C¹` manifold-with-boundary chart (`vCrease_not_C1_halfSpace`, compiled cleanly in `ReviewRow34Counter.lean`: the Bouligand tangent cone of `{x₃ ≤ |x₀|}` at `0` contains `(1,0,0,1)` and `(-1,0,0,1)` but not their sum `(0,0,0,2)`).
  5. Hence `Graft G P_wild J` is **empty**, and universal `graftTarget` is **FALSE**!
- **Resolution:** Add block-interior smoothness (already proved for the actual canonical branch by `R3CGraftInhabit.actualSubTower_block_interior_smooth`, `R3CGraftInhabit.lean:28-41`!) to `SubTower`, OR specialize `graftTarget` to `B7A.topologicalSubTower`.

### 2.4 Author-flagged point 2 — Root-thinning requirement in B7c (`graftPi1Target`, `R3CGraft.lean:56-62`)
- `Graft` (`R3CGraft.lean:43-46`) constrains `upperPart` (`upper_eq` + `spine_axis`), `C₁₋₃` (`AgreesUpTo 2`), and `boundary_meet`, but places **no constraint on the root block** `W.whole.into '' rootBlock`.
- The accepted exterior proof (`B7WholeExteriorRoof.motion_avoids`, `B7WholeExteriorRoof.lean:53-88`) relies directly on `rootMap_rayHomeo_iff` (radial root thinning inside `B₁⁰`), which is NOT implied by `W : Graft G P J`.
- Moreover, without root containment in `B₁⁰` (or radial thinning), an arbitrary `W : Graft G P J` is not constrained from extending its root block into `branchSet Q 2 a \ range (childMap a)` in ways that invalidate the roof-retraction decomposition, and arbitrary non-canonical `P : SubTower` further blocks direct transport of `B7ExteriorComparison`.
- **Recommendation:** Carry the thinned-root read in `Graft` (or specialize `graftPi1Target` to the thinned-root actual placement `actualGraft` from `B7Theorem42Actual.actualPlacement`, while preserving `theorem42Strong_of`). Do not waste effort trying to prove universal `graftPi1Target` over unconstrained `W : Graft`.

---

## 3. Inhabitance Audit: Actual Object vs Model Only

| R3 structure | Inhabited? | Actual object or model only? | Evidence / gap |
|---|---|---|---|
| `Row3Geometry` | Model only | **Degenerate 0-port model only** (`zeroTree`, `PortIndex zeroTree 1` empty) | `B4Model.geometry` (`R3CB4Model.lean:50-66`, `isEmptyElim` on every port field). Actual positive-port `Row3Geometry` is **OPEN** (`inwardTorus_in_nativeChart` checks only the torus). |
| `Row3AlgebraicDualOutput`, `Row3WhitneyDual` | Model only (vacuous on `zeroTree`) | **No actual positive-port inhabitant** | Open (`a9Target` / `CapInteriorSmoothingTarget` / `ParallelCapWhitneyPairingTarget`). |
| `MovedCores` | Model only | **Degenerate 0-port model only** (`zeroTree`) | `B4Model.movedCores` (`R3CB4Model.lean:68-88`, `isEmptyElim`). Actual producer `lemma31MovesTarget` is **OPEN**. |
| `SubTower` | **YES — ACTUAL** | **Actual object** (unconditional for all `Q, m, G, pin, a`) | `subTowerTarget_holds` (`R3CGraftInhabit.lean:24-25`, from `B7A.topologicalSubTower`). |
| `ChildCollar`, `CompressedUpper` | Conditional actual | **Actual topological paste** (`actualPlacement`), conditional on `theorem41Strong` | `actualChildCollar`, `actualUpper` (`R3CGraftInhabit.lean:89-107`). |
| `Graft` | Conditional actual | **Conditional on `theorem41Strong` + `actualPlacementSmooth`** | `actualGraft` (`R3CGraftInhabit.lean:130-134`); unconditional actual inhabitant **OPEN**. |
| `RestrictedTower` | **YES — ACTUAL** | **Actual object** (unconditional for all `Q, m, G, pin`) | `restrictTowerTarget_holds` (`R3CInhabit.lean:28`). |
| `CollarTorusPush` | **YES — ACTUAL** | **Actual object** (unconditional for every `I : InternalTower Q 3 T 3`) | `actualCollarTorusPush` (`R3CCollarPushWitness.lean:120-176`). |
| `CorrectedAnnulus`, `ImmersedCleanCollar`, `PortCollar`, `CollarChain`, `TriangularStage` | **NO** | **No inhabitant (actual or model)** | `PortCollar.ofFirst` and `collarChain_zero` are conditional reductions from `ImmersedCleanCollar`; `embeddedShadowStrong` / `collarCorrectionTarget` / `triangularStageTarget` are **OPEN**. |

---

## 4. Triage of the Open Leaves (`LEAVES_R3.md`)

(Note: `secondMeridianNullTarget`, `lowSpinePi1Target`, `torusOffTarget`, `row3OutputTarget`, `subTowerTarget`, `restrictTowerTarget`, and — in `R3CAudit2` — `geometricDualNegligibleTarget` plus `Simple/Dual/DoublePointChartsTarget` are already **PROVED**.)

- **FALSE as stated (must edit before dispatch):**
  1. `CapInteriorSmoothingTarget` (`A9AGlobalWindows.lean:205`) — refuted by shrunk aspherical `E.charts.regular` (`not_capInteriorSmoothing_of_aspherical_nbhd`).
  2. `torusCompressionBridgeTarget` (`R3CRow3.lean:31`) — refuted by the same shrunk `E.charts.regular` (`not_torusCompressionBridge_of_aspherical_nbhd`).
  3. `graftTarget` (B7b, `R3CGraft.lean:49`) — refuted by non-smooth topological `SubTower` reparametrization (`reparametrizeSubTower` + `vCrease_not_C1_halfSpace`).
- **UNPROVABLE via accepted route / over-quantified over degenerate inputs (edit before dispatch):**
  4. `lemma31MovesTarget` (B4a, `R3CRow3.lean:90`) — quantifies over arbitrary `E : Row3Geometry Q` with arbitrary `E.charts.regular` (no `RootChartsCompatible` / full interior coverage); shrinking `E.charts.regular` traps `M.core`/`M.dual` away from Whitney nullhomotopy disks.
  5. `ParallelCapWhitneyPairingTarget` (`A9AGlobalWindows.lean:213`) — same arbitrary `E.charts.regular` exposure (plus `E.core` lacks `off_boundary` in `Row3Geometry`).
  6. `graftPi1Target` (B7c, `R3CGraft.lean:56`) — unconstrained root block + arbitrary `TopologicalSubTower`; unprovable by `B7WholeExteriorRoof` without thinned-root provenance.
- **Hidden heavy obligation (mathematically true, risky to formalize as stated):**
  7. `towerNeighbourhoodTarget` (B5, `R3CRow3.lean:108`) — requires `R.tower : GeometricTower R.tree 2` (`0 < R.tree.kinkCount 2 v`), whereas `MovedCores` does not record `0 < (M.crossings a).count` (`R3CB4B5Pipeline.lean:39-47`). Mathematically `(M.crossings a).count ≥ Q.kinkCount 2 v ≥ 1` holds on `LowNonterminal Q 2` via Wall's `μ` self-intersection invariant, but proving that from scratch in Lean is a major detour when B4a naturally produces `0 < (M.crossings a).count` (Casson moves only add kinks).
- **Sound open leaves (no structural defect found):** `torusTransverseOnceTarget`, `CompatibleInwardGeometryTarget`, `row3AlgebraicDualTarget`, `a9Target`, `lemma31Target` (once B4a is scoped), `embeddedShadowStrong`, `collarCorrectionTarget`, `collarChainStepTarget`, `triangularStageTarget`, `addendumFiveTarget`, `addendumSevenTarget`, `visibleInfiniteBridgeTarget`, `terminalReductionTarget`, `terminalRow4Reduction`, `rootNormalizationTarget`, `connectedExteriorNormalizationTarget`, `basedContainmentNoLinkingTarget`.

---

## 5. Exact Mandatory Edits (`file:line`)

1. **`R3CRow3.lean:31,33` and `A9AGlobalWindows.lean:145-147,205-218`:** Scope `torusCompressionBridgeTarget`, `CapInteriorSmoothingTarget`, and `ParallelCapWhitneyPairingTarget` to chart systems covering `interior (Stage Q 2)` (or `RootChartsCompatible G.smoothStage E.charts`), OR specialize the two A9 auxiliary leaves to the chosen compatible geometry produced by `CompatibleInwardGeometryTarget`.
2. **`R3CRow3.lean:90-94,101-105` (`lemma31MovesTarget`, `lemma31Target`):** Add `interior (Stage Q 2) ⊆ (Subtype.val : Stage Q 2 → Handle Q) ⁻¹' E.charts.regular` (or `RootChartsCompatible G.smoothStage E.charts`, already available in `theorem41Strong_of` at `R3CAssembly.lean:47-48`!). Also strongly recommend adding `pos_crossings : ∀ a, 0 < (crossings a).count` to `MovedCores` (`R3CRow3.lean:65`) to discharge `B5.movedCrossingTree_low_iff` without formalizing Wall's `μ` invariant.
3. **`R3CGraft.lean:20,49-53` (`SubTower`, `graftTarget`):** Add block-interior smoothness (matching `R3CGraftInhabit.actualSubTower_block_interior_smooth`, `R3CGraftInhabit.lean:28-41`) to `SubTower`, OR specialize `graftTarget` to the canonical branch `B7A.topologicalSubTower`.
4. **`R3CGraft.lean:43-46,56-62` (`Graft`, `graftPi1Target`):** Add thinned-root provenance (`root_image` / `rootMap`) to `Graft` or specialize `graftPi1Target` to `actualGraft`, matching `B7WholeExteriorRoof`.
5. **`R3CCollars.lean:41-42` (minor doc fix):** Update the stale R2 doc-comment on `CorrectedAnnulus` so it accurately reflects `annulusInterior` (`Ioo 0 1`) instead of claiming tangent planes at the boundary circles.
