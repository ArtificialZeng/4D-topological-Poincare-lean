# Review of the Five Open I4 Leaves on R22 (`lead_h1_i4_chain_r16`)

**Scope reviewed (read-only):**
- [I4CRepairR22.lean](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CRepairR22.lean), [I4CStatements.lean](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CStatements.lean), [I4CObstruction.lean](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CObstruction.lean), [I4CWitness.lean](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CWitness.lean)
- **Compiled counter-instance probe (in review scope):** [ArchObstruction.lean](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/probe_i4/dev/probe/ArchObstruction.lean) (probe run `010-ArchObstruction`, **exit 0**, 69 s, standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`).

## Summary of Verdicts

| Leaf | Location | Verdict | Bet / Risk |
|---|---|---|---|
| `I4GeneratorBatchConnected R` | [I4CRepairR22.lean:143-156](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CRepairR22.lean#L143-L156) | **REJECT (FALSE — compiled refutation)** | **#1 FALSE** (proven false by arch obstruction + premature `∃ b` before `∀ X`) |
| `I4PreservesInv123 R` | [I4CStatements.lean:165-170](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CStatements.lean#L165-L170) | **ACCEPT WITH CHANGES** | **#2 MOST LIKELY FALSE** (quantifies over arbitrary `j : ℕ` and `∀ Res : HandleResultR2` without `Pairwise Disjoint (cocore i).set`) |
| `I4TunnelIsolatedFrontier R` | [I4CRepairR22.lean:128-138](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CRepairR22.lean#L128-L138) | **ACCEPT WITH CHANGES** | True as stated (via `.interior` 1-handles), but **too weak** as Step 1 for Step 2 (must also kill arch components in `frontier X ∩ V_s`) |
| `I4CompactH1FG U` | [I4CStatements.lean:115-117](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CStatements.lean#L115-L117) | **ACCEPT** | True (compact 5-manifold with corners) |
| `I4TraceH1Zero U` | [I4CStatements.lean:141-146](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CStatements.lean#L141-L146) | **ACCEPT** | True (`Res.retract_core` reduces `H₁(traceMinus, ∂⁻_n X)` to attaching disjoint 2-disks along `S¹` or inside `V_s`) |

---

## 1. Compiled Refutation of `I4GeneratorBatchConnected R` (**REJECT**)

### Mathematical obstruction (the arch / Mayer-Vietoris obstruction)
R22 correctly repaired the isolated-interior-frontier obstruction by requiring `FrontierComponentsMeetSide U (minusSide n) X` (every component of `frontier X` meets `V_s := sideSet U (minusSide n)` *at least once*). However, it missed the dual failure: **a single component of `frontier X` can meet `V_s` in two or more disconnected components `M₀ ⊔ M₁`!**

Concretely, inside any product chart `Φ : B⁴(0, 5) × [0, 1] ↪ X_init`, carve the open semicircular arch tube
$$\text{archPoly}_n(p, t) := (p_0^2 + 4 s_n(t)^2 - 1)^2 + p_1^2 + p_2^2 + p_3^2 - \frac{1}{16} < 0,$$
where `s_n(t) = t` (even `n`) or `1 - t` (odd `n`). For `X := archTail n Φ`:
1. The arch frontier `S³ × [0, 1]` is connected and meets `V_s` in **two disjoint 3-spheres** (`p₀ ≈ +1` in `M₀`, `p₀ ≈ -1` in `M₁`), so **`FrontierComponentsMeetSide U (minusSide n) X` holds**.
2. `X` carries an explicit mixed relative 2-disk `D : (D², S¹) → (X, ∂⁻_n X)` whose upper semicircle lies in `X ∩ V_s`, lower semicircle lies in `frontier X`, and corners `(±1, 0)` lie in `M₀, M₁`. Its boundary `∂[D] ∈ H₁(∂⁻_n X)` has nonzero image under the Mayer-Vietoris connecting map `H₁(frontier X ∪ (X ∩ V_s)) → H̃₀(frontier X ∩ V_s)`.
3. By `I3C.mixed_handleSiteR2_impossible`, **no `HandleSiteR2` has placement `.mixed s'`**. Every `HandleSiteR2 X N .subtract` site is `.interior` (disjoint from `V_s`), `.half s'` with `s' ≠ s` (disjoint from `V_s`), or `.half s` (already contained in `X ∩ V_s`).
4. Therefore, for **every** subtracted batch `S : Fin j → HandleSiteR2 X N .subtract` (of *any* `k`, *any* placement) and **every** `Res : HandleResultR2 X N .subtract S O` with `O ⊆ band R m b`, the strata-preserving core retraction `Res.retract_core` decomposes `traceMinus n X Res.tail = TA ∪ TB` with `TA ∩ TB ⊆ C₀ ⊔ C₁` (separated closed sets mapping under `r` into `M₀, M₁`). Gluing a lower semicircle on `TA` with a Urysohn upper semicircle on `TB` produces a continuous `Φ_map : traceMinus n X Res.tail → S¹` such that `Φ_map ∘ ι ∘ D|_{S¹}` is hemisphere-preserving (hence homotopic to `id_{S¹}`), forcing
   $$\text{integralRelativeHomologyMap } 2\ (\text{id}_X)\ (\text{subset\_minusBoundary\_traceMinus } n\ \text{Res.nested}) \neq 0!$$

### Compiled theorems ([ArchObstruction.lean](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy/probe_i4/dev/probe/ArchObstruction.lean), run `010-ArchObstruction`, exit 0)
- `Poincare4D.H1.Handle.I4C.ArchReview.arch_obstruction_batch_ne_zero` — general obstruction for any tail with separated `M₀, M₁` and mixed 2-disk `D` (axioms: `[propext, Classical.choice, Quot.sound]`).
- `Poincare4D.H1.Handle.I4C.ArchReview.archTail_obstruction_batch_ne_zero` — concrete polynomial arch tail `archTail n Φ` inside any `ProductChartInTail U X_init` (axioms: `[propext, Classical.choice, Quot.sound]`).
- `Poincare4D.H1.Handle.I4C.ArchReview.not_i4GeneratorBatchConnected_of_archWitness` — `ArchWitnessPacket R → ¬ I4GeneratorBatchConnected R` (axioms: `[propext, Classical.choice, Quot.sound]`).

### Secondary defect in `I4GeneratorBatchConnected R`
Line 144 of [I4CRepairR22.lean](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CRepairR22.lean#L144) also puts `∃ b, h ≤ b` **before** `∀ (X : Set (W U))`! Even after fixing the arch obstruction, a uniform `b` independent of `X` is questionable: a tail `X ⊇ W_h` can attach a frontier loop in `{f = h}` whose minimal null-homotopy in `W_h` climbs to arbitrarily high levels `b_X` depending on `X` (the premature `∃ b` was forced only by choosing `b₂` before seeing `Res₁` in `i4GeometryWR22_of_two_stage_leaves` line 173).

---

## 2. Assessment of the Remaining Four R22 Leaves

1. **`I4PreservesInv123 R`** ([I4CStatements.lean:165-170](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CStatements.lean#L165-L170)) — **#2 most likely false / unprovable as stated:**
   - Quantifies over arbitrary batch size `j : ℕ` and arbitrary `Res : HandleResultR2 X N .subtract S O`, while `HandleResultR2` ([H1HandleTargetR2.lean:157-168](file:///Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_handle_leaf/source/H1HandleTargetR2.lean#L157-L168)) **omits `Pairwise Disjoint (Res.cocore i).set (Res.cocore i').set`**. Both `I5X` and `I3C` deliberately restricted subtraction moves to singletons (`j = 1`) for this exact reason. Note also that `.half s` 2-handle subtraction is actually fine for `Inv3` when `j = 1` (attaching the 2-cell cocore in `V_s` is `π₁`-surjective on `V_s`, and the 3-cell half-cocore in `W U` is a `π₁`-isomorphism), so **restricting `I4PreservesInv123` to `j = 1` (and running Step 2 as a `seqProg` of singletons)** eliminates the overlapping-cocore hazard.
2. **`I4TunnelIsolatedFrontier R`** ([I4CRepairR22.lean:128-138](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CRepairR22.lean#L128-L138)):
   - Mathematically true via `.interior` 1-handles connecting each isolated interior frontier component to a component meeting `V_s` (which exists by `Inv2` + `ComponentsMeetFrontier`).
   - **Mandatory edit to make R22 work:** Strengthen Step 1 (as a finite `seqProg` of singleton `k = 1` moves, both `.interior` and `.half (minusSide n)`) so it establishes **both** `FrontierComponentsMeetSide` **and** injectivity of `π₀(frontier X ∩ V_s) → π₀(frontier X)` (merging multi-foot arches via `.half (minusSide n)` 1-handle subtractions!), before running Step 2 (`k = 2` interior subtractions). Also avoid `j ≥ 2` batches under arbitrary `HandleResultR2`.
3. **`I4CompactH1FG U`** ([I4CStatements.lean:115-117](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CStatements.lean#L115-L117)): **ACCEPT.** True for every compact neat `compactCompl X` (compact 5-manifold with corners).
4. **`I4TraceH1Zero U`** ([I4CStatements.lean:141-146](file:///Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16/source/I4CStatements.lean#L141-L146)): **ACCEPT.** True: `Res.retract_core` deformation retracts `(traceMinus, ∂⁻_n X)` onto `(∂⁻_n X ∪ ⋃ (S i).disk, ∂⁻_n X)` with disjoint 2-disks attached along `S¹ ⊆ frontier X` or contained in `X ∩ V_s`, giving `H₁ = 0`.
