# Actual Type-II first-component descendant trace and native next inverse

Task **CL-ACTUAL-TYPE-II-RAMIFIED-COMPONENT-DESCENDANTS**. The existing Claude proof engineer is the sole author, in the exclusive new worktree scope `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_type_ii_ramified_component_descendants`. Root registers and approves the work in shared Git. This shared-Git contract is the actual root dispatch; it is not an author ACK. Preserve other scopes, source choices, prior checkpoints, historical attempts, and the existing author's session. No model restart or new host.

The source-bound ramified predecessor is Claude candidate `91cf116477dae14b9e85e4dca40ce8f8ed6f8cf6`, handoff `a88d76dcf4d4c83ab7c0c9e4ae00e786d8e1fa7b`. Its actual source integration is d1f1e2be4deba647308bb97b84470e73c2277416, independent scoped SOURCE+EVIDENCE review PASS; no independent rebuild. The original hatch/guard/unary predecessor is accepted in integration `b1c6638ee6d70b5f411409ed4036be16a38dff79`, Claude `d351853d4ac59240d634ac4a76af0ace71a104c9`. Consume these producers. Keep the actual original `T,D,w,L,h,v₀`, the old parent sign and the first and subsequent child signs separate, and all source parameters and original `stdPath` placements.

## Freeze the exact bounded raw and complete expanded literal

Use `source/TypeIIComponentDescendantTarget.lean` and `source/TypeIIComponentDescendantFullLiteralTarget.lean` for `originalRamifiedComponentDescendantTraceTarget` and its complete literal. The raw may use owned helpers for common index casts and formulas. The literal must independently write out the full quantifiers, definitions, original parameter read, both inclusions, strict ambient interior, and second inverse formulas. It may use existing upstream original symbols such as `descPiece`, `stdPath`, `relStd`, `childPhase`, `phaseExponent` and `tubeChart`. Expand any owned helper and the displayed branch formulas by local lets. Prove an `Iff.rfl` or exact propositional equality in the eventual official gate.

Notation follows the existing Lean modules. For
`T : LevelTree`, `D : ℕ`, `w : Vertex T (D+1)`, `L : ℝ`, `h : Bool`, and `v₀ : Desc T D w 0`, put `d := D+1`, `d₁ := d+1`, `B₂ := closedBall (0:ℂ) 2` and `Parameters = Real.Angle × B₂`. Let `a := (T.children d v₀.val).1`, `k := (T.children d v₀.val).2`, `sign := T.sign d a`, `m := sign k ^^ true`. The original `v₀.property` is `a = w`. The only geometric premise for the selected first port is the actual existing `phaseBudget k < 1 ∨ T.kinkCount d w ≤ 9`. In particular an arbitrary first port of width greater than 9 is covered here only with the proved explicit budget. There is no extra restriction on any *next* port in the guard below.

### 1. One exact native parameter family on the fixed first component

For each `b : Bool`, `ξ : B₂`, define all of the following by the same formulas as the accepted raw. `C_s = conjIf s` and `e = angleH`.

```text
W_b(ξ) = (if b then -lq else lq) + (wtr : ℂ) * ξ
v_b(ξ) = C_m W_b(ξ)
z_b(ξ) = diskUinv (parentSign T D w) (hatchAngle h)
         (childA k + childC (n := T.kinkCount d a) • v_b(ξ))
G_b(ξ) = hatchMap h (z_b(ξ))
α_b(ξ) = hatchAlpha h - phaseLift sign k (v_b(ξ))
σ_b(ξ) = if b then (9π - 3/4 - α_b(ξ))/4 else (α_b(ξ) + 3π - 3/4)/4
ζ_b(ξ) = if b then frameInv (AIII α_b(ξ)) true ξ else frameInv (AI α_b(ξ)) false ξ
c_b(ξ) = C_(sign k) (((e (σ_b(ξ) : Real.Angle) ^ 2)⁻¹ : Circle) * ζ_b(ξ))
```

In the last line coerce the Circle factor to ℂ before multiplying. The literal `phaseLift` is the full finite sum over `ℓ : Fin (T.kinkCount d a)` with zero at `ℓ=k`, actual factor `d_ℓ(v)=1+[7/(32(k-ℓ))]v` and term `(phaseExponent (sign ℓ) : ℝ) * Real.arctan ((d_ℓ v).im / (d_ℓ v).re)`. The literal budget is the finite sum with zero at `ℓ=k` and term `238/(2048*|(k.val:ℝ)-(ℓ.val:ℝ)|-119)`. Preserve the first-port phase and the actual original signs. No constant-angle replacement.

Produce one family `P : Bool → B₂ → Parameters` with its displayed first coordinate `-(σ_b(ξ):Real.Angle)` and second complex coordinate `c_b(ξ)`, for every point including the closed-disk boundary. Supply the original lift `zB : B₂` with `(zB:ℂ)=z_b(ξ)` and
`hatchParam T D w h zB = stdPattern sign k (P b ξ)`, with uniqueness of the child parameter in `Parameters`. This is a construction from `ramifiedChild_holds` and its actual norm bounds, not an additional input. The `P` witness may be chosen pointwise using the proved unique preimage. If convenient use the explicit subtype parameter with the norm proof and identify it with the unique existing witness by `Prod.ext` and `Subtype.ext`.

On these exact points, prove the full original read
```text
sourceRead T D w L (G_b ξ) = toPair (stdPath T d₁ v₀.val (P b ξ)).
```
Use `read_hatch`, the displayed exact child equality, and the original first `stdPath` step with `v₀.property`. This equality must carry the same `P` used in all remaining clauses. Do not pick a replacement first parameter per depth.

### 2. Fixed-first-ancestor descent for all original finite depths

For `j : ℕ` and `u : Desc T D w j`, its literal vertex `u.val` has depth `d + (j+1)`. Set
`u′ : Vertex T (d₁+j)` by transporting that value along the arithmetic equality `d + (j+1) = (d+1)+j` (the direction follows `Nat.add_right_comm d j 1` after the definitional addition reduction). A transparent cast helper is allowed in raw, but spell out the same cast in the full literal. Use the routing hypothesis
`ancestor T d₁ j u′ = v₀.val`. This specifies the actual first port of the displayed original descendant. It supplies no successful geometry.

With `E_b(j,u) := descPiece T D w L j (h,u) ∩ range (G b)`, prove the exact source formula
```text
E_b(j,u) = G b '' {ξ : B₂ | P b ξ ∈ range (relStd T d₁ j u′)}.
```
Prove both directions on the actual source sets. Use `stdPath_ancestor T d₁ j u′`, the already proved original source read on the component, and injectivity of `toPair` and `stdPath T d₁ v₀.val`. The `u′` tube and the original `u.val` tube are the same after transport. Within the image, use injectivity of the actual `G b` from `ramifiedComponent_holds` if a pointwise membership iff at a given `ξ` is needed. Return that pointwise iff as a separate field for later consumers.

Prove both `E_false(j,u)` and `E_true(j,u)` compact and disjoint, with their union exactly the original `descPiece T D w L j (h,u)`. For coverage, use the actual ancestor tube containment via `stdPath_range_subset_ancestor` to prove that this original source piece lies in `descPiece T D w L 0 (h,v₀)`, then use the predecessor's exact two-disk union. Compactness follows from the original compact source piece and the compact, hence closed, component image. Original same-depth distinct descendants remain disjoint after intersection; if exposing a family disjointness field, use the existing `disjoint_descPiece`.

For `u : Desc T D w (j+1)` and its actual `par T D w j u`, with the same fixed first ancestor, prove
```text
E_b(j+1,u) ⊆ interior (E_b(j,par T D w j u)).
```
Here `interior` is in the original ambient source `ℝ × ℝ`. Use `desc_nested`. A point of the branch lies in the open set consisting of the old parent's interior minus the closed opposite first disk. This open set lies in the same parent refined piece, using coverage of the old parent by the two first disks. This justifies ambient strict nesting without assuming an interior point of a closed disk. The first-ancestor routing equality for both displayed vertices may remain explicit in this bounded contract if proving invariance under `par` needs a separate arithmetic transport. A later full refined index must prove canonical routing and retain any unbudgeted first port as an unsplit label. Do not present this fixed-port result as coverage for all first ports.

### 3. A real depth-one consumer with the original second-port inverse

Specialize the same source formula to `j=1`, with the same `v₀` and `u : Desc T D w 1` routed through it. For the actual `u′ : Vertex T (d₁+1)` put `a′ := (T.children d₁ u′).1`, `k′ := (T.children d₁ u′).2`, `sign′ := T.sign d₁ a′` and `m′ := sign′ k′ ^^ true`. The routing equality is the actual `a′=v₀.val`. For any `b,ξ`, read `(θ,Z) := toPair (P b ξ)` and define
```text
v′ := (childC (n := T.kinkCount d₁ a′))⁻¹ • (Z-childA k′)
y′ := (angleH.symm ((childPhase sign′ k′ v′)⁻¹ * angleH θ), conjIf m′ v′)
x′ := tubeChart.symm y′
c′ := conjIf (sign′ k′) ((((angleH x′.1 ^ 2)⁻¹ : Circle) : ℂ) * x′.2)
```
The actual point `G_b(ξ)` belongs to the original depth-one source piece exactly when `y′ ∈ tubeChart.target ∧ ‖x′.2‖ ≤ 2`. Under that guard, return the norm bound `‖c′‖≤2` and the unique `p′ : Parameters` with first coordinate `-x′.1`, second complex coordinate `c′`, and `stdPattern sign′ k′ p′ = P b ξ`. Keep the genuine second signed phase `childPhase sign′ k′ v′` and both guard clauses. Use `relStd` at one step and the already proved `inverse_holds`, canceling `toPair` only by its actual injectivity. The second angular coordinate depends on `ξ`. Even two budget bounds smaller than 1 do not supply the generic-angle hypotheses for a second component theorem. No rotated-stage recursion may be substituted.

## Exact source dependencies and gate

- `actual_type_ii_ramified_hatch_components/source/TypeIIRamifiedHatchTarget.lean:59` and `:94`, `:114` contain the actual factor and component/child contracts. Theorems `Poincare4D.ActualTypeIIRamifiedHatch.ramifiedComponent_holds` and `ramifiedChild_holds` are in `TypeIIRamifiedComponents.lean` and `TypeIIRamifiedChild.lean`.
- `actual_type_ii_hatch_meridian/source/TypeIIHatchMeridian.lean:145` (`read_hatch`), `:154` (`descPiece_eq`), `:281` (`inverse_holds`), `:355` (`successor_holds`). The original `toPair_injective` is in `TypeIIFirstHeight`.
- `depth_design/DepthTubes.lean:108–146` has the original `ancestor`, `relStd`, `stdPath_ancestor`, `stdPath_range_subset_ancestor`. `depth_design/DepthDesignContract.lean:100` has `injective_stdPath`.
- `actual_type_ii_descendant_trace/source/TypeIIDescendantTraceTarget.lean:48–56` has the exact `Desc`, `par`, `descPiece`. `TypeIIDescendantTrace.lean:140`, `:146`, `:196` give compactness, same-depth disjointness and `desc_nested`.
- Module names are imported from the single already pinned predecessor object chain. Preserve its real Mathlib overlay and any explicit aliases. Copy the predecessor's source-bound build wrapper into the new scope, adjust only scope paths, allowed module names and new owned objects, and retain Lean 4.35, 240 seconds, 8 GiB, 8M heartbeats or any stricter inherited limit.

After creating the exact two raw files and setting the new scope-local build environment, run from the new scope:
```sh
python3 environment/build.py TypeIIComponentDescendantTarget
python3 environment/build.py TypeIIComponentDescendantFullLiteralTarget
```
Record exact target hashes, frozen source bytes, both official receipts, snapshots, environment and objects, plus an actual ACK/raw review request by shared Git. **Wait for explicit root raw/Core approval before the first proof compilation.** After approval, suggested module names and commands are:
```sh
python3 environment/build.py TypeIIComponentDescendantRead
python3 environment/build.py TypeIIComponentDescendantCore
python3 environment/build.py TypeIIComponentDescendantLiteral
python3 environment/build.py AuditTypeIIComponentDescendant
```
Register any additional bounded helper module in the build wrapper before using it. Keep every failed probe and numbered receipt. Official author gate must verify exact target and full literal, declaration origin, real consumption of the old native child and original descendant suppliers, standard-three axioms and safety for all owned declarations, actual dependency closure, and complete source/snapshot/environment/log/object binding. Report actual compile status, writer ACK and handoff. Independent source review is separate from independent rebuild.

The deeper refined pieces may be empty or disconnected. This proves fixed-first-ancestor source read, exact finite-depth refinement and the guarded original next child read. Canonical all-port refined indexing, actual relevel on that index, cross-depth contraction or singleton control, survival of both branches, radial identification, hairs, mapping cylinder, Casson standardness, DET, cancellation and Freedman's full theorem remain open. No public push, unsafe, sorry/admit/sorryAx, or unproved new mathematical axioms.
