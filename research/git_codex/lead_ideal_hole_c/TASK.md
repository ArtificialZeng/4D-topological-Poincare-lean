# LEAD-CX-HOLE-C (2026-11-10): prove the frozen `idealHoleCTarget` ((C′))

You are Codex, a proof engineer under the lead (Claude). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox: the boundaries below are binding. Nobody answers questions; when blocked, write
`HANDOFF.md` and stop.

## Boundaries

- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_hole_c` (this scope). Everything
  else on the machine is read-only. No Git state changes (`add`, `commit`, `push`, `reset`, `clean`, `checkout`, `stash`,
  `merge`, …). No installs, no toolchain or config changes, no sub-agents.
- Lean 4.35.0 through `python3 environment/build.py <Module>` (official: receipt in `build/`, object in `objects/`) and
  the probe `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (no receipt; iterate there). The environment is
  prepared and tested: `dev/probe/Imp.lean` imports everything you need (run 001, exit 0). Do not edit
  `environment/`. Do not rebuild dependencies. Caps 240 s / 8 GiB per module: split modules instead of raising caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. The frozen target must not be changed: it lives in the lead's module
  `IdealStepThreeTarget` (`Poincare4D.IdealDesign.idealHoleCTarget`), already on your `LEAN_PATH`.
- Three strikes: at most three failed OFFICIAL builds per module and at most fifteen failed probe compiles per
  module; then stop, record the last error and your diagnosis in `HANDOFF.md`. Never rerun a killed job unchanged.
- This is one leaf of Step 3 of Freedman §8 for the ideal design. The original theorem stays INCOMPLETE; report
  exactly what you proved.

## Deliverables

1. Modules in `source/` ending in `IdealHoleC.lean` with
   `theorem Poincare4D.IdealDesign.idealHoleC_holds : idealHoleCTarget`. `source/HoleCharts.lean` (the lead's draft of the
   level charts; official `-001` exit 0 here) is yours to extend or split.
2. `source/AuditIdealHoleC.lean`: a `run_cmd` gate that THROWS unless: `idealHoleC_holds` has type exactly
   `mkConst ``idealHoleCTarget`; the target comes from module `IdealStepThreeTarget`; every constant of your own modules
   (enumerate via `env.header.moduleData[i]!.constNames`) is not an axiom, not unsafe/partial/implementedBy, and has
   axioms within the three standard ones; the proof consumes `Poincare4D.RelLevelStages.relLevelPair_holds`
   (follow your own auxiliary declarations). Template:
   `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/AuditIdealHoleE.lean`.
3. `REPORT.md` (what is proved, every official receipt with exit code, every failure) and `HANDOFF.md` (status
   DONE/PARTIAL/BLOCKED, sha256 of every file you created or changed, failed-build counts per module, open points).

## The statement (read `IdealStepThreeTarget.lean` and `IdealHoleConeTarget.lean` in
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/`)

For `p ∈ P e`: `∃ Λ₀ > 1, ∀ lam₁ ∈ (1, Λ₀), ∀ qc` (quotient of `↥coreK` by `HoleCRel`: the disk `D = placedDisk p (θ e p)`
is one class, each element of Wh inside the closed hole `H = closedHole e p` is one class) `∀ qm` (quotient by
`HoleModRel … lam₁`: the disk, and the radial copies `holeRay e p lam '' E` of the face elements `E` for `0 < lam ≤ lam₁`),
`∃ a' : Xc ≃ₜ Xm, a' '' (qc '' holeSet e p) = qm '' holeSet e p`.

## Proof plan (the lead's design; every step checked on paper; follow it unless a step fails to compile)

Notation: `m = gapCentre e`, `j = gapHalfWidth e`, face level `c_d` = `rightEndpoint e` (`d = true`, branch `topBranch`)
or `leftEndpoint e` (`d = false`, `botBranch`); `c_d − m = ± j`. `holeRay e p lam X₀ = lift4 (pathMap p) (holeHom s m lam X₀)`,
height `m + lam (X₀.2.1 − m)` (`holeRay_height`). All lemma names below without a path are in the lead's module
`IdealHoleCone.lean` (same `source/` directory as above; read their statements there): `exists_face_margin` (gives ONE
`r₀ < 2` bounding every tube of depth one below `p` AND every Wh point of the faces), `disk_in_tube` (clearance `δ₀`),
`holeRay_mem_coreU`, `holeRay_notMem_disk`, `holeRay_inj`, `holeRay_height_mem_iff`, `holeRay_mem_closedHole`,
`holeRay_one`, `holeHom_zero`, `norm_holeHom_le'`, `face_norm_le`, `face_height`, `endpoint_of_mem_stages`,
`holeCRel_subset_mod`, `holeCRel_equivalence`, `holeModRel_equivalence`, `continuous_holeHom`,
`continuousOn_lift4_pathMap`, `isCompact_faceModel`, `isCompact_placedDisk`, `isClosed_ssp`, `ssp_symm/left/trans`,
`placedEdge_eq`, `lift4_mem_closedHole`, `gapCentre_eq`, `gapHalfWidth_eq`. From `IdealHoleE.lean`: `coreProj`,
`coreProj_of_mem`, `face_small_branch` (a model for step 5). From `ideal_step_one/source/IdealStageShrink.lean`:
`pathChart`, `placeChart`, `outer_unit_mem_openT`, `outer_unit_ne`, `first_step_anti`, `piece_subset_chart` (its proof
shows how a point of a child tube is `pathMap r (outer st w)` with `w ∈ levelTube (1/64)`, via `stepMap_eq`,
`norm_twist_gauge`, `tubeChart_mem_levelTube`), `finite_chartIdx` and `idealStageShrink_holds` (the `Fin n` bookkeeping
to copy). From `BranchWh.lean`: `branchWh_holds` (clauses 2, 3 = the face elements are the classes of the branch
systems), `isPieceSystem_below` (copy its use of `hP.ext`, `hP.ancestor`), `tube_append_subset`.

0. `Λ₀ := min (min (1 + (2 − r₀)/4) (1 + δ₀/j)) 2` as in `idealHoleCone_holds`. Given `lam₁`, put `Λ := (lam₁ + Λ₀)/2`.
   Every ratio used below lies in `(0, Λ]`, so for face points `X₀ ∈ faceModel e` with `‖X₀.2.2‖ ≤ r₀`:
   the ray point is in `coreU`, not in `D`, `(lam, X₀) ↦ holeRay` is injective, it is in `H` iff `lam ≤ 1`.
1. Factor map: `compactQuotient_holds.2.2 qc qm …` (see `QuotientShrink.lean`, `exists_induced`) gives continuous
   `a : Xc → Xm` with `a (qc x) = qm x` (uses `holeCRel_subset_mod`); `a` is surjective; `Xc`, `Xm` are compact
   (`isCompact_range`). Apply `relLevelPair_holds` to `a`, `C := qc '' holeSet e p` (closed), `A := frontier C`, with
   `ε = 1` at the end: its conclusion `e '' C = a '' C` is the goal.
2. Singleton classes. `U₀ := {x | x ∈ coreU ∧ x ∉ D ∧ ¬ (x ∈ H ∧ ∀ n, SameStagePiece P n x x)}` is open; a point of `U₀`
   is alone in its `HoleCRel` class (use `closedHole_saturated`). Every ray point with ratio in `(0, Λ] \ {1}` over a
   face point of norm `≤ r₀` lies in `U₀` (heights: `m ± lam·j` is an end of the gap only for `lam = 1`).
   `quotientChart_holds` on `{x : ↥coreK | ↑x ∈ U₀}` composed with the inclusion chart of `coreU` (toFun `coreProj`,
   invFun `Subtype.val`) gives `k : OpenPartialHomeomorph Ambient Xc`, `k.source = U₀`, `k x = qc (coreProj x)`.
   Write `Gc lam X₀ := qc (coreProj (holeRay e p lam X₀))`, `Gm` likewise with `qm`; `a (Gc lam X₀) = Gm lam X₀`.
   `Gc` is injective in `(lam, X₀)` on ratios in `(0, Λ] \ {1}` and face points of norm `≤ r₀`.
3. Model piece systems (model coordinates of the tube of `p`, shifted by one depth):
   `modelIdx d k := {r | p ++ r ∈ P (e ++ branchWord (branch d) (k + 1))}` with pieces `tube3 r = pathMap r '' stageT`.
   It is an `IsPieceSystem` (finite: injective preimage; compact `isCompact_tube`; connected
   `isConnected_stageT.image _ (pathMap_continuousOn r)`; disjoint from `hP.disjoint_tubes` and
   `pathMap (p ++ r) = pathMap p ∘ pathMap r`; nest from `hP.ext` + `hP.ancestor` as in `isPieceSystem_below`).
   All its pieces have model norm `≤ r₀`. For `x, y` in one class of the system, the lifts of `(x.1, c_d, x.2)` and
   `(y.1, c_d, y.2)` are in one stage piece at every depth (clause 2/3 of `branchWh_holds`), and conversely the
   class of a face Wh point is of this form (same face, same model tubes at every depth).
4. Charts for a depth `K`: index `(d, σ, r, st)` with `r ∈ modelIdx d K`, `∃ v, r ++ st :: v ∈ modelIdx d (K+1)`,
   `σ` = inside/outside. Chart `Φ := (holeChart e p r st c_d _ h_σ).trans k`, where `h_σ = plH` through the nodes
   inside `(λlo/2, λlo, 1 − δ, 1 − δ/2)`, outside `(1 + δ/2, 1 + δ, lam₁, lam₁ + γ)` (`HoleCharts.lean`:
   `holeChart_apply : holeChart … q = holeRay e p (h q.2.1) (chartFace r st c q)`, `holeChart_source`).
   So `Φ q = Gc (h q.2.1) (chartFace r st c_d q)` for all `q`; `solidTorus 1 ⊆ Φ.source`; for `q ∈ solidTorus 1` the
   face point `chartFace …` has its spatial part in `tube3 r` (norm `≤ r₀`) and `h q.2.1 ∈ [a₀, a₃]`.
   You need extra facts on `plFun`: values in `[a₀,a₁]`, `[a₁,a₂]`, `[a₂,a₃]` on `[-1,-1/2]`, `[-1/2,1/2]`, `[1/2,1]`;
   every `lam ∈ [a₀,a₃]` is `plFun t` with `|t| ≤ 1`, and `|t| ≤ 1/2` iff `lam ∈ [a₁,a₂]`;
   `|plFun t − plFun t'| ≤ 2 |t − t'|` when all slopes are `≤ 2` (`plFun_sub_le`).
5. Smallness. (i) `Gc`, `Gm` are uniformly continuous on `Icc 0 Λ ×ˢ {X₀ ∈ faceModel e | ‖X₀.2.2‖ ≤ r₀}` (compact;
   continuity through `continuous_holeHom`, `continuousOn_lift4_pathMap`, `norm_holeHom_le'`; the ray point is in
   `coreK`, at ratio `0` because it is in `H`). Get `η_c`, `η_m` for `ε/3`. (ii) `pieceSmall_holds` on the model system
   with parameter space `↥(Icc 0 lam₁)` and `(μ, x) ↦ Gm μ (x.1, c_d, x.2)`: constant on classes (ratio `0`: both are
   edge points, hence in `D` (`holeHom_zero`, `placedEdge_eq`, the edge lies in the disk); ratio `> 0`: third
   alternative of `HoleModRel`) gives `N_m`: tubes of depth `≥ N_m` have `Gm μ`-images of diameter `< ε/3` for all
   `μ ∈ [0, lam₁]`. (iii) the same with `Gc` at the single ratio `1` gives `N_c`. `K := max` of these over both faces.
   Constants: `λlo := min (η_c/4) (1/4)`, `δ := min (min (η_c/4) (1/4)) ((lam₁ − 1)/4)`, `γ := min (η_m/2) (Λ − lam₁)`,
   `s := min (min (η_c/8) (η_m/8)) (min (λlo/2) (δ/2))`.
6. The six hypotheses of `relLevelPairTarget`:
   * sources: step 4. * pairwise disjoint: `Gc` injective; different faces have different levels, different sides
   disjoint ratio ranges, different `r` disjoint tubes, same `r` and different `st`: `first_step_anti`,
   `outer_unit_ne`, `pathMap_injOn`. * disjoint from `frontier C`: inside ray points lie in
   `qc '' {x | ↑x ∈ U₀ ∩ W}`, `W := levelProd (pathChart p) (Homeomorph.refl ℝ) '' {‖w‖ < 2, height in the open gap}`,
   open by `isOpen_image_of_singleton_fibres` and contained in `C`; outside ray points are not in `C` (height off the
   closed gap; `C` closed so `frontier C ⊆ C`). * vertical: same face point, `|Δlam| ≤ 4s < η_c`. * slabs (in `Xm`):
   with `μ := min lam lam₁`: `Gm lam X → Gm μ X` (`≤ γ < η_m`), `Gm μ X → Gm μ X'` (step 5 ii), `Gm μ X' → Gm lam' X'`
   (`≤ γ + 2s < η_m`). * fibres: a nontrivial fibre of `a` is contained in `{Gc lam Z₀ | Z₀ in the class of X₀}` for
   one ratio `lam ∈ (0, lam₁] \ {1}` and one face Wh point `X₀` (unfold `HoleModRel`; `holeRay_inj`, `face_norm_le`).
   The class lies in one tube `r ++ st :: v` of depth `K + 1`, hence in the chart `(d, σ, r, st)`.
   `lam ∈ [a₁, a₂]` of a chart: first alternative (`t` with `h t = lam`, `|t| ≤ 1/2`, points `(w.1, t, w.2)`,
   `w ∈ levelTube (1/64)`). `lam ∈ [a₀, a₁) ∪ (a₂, a₃]`: second alternative with `S` = the level `t` of `solidTorus 1`;
   smallness in `Xc`: near the apex (`lam ≤ 2 λlo`) every `Gc lam X` is within `ε/3` of the class of the disk
   (`Gc 0 X` is the same point for all `X`); near a face (`|lam − 1| ≤ 2δ`) use `Gc lam X → Gc 1 X → Gc 1 X' → Gc lam' X'`
   (step 5 i, iii). `lam < λlo/2` or `|lam − 1| < δ/2`: third alternative (the fibre misses every chart by
   injectivity of `Gc` and the ratio ranges; diameter `< ε` as in the two smallness arguments, `Gc 1 Z₀` being
   constant on the class by the third alternative of `HoleCRel`).

Lean 4.35 notes: no `π`/`λ` as identifiers; `push_neg` → `push Not`; `continuousOn_iff_continuous_domRestrict`;
`Set.domRestrict`; `simp only [coreProj, h, ↓reduceDIte]`; give binder types in `fun x : ↥S => …`; use
`isCompact_iff_compactSpace.1 isCompact_coreK` for `CompactSpace ↥coreK`; `Finite.equivFin` for `Fin n` indices.
Suggested modules (each well under the caps): `HoleCharts` (+ window lemmas), `HoleCModel` (steps 2–3, 5),
`IdealHoleC` (steps 0–1, 4, 6). Final message: status, `HANDOFF.md` path, official exit codes.
