# CL-ACTUAL-DEPTH-DESIGN — proposal: compatible framed choices through depth (spec phase first)

- Status: **dispatched** by root `8bac9e4f6` (BRIEF `coord/dispatch/claude-actual-depth-design/BRIEF.md`) with a
  CORRECTED contract: tubes are matched setwise at every depth, with the boundary marking pointwise, the deepest level
  pointwise, and the increment supported in the standard depth-`D` tubes. Exclusive scope:
  `research/git_claude/depth_design/`. The ACK is in that scope. The proposal text below is kept for the record. Its
  item 2 (pointwise at all depths) is superseded by the BRIEF.
  - CP0 is DELIVERED: `5b240dd3d`. `hPhi` is discharged, the `nodeEmbedding` identity and the forced-pattern
    diagnostic are proved, and the corrected contract is stated.
  - CP1 is DELIVERED: `650cc720b`. It proves the disjoint nested standard tubes, 3D invariance of domain, and that each
    frontier lies in its boundary-torus image.
  - CP2 is DELIVERED: `a22f5fa46`, receipt DD-CP2. It gives the finite supported pasting, and `depthDesignFamily T` for every `LevelTree`.
    It is finite only.
  - CP2a: `f792ba632`, receipt DD-CP2a. It is the same family on the root boundary sphere, on the ORIGINAL `nodeEmbedding` cofaces
    (`rootDepthDesign`). It is finite only.
- Owner (proposed): Claude, `agent/claude`. Proposed reviewer: Codex.
- Proposed write scope:
  - `research/git_claude/depth_design/`;
  - this file;
  - `coord/handoffs/CLAUDE-DEPTH-*.md`.
- Dependencies: CL-ACTUAL-MULTICHILD-FRAMED, i.e. CP2 `f74f3193d`, MC3 `baace60b6` and MC4 `5d744cd4e`. Like those, it
  is conditional on Codex's open `FullProductExists`, at both signs.
- Real consumer: the next item after the multi-child comparison in `coord/dispatch/claude-actual-signed-coface/BRIEF.md`
  ("compatible choices through depth"). Freedman 1982 footnote 8 (printed p.395) gives `X_n = ∂W_n ∩ ∂H`.

## The objects (all already in Lean, MC4)

- For a vertex `w` at depth `d ≥ 1`, let `(v_0, k_0), …, (v_{d-1}, k_{d-1})` be its ancestor ports, read from
  `T.children`. Define:
  - `actPath T d w := patternAct (sign v_0) k_0 ∘ ⋯ ∘ patternAct (sign v_{d-1}) k_{d-1}`, the ACTUAL pattern;
  - `stdPath T d w := patternStd (sign v_0) … k_0 ∘ ⋯`, the STANDARD pattern. It is explicit through `patternStd_eq`.
- By induction on `nodeEmbedding_child_pattern`, `nodeEmbedding T d w (cofaceParam _ a) = cofaceParam root (actPath a)`.
  So every actual depth-`d` coattaching solid torus lies in the root's coattaching solid torus as `actPath(Parameters)`.

## Proposed bounded first checkpoint (specification, not proof)

Deliver a typechecked contract with:
1. `actPath` and `stdPath`, together with the PROVED identification of `nodeEmbedding` with `actPath` above.
2. `DepthDesign T D`: there is one `G : Parameters ≃ₜ Parameters` that fixes `Angle × sphere 0 2` pointwise and
   satisfies `G ∘ actPath T d w = stdPath T d w` for all `d ≤ D` and all `w` at depth `d`. It comes with the
   compatibility clause `G_{D+1} = G_D` off the standard depth-`D` tubes.
3. The lift to the root boundary sphere. On the attaching solid torus the lift is the identity. On `CofacePart`, it
   is `cofaceHomeomorph ∘ G ∘ cofaceHomeomorph⁻¹`. The two pieces are pasted along the explicit torus, and the result
   sends every actual depth-`≤ D` coattaching torus to its iterated standard tube.

## Proof route (later checkpoints)

The proof is by induction on `D`, with `G_0 = id`.
- At each standard depth-`D` tube `U_w = stdPath w (Parameters)`, patch by `stdPath w ∘ P_w ∘ (stdPath w)⁻¹`, and
  take the identity elsewhere. Here `P_w` comes from `tree_nodePattern` and fixes the boundary torus.
- **Needed topological fact:** `frontier U_w ⊆ stdPath w (Angle × sphere 0 2)`. This is invariance of domain in
  dimension 3. The library has `DifferentialGeometry/Topology/InvarianceOfDomainManifold.lean`, with
  `invariance_of_domain_isOpen_image` and `invariance_of_domain_isOpen_image_of_finrank_eq`. It applies in local
  `ℝ × ℂ` charts of `Angle × ball 0 2`. The standard tubes lie strictly inside, by the block-base bound
  `block_base_lt`.
- Disjointness of distinct depth-`D` tubes follows from `disjoint_targetBlocks` at the branching node and injectivity
  of the outer `stdPath`.
- Then `G_{D+1} ∘ actPath(child) = stdPath w ∘ P_w ∘ patternAct = stdPath(child)`.

## Spec questions to settle in the first checkpoint

1. Whether the iterated `stdPath` is the tower of recursive ramified Whitehead tori with preferred zero framings of
   Thm 5.1 (pp. 393–395). Each level uses the zero-framed `target` parametrization, the explicit block placement and
   `innerPhaseExtension`.
2. Whether the consumer needs the finite-stage family `G_D` only, or also a limit on the complement of the limit set.

## Not in scope

The following stay out of scope:
- the τ-labelled six-stage dyadic control (pp. 398–400) and radial coherence (pp. 401–402);
- `FullProductExists` (Codex);
- Casson standardness, DET and Poincaré.
