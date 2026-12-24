import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4CrossNoPingPong_Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_BalancedDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Seam_CrossIndexSep4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_DualGaugeObstruction4D
import Submission.P4D.OAI.DifferentialTopology.Handles.NewCap

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Single-Index Seal Analysis, Opaque-`Z_prot` Obstruction Diagnosis & Finite-2D-Obstacle Reduction (`OAI_SwarmL4SingleSeal_ObstructionAndReduce4D`)

Provides four machine-checked results directly addressing Frontier #5
(`P1BSeparatedGeometricTowerAssemblyV3_v2`) on top of the hot `.direct/` artifacts
(`OAI_SwarmL4CrossNoPingPong_*`, `OAI_SwarmL4Seam_*`, `OAI_SwarmL4Disk_*`,
`OAI_SwarmTower_*`):

1. **Section 1 — Formal Diagnosis of the Opaque-`Z_prot` Obstruction in `SwarmL4SingleIndexBuilderSeam`**:
   - `l4SingleSeal_preOutletCap_continuousDisk_compl`: any `SwarmL4SinglePreOutletCap T t`
     whose core avoids `Z_prot` induces a continuous disk `ClosedD2 → Z_protᶜ` bounding the
     terminal circle `T.Φ ∘ (T.tower.terminalBoundary t).circle ∘ l4BoundaryUnit_A8`.
   - `l4SingleSeal_no_disk_of_nonzeroWinding_retract`: general `S¹`-retract obstruction via
     `swarm_disk_rotation_no_nonzero_turn` — no continuous disk in `U` can bound a circle
     mapped with nonzero winding degree by a continuous `π : U → unitCircle`.
   - `l4SingleSeal_opaqueZ_obstruction_of_circleRetract`: directly refutes the single-index
     claim of `SwarmL4SingleIndexBuilderSeam` at `Z_prot := Uᶜ` whenever ANY open neighborhood
     `U ⊇ l4CrossBaseCarrier T` admits a continuous `π : U → unitCircle` with nonzero degree
     on a terminal boundary circle `t : T.tower.Terminal`.
   - `l4SingleSeal_modelTorus_noDiskInCompl`: concrete unconditional witness in `complexTwoSpace`:
     on the open neighborhood `U_model := {p : complexTwoSpace | p.2 ≠ 0}` of the Stage-3
     punctured torus `S¹ × S¹` union its `.first` cap `D² × {1}`, the closed complement
     `Z_model := U_modelᶜ` is disjoint from `(S¹ × S¹) ∪ (D² × {1})`, yet NO continuous disk
     `ClosedD2 → U_model` can bound the `.second` circle `u ↦ (1, u)`.
   - `l4SingleSeal_opaqueZ_forces_prefix_inessential`: proves via
     `l4Cross_build_level4Only_of_singleIndex` + `swarm_exists_inward_fixedCollar_seamRelative`
     + `Tower.Admissible.inessentialNeighborhood_truncate` that any `SwarmL4SingleIndexPreCarrierOn T ε_T`
     avoiding `Z_prot := Uᶜ` forces a 4-level `OAIInwardTowerChart` inside `U ∩ OG.obstacleWExtᶜ`
     whose 3-level `[.uncapped, .uncapped, .partiallyCapped]` prefix has an inessential
     neighborhood (`HasInessentialNeighborhood C.W y.support`).

2. **Section 2 — Shell-Band Locality & Strict Finiteness of All Interacting Obstacles**:
   - `l4SingleSeal_sepShellBand_disjoint_of_dist_ge3`: distinct shells at distance `≥ 3`
     (`m + 3 ≤ n ∨ n + 3 ≤ m`) have strictly disjoint `sepShellBand δ` intervals.
   - `l4SingleSeal_interacting_indices_finite`: for every shell `m : ℕ`, the set of ALL
     indices `l : OG.κ` whose shell band meets `sepShellBand ε_T m` is **FINITE** (strictly
     contained in the union of shell fibers `n ≤ m + 2`).
   - `l4SingleSeal_closedUnion_eq_finite_on_band`: inside `r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)`,
     every infinite global chromatic union `⋃ l ∈ S, A l` equals a **FINITE** union over
     nearby indices `l ∈ S` with `|shell l - shell k| ≤ 2`.

3. **Section 3 — AGY #15 (`OAI_SwarmL4Seam_*`) ↔ AGY #28 (`OAI_SwarmL4CrossNoPingPong_*`) Bridge & Unconditional Raw Data**:
   - `l4SingleSeal_singlePreOutletCap_of_actual` / `l4SingleSeal_actualPreOutletCap_of_single`:
     lossless two-way bridge between `SwarmL4ActualPreOutletCap` and `SwarmL4SinglePreOutletCap`.
   - `l4SingleSeal_singlePreOutletCap_of_zeroWinding`: direct zero-winding packaging into
     `SwarmL4SinglePreOutletCap` (wrapping `l4Seam_actualPreOutletCap_of_zeroWinding` with zero
     manual `θ₀` construction).
   - `l4SingleSeal_unconditional_rawL4_duals_and_threeLevel`: unconditionally constructs from
     the frozen V2 Frontier #5 inputs ALL AT ONCE: pairwise-disjoint re-rooted 3-level charts
     `T k` in pairwise-disjoint open rooms `U_base k`, balanced closed dual spheres `S_bal k`,
     and initial smooth generic Level-4 cores `g_{k, t}` from `OG.one_connected_compl_eta`.

4. **Section 4 — Repaired Non-Vacuous Finite-2D-Obstacle Seam (`SwarmL4Finite2DObstacleSeam`) → Literal `P1BSeparatedGeometricTowerAssemblyV3_v2` & `hP1B_v3`**:
   - Replaces AGY #28's uninhabitable opaque-`Z_prot` quantifier with a strictly **FINITE**
     set `L_near : Finset OG.κ` of nearby foreign 3-level bases (`|shell l - shell k| ≤ 2`,
     `k ∉ L_near`) and a strictly **FINITE** family `C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap`
     of pairwise open-core-disjoint, base-disjoint frozen Level-4 pre-caps on `L_near`.
   - Proves `l4SingleSeal_global_separation_of_finite2DObstacle`,
     `l4SingleSeal_p1b_tower_v2_of_finite2DObstacle : SwarmL4Finite2DObstacleSeam → P1BSeparatedGeometricTowerAssemblyV3_v2`,
     `l4SingleSeal_hP1B_v3_of_finite2DObstacle`, and `l4SingleSeal_finite2D_of_opaqueZ`.

5. **Section 5 — Static Body-Clear + Finite-Cap Clearance Adapter (`l4SingleSeal_p1b_tower_v2_of_static_and_finiteClear`)**:
   - Direct adapter from static per-index `SwarmL4SingleIndexPreCarrierOn (T k) ε_T` plus a
     clearance step against strictly finite nearby bases and finite smooth frozen Level-4 caps
     directly into literal `P1BSeparatedGeometricTowerAssemblyV3_v2`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Metric Topology
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Formal Obstruction Diagnosis for Opaque-`Z_prot` `SwarmL4SingleIndexBuilderSeam` -/

section OpaqueZObstruction

/-- Conversion between `OAI`'s `unitCircle` and `Poincare4DModern.DiffTop`'s `BoundaryS1`
via `complexToEuc2CLE_A8`. -/
def l4SingleSeal_unitCircleToBoundaryS1 (u : unitCircle) : BoundaryS1 :=
  ⟨complexToEuc2CLE_A8 u.val, mem_sphere_zero_iff_norm.mpr (by
    rw [complexToEuc2CLE_A8_norm]; exact u.unit)⟩

lemma l4SingleSeal_l4BoundaryUnit_comp_unitCircle (u : unitCircle) :
    l4BoundaryUnit_A8 (l4SingleSeal_unitCircleToBoundaryS1 u) = u := by
  apply Subtype.ext
  change complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 u.val) = u.val
  exact complexToEuc2CLE_A8.symm_apply_apply u.val

/-- Continuous identification `closedBall (0 : ℂ) 1 → ClosedD2` via `complexToEuc2CLE_A8`. -/
def l4SingleSeal_complexDiskToClosedD2 (z : Metric.closedBall (0 : ℂ) 1) : ClosedD2 :=
  ⟨complexToEuc2CLE_A8 z.val, mem_closedBall_zero_iff.mpr (by
    rw [complexToEuc2CLE_A8_norm]; exact mem_closedBall_zero_iff.mp z.property)⟩

lemma continuous_l4SingleSeal_complexDiskToClosedD2 :
    Continuous l4SingleSeal_complexDiskToClosedD2 :=
  (complexToEuc2CLE_A8.continuous.comp continuous_subtype_val).subtype_mk _

lemma l4SingleSeal_complexDiskToClosedD2_boundary (u : unitCircle) :
    l4SingleSeal_complexDiskToClosedD2 ⟨u.val, mem_closedBall_zero_iff.mpr u.unit.le⟩ =
      boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u) := rfl

/-- **General `S¹`-Retract Obstruction (`l4SingleSeal_no_disk_of_nonzeroWinding_retract`)**:
If a continuous disk `D : C(ClosedD2, U)` into a space `U` composes with a continuous map
`π : C(U, unitCircle)` so that on the boundary `u ↦ π (D (u))` has nonzero winding degree `n : ℤ`
(namely `π (D (u)) = OAIBridge.circlePow n u`), then `n = 0`. -/
theorem l4SingleSeal_no_disk_of_nonzeroWinding_retract
    {U : Type*} [TopologicalSpace U]
    (D : C(ClosedD2, U)) (π : C(U, unitCircle)) (n : ℤ)
    (hbdy : ∀ u : unitCircle,
      π (D (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u))) =
        OAIBridge.circlePow n u) :
    n = 0 := by
  let g : C(Metric.closedBall (0 : ℂ) 1, unitCircle) :=
    ⟨fun z => (π (D (l4SingleSeal_complexDiskToClosedD2 z)))⁻¹,
      continuous_inv.comp (π.continuous.comp (D.continuous.comp continuous_l4SingleSeal_complexDiskToClosedD2))⟩
  refine swarm_disk_rotation_no_nonzero_turn g n fun u => ?_
  change (π (D (l4SingleSeal_complexDiskToClosedD2 ⟨u.val, mem_closedBall_zero_iff.mpr u.unit.le⟩)))⁻¹ *
      OAIBridge.circlePow n u = 1
  rw [l4SingleSeal_complexDiskToClosedD2_boundary u, hbdy u, inv_mul_cancel]

/-- **Concrete Model Stage-3 Torus Witness (`l4SingleSeal_modelTorus_noDiskInCompl`)**:
In `complexTwoSpace = ℂ × ℂ`, the open set `U_model := {p : complexTwoSpace | p.2 ≠ 0}`
contains the entire model Stage-3 torus `S¹ × S¹` together with its embedded `.first` cap
`D² × {1}`. Its closed complement `Z_model := U_modelᶜ` is disjoint from `(S¹ × S¹) ∪ (D² × {1})`,
yet NO continuous disk `ClosedD2 → U_model` can bound the `.second` terminal circle
`u ↦ (1, u)`! -/
theorem l4SingleSeal_modelTorus_noDiskInCompl :
    let U_model : Set complexTwoSpace := {p : complexTwoSpace | p.2 ≠ 0}
    let Z_model : Set complexTwoSpace := U_modelᶜ
    let Base_model : Set complexTwoSpace :=
      {p : complexTwoSpace | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1} ∪
      {p : complexTwoSpace | ‖p.1‖ ≤ 1 ∧ p.2 = 1}
    IsOpen U_model ∧
    IsClosed Z_model ∧
    Disjoint Base_model Z_model ∧
    ¬ ∃ D : C(ClosedD2, complexTwoSpace),
        Disjoint (range D) Z_model ∧
        (∀ u : unitCircle,
          D (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u)) = (1, u.val)) := by
  intro U_model Z_model Base_model
  have hUo : IsOpen U_model := isOpen_ne.preimage continuous_snd
  have hZc : IsClosed Z_model := hUo.isClosed_compl
  have hDisj : Disjoint Base_model Z_model := by
    rw [disjoint_compl_right_iff_subset]
    rintro ⟨z, w⟩ (⟨_, hw⟩ | ⟨_, rfl⟩)
    · change w ≠ 0
      intro h0; rw [h0, norm_zero] at hw; norm_num at hw
    · change (1 : ℂ) ≠ 0; exact one_ne_zero
  refine ⟨hUo, hZc, hDisj, ?_⟩
  rintro ⟨D, hDdisj, hDbdy⟩
  have hDsub : range D ⊆ U_model := disjoint_compl_right_iff_subset.mp hDdisj
  let D_U : C(ClosedD2, U_model) :=
    ⟨fun x => ⟨D x, hDsub (mem_range_self x)⟩, D.continuous.subtype_mk _⟩
  let π : C(U_model, unitCircle) :=
    ⟨fun p => radialDirection p.1.2, by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      exact ContinuousAt.comp (g := radialDirection) (f := fun q : U_model => q.1.2)
        (SmoothAt.radialDirection_smoothAt p.2).continuousAt
        (continuous_snd.comp continuous_subtype_val).continuousAt⟩
  have h1 : (1 : ℤ) = 0 :=
    l4SingleSeal_no_disk_of_nonzeroWinding_retract D_U π 1 fun u => by
      change radialDirection (D (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u))).2 =
        OAIBridge.circlePow 1 u
      rw [hDbdy u]
      change radialDirection u.val = OAIBridge.circlePow 1 u
      rw [radialDirection_at u]
      apply Subtype.ext
      simp [OAIBridge.circlePow]
  exact one_ne_zero h1

/-- **Compact Dual 2-Sphere Meridian Obstruction (`l4SingleSeal_compactDualSphere_meridian_obstruction`)**:
In the simply connected 4-manifold `S² × ℂ`, the compact closed 2-sphere `Q_dual := S² × {0}` is
disjoint from the meridian circle `γ(u) = (p₀, u)` (which bounds the explicit continuous disk
`z ↦ (p₀, z)` in `S² × ℂ`), yet **no** continuous disk `D : ClosedD2 → S² × ℂ` bounding `γ` can be
disjoint from `Q_dual`.

This formalizes the homological mechanism behind cross-cap dual ping-pong under `V3BalancedCoreCaps_v2`:
when a balanced Stage-2 cap `E.cap` performs a finger move around the meridian of `Q.dual`, every
Level-4 disk `D` bounding the resulting Stage-3 double-point circle MUST intersect `Q.dual`. -/
theorem l4SingleSeal_compactDualSphere_meridian_obstruction :
    let S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let p₀ : S2 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
    let Q_dual : Set (S2 × ℂ) := Set.univ ×ˢ {(0 : ℂ)}
    let γ : unitCircle → S2 × ℂ := fun u => (p₀, u.val)
    IsCompact Q_dual ∧ IsClosed Q_dual ∧ Disjoint (range γ) Q_dual ∧
      (∃ D₀ : C(ClosedD2, S2 × ℂ),
        ∀ u : unitCircle,
          D₀ (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u)) = γ u) ∧
      ¬ ∃ D : C(ClosedD2, S2 × ℂ),
        Disjoint (range D) Q_dual ∧
        ∀ u : unitCircle,
          D (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u)) = γ u := by
  intro S2 p₀ Q_dual γ
  have hS2_cpt : IsCompact (Set.univ : Set S2) := by
    let : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
    exact isCompact_univ
  have hQcpt : IsCompact Q_dual := hS2_cpt.prod isCompact_singleton
  have hQcl : IsClosed Q_dual := isClosed_univ.prod isClosed_singleton
  have hDisj : Disjoint (range γ) Q_dual := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨_, h0⟩
    have hu0 : u.val = 0 := h0
    have h1 : ‖u.val‖ = 1 := u.unit
    rw [hu0, norm_zero] at h1
    norm_num at h1
  have hExists : ∃ D₀ : C(ClosedD2, S2 × ℂ),
      ∀ u : unitCircle,
        D₀ (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u)) = γ u := by
    refine ⟨⟨fun z => (p₀, complexToEuc2CLE_A8.symm z.1),
      continuous_const.prodMk (complexToEuc2CLE_A8.symm.continuous.comp continuous_subtype_val)⟩, ?_⟩
    intro u
    apply Prod.ext rfl
    change complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 u.val) = u.val
    exact complexToEuc2CLE_A8.symm_apply_apply u.val
  refine ⟨hQcpt, hQcl, hDisj, hExists, ?_⟩
  rintro ⟨D, hDdisj, hDbdy⟩
  let U_compl : Set (S2 × ℂ) := {p | p.2 ≠ 0}
  have hDsub : range D ⊆ U_compl := by
    rintro _ ⟨z, rfl⟩ h0
    exact disjoint_left.mp hDdisj (mem_range_self z) ⟨mem_univ _, h0⟩
  let D_U : C(ClosedD2, U_compl) :=
    ⟨fun x => ⟨D x, hDsub (mem_range_self x)⟩, D.continuous.subtype_mk _⟩
  let π : C(U_compl, unitCircle) :=
    ⟨fun p => radialDirection p.1.2, by
      refine continuous_iff_continuousAt.mpr fun p => ?_
      exact ContinuousAt.comp (g := radialDirection) (f := fun q : U_compl => q.1.2)
        (SmoothAt.radialDirection_smoothAt p.2).continuousAt
        (continuous_snd.comp continuous_subtype_val).continuousAt⟩
  have h1 : (1 : ℤ) = 0 :=
    l4SingleSeal_no_disk_of_nonzeroWinding_retract D_U π 1 fun u => by
      change radialDirection (D (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u))).2 =
        OAIBridge.circlePow 1 u
      rw [hDbdy u]
      change radialDirection u.val = OAIBridge.circlePow 1 u
      rw [radialDirection_at u]
      apply Subtype.ext
      simp [OAIBridge.circlePow]
  exact one_ne_zero h1

section ManifoldObstruction

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- Any `SwarmL4SinglePreOutletCap T t` whose core avoids `Z_prot` produces a continuous disk
`ClosedD2 → Z_protᶜ` matching `T.Φ ∘ (T.tower.terminalBoundary t).circle` on `BoundaryS1`. -/
theorem l4SingleSeal_preOutletCap_continuousDisk_compl
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    (C : SwarmL4SinglePreOutletCap T t) {Z_prot : Set M}
    (hZ : Disjoint (range C.D.disc.core) Z_prot) :
    ∃ D : C(ClosedD2, (Z_protᶜ : Set M)),
      ∀ u : unitCircle,
        (D (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u))).val =
          T.Φ ((T.tower.terminalBoundary t).circle u) := by
  have hSub : range C.D.disc.core ⊆ Z_protᶜ := fun _ hx hz => disjoint_left.mp hZ hx hz
  refine ⟨⟨fun x => ⟨C.D.disc.core x, hSub (mem_range_self x)⟩,
    C.D.disc.core.continuous.subtype_mk _⟩, fun u => ?_⟩
  let zB := l4SingleSeal_unitCircleToBoundaryS1 u
  have hz1 : ‖(zB.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp zB.2
  change C.D.disc.core (boundaryS1ToD2 zB) = T.Φ ((T.tower.terminalBoundary t).circle u)
  rw [← discCoreMap4D_eq_core C.D.disc (boundaryS1ToD2 zB)]
  change C.D.disc.extMap (euc2ProdToEuc4 (zB.1, 0)) = _
  rw [C.core_match zB.1 (hz1 ▸ C.d_lt1) (hz1 ▸ C.R_col_gt1)]
  have hpair : complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (zB.1, 0)) = (u.val, 0) := by
    apply Prod.ext
    · change complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 u.val) = u.val
      exact complexToEuc2CLE_A8.symm_apply_apply u.val
    · change complexToEuc2CLE_A8.symm 0 = 0
      exact map_zero _
  change T.Φ ((T.tower.terminalBoundary t).chart (complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (zB.1, 0)))) =
    T.Φ ((T.tower.terminalBoundary t).chart (u.val, 0))
  rw [hpair]

/-- **Formal Obstruction to Opaque-`Z_prot` `SwarmL4SingleIndexBuilderSeam`
(`l4SingleSeal_opaqueZ_obstruction_of_circleRetract`)**:
For ANY re-rooted 3-level chart `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`, ANY terminal
outlet `t : T.tower.Terminal`, and ANY open neighborhood `U` of `l4CrossBaseCarrier T` admitting
a continuous `π : C(U, unitCircle)` whose restriction to `T.Φ ∘ (T.tower.terminalBoundary t).circle`
has nonzero winding degree `n ≠ 0`, setting `Z_prot := Uᶜ` satisfies:
1. `IsClosed Z_prot`,
2. `Disjoint (l4CrossBaseCarrier T) Z_prot`, and
3. **NO `SwarmL4SingleIndexPreCarrierOn T ε_T` can have its Level-4 cores disjoint from `Z_prot`!**

This formally explains why AGY #28's `SwarmL4SingleIndexBuilderSeam` with an arbitrary opaque
closed `Z_prot` is mathematically uninhabitable on any nontrivial 3-level tower `T` (take `U`
to be a tubular neighborhood deformation-retracting onto `l4CrossBaseCarrier T`). -/
theorem l4SingleSeal_opaqueZ_obstruction_of_circleRetract
    {ε_T : ControlRadius} {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (t : T.tower.Terminal)
    {U : Set M} (hUo : IsOpen U) (hBaseU : l4CrossBaseCarrier T ⊆ U)
    (π : C(U, unitCircle)) (n : ℤ) (hn : n ≠ 0)
    (hWind : ∀ u : unitCircle,
      ∃ hmem : T.Φ ((T.tower.terminalBoundary t).circle u) ∈ U,
        π ⟨T.Φ ((T.tower.terminalBoundary t).circle u), hmem⟩ = OAIBridge.circlePow n u) :
    let Z_prot : Set M := Uᶜ
    IsClosed Z_prot ∧
    Disjoint (l4CrossBaseCarrier T) Z_prot ∧
    ¬ ∃ S : SwarmL4SingleIndexPreCarrierOn T ε_T,
        ∀ t' : T.tower.Terminal, Disjoint (range (S.cap t').D.disc.core) Z_prot := by
  intro Z_prot
  refine ⟨hUo.isClosed_compl, disjoint_compl_right_iff_subset.mpr hBaseU, ?_⟩
  rintro ⟨S, hDisj⟩
  obtain ⟨D_compl, hDbdy⟩ := l4SingleSeal_preOutletCap_continuousDisk_compl (S.cap t) (hDisj t)
  let D_U : C(ClosedD2, U) :=
    ⟨fun x => ⟨(D_compl x).1, not_not.mp (D_compl x).2⟩,
      (continuous_subtype_val.comp D_compl.continuous).subtype_mk _⟩
  have hzero : n = 0 :=
    l4SingleSeal_no_disk_of_nonzeroWinding_retract D_U π n fun u => by
      obtain ⟨hmem, hπ⟩ := hWind u
      have heq : D_U (boundaryS1ToD2 (l4SingleSeal_unitCircleToBoundaryS1 u)) =
          ⟨T.Φ ((T.tower.terminalBoundary t).circle u), hmem⟩ :=
        Subtype.ext (hDbdy u)
      rw [heq, hπ]
  exact hn hzero

/-- **Prefix-Inessentiality Consequence of Opaque-`Z_prot` Clearance
(`l4SingleSeal_opaqueZ_forces_prefix_inessential`)**:
If a single-index `S : SwarmL4SingleIndexPreCarrierOn T ε_T` has all its Level-4 cores inside an
open neighborhood `U` of `l4CrossBaseCarrier T` (i.e., disjoint from `Z_prot := Uᶜ`), then
`l4Cross_build_level4Only_of_singleIndex` + `swarm_exists_inward_fixedCollar_seamRelative` +
`Tower.Admissible.inessentialNeighborhood_truncate` produce a genuine 4-level
`OAIInwardTowerChart M` inside `U ∩ OG.obstacleWExtᶜ` whose 3-level
`[.uncapped, .uncapped, .partiallyCapped]` prefix `y` has `HasInessentialNeighborhood C.W y.support`! -/
theorem l4SingleSeal_opaqueZ_forces_prefix_inessential
    {ε_T : ControlRadius} {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (S : SwarmL4SingleIndexPreCarrierOn T ε_T)
    {U : Set M} (hUo : IsOpen U) (hBaseU : l4CrossBaseCarrier T ⊆ U)
    (hCoresU : ∀ t : T.tower.Terminal, Disjoint (range (S.cap t).D.disc.core) Uᶜ) :
    ∃ C : OAIInwardTowerChart M,
      C.V ⊆ U ∩ OG.obstacleWExtᶜ ∧
      Nonempty (OAIWhitneyFixedCollar (OG.b_W k)
        ((U ∩ OG.obstacleWExtᶜ) ∪ range T.collar.collarMap)
        ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) C) ∧
      ∃ y : Tower, y.Admissible ∧
        y.HasLevels [.uncapped, .uncapped, .partiallyCapped] ∧
        HasInessentialNeighborhood C.W y.support := by
  let Ω_int : Set M := U ∩ OG.obstacleWExtᶜ
  have hΩo : IsOpen Ω_int := hUo.inter OG.isClosed_obstacleWExt.isOpen_compl
  let S_full : SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k := SwarmL4SingleIndexPreCarrier.mk T S
  have hChartCores : S_full.chartAndCores ⊆ Ω_int := by
    refine subset_inter ?_ S_full.chartAndCores_sub_obsCompl
    refine union_subset (subset_union_left.trans hBaseU) (iUnion_subset fun t => ?_)
    exact disjoint_compl_right_iff_subset.mp (hCoresU t)
  obtain ⟨F, _⟩ := l4Cross_build_level4Only_of_singleIndex S_full hΩo hChartCores
  obtain ⟨C, hCV, hCol⟩ :=
    swarm_exists_inward_fixedCollar_seamRelative F.toUniv hΩo F.chart_carrier_sub F.disk_core
  have hC_sub : C.tower.support ⊆ C.W := by
    intro z hz
    by_cases hIn : z ∈ C.tower.attachingBoundary.support
    · obtain ⟨p, hp, rfl⟩ := hIn
      exact C.boundary_sub hp
    · exact C.U_sub (C.interior_sub ⟨hz, hIn⟩)
  have hPat : Tower.cappingPattern = [.uncapped, .uncapped, .partiallyCapped] ++ [.partiallyCapped] := rfl
  obtain ⟨y, hyAdm, _, hyLev, _, _, hyIness⟩ :=
    C.admissible.inessentialNeighborhood_truncate (hPat ▸ C.levels) (by simp) C.openW hC_sub
  exact ⟨C, hCV, hCol, y, hyAdm, hyLev, hyIness⟩

end ManifoldObstruction

end OpaqueZObstruction

/-! ## Section 2 — Shell-Band Locality & Strict Finiteness of All Interacting Obstacles -/

section ShellBandFiniteness

/-- **Universal Shell-Band Separation at Distance `≥ 3`
(`l4SingleSeal_sepShellBand_disjoint_of_dist_ge3`)**:
Whenever two shell indices satisfy `m + 3 ≤ n` or `n + 3 ≤ m`, their open adaptive `r`-bands
`sepShellBand δ m` and `sepShellBand δ n` are strictly disjoint! -/
theorem l4SingleSeal_sepShellBand_disjoint_of_dist_ge3 (δ : ControlRadius) {m n : ℕ}
    (hdist : m + 3 ≤ n ∨ n + 3 ≤ m) :
    Disjoint (sepShellBand δ m) (sepShellBand δ n) := by
  rcases hdist with hmn | hnm
  · refine sepShellBand_disjoint_of_last_lt_first δ ?_
    unfold sepShellLast sepShellFirst; omega
  · refine (sepShellBand_disjoint_of_last_lt_first δ ?_).symm
    unfold sepShellLast sepShellFirst; omega

/-- Contrapositive: if `sepShellBand δ n` intersects `sepShellBand δ m`, then `n ≤ m + 2` and
`m ≤ n + 2`. -/
lemma l4SingleSeal_shell_dist_le2_of_band_inter (δ : ControlRadius) {m n : ℕ}
    (h : (sepShellBand δ n ∩ sepShellBand δ m).Nonempty) :
    n ≤ m + 2 ∧ m ≤ n + 2 := by
  constructor <;> by_contra hgt
  · exact Set.not_disjoint_iff_nonempty_inter.mpr h
      (l4SingleSeal_sepShellBand_disjoint_of_dist_ge3 δ (Or.inl (by omega))).symm
  · exact Set.not_disjoint_iff_nonempty_inter.mpr h
      (l4SingleSeal_sepShellBand_disjoint_of_dist_ge3 δ (Or.inr (by omega))).symm

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Strict Finiteness of All Nearby Interacting Indices (`l4SingleSeal_interacting_indices_finite`)**:
For ANY shell index `m : ℕ`, the set of ALL indices `l : OG.κ` with `l4CrossShell δ_shell OG l ≤ m + 2`
(hence EVERY index whose shell band can intersect `sepShellBand δ_shell m`!) is **FINITE**! -/
theorem l4SingleSeal_interacting_indices_finite
    (δ_shell : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀) (m : ℕ) :
    {l : OG.κ | l4CrossShell δ_shell OG l ≤ m + 2 ∧ m ≤ l4CrossShell δ_shell OG l + 2}.Finite := by
  have hUnionFin : (⋃ n ∈ (Finset.range (m + 3) : Set ℕ), {l : OG.κ | l4CrossShell δ_shell OG l = n}).Finite :=
    (Finset.finite_toSet (Finset.range (m + 3))).biUnion fun n _ =>
      l4Cross_shell_fiber_finite δ_shell hGW_sub hNlf n
  refine hUnionFin.subset fun l hl => ?_
  have hl1 : l4CrossShell δ_shell OG l ≤ m + 2 := hl.1
  exact mem_iUnion₂.mpr ⟨l4CrossShell δ_shell OG l, Finset.mem_range.mpr (by omega), rfl⟩

/-- **Global-to-Finite Band Localization (`l4SingleSeal_closedUnion_eq_finite_on_band`)**:
Inside the open shell band `r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k)`, ANY global
union `⋃ l ∈ S, A l` of shell-band-confined sets `A l ⊆ r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG l)`
coincides identically with the union over the **FINITE** nearby set
`{l ∈ S | |shell l - shell k| ≤ 2}`! -/
theorem l4SingleSeal_closedUnion_eq_finite_on_band
    (δ_shell : ControlRadius) (A : OG.κ → Set M)
    (hBand : ∀ l, A l ⊆ r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG l))
    (S : Set OG.κ) (k : OG.κ) :
    (r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k)) ∩ (⋃ l ∈ S, A l) =
    (r ⁻¹' sepShellBand δ_shell (l4CrossShell δ_shell OG k)) ∩
      (⋃ l ∈ {l : OG.κ | l ∈ S ∧
        l4CrossShell δ_shell OG l ≤ l4CrossShell δ_shell OG k + 2 ∧
        l4CrossShell δ_shell OG k ≤ l4CrossShell δ_shell OG l + 2}, A l) := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hxk, l, hlS, hxl⟩
    have hne : (sepShellBand δ_shell (l4CrossShell δ_shell OG l) ∩
        sepShellBand δ_shell (l4CrossShell δ_shell OG k)).Nonempty :=
      ⟨r x, hBand l hxl, hxk⟩
    obtain ⟨h1, h2⟩ := l4SingleSeal_shell_dist_le2_of_band_inter δ_shell hne
    exact ⟨hxk, l, ⟨hlS, h1, h2⟩, hxl⟩
  · rintro ⟨hxk, l, ⟨hlS, _, _⟩, hxl⟩
    exact ⟨hxk, l, hlS, hxl⟩

end ShellBandFiniteness

/-! ## Section 3 — AGY #15 ↔ AGY #28 Single-Cap Bridge & Unconditional Raw Level-4 + Dual Data -/

section SeamCrossBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- Lossless conversion from AGY #15's `SwarmL4ActualPreOutletCap` (`OAI_SwarmL4Seam_CrossIndexSep4D`)
to AGY #28's `SwarmL4SinglePreOutletCap` (`OAI_SwarmL4CrossNoPingPong_Shells4D`). -/
def l4SingleSeal_singlePreOutletCap_of_actual
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {A_int : Set M}
    {t : T.tower.Terminal} (C : SwarmL4ActualPreOutletCap T A_int t) :
    SwarmL4SinglePreOutletCap T t where
  b_t := C.b_t
  D := C.D
  dp_open := C.dp_open
  transverse := C.transverse
  no_triple := C.no_triple
  openCore_avoid_ownBase := C.openCore_avoid_base
  openCore_avoid_ownCollar := C.openCore_avoid_collar
  U_col := C.U_col
  V_col := C.V_col
  Φ_inv := C.Φ_inv
  Ucol_open := C.Ucol_open
  Vcol_open := C.Vcol_open
  d := C.d
  R_col := C.R_col
  ε_col := C.ε_col
  d_pos := C.d_pos
  d_lt1 := C.d_lt1
  R_col_gt1 := C.R_col_gt1
  ε_col_pos := C.ε_col_pos
  ann_sub_U := C.ann_sub_U
  Φcol_cd := C.Φcol_cd
  Φcol_bij := C.Φcol_bij
  Φcol_maps := C.Φcol_maps
  Φinv_cd := C.Φinv_cd
  Φ_left := C.Φ_left
  Φ_right := C.Φ_right
  core_match := C.core_match
  θ₀ := C.θ₀
  A_det := C.A_det
  θ₀_cd := C.θ₀_cd
  θ₀_cos := C.θ₀_cos
  θ₀_sin := C.θ₀_sin

/-- Lossless converse conversion from AGY #28's `SwarmL4SinglePreOutletCap` into AGY #15's
`SwarmL4ActualPreOutletCap` inside any room `A_int` containing `range C.D.disc.core`. -/
def l4SingleSeal_actualPreOutletCap_of_single
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {A_int : Set M}
    {t : T.tower.Terminal} (C : SwarmL4SinglePreOutletCap T t)
    (hCoreSub : range C.D.disc.core ⊆ A_int) :
    SwarmL4ActualPreOutletCap T A_int t where
  b_t := C.b_t
  D := C.D
  dp_open := C.dp_open
  transverse := C.transverse
  no_triple := C.no_triple
  core_sub_A := hCoreSub
  openCore_avoid_base := C.openCore_avoid_ownBase
  openCore_avoid_collar := C.openCore_avoid_ownCollar
  U_col := C.U_col
  V_col := C.V_col
  Φ_inv := C.Φ_inv
  Ucol_open := C.Ucol_open
  Vcol_open := C.Vcol_open
  d := C.d
  R_col := C.R_col
  ε_col := C.ε_col
  d_pos := C.d_pos
  d_lt1 := C.d_lt1
  R_col_gt1 := C.R_col_gt1
  ε_col_pos := C.ε_col_pos
  ann_sub_U := C.ann_sub_U
  Φcol_cd := C.Φcol_cd
  Φcol_bij := C.Φcol_bij
  Φcol_maps := C.Φcol_maps
  Φinv_cd := C.Φinv_cd
  Φ_left := C.Φ_left
  Φ_right := C.Φ_right
  core_match := C.core_match
  θ₀ := C.θ₀
  A_det := C.A_det
  θ₀_cd := C.θ₀_cd
  θ₀_cos := C.θ₀_cos
  θ₀_sin := C.θ₀_sin

/-- **Zero-Winding Packaging Directly into AGY #28's `SwarmL4SinglePreOutletCap`
(`l4SingleSeal_singlePreOutletCap_of_zeroWinding`)**:
Combines `l4Seam_actualPreOutletCap_of_zeroWinding` with `l4SingleSeal_singlePreOutletCap_of_actual`
so ANY body/collar-clear, regular, self-transverse, triple-free `SmoothCap4D b_t` with `0 < det A`
and vanishing kink-adjusted winding (`w = 0`) becomes a literal `SwarmL4SinglePreOutletCap T t`
preserving `discCoreMap4D` and `range core` identically (ZERO manual `θ₀` construction)! -/
theorem l4SingleSeal_singlePreOutletCap_of_zeroWinding
    {k : OG.κ} {T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {t : T.tower.Terminal}
    {b_t : FramedDiskBoundary M OG.obstacleWExt}
    (D : SmoothCap4D b_t)
    (hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (htransverse : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D.disc) (discCoreMap4D D.disc) u v)
    (hno_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D.disc u = discCoreMap4D D.disc v →
      discCoreMap4D D.disc u = discCoreMap4D D.disc w → u = v ∨ u = w ∨ v = w)
    (havoid_base : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D D.disc u ∉ T.Φ '' (T.tower.support ∪ T.L))
    (havoid_col : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D D.disc u ∉ T.collar.collarMap '' outerCollarClosedHalf)
    {U_col : Set Euc4} {V_col : Set M} {Φ_inv : M → Euc4}
    (hUcol_open : IsOpen U_col) (hVcol_open : IsOpen V_col)
    {d R_col ε_col : ℝ} (hd_pos : 0 < d) (hd_lt1 : d < 1) (hR_col_gt1 : 1 < R_col) (hε_col_pos : 0 < ε_col)
    (hann_sub_U : {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
      ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col)
    (hΦcol_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col)
    (hΦcol_bij : ∀ q ∈ U_col, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q))
    (hΦcol_maps : MapsTo (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col)
    (hΦinv_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col)
    (hΦ_left : ∀ q ∈ U_col, Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q)
    (hΦ_right : ∀ y ∈ V_col, (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y)
    (hcore_match : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      D.disc.extMap (euc2ProdToEuc4 (u, 0)) =
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    (hA_det : ∀ u : Euc2, d < ‖u‖ → ‖u‖ < R_col →
      0 < LinearMap.det (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).toLinearMap)
    (hZeroWind : ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, α (s + 2 * Real.pi) = α s) ∧
      ∀ s,
        let u : Euc2 := WithLp.toLp 2 ![Real.cos s, Real.sin s]
        let N : ℤ := 2 * (frameOrientSign4D P.orient D.disc.extMap * (-discSelfInterSignSum P.orient D.disc))
        let A_adj := (normalBlock4D_A8 (fderiv ℝ (Φ_inv ∘ D.disc.extMap) (euc2ProdToEuc4 (u, 0)))).comp
          (l4Disk_complexMulCLM ((OAIBridge.circlePow N
            (OAI.DifferentialTopology.radialDirection (complexToEuc2CLE_A8.symm u))).val))
        Real.cos (α s) = A_adj (euc2BasisFun 0) 0 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2) ∧
        Real.sin (α s) = A_adj (euc2BasisFun 0) 1 /
          Real.sqrt ((A_adj (euc2BasisFun 0) 0) ^ 2 + (A_adj (euc2BasisFun 0) 1) ^ 2)) :
    ∃ C : SwarmL4SinglePreOutletCap T t,
      discCoreMap4D C.D.disc = discCoreMap4D D.disc ∧
      range C.D.disc.core = range D.disc.core := by
  obtain ⟨P_cap, hCoreMap, hRng⟩ :=
    l4Seam_actualPreOutletCap_of_zeroWinding T (A_int := Set.univ) t D hdp_open htransverse hno_triple
      (subset_univ _) havoid_base havoid_col hUcol_open hVcol_open hd_pos hd_lt1 hR_col_gt1 hε_col_pos
      hann_sub_U hΦcol_cd hΦcol_bij hΦcol_maps hΦinv_cd hΦ_left hΦ_right hcore_match hA_det hZeroWind
  exact ⟨l4SingleSeal_singlePreOutletCap_of_actual P_cap, hCoreMap, hRng⟩

/-- **Unconditional Simultaneous Construction of Pairwise-Disjoint 3-Level Charts, Balanced Closed
Dual Spheres, and Initial Generic Level-4 Cores (`l4SingleSeal_unconditional_rawL4_duals_and_threeLevel`)**:
From the exact frozen V2 Frontier #5 hypotheses alone, unconditionally builds ALL THREE pieces:
1. Pairwise-disjoint re-rooted 3-level charts `T k` in pairwise-disjoint open rooms `U_base k`,
   with every `l4CrossBaseCarrier (T k)` inside `r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)`,
2. For every `k : OG.κ`, a balanced closed immersed dual sphere `S_bal k` (`discSelfInterSignSum = 0`,
   unique hit on `(G_W k).stage1`, avoiding `OG.obstacleWExt`, Stage 2, all foreign bodies,
   all `E.cap`, and all outer collars),
3. For every `k : OG.κ` and every terminal `t : (T k).tower.Terminal`, an initial smooth generic
   Level-4 core `g_{k, t}` from `OG.one_connected_compl_eta` agreeing with `T.Φ ∘ (terminalBoundary t).chart`
   on an outer collar, avoiding `OG.obstacleWExt`, and controlled at radius `ε_T`! -/
theorem l4SingleSeal_unconditional_rawL4_duals_and_threeLevel
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map ⊆ interior (N₀ k))
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (range (OG.outerCollar k₂).collarMap))
    (hBody_pw : Pairwise (fun k₁ k₂ =>
      Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
    (hNlf : LocallyFinite N₀)
    (hPair : Pairwise (fun i j : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap i.1 i.2).disc.framing) (range (E.cap j.1 j.2).disc.framing)))
    (ε_T : ControlRadius)
    (hδ_div20 : ∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius ε_T 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius ε_T 3 (by omega) t) :
    ∃ (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (U_base : OG.κ → Set M),
      (∀ k, IsOpen (U_base k)) ∧
      Pairwise (fun k l => Disjoint (U_base k) (U_base l)) ∧
      Pairwise (fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l))) ∧
      (∀ k, l4CrossBaseCarrier (T k) ⊆ U_base k) ∧
      (∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
      (∀ k : OG.κ,
        ∃ (R : ℝ) (_hR : 0 < R) (b_bal : FramedDiskBoundary M OG.obstacleWExt)
          (C_bal : SmoothCap4D b_bal) (S_bal : C(SphereS2, M)),
          discSelfInterSignSum P.orient C_bal.disc = 0 ∧
          S_bal (Q.hitSphere k) = (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, 0)) ∧
          range S_bal ∩ (G_W k).stage1.toThickened.coreSurface =
            {(G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, 0))} ∧
          range S_bal ⊆ interior (N₀ k) ∧
          Disjoint (range S_bal) OG.obstacleWExt ∧
          (∀ l, k ≠ l → Disjoint (range S_bal) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
          (∀ l i, Disjoint (range S_bal) (range (E.cap l i).disc.framing)) ∧
          (∀ l, Disjoint (range S_bal) (range (OG.outerCollar l).collarMap))) ∧
      (∀ (k : OG.κ) (j : (T k).tower.Terminal),
        ∃ (g : Euc2 → M) (V : Set Euc2) (d : ℝ),
          IsOpen V ∧ ClosedD2 ⊆ V ∧ d < 1 ∧
          ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
          (∀ u : Euc2, d ≤ ‖u‖ → ‖u‖ ≤ 1 →
            g u = (T k).Φ (((T k).tower.terminalBoundary j).chart (oaiEuc2Iso u, 0))) ∧
          Disjoint (g '' ClosedD2) OG.obstacleWExt ∧
          HasControlDiameter r ε_T (g '' ClosedD2) ∧
          (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
          (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
          {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
            p.1 ≠ p.2 ∧ g p.1 = g p.2}.Finite ∧
          (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → g u = g v → ‖u‖ < 1 ∧ ‖v‖ < 1)) := by
  obtain ⟨T, U_base, hUo, _, _, hBaseU, hUpw, hBasePw, _⟩ :=
    l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel E hGW hGW_int hN₀_disj hBody_pw hPair
  have hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) :=
    l4Cross_baseCarrier_subset_shellBand ε_T hδ_div20 hGW E.N_sep_sup E.N_sep_small T
  refine ⟨T, U_base, hUo, hUpw, hBasePw, hBaseU, hBaseBand, ?_, ?_⟩
  · intro k
    obtain ⟨R, hR, b_bal, C_bal, S_bal, hSum, _, _, hHit, hHitUniq, hSub, hObs, _, _, hFor, _, hE, hCol⟩ :=
      l4Seam_balanced_closedDual_sphere E hGW hNlf hN₀_other k isOpen_univ isClosed_empty
        (subset_univ _) (disjoint_empty _)
    exact ⟨R, hR, b_bal, C_bal, S_bal, hSum, hHit, hHitUniq, hSub.trans inter_subset_right,
      hObs, hFor, hE, hCol⟩
  · intro k
    exact swarm_level4_actual_relative_cores_of_controlled_chart E k (T k).tower (T k).Φ
      (T k).openW (subset_union_left.trans (T k).base_sub) (T k).smooth (T k).regular
      (T k).injective (T k).terminal_sub ε_T hδ hη

end SeamCrossBridge

/-! ## Section 4 — Repaired Non-Vacuous Finite-2D-Obstacle Chromatic Seam → Literal `P1BSeparatedGeometricTowerAssemblyV3_v2` -/

section Finite2DObstacleChromaticEngine

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Finite-2D-Obstacle Global 3-Color Chromatic Separation
(`l4SingleSeal_global_separation_of_finite2DObstacle`)**:
Eliminates AGY #28's uninhabitable opaque `Z_prot : Set M` entirely!
Runs the 3-color chromatic shell loop (`Color 0`: `2q`, `Color 1`: `4r + 1`, `Color 2`: `4r + 3`)
calling the single-index step ONLY against:
- the **FINITE** set `L_near : Finset OG.κ` of nearby foreign indices (`l ≠ k`, `|shell l - shell k| ≤ 2`), and
- a **FINITE** list `C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap (T (l_prev i)) (t_prev i)`
  of previously finalized, pairwise open-core-disjoint, base-disjoint smooth Level-4 pre-caps
  living on `L_near`! -/
theorem l4SingleSeal_global_separation_of_finite2DObstacle
    (ε_T : ControlRadius)
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k))
    (hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
    (hFiniteStep :
      ∀ (k : OG.κ) (L_near : Finset OG.κ),
        k ∉ L_near →
        (∀ l ∈ L_near,
          l4CrossShell ε_T OG l ≤ l4CrossShell ε_T OG k + 2 ∧
          l4CrossShell ε_T OG k ≤ l4CrossShell ε_T OG l + 2) →
        ∀ (n_prev : ℕ) (l_prev : Fin n_prev → OG.κ)
          (t_prev : ∀ i : Fin n_prev, (T (l_prev i)).tower.Terminal)
          (C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap (T (l_prev i)) (t_prev i)),
          (∀ i, l_prev i ∈ L_near) →
          (∀ i, range (C_prev i).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG (l_prev i))) →
          (∀ i, Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T k))) →
          (∀ i, ∀ l ∈ L_near, l ≠ l_prev i →
            Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T l))) →
          Pairwise (fun i j =>
            Disjoint (discCoreMap4D (C_prev i).D.disc '' OpenD2)
              (discCoreMap4D (C_prev j).D.disc '' OpenD2)) →
          ∃ S : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
            (∀ t : (T k).tower.Terminal,
              range (S.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
            (∀ t : (T k).tower.Terminal, ∀ l ∈ L_near,
              Disjoint (range (S.cap t).D.disc.core) (l4CrossBaseCarrier (T l))) ∧
            (∀ t : (T k).tower.Terminal, ∀ i : Fin n_prev,
              Disjoint (range (S.cap t).D.disc.core) (range (C_prev i).D.disc.core))) :
    ∃ S : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k,
      (∀ k, (S k).T = T k) ∧
      (∀ k, (S k).preCarrier ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
      Pairwise fun k l => Disjoint (S k).preCarrier (S l).preCarrier := by
  classical
  -- Helper: given a set `Done : Set OG.κ` of already-constructed pairwise-disjoint pre-carriers
  -- (avoiding all foreign bases) and any `k ∉ Done`, invoke `hFiniteStep` on the FINITE subset
  -- `L_near` of nearby foreign indices and the FINITE list of caps on `Done ∩ L_near`.
  have hExtendOne :
      ∀ (Done : Set OG.κ)
        (S_done : ∀ l : Done, SwarmL4SingleIndexPreCarrierOn (T l.1) ε_T),
        (∀ l : Done,
          (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done l)).preCarrier ⊆
            r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG l.1)) →
        (∀ (l : Done) (q : OG.κ), q ≠ l.1 →
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done l)).preCarrier
            (l4CrossBaseCarrier (T q))) →
        Pairwise (fun l₁ l₂ : Done =>
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T l₁.1) (S_done l₁)).preCarrier
            (SwarmL4SingleIndexPreCarrier.mk (T l₂.1) (S_done l₂)).preCarrier) →
        ∀ (k : OG.κ), k ∉ Done →
          ∃ S_k : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
            (SwarmL4SingleIndexPreCarrier.mk (T k) S_k).preCarrier ⊆
              r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) ∧
            (∀ q : OG.κ, q ≠ k →
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k) S_k).preCarrier
                (l4CrossBaseCarrier (T q))) ∧
            (∀ l : Done,
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k) S_k).preCarrier
                (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done l)).preCarrier) := by
    intro Done S_done hBandD hForD hPairD k hkNotDone
    set m := l4CrossShell ε_T OG k
    have hNearFin : {l : OG.κ | l ≠ k ∧
        l4CrossShell ε_T OG l ≤ m + 2 ∧ m ≤ l4CrossShell ε_T OG l + 2}.Finite :=
      (l4SingleSeal_interacting_indices_finite ε_T hGW_sub hNlf m).subset fun l hl => hl.2
    let L_near : Finset OG.κ := hNearFin.toFinset
    have hmem_L (l : OG.κ) :
        l ∈ L_near ↔ l ≠ k ∧ l4CrossShell ε_T OG l ≤ m + 2 ∧ m ≤ l4CrossShell ε_T OG l + 2 :=
      hNearFin.mem_toFinset
    have hk_not_L : k ∉ L_near := fun hk => ((hmem_L k).mp hk).1 rfl
    have hL_bounds : ∀ l ∈ L_near,
        l4CrossShell ε_T OG l ≤ m + 2 ∧ m ≤ l4CrossShell ε_T OG l + 2 := fun l hl =>
      ((hmem_L l).mp hl).2
    -- Finite set of already-finalized indices in `L_near`:
    let DoneNear : Finset OG.κ := L_near.filter (fun l => l ∈ Done)
    let PrevIdx : Type := Σ l : {l : OG.κ // l ∈ DoneNear}, (T l.1).tower.Terminal
    let : Fintype {l : OG.κ // l ∈ DoneNear} := Finset.fintypeCoeSort DoneNear
    let : ∀ l : {l : OG.κ // l ∈ DoneNear}, Fintype (T l.1).tower.Terminal := fun l =>
      Fintype.ofFinite (T l.1).tower.Terminal
    let : Fintype PrevIdx := inferInstanceAs (Fintype (Σ l : {l : OG.κ // l ∈ DoneNear}, (T l.1).tower.Terminal))
    let n_prev : ℕ := Fintype.card PrevIdx
    let eP : PrevIdx ≃ Fin n_prev := Fintype.equivFin PrevIdx
    let l_prev : Fin n_prev → OG.κ := fun i => (eP.symm i).1.1
    let t_prev : ∀ i : Fin n_prev, (T (l_prev i)).tower.Terminal := fun i => (eP.symm i).2
    have hl_prev_mem_DoneNear (i : Fin n_prev) : l_prev i ∈ DoneNear := (eP.symm i).1.2
    have hl_prev_mem_L (i : Fin n_prev) : l_prev i ∈ L_near :=
      (Finset.mem_filter.mp (hl_prev_mem_DoneNear i)).1
    have hl_prev_mem_Done (i : Fin n_prev) : l_prev i ∈ Done :=
      (Finset.mem_filter.mp (hl_prev_mem_DoneNear i)).2
    let C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap (T (l_prev i)) (t_prev i) :=
      fun i => (S_done ⟨l_prev i, hl_prev_mem_Done i⟩).cap (t_prev i)
    have hCprev_sub_pre (i : Fin n_prev) :
        range (C_prev i).D.disc.core ⊆
          (SwarmL4SingleIndexPreCarrier.mk (T (l_prev i)) (S_done ⟨l_prev i, hl_prev_mem_Done i⟩)).preCarrier :=
      (subset_iUnion (fun t => range ((S_done ⟨l_prev i, hl_prev_mem_Done i⟩).cap t).D.disc.core) (t_prev i)).trans
        subset_union_right
    have hCprev_band (i : Fin n_prev) :
        range (C_prev i).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG (l_prev i)) :=
      (hCprev_sub_pre i).trans (hBandD ⟨l_prev i, hl_prev_mem_Done i⟩)
    have hCprev_disj_k (i : Fin n_prev) :
        Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T k)) :=
      (hForD ⟨l_prev i, hl_prev_mem_Done i⟩ k ((hmem_L (l_prev i)).mp (hl_prev_mem_L i)).1.symm).mono_left
        (hCprev_sub_pre i)
    have hCprev_disj_L (i : Fin n_prev) (l : OG.κ) (_ : l ∈ L_near) (hne : l ≠ l_prev i) :
        Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T l)) :=
      (hForD ⟨l_prev i, hl_prev_mem_Done i⟩ l hne).mono_left (hCprev_sub_pre i)
    have hCprev_open_pair : Pairwise fun i j : Fin n_prev =>
        Disjoint (discCoreMap4D (C_prev i).D.disc '' OpenD2)
          (discCoreMap4D (C_prev j).D.disc '' OpenD2) := by
      intro i j hij
      by_cases hleq : l_prev i = l_prev j
      · have hne_t : ∀ {a b : {l : OG.κ // l ∈ DoneNear}} (hab : a = b)
            (ta : (T a.1).tower.Terminal) (tb : (T b.1).tower.Terminal),
            (⟨a, ta⟩ : PrevIdx) ≠ ⟨b, tb⟩ →
            Disjoint
              (discCoreMap4D ((S_done ⟨a.1, (Finset.mem_filter.mp a.2).2⟩).cap ta).D.disc '' OpenD2)
              (discCoreMap4D ((S_done ⟨b.1, (Finset.mem_filter.mp b.2).2⟩).cap tb).D.disc '' OpenD2) := by
          rintro a _ rfl ta tb hne_sig
          have htne : ta ≠ tb := fun ht => hne_sig (by subst ht; rfl)
          exact (S_done ⟨a.1, (Finset.mem_filter.mp a.2).2⟩).core_pair htne
        exact hne_t (Subtype.ext hleq) (t_prev i) (t_prev j) (fun h => hij (eP.symm.injective h))
      · have hOpenSub : ∀ q : Fin n_prev,
            discCoreMap4D (C_prev q).D.disc '' OpenD2 ⊆ range (C_prev q).D.disc.core := by
          rintro q _ ⟨u, hu, rfl⟩
          exact ⟨⟨u, ball_subset_closedBall hu⟩, (discCoreMap4D_eq_core (C_prev q).D.disc _).symm⟩
        exact (hPairD (i := ⟨l_prev i, hl_prev_mem_Done i⟩) (j := ⟨l_prev j, hl_prev_mem_Done j⟩)
          (fun h => hleq (Subtype.mk.inj h))).mono
          ((hOpenSub i).trans (hCprev_sub_pre i)) ((hOpenSub j).trans (hCprev_sub_pre j))
    obtain ⟨S_k, hSk_band, hSk_L, hSk_prev⟩ :=
      hFiniteStep k L_near hk_not_L hL_bounds n_prev l_prev t_prev C_prev
        hl_prev_mem_L hCprev_band hCprev_disj_k hCprev_disj_L hCprev_open_pair
    have hPreBand : (SwarmL4SingleIndexPreCarrier.mk (T k) S_k).preCarrier ⊆ r ⁻¹' sepShellBand ε_T m :=
      union_subset (hBaseBand k) (iUnion_subset hSk_band)
    have hBandDisjOfNotNear : ∀ q : OG.κ, q ≠ k → q ∉ L_near →
        Disjoint (r ⁻¹' sepShellBand ε_T m) (r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG q)) := by
      intro q hqk hqNotL
      have hnot : ¬ (l4CrossShell ε_T OG q ≤ m + 2 ∧ m ≤ l4CrossShell ε_T OG q + 2) :=
        fun h => hqNotL ((hmem_L q).mpr ⟨hqk, h⟩)
      have hdist : m + 3 ≤ l4CrossShell ε_T OG q ∨ l4CrossShell ε_T OG q + 3 ≤ m := by omega
      exact (l4SingleSeal_sepShellBand_disjoint_of_dist_ge3 ε_T hdist).preimage r
    have hPreFor : ∀ q : OG.κ, q ≠ k →
        Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k) S_k).preCarrier (l4CrossBaseCarrier (T q)) := by
      intro q hqk
      by_cases hqL : q ∈ L_near
      · exact Disjoint.union_left (hBasePair hqk.symm)
          (disjoint_iUnion_left.mpr fun t => hSk_L t q hqL)
      · exact (hBandDisjOfNotNear q hqk hqL).mono hPreBand (hBaseBand q)
    have hPreDone : ∀ l : Done,
        Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k) S_k).preCarrier
          (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done l)).preCarrier := by
      intro l
      have hlk : l.1 ≠ k := fun h => hkNotDone (h ▸ l.2)
      by_cases hlL : l.1 ∈ L_near
      · have hlDN : l.1 ∈ DoneNear := Finset.mem_filter.mpr ⟨hlL, l.2⟩
        refine Disjoint.union_right (hPreFor l.1 hlk) (disjoint_iUnion_right.mpr fun s => ?_)
        refine Disjoint.union_left ?_ (disjoint_iUnion_left.mpr fun t => ?_)
        · exact ((hForD l k hlk.symm).mono_left
            ((subset_iUnion (fun u => range ((S_done l).cap u).D.disc.core) s).trans subset_union_right)).symm
        · let idx : PrevIdx := ⟨⟨l.1, hlDN⟩, s⟩
          let i : Fin n_prev := eP idx
          have hi_eq : eP.symm i = idx := eP.symm_apply_apply idx
          have hCapEq : range (C_prev i).D.disc.core = range ((S_done l).cap s).D.disc.core := by
            dsimp only [C_prev, l_prev, t_prev]
            have hAux : ∀ (p q : PrevIdx) (hpq : p = q),
                range ((S_done ⟨p.1.1, (Finset.mem_filter.mp p.1.2).2⟩).cap p.2).D.disc.core =
                range ((S_done ⟨q.1.1, (Finset.mem_filter.mp q.1.2).2⟩).cap q.2).D.disc.core := by
              rintro p _ rfl; rfl
            exact hAux (eP.symm i) idx hi_eq
          rw [← hCapEq]
          exact hSk_prev t i
      · exact (hBandDisjOfNotNear l.1 hlk hlL).mono hPreBand (hBandD l)
    exact ⟨S_k, hPreBand, hPreFor, hPreDone⟩
  -- Helper: run one chromatic color round `c : Fin 3` on top of an already-finalized set `Done_prev`
  -- of earlier colors (whose indices are disjoint from `{k | l4CrossIdxColor ε_T OG k = c}`).
  have hColorRound :
      ∀ (c : Fin 3) (Done_prev : Set OG.κ)
        (S_prev : ∀ l : Done_prev, SwarmL4SingleIndexPreCarrierOn (T l.1) ε_T),
        (∀ l : Done_prev, l4CrossIdxColor ε_T OG l.1 ≠ c) →
        (∀ l : Done_prev,
          (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_prev l)).preCarrier ⊆
            r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG l.1)) →
        (∀ (l : Done_prev) (q : OG.κ), q ≠ l.1 →
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_prev l)).preCarrier
            (l4CrossBaseCarrier (T q))) →
        Pairwise (fun l₁ l₂ : Done_prev =>
          Disjoint (SwarmL4SingleIndexPreCarrier.mk (T l₁.1) (S_prev l₁)).preCarrier
            (SwarmL4SingleIndexPreCarrier.mk (T l₂.1) (S_prev l₂)).preCarrier) →
        ∃ S_c : ∀ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = c}, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T,
          (∀ k, (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_c k)).preCarrier ⊆
            r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k.1)) ∧
          (∀ (k : {k : OG.κ // l4CrossIdxColor ε_T OG k = c}) (l : Done_prev),
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_c k)).preCarrier
              (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_prev l)).preCarrier) ∧
          (∀ (k : {k : OG.κ // l4CrossIdxColor ε_T OG k = c}) (q : OG.κ), q ≠ k.1 →
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_c k)).preCarrier
              (l4CrossBaseCarrier (T q))) ∧
          Pairwise (fun k₁ k₂ : {k : OG.κ // l4CrossIdxColor ε_T OG k = c} =>
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁.1) (S_c k₁)).preCarrier
              (SwarmL4SingleIndexPreCarrier.mk (T k₂.1) (S_c k₂)).preCarrier) := by
    intro c Done_prev S_prev hDisjColor hBandPrev hForPrev hPairPrev
    -- Within each shell `m` of color `c`, run finite induction over the finite shell fiber `F_m`:
    have hPerShell : ∀ m : {m : ℕ // l4CrossColor m = c},
        ∃ S_m : ∀ k : {k : OG.κ // l4CrossShell ε_T OG k = m.1}, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T,
          (∀ k, (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier ⊆ r ⁻¹' sepShellBand ε_T m.1) ∧
          (∀ k (l : Done_prev),
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier
              (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_prev l)).preCarrier) ∧
          (∀ k (q : OG.κ), q ≠ k.1 →
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier
              (l4CrossBaseCarrier (T q))) ∧
          Pairwise (fun k₁ k₂ : {k : OG.κ // l4CrossShell ε_T OG k = m.1} =>
            Disjoint (SwarmL4SingleIndexPreCarrier.mk (T k₁.1) (S_m k₁)).preCarrier
              (SwarmL4SingleIndexPreCarrier.mk (T k₂.1) (S_m k₂)).preCarrier) := by
      intro m
      let F_m := {k : OG.κ // l4CrossShell ε_T OG k = m.1}
      have hFm_fin : Finite F_m := (l4Cross_shell_fiber_finite ε_T hGW_sub hNlf m.1).to_subtype
      let : Fintype F_m := Fintype.ofFinite F_m
      let N : ℕ := Fintype.card F_m
      let e : F_m ≃ Fin N := Fintype.equivFin F_m
      have hPrefix : ∀ n : ℕ, n ≤ N →
          ∃ S_p : ∀ i : {i : Fin N // i.1 < n}, SwarmL4SingleIndexPreCarrierOn (T (e.symm i.1).1) ε_T,
            (∀ i, (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_p i)).preCarrier ⊆
              r ⁻¹' sepShellBand ε_T m.1) ∧
            (∀ i (l : Done_prev),
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_p i)).preCarrier
                (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_prev l)).preCarrier) ∧
            (∀ i (q : OG.κ), q ≠ (e.symm i.1).1 →
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_p i)).preCarrier
                (l4CrossBaseCarrier (T q))) ∧
            Pairwise (fun i₁ i₂ : {i : Fin N // i.1 < n} =>
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i₁.1).1) (S_p i₁)).preCarrier
                (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i₂.1).1) (S_p i₂)).preCarrier) := by
        intro n
        induction n with
        | zero =>
          intro _
          refine ⟨fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1.1 i.2).elim,
            fun i => (Nat.not_lt_zero i.1.1 i.2).elim⟩
        | succ n ih =>
          intro hn
          obtain ⟨S_p, hBandP, hPrevP, hForP, hPairP⟩ := ih (Nat.le_of_succ_le hn)
          let idxN : Fin N := ⟨n, hn⟩
          let kN : F_m := e.symm idxN
          -- Combine `Done_prev` and the `n` already-processed indices in `F_m` into ONE `Done` set!
          let Done_n : Set OG.κ :=
            Done_prev ∪ {q : OG.κ | ∃ i : {i : Fin N // i.1 < n}, (e.symm i.1).1 = q}
          have hDisj_prev_Fm : ∀ (l : Done_prev) (i : {i : Fin N // i.1 < n}),
              l.1 ≠ (e.symm i.1).1 := fun l i hEq => by
            have hc := hDisjColor l
            apply hc
            unfold l4CrossIdxColor
            rw [hEq, (e.symm i.1).2, m.2]
          let S_done_n : ∀ l : Done_n, SwarmL4SingleIndexPreCarrierOn (T l.1) ε_T := fun l =>
            if h1 : l.1 ∈ Done_prev then S_prev ⟨l.1, h1⟩
            else
              have hex : ∃ i : {i : Fin N // i.1 < n}, (e.symm i.1).1 = l.1 :=
                l.2.resolve_left h1
              hex.choose_spec ▸ S_p hex.choose
          have hSdone_pre_prev : ∀ (l : Done_n) (h1 : l.1 ∈ Done_prev),
              (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done_n l)).preCarrier =
              (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_prev ⟨l.1, h1⟩)).preCarrier := by
            intro l h1; simp only [S_done_n, dite_eq_left h1]
          have hSdone_pre_p : ∀ (l : Done_n) (h1 : l.1 ∉ Done_prev)
              (i : {i : Fin N // i.1 < n}) (hi : (e.symm i.1).1 = l.1),
              (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done_n l)).preCarrier =
              (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_p i)).preCarrier := by
            intro l h1 i hi
            have hex : ∃ j : {j : Fin N // j.1 < n}, (e.symm j.1).1 = l.1 := ⟨i, hi⟩
            have hEqIdx : hex.choose = i := Subtype.ext (e.symm.injective (Subtype.ext (hex.choose_spec.trans hi.symm)))
            have hCast : ∀ {a b : OG.κ} (hab : a = b) (s : SwarmL4SingleIndexPreCarrierOn (T a) ε_T),
                (SwarmL4SingleIndexPreCarrier.mk (T b) (hab ▸ s)).preCarrier =
                (SwarmL4SingleIndexPreCarrier.mk (T a) s).preCarrier := by
              rintro a _ rfl s; rfl
            simp only [S_done_n, dite_eq_right h1]
            rw [hCast hex.choose_spec (S_p hex.choose), hEqIdx]
          have hBandDn : ∀ l : Done_n,
              (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done_n l)).preCarrier ⊆
                r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG l.1) := by
            intro l
            by_cases h1 : l.1 ∈ Done_prev
            · rw [hSdone_pre_prev l h1]; exact hBandPrev ⟨l.1, h1⟩
            · obtain ⟨i, hi⟩ := l.2.resolve_left h1
              rw [hSdone_pre_p l h1 i hi, ← hi, (e.symm i.1).2]
              exact hBandP i
          have hForDn : ∀ (l : Done_n) (q : OG.κ), q ≠ l.1 →
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_done_n l)).preCarrier
                (l4CrossBaseCarrier (T q)) := by
            intro l q hq
            by_cases h1 : l.1 ∈ Done_prev
            · rw [hSdone_pre_prev l h1]; exact hForPrev ⟨l.1, h1⟩ q hq
            · obtain ⟨i, hi⟩ := l.2.resolve_left h1
              rw [hSdone_pre_p l h1 i hi]; exact hForP i q (hi.symm ▸ hq)
          have hPairDn : Pairwise fun l₁ l₂ : Done_n =>
              Disjoint (SwarmL4SingleIndexPreCarrier.mk (T l₁.1) (S_done_n l₁)).preCarrier
                (SwarmL4SingleIndexPreCarrier.mk (T l₂.1) (S_done_n l₂)).preCarrier := by
            intro l₁ l₂ hne
            by_cases h1 : l₁.1 ∈ Done_prev <;> by_cases h2 : l₂.1 ∈ Done_prev
            · rw [hSdone_pre_prev l₁ h1, hSdone_pre_prev l₂ h2]
              exact hPairPrev (i := ⟨l₁.1, h1⟩) (j := ⟨l₂.1, h2⟩) (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
            · obtain ⟨i₂, hi₂⟩ := l₂.2.resolve_left h2
              rw [hSdone_pre_prev l₁ h1, hSdone_pre_p l₂ h2 i₂ hi₂]
              exact (hPrevP i₂ ⟨l₁.1, h1⟩).symm
            · obtain ⟨i₁, hi₁⟩ := l₁.2.resolve_left h1
              rw [hSdone_pre_p l₁ h1 i₁ hi₁, hSdone_pre_prev l₂ h2]
              exact hPrevP i₁ ⟨l₂.1, h2⟩
            · obtain ⟨i₁, hi₁⟩ := l₁.2.resolve_left h1
              obtain ⟨i₂, hi₂⟩ := l₂.2.resolve_left h2
              rw [hSdone_pre_p l₁ h1 i₁ hi₁, hSdone_pre_p l₂ h2 i₂ hi₂]
              exact hPairP (i := i₁) (j := i₂) (fun h => hne (Subtype.ext (by rw [← hi₁, ← hi₂, h])))
          have hkN_not : kN.1 ∉ Done_n := by
            rintro (h1 | ⟨i, hi⟩)
            · exact hDisjColor ⟨kN.1, h1⟩ (by unfold l4CrossIdxColor; rw [kN.2, m.2])
            · have hEq : i.1 = idxN := e.symm.injective (Subtype.ext hi)
              exact (Nat.ne_of_lt i.2) (congrArg Fin.val hEq)
          obtain ⟨S_new, hNewBand, hNewFor, hNewDone⟩ :=
            hExtendOne Done_n S_done_n hBandDn hForDn hPairDn kN.1 hkN_not
          have hNewBand_m : (SwarmL4SingleIndexPreCarrier.mk (T kN.1) S_new).preCarrier ⊆
              r ⁻¹' sepShellBand ε_T m.1 := by
            intro x hx
            have h := hNewBand hx
            change r x ∈ sepShellBand ε_T m.1
            rwa [← kN.2]
          let S_next : ∀ i : {i : Fin N // i.1 < n + 1}, SwarmL4SingleIndexPreCarrierOn (T (e.symm i.1).1) ε_T :=
            fun i =>
              if hlt : i.1.1 < n then S_p ⟨i.1, hlt⟩
              else
                have heq : (e.symm i.1).1 = kN.1 := by
                  have hfi : i.1 = idxN := Fin.ext (by have := i.2; dsimp only [idxN]; omega)
                  rw [hfi]
                heq.symm ▸ S_new
          have hNext_lt : ∀ (i : {i : Fin N // i.1 < n + 1}) (hlt : i.1.1 < n),
              (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_next i)).preCarrier =
              (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_p ⟨i.1, hlt⟩)).preCarrier := by
            intro i hlt; simp only [S_next, dite_eq_left hlt]
          have hNext_eq : ∀ (i : {i : Fin N // i.1 < n + 1}) (hnlt : ¬ i.1.1 < n),
              (SwarmL4SingleIndexPreCarrier.mk (T (e.symm i.1).1) (S_next i)).preCarrier =
              (SwarmL4SingleIndexPreCarrier.mk (T kN.1) S_new).preCarrier := by
            intro i hnlt
            have hCast : ∀ {a b : OG.κ} (hab : a = b) (s : SwarmL4SingleIndexPreCarrierOn (T a) ε_T),
                (SwarmL4SingleIndexPreCarrier.mk (T b) (hab ▸ s)).preCarrier =
                (SwarmL4SingleIndexPreCarrier.mk (T a) s).preCarrier := by
              rintro a _ rfl s; rfl
            simp only [S_next, dite_eq_right hnlt]
            exact hCast _ S_new
          refine ⟨S_next, ?_, ?_, ?_, ?_⟩
          · intro i
            by_cases hlt : i.1.1 < n
            · rw [hNext_lt i hlt]; exact hBandP ⟨i.1, hlt⟩
            · rw [hNext_eq i hlt]; exact hNewBand_m
          · intro i l
            by_cases hlt : i.1.1 < n
            · rw [hNext_lt i hlt]; exact hPrevP ⟨i.1, hlt⟩ l
            · rw [hNext_eq i hlt]
              have h := hNewDone ⟨l.1, Or.inl l.2⟩
              rwa [hSdone_pre_prev ⟨l.1, Or.inl l.2⟩ l.2] at h
          · intro i q hq
            by_cases hlt : i.1.1 < n
            · rw [hNext_lt i hlt]; exact hForP ⟨i.1, hlt⟩ q hq
            · rw [hNext_eq i hlt]
              have hfi : i.1 = idxN := Fin.ext (by have := i.2; dsimp only [idxN]; omega)
              exact hNewFor q (by simpa only [kN, ← hfi] using hq)
          · intro i₁ i₂ hne
            by_cases h1 : i₁.1.1 < n <;> by_cases h2 : i₂.1.1 < n
            · rw [hNext_lt i₁ h1, hNext_lt i₂ h2]
              exact hPairP (i := ⟨i₁.1, h1⟩) (j := ⟨i₂.1, h2⟩) (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
            · rw [hNext_lt i₁ h1, hNext_eq i₂ h2]
              let l₁ : Done_n := ⟨(e.symm i₁.1).1, Or.inr ⟨⟨i₁.1, h1⟩, rfl⟩⟩
              have hl₁_not : l₁.1 ∉ Done_prev := fun hm => hDisj_prev_Fm ⟨l₁.1, hm⟩ ⟨i₁.1, h1⟩ rfl
              have h := hNewDone l₁
              rw [hSdone_pre_p l₁ hl₁_not ⟨i₁.1, h1⟩ rfl] at h
              exact h.symm
            · rw [hNext_eq i₁ h1, hNext_lt i₂ h2]
              let l₂ : Done_n := ⟨(e.symm i₂.1).1, Or.inr ⟨⟨i₂.1, h2⟩, rfl⟩⟩
              have hl₂_not : l₂.1 ∉ Done_prev := fun hm => hDisj_prev_Fm ⟨l₂.1, hm⟩ ⟨i₂.1, h2⟩ rfl
              have h := hNewDone l₂
              rwa [hSdone_pre_p l₂ hl₂_not ⟨i₂.1, h2⟩ rfl] at h
            · exfalso
              exact hne (Subtype.ext (Fin.ext (by have := i₁.2; have := i₂.2; omega)))
      obtain ⟨S_N, hBand_N, hPrev_N, hFor_N, hPair_N⟩ := hPrefix N le_rfl
      let S_m : ∀ k : F_m, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T := fun k =>
        have hk_eq : (e.symm (e k)).1 = k.1 := congrArg Subtype.val (e.symm_apply_apply k)
        hk_eq ▸ S_N ⟨e k, (e k).isLt⟩
      have hCastPre : ∀ {a b : OG.κ} (hab : a = b) (s : SwarmL4SingleIndexPreCarrierOn (T a) ε_T),
          (SwarmL4SingleIndexPreCarrier.mk (T b) (hab ▸ s)).preCarrier =
          (SwarmL4SingleIndexPreCarrier.mk (T a) s).preCarrier := by
        rintro a _ rfl s; rfl
      have hSm_pre (k : F_m) :
          (SwarmL4SingleIndexPreCarrier.mk (T k.1) (S_m k)).preCarrier =
          (SwarmL4SingleIndexPreCarrier.mk (T (e.symm (e k)).1) (S_N ⟨e k, (e k).isLt⟩)).preCarrier :=
        hCastPre _ _
      refine ⟨S_m, fun k => by rw [hSm_pre k]; exact hBand_N ⟨e k, (e k).isLt⟩,
        fun k l => by rw [hSm_pre k]; exact hPrev_N ⟨e k, (e k).isLt⟩ l,
        fun k q hq => by
          rw [hSm_pre k]
          have hq' : q ≠ (e.symm (e k)).1 := by rwa [e.symm_apply_apply k]
          exact hFor_N ⟨e k, (e k).isLt⟩ q hq',
        fun k₁ k₂ hne => by
          dsimp only
          rw [hSm_pre k₁, hSm_pre k₂]
          exact hPair_N (i := ⟨e k₁, (e k₁).isLt⟩) (j := ⟨e k₂, (e k₂).isLt⟩)
            (fun h => hne (e.injective (congrArg Subtype.val h)))⟩
    choose S_m hBand_m hPrev_m hFor_m hPair_m using hPerShell
    let S_c : ∀ k : {k : OG.κ // l4CrossIdxColor ε_T OG k = c}, SwarmL4SingleIndexPreCarrierOn (T k.1) ε_T :=
      fun k => S_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩
    refine ⟨S_c,
      fun k => hBand_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩,
      fun k l => hPrev_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩ l,
      fun k q hq => hFor_m ⟨l4CrossShell ε_T OG k.1, k.2⟩ ⟨k.1, rfl⟩ q hq,
      fun k₁ k₂ hne => ?_⟩
    by_cases hsh : l4CrossShell ε_T OG k₁.1 = l4CrossShell ε_T OG k₂.1
    · have h1 := hPair_m ⟨l4CrossShell ε_T OG k₁.1, k₁.2⟩
        (i := ⟨k₁.1, rfl⟩) (j := ⟨k₂.1, hsh.symm⟩)
        (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
      have hEq2 :
          ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (h1c : l4CrossColor m₁ = c) (h2c : l4CrossColor m₂ = c)
            (hk2₁ : l4CrossShell ε_T OG k₂.1 = m₁) (hk2₂ : l4CrossShell ε_T OG k₂.1 = m₂),
            S_m ⟨m₂, h2c⟩ ⟨k₂.1, hk2₂⟩ = S_m ⟨m₁, h1c⟩ ⟨k₂.1, hk2₁⟩ := by
        rintro m₁ _ rfl h1c h2c hk2₁ hk2₂; rfl
      have hEq2' := hEq2 hsh k₁.2 k₂.2 hsh.symm rfl
      simpa only [S_c, hEq2'] using h1
    · have hd := l4Cross_sameColor_diffShell_band_disjoint ε_T (k₁.2.trans k₂.2.symm) hsh
      exact (hd.preimage r).mono
        (hBand_m ⟨l4CrossShell ε_T OG k₁.1, k₁.2⟩ ⟨k₁.1, rfl⟩)
        (hBand_m ⟨l4CrossShell ε_T OG k₂.1, k₂.2⟩ ⟨k₂.1, rfl⟩)
  -- Round 0 (Color `0`):
  obtain ⟨S₀, hBand₀, _, hFor₀, hPair₀⟩ :=
    hColorRound 0 ∅ (fun l => l.2.elim) (fun l => l.2.elim) (fun l => l.2.elim)
      (fun l => l.2.elim) (fun l => l.2.elim)
  -- Round 1 (Color `1`, freezing Color `0`):
  let Done₀ : Set OG.κ := {k : OG.κ | l4CrossIdxColor ε_T OG k = 0}
  obtain ⟨S₁, hBand₁, hPrev₁, hFor₁, hPair₁⟩ :=
    hColorRound 1 Done₀ (fun l => S₀ ⟨l.1, l.2⟩)
      (fun l => by rw [l.2]; decide)
      (fun l => hBand₀ ⟨l.1, l.2⟩)
      (fun l q hq => hFor₀ ⟨l.1, l.2⟩ q hq)
      (fun l₁ l₂ hne => hPair₀ (i := ⟨l₁.1, l₁.2⟩) (j := ⟨l₂.1, l₂.2⟩)
        (fun h => hne (Subtype.ext (congrArg Subtype.val h))))
  -- Round 2 (Color `2`, freezing Color `0` and Color `1`):
  let Done₁ : Set OG.κ := {k : OG.κ | l4CrossIdxColor ε_T OG k = 0 ∨ l4CrossIdxColor ε_T OG k = 1}
  let S_01 : ∀ l : Done₁, SwarmL4SingleIndexPreCarrierOn (T l.1) ε_T := fun l =>
    if h0 : l4CrossIdxColor ε_T OG l.1 = 0 then S₀ ⟨l.1, h0⟩
    else S₁ ⟨l.1, l.2.resolve_left h0⟩
  have hS01_eq0 : ∀ (l : Done₁) (h0 : l4CrossIdxColor ε_T OG l.1 = 0),
      (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_01 l)).preCarrier =
      (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S₀ ⟨l.1, h0⟩)).preCarrier := by
    intro l h0; simp only [S_01, dite_eq_left h0]
  have hS01_eq1 : ∀ (l : Done₁) (h1 : l4CrossIdxColor ε_T OG l.1 = 1),
      (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S_01 l)).preCarrier =
      (SwarmL4SingleIndexPreCarrier.mk (T l.1) (S₁ ⟨l.1, h1⟩)).preCarrier := by
    intro l h1
    have h0 : l4CrossIdxColor ε_T OG l.1 ≠ 0 := by rw [h1]; decide
    simp only [S_01, dite_eq_right h0]
  obtain ⟨S₂, hBand₂, hPrev₂, _, hPair₂⟩ :=
    hColorRound 2 Done₁ S_01
      (fun l => by
        rcases l.2 with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide)
      (fun l => by
        rcases l.2 with h0 | h1
        · rw [hS01_eq0 l h0]; exact hBand₀ ⟨l.1, h0⟩
        · rw [hS01_eq1 l h1]; exact hBand₁ ⟨l.1, h1⟩)
      (fun l q hq => by
        rcases l.2 with h0 | h1
        · rw [hS01_eq0 l h0]; exact hFor₀ ⟨l.1, h0⟩ q hq
        · rw [hS01_eq1 l h1]; exact hFor₁ ⟨l.1, h1⟩ q hq)
      (fun l₁ l₂ hne => by
        rcases l₁.2 with h10 | h11 <;> rcases l₂.2 with h20 | h21
        · rw [hS01_eq0 l₁ h10, hS01_eq0 l₂ h20]
          exact hPair₀ (i := ⟨l₁.1, h10⟩) (j := ⟨l₂.1, h20⟩) (fun h => hne (Subtype.ext (Subtype.mk.inj h)))
        · rw [hS01_eq0 l₁ h10, hS01_eq1 l₂ h21]
          exact (hPrev₁ ⟨l₂.1, h21⟩ ⟨l₁.1, h10⟩).symm
        · rw [hS01_eq1 l₁ h11, hS01_eq0 l₂ h20]
          exact hPrev₁ ⟨l₁.1, h11⟩ ⟨l₂.1, h20⟩
        · rw [hS01_eq1 l₁ h11, hS01_eq1 l₂ h21]
          exact hPair₁ (i := ⟨l₁.1, h11⟩) (j := ⟨l₂.1, h21⟩) (fun h => hne (Subtype.ext (Subtype.mk.inj h))))
  -- Combine all 3 chromatic rounds:
  let S_all : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrier N₀ N_sep ε_T k := fun k =>
    if h0 : l4CrossIdxColor ε_T OG k = 0 then
      SwarmL4SingleIndexPreCarrier.mk (T k) (S₀ ⟨k, h0⟩)
    else if h1 : l4CrossIdxColor ε_T OG k = 1 then
      SwarmL4SingleIndexPreCarrier.mk (T k) (S₁ ⟨k, h1⟩)
    else
      have h2 : l4CrossIdxColor ε_T OG k = 2 := by
        have hv := (l4CrossIdxColor ε_T OG k).isLt
        have hne0 : (l4CrossIdxColor ε_T OG k).val ≠ 0 := fun h => h0 (Fin.ext h)
        have hne1 : (l4CrossIdxColor ε_T OG k).val ≠ 1 := fun h => h1 (Fin.ext h)
        exact Fin.ext (by omega)
      SwarmL4SingleIndexPreCarrier.mk (T k) (S₂ ⟨k, h2⟩)
  have hS_eq0 : ∀ (k : OG.κ) (h0 : l4CrossIdxColor ε_T OG k = 0),
      (S_all k).preCarrier = (SwarmL4SingleIndexPreCarrier.mk (T k) (S₀ ⟨k, h0⟩)).preCarrier := by
    intro k h0; simp only [S_all, dite_eq_left h0]
  have hS_eq1 : ∀ (k : OG.κ) (h1 : l4CrossIdxColor ε_T OG k = 1),
      (S_all k).preCarrier = (SwarmL4SingleIndexPreCarrier.mk (T k) (S₁ ⟨k, h1⟩)).preCarrier := by
    intro k h1
    have h0 : l4CrossIdxColor ε_T OG k ≠ 0 := by rw [h1]; decide
    simp only [S_all, dite_eq_right h0, dite_eq_left h1]
  have hS_eq2 : ∀ (k : OG.κ) (h2 : l4CrossIdxColor ε_T OG k = 2),
      (S_all k).preCarrier = (SwarmL4SingleIndexPreCarrier.mk (T k) (S₂ ⟨k, h2⟩)).preCarrier := by
    intro k h2
    have h0 : l4CrossIdxColor ε_T OG k ≠ 0 := by rw [h2]; decide
    have h1 : l4CrossIdxColor ε_T OG k ≠ 1 := by rw [h2]; decide
    simp only [S_all, dite_eq_right h0, dite_eq_right h1]
  refine ⟨S_all, fun k => by dsimp only [S_all]; split_ifs <;> rfl, ?_, ?_⟩
  · intro k
    have hc : l4CrossIdxColor ε_T OG k = 0 ∨ l4CrossIdxColor ε_T OG k = 1 ∨ l4CrossIdxColor ε_T OG k = 2 := by
      generalize l4CrossIdxColor ε_T OG k = x; fin_cases x <;> simp
    rcases hc with h0 | h1 | h2
    · rw [hS_eq0 k h0]; exact hBand₀ ⟨k, h0⟩
    · rw [hS_eq1 k h1]; exact hBand₁ ⟨k, h1⟩
    · rw [hS_eq2 k h2]; exact hBand₂ ⟨k, h2⟩
  · intro k l hkl
    have hck : l4CrossIdxColor ε_T OG k = 0 ∨ l4CrossIdxColor ε_T OG k = 1 ∨ l4CrossIdxColor ε_T OG k = 2 := by
      generalize l4CrossIdxColor ε_T OG k = x; fin_cases x <;> simp
    have hcl : l4CrossIdxColor ε_T OG l = 0 ∨ l4CrossIdxColor ε_T OG l = 1 ∨ l4CrossIdxColor ε_T OG l = 2 := by
      generalize l4CrossIdxColor ε_T OG l = x; fin_cases x <;> simp
    rcases hck with hk0 | hk1 | hk2 <;> rcases hcl with hl0 | hl1 | hl2
    · rw [hS_eq0 k hk0, hS_eq0 l hl0]
      exact hPair₀ (i := ⟨k, hk0⟩) (j := ⟨l, hl0⟩) (fun h => hkl (congrArg Subtype.val h))
    · rw [hS_eq0 k hk0, hS_eq1 l hl1]
      exact (hPrev₁ ⟨l, hl1⟩ ⟨k, hk0⟩).symm
    · rw [hS_eq0 k hk0, hS_eq2 l hl2]
      have h := (hPrev₂ ⟨l, hl2⟩ ⟨k, Or.inl hk0⟩).symm
      rwa [hS01_eq0 ⟨k, Or.inl hk0⟩ hk0] at h
    · rw [hS_eq1 k hk1, hS_eq0 l hl0]
      exact hPrev₁ ⟨k, hk1⟩ ⟨l, hl0⟩
    · rw [hS_eq1 k hk1, hS_eq1 l hl1]
      exact hPair₁ (i := ⟨k, hk1⟩) (j := ⟨l, hl1⟩) (fun h => hkl (congrArg Subtype.val h))
    · rw [hS_eq1 k hk1, hS_eq2 l hl2]
      have h := (hPrev₂ ⟨l, hl2⟩ ⟨k, Or.inr hk1⟩).symm
      rwa [hS01_eq1 ⟨k, Or.inr hk1⟩ hk1] at h
    · rw [hS_eq2 k hk2, hS_eq0 l hl0]
      have h := hPrev₂ ⟨k, hk2⟩ ⟨l, Or.inl hl0⟩
      rwa [hS01_eq0 ⟨l, Or.inl hl0⟩ hl0] at h
    · rw [hS_eq2 k hk2, hS_eq1 l hl1]
      have h := hPrev₂ ⟨k, hk2⟩ ⟨l, Or.inr hl1⟩
      rwa [hS01_eq1 ⟨l, Or.inr hl1⟩ hl1] at h
    · rw [hS_eq2 k hk2, hS_eq2 l hl2]
      exact hPair₂ (i := ⟨k, hk2⟩) (j := ⟨l, hl2⟩) (fun h => hkl (congrArg Subtype.val h))

end Finite2DObstacleChromaticEngine

/-! ## Section 5 — Repaired Frontier #5 Flagship Seam & Literal `P1BSeparatedGeometricTowerAssemblyV3_v2` Exports -/

section RepairedFlagshipExports

/-- **Repaired Non-Vacuous Single-Index Finite-2D-Obstacle Seam (`SwarmL4Finite2DObstacleSeam`)**:
Replaces AGY #28's uninhabitable opaque closed `Z_prot` with the exact finite 2D geometric
obstacles arising in the 3-color chromatic shell loop:
- a **FINITE** set `L_near : Finset OG.κ` of nearby foreign 3-level bases (`k ∉ L_near`,
  `|shell l - shell k| ≤ 2`), and
- a **FINITE** list `C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap (T (l_prev i)) (t_prev i)`
  of previously finalized, smooth, regular, self-transverse, triple-free, pairwise
  open-core-disjoint Level-4 pre-outlet caps on `L_near` avoiding `l4CrossBaseCarrier (T k)`! -/
def SwarmL4Finite2DObstacleSeam : Prop :=
  ∀ (ε : ControlRadius),
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (N₀ : OG.κ → Set M)
      (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
      (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
      (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
      (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
      (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
      (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
      (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
      (_hBody_pw : Pairwise (fun k₁ k₂ =>
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
      (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
        Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
          (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
      (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet)
      (Q : P1BGeometricHandoffV3 OG N₀ G_W)
      (_hNlf : LocallyFinite N₀)
      (N_sep : OG.κ → Set M)
      (E : V3BalancedCoreCaps_v2 Q N_sep)
      (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
        Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
      (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (_hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
      (_hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k))
      (k : OG.κ) (L_near : Finset OG.κ),
      k ∉ L_near →
      (∀ l ∈ L_near,
        l4CrossShell ε_T OG l ≤ l4CrossShell ε_T OG k + 2 ∧
        l4CrossShell ε_T OG k ≤ l4CrossShell ε_T OG l + 2) →
      ∀ (n_prev : ℕ) (l_prev : Fin n_prev → OG.κ)
        (t_prev : ∀ i : Fin n_prev, (T (l_prev i)).tower.Terminal)
        (C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap (T (l_prev i)) (t_prev i)),
        (∀ i, l_prev i ∈ L_near) →
        (∀ i, range (C_prev i).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG (l_prev i))) →
        (∀ i, Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T k))) →
        (∀ i, ∀ l ∈ L_near, l ≠ l_prev i →
          Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T l))) →
        Pairwise (fun i j =>
          Disjoint (discCoreMap4D (C_prev i).D.disc '' OpenD2)
            (discCoreMap4D (C_prev j).D.disc '' OpenD2)) →
        ∃ S : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
          (∀ t : (T k).tower.Terminal,
            range (S.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
          (∀ t : (T k).tower.Terminal, ∀ l ∈ L_near,
            Disjoint (range (S.cap t).D.disc.core) (l4CrossBaseCarrier (T l))) ∧
          (∀ t : (T k).tower.Terminal, ∀ i : Fin n_prev,
            Disjoint (range (S.cap t).D.disc.core) (range (C_prev i).D.disc.core))

/-- Strict weakening check: AGY #28's opaque-`Z_prot` seam implies our repaired finite-2D-obstacle
seam (since every finite union of compact bases and compact smooth cores is closed and disjoint
from `l4CrossBaseCarrier (T k)`). -/
theorem l4SingleSeal_finite2D_of_opaqueZ
    (hOpaque : SwarmL4SingleIndexBuilderSeam) :
    SwarmL4Finite2DObstacleSeam := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q hNlf N_sep E hPair T hBasePair hBaseBand
    k L_near hkNotL _ n_prev l_prev t_prev C_prev _ _ hCprev_disj_k _ _
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Z_fin : Set M :=
    (⋃ l ∈ (L_near : Set OG.κ), l4CrossBaseCarrier (T l)) ∪
    (⋃ i : Fin n_prev, range (C_prev i).D.disc.core)
  have hZcl : IsClosed Z_fin :=
    ((L_near.finite_toSet.isCompact_biUnion fun l _ => isCompact_l4CrossBaseCarrier (T l)).isClosed).union
      (isCompact_iUnion fun i => isCompact_range (C_prev i).D.disc.core.continuous).isClosed
  have hZdisj : Disjoint (l4CrossBaseCarrier (T k)) Z_fin :=
    Disjoint.union_right
      (disjoint_iUnion₂_right.mpr fun l hl => hBasePair (fun h => hkNotL (h ▸ hl)))
      (disjoint_iUnion_right.mpr fun i => (hCprev_disj_k i).symm)
  obtain ⟨S, hBand, hDisj⟩ :=
    hOpaque ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
      hBody_pw hCapBody_cross hInner_GW Q hNlf N_sep E hPair T hBasePair hBaseBand
      k Z_fin hZcl hZdisj
  refine ⟨S, hBand, fun t l hl => ?_, fun t i => ?_⟩
  · exact (hDisj t).mono_right ((subset_biUnion_of_mem (u := fun q => l4CrossBaseCarrier (T q)) hl).trans subset_union_left)
  · exact (hDisj t).mono_right ((subset_iUnion (fun j => range (C_prev j).D.disc.core) i).trans subset_union_right)

/-- **FLAGSHIP FRONTIER #5 EXPORT (`l4SingleSeal_p1b_tower_v2_of_finite2DObstacle`)**:
Directly discharges the **LITERAL frozen Frontier #5 target `P1BSeparatedGeometricTowerAssemblyV3_v2`**
from our repaired non-vacuous finite-2D-obstacle seam `SwarmL4Finite2DObstacleSeam`, bypassing
AGY #28's uninhabitable opaque-`Z_prot` contract completely! -/
theorem l4SingleSeal_p1b_tower_v2_of_finite2DObstacle
    (hFinite : SwarmL4Finite2DObstacleSeam) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q
    _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ _ _ hlf _
    _ _ _ _ _ _ _ _ N_sep E hPair _
  obtain ⟨T, _, _, _, _, _, _, hBasePair, _⟩ :=
    l4Cross_exists_pairwiseDisjoint_rerootedThreeLevel E hGW_sub hGW_int hN₀_disj hBody_pw hPair
  have hδ_div20 : ∀ t, δ_out t ≤ sepBaseRadius ε_T t / 20 :=
    (l4Cross_controlRadius_shell_bounds ε).2.2.1
  have hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k) :=
    l4Cross_baseCarrier_subset_shellBand ε_T hδ_div20 hGW_sub E.N_sep_sup E.N_sep_small T
  obtain ⟨S, _, _, hPrePair⟩ :=
    l4SingleSeal_global_separation_of_finite2DObstacle ε_T hGW_sub hlf T hBaseBand hBasePair
      (fun k L_near hkL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw =>
        hFinite ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
          hBody_pw hCapBody_cross hInner_GW Q hlf N_sep E hPair T hBasePair hBaseBand
          k L_near hkL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw)
  exact l4Cross_seamRelative_rooms_and_assembly hGW_sub hlf S hPrePair

/-- **Frontier #4 + Repaired Finite-2D-Obstacle Seam → Literal Frozen `hP1B_v3`**! -/
theorem l4SingleSeal_hP1B_v3_of_finite2DObstacle
    (hSep : P1BHeight2CoreCapSeparationV3_v2)
    (hFinite : SwarmL4Finite2DObstacleSeam) :
    hP1B_v3 :=
  hP1B_v3_of_separatedGeometricTowerAssembly_v2 hSep
    (l4SingleSeal_p1b_tower_v2_of_finite2DObstacle hFinite)

/-- **Static Body-Clear Pre-Caps + Finite-Cap Clearance Move → Literal `P1BSeparatedGeometricTowerAssemblyV3_v2`
(`l4SingleSeal_p1b_tower_v2_of_static_and_finiteClear`)**:
Adapter when a single-index producer first yields static body-clear per-index pre-carriers
`S₀ k : SwarmL4SingleIndexPreCarrierOn (T k) ε_T` together with a clearance step clearing a single
index `k`'s Level-4 cores off finitely many nearby foreign 3-level bases and finitely many
previously frozen smooth regular self-transverse triple-free Level-4 caps! -/
theorem l4SingleSeal_p1b_tower_v2_of_static_and_finiteClear
    (hStatic :
      ∀ (ε : ControlRadius),
        let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
        let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
        let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
        let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
        let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
          [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
          {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
          (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
          (OG : TwoScaleProp16_1Output P δ_out η_fill)
          (N₀ : OG.κ → Set M)
          (_hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
          (_hN₀_small : ∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k))
          (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
          (_hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
          (_hGW_int : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k))
          (_hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
          (_hN₀_other : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap))
          (_hBody_pw : Pairwise (fun k₁ k₂ =>
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier))
          (_hCapBody_cross : ∀ k₁ k₂, k₁ ≠ k₂ →
            Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
              (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hInner_GW : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
            (G_W k).stage1.toThickened.intSet)
          (Q : P1BGeometricHandoffV3 OG N₀ G_W)
          (_hNlf : LocallyFinite N₀)
          (N_sep : OG.κ → Set M)
          (E : V3BalancedCoreCaps_v2 Q N_sep)
          (_hPair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
            Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
          (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
          (_hBasePair : Pairwise fun k l => Disjoint (l4CrossBaseCarrier (T k)) (l4CrossBaseCarrier (T l)))
          (_hBaseBand : ∀ k, l4CrossBaseCarrier (T k) ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)),
          ∃ S₀ : ∀ k : OG.κ, SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
            ∀ (k : OG.κ) (L_near : Finset OG.κ),
              k ∉ L_near →
              (∀ l ∈ L_near,
                l4CrossShell ε_T OG l ≤ l4CrossShell ε_T OG k + 2 ∧
                l4CrossShell ε_T OG k ≤ l4CrossShell ε_T OG l + 2) →
              ∀ (n_prev : ℕ) (l_prev : Fin n_prev → OG.κ)
                (t_prev : ∀ i : Fin n_prev, (T (l_prev i)).tower.Terminal)
                (C_prev : ∀ i : Fin n_prev, SwarmL4SinglePreOutletCap (T (l_prev i)) (t_prev i)),
                (∀ i, l_prev i ∈ L_near) →
                (∀ i, range (C_prev i).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG (l_prev i))) →
                (∀ i, Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T k))) →
                (∀ i, ∀ l ∈ L_near, l ≠ l_prev i →
                  Disjoint (range (C_prev i).D.disc.core) (l4CrossBaseCarrier (T l))) →
                Pairwise (fun i j =>
                  Disjoint (discCoreMap4D (C_prev i).D.disc '' OpenD2)
                    (discCoreMap4D (C_prev j).D.disc '' OpenD2)) →
                ∃ S : SwarmL4SingleIndexPreCarrierOn (T k) ε_T,
                  S.D_o = (S₀ k).D_o ∧
                  (∀ t : (T k).tower.Terminal,
                    range (S.cap t).D.disc.core ⊆ r ⁻¹' sepShellBand ε_T (l4CrossShell ε_T OG k)) ∧
                  (∀ t : (T k).tower.Terminal, ∀ l ∈ L_near,
                    Disjoint (range (S.cap t).D.disc.core) (l4CrossBaseCarrier (T l))) ∧
                  (∀ t : (T k).tower.Terminal, ∀ i : Fin n_prev,
                    Disjoint (range (S.cap t).D.disc.core) (range (C_prev i).D.disc.core))) :
    P1BSeparatedGeometricTowerAssemblyV3_v2 := by
  refine l4SingleSeal_p1b_tower_v2_of_finite2DObstacle ?_
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW Q hNlf N_sep E hPair T hBasePair hBaseBand
    k L_near hkL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw
  obtain ⟨_, hClear⟩ :=
    hStatic ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other
      hBody_pw hCapBody_cross hInner_GW Q hNlf N_sep E hPair T hBasePair hBaseBand
  obtain ⟨S, _, hB, hL, hC⟩ :=
    hClear k L_near hkL hLb n_prev l_prev t_prev C_prev hlpL hCb hCk hCL hCpw
  exact ⟨S, hB, hL, hC⟩

end RepairedFlagshipExports

#print axioms l4SingleSeal_no_disk_of_nonzeroWinding_retract
#print axioms l4SingleSeal_modelTorus_noDiskInCompl
#print axioms l4SingleSeal_compactDualSphere_meridian_obstruction
#print axioms l4SingleSeal_preOutletCap_continuousDisk_compl
#print axioms l4SingleSeal_opaqueZ_obstruction_of_circleRetract
#print axioms l4SingleSeal_opaqueZ_forces_prefix_inessential
#print axioms l4SingleSeal_sepShellBand_disjoint_of_dist_ge3
#print axioms l4SingleSeal_interacting_indices_finite
#print axioms l4SingleSeal_closedUnion_eq_finite_on_band
#print axioms l4SingleSeal_singlePreOutletCap_of_zeroWinding
#print axioms l4SingleSeal_unconditional_rawL4_duals_and_threeLevel
#print axioms l4SingleSeal_global_separation_of_finite2DObstacle
#print axioms l4SingleSeal_finite2D_of_opaqueZ
#print axioms l4SingleSeal_p1b_tower_v2_of_finite2DObstacle
#print axioms l4SingleSeal_hP1B_v3_of_finite2DObstacle
#print axioms l4SingleSeal_p1b_tower_v2_of_static_and_finiteClear

end Poincare4DModern.Core
