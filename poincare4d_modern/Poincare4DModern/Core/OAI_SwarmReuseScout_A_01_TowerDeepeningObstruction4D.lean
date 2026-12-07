import OAI.DifferentialTopology.Handles.TowerModel.Existence
import OAI.DifferentialTopology.Handles.SurfaceSpine.CompressSurface
import OAI.DifferentialTopology.Handles.CornerTori
import OAI.DifferentialTopology.Handles.PairedFamilies
import OAIBridge.LocalTowerDiskFilling
import OAIBridge.CornerDomainObstruction
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Stage0Prep4D
import Poincare4DModern.Core.OAI_SwarmTower_DualGaugeObstruction4D
import Poincare4DModern.Core.OAI_SwarmTower_RouteB4D

/-!
# Scout A (Msg 22): Formal Obstructions to OAI Tower-Deepening Reuse for Pillar B `3A`
(`OAI_SwarmReuseScout_A_01_TowerDeepeningObstruction4D`)

Machine-checked **Outcome B (OBSTRUCTION)** for Msg 22 §1–§2, evaluating whether upstream OpenAI
tower-deepening machinery (`SurfaceSpine.compress_surface`, `exists_collarCompression`,
`compress_tower_of_surface_and_collar`, `TowerModel.arbitraryDepth_of_compressionCriterion`,
`TowerModel.exists_realization_at_depth`, `AmbientTowerDomain.exists_tower_family`,
`PairedBoundaryData`, `Tower.Admissible.extend_over_pair`) can close Pillar B `3A` or any open
piece of Prop. 18.1 `Step 1 / Step 2 / Step 3` directly inside `T6 k`'s single chart `Φ`.

## What This File Proves (Strictly `[propext, Classical.choice, Quot.sound]`)

1. **Section 1 — Positive Half of Q1 (`scoutA_t6_exists_realizable_avoiding`)**:
   Inside `T6.W ⊆ ℂ²`, every `T6 : P1BDirectRerootedSixLevel D H5.U k` DOES possess an open inward
   neighborhood `U ⊆ T6.W` satisfying `TowerModel.Realizable T6.tower U` while avoiding the outer
   collar `T6.collar.collarMap '' outerCollarClosedHalf`, `OG.obstacleWExt`, and all foreign rooms
   `H5.U l` (`l ≠ k`).

2. **Section 2 — Boundary Incompatibility in Q1 (`scoutA_realizable_not_hasInessentialNeighborhood`)**:
   For ANY `x : Tower` and ANY `U : Set complexTwoSpace`, `TowerModel.Realizable x U` and
   `HasInessentialNeighborhood U x.support` are logically contradictory: `InwardBoundary` forces
   `x.attachingBoundary.chart (1, 0) ∉ U`, whereas `HasInessentialNeighborhood U x.support` forces
   `x.support ⊆ U`.

3. **Section 3 — Topological / `π₁` Obstruction in Q1 (`scoutA_not_hasInessentialNeighborhood_of_circleRetract`,
   `scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract`,
   `scoutA_concrete_modelTower_not_hasInessentialNeighborhood`)**:
   Even on the larger open chart `W = T6.W ⊇ T6.tower.support` (or any open `V ⊆ T6.W` housing a
   Stage-1 child `dec.h₁ i₁`), `HasInessentialNeighborhood W T.support` forces EVERY terminal circle
   `(T.terminalBoundary t).circle` to bound a `SpanningDisk` inside `W`, which is impossible
   whenever `W` admits a continuous map `π : C(W, unitCircle)` with nonzero winding degree on
   `(T.terminalBoundary t).circle`. Gives a concrete unconditional witness on
   `U_model := {p : complexTwoSpace | p.2 ≠ 0}` for both the model Stage-6 punctured torus + `.first`
   cap AND an actual admissible OAI `Tower`.

4. **Section 4 — Pattern & 1-vs-2 `.partiallyCapped` Pinch in Q2 (`scoutA_sixLevel_not_oai_deepening_patterns`,
   `scoutA_sixLevel_truncated_no_partiallyCapped`, `scoutA_t6_paired_pinch`)**:
   Whenever `T` has `T.HasLevels p1bSixLevelBodyPattern` (`[.uncapped^5, .partiallyCapped]`) and
   `Nonempty T.Terminal` (at least one Stage-6 handle / Stage-5 cap double point — the entire
   nontrivial regime of `3A`), `T.HasLevels` is uniquely `p1bSixLevelBodyPattern` and CANNOT match
   ANY of:
   - `Tower.cappingPattern` (`CommonExterior.fill_tower_disk` / `OAIBridge.LocalTowerDisk`),
   - `TowerModel.paddedPattern d` (`TowerModel.SupportsTower` / `arbitraryDepth_of_compressionCriterion`),
   - `l ++ TowerModel.terminalPattern` (`TowerModel.exists_realization_at_depth`),
   - `.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped])`
     (`Tower.Admissible.extend_over_pair`).
   Moreover, for OAI's `PairedBoundaryData` / `CollaredTower.exists_admissibleCaps`: keeping Stage 6
   fails `HasInessentialNeighborhood V y.support`, whereas truncating Stage 6 via
   `Admissible.inessentialNeighborhood_truncate` drops the sole `.partiallyCapped` stage so
   `¬ ∃ l, y.HasLevels ((.uncapped :: l) ++ [.partiallyCapped])`.

5. **Section 5 — `AmbientTowerDomain.exists_tower_family` Obstructions in Q2
   (`scoutA_ambientTowerDomain_not_of_circleRetract`, `scoutA_ambientTowerDomain_obstructions`)**:
   Combines `OAIBridge.ambientTowerDomain_not_compact_collar` (compact collars fail) with the
   `InessentialIn V V` simple-connectivity obstruction: ANY open `V ⊆ complexTwoSpace` carrying a
   loop with a nonzero-winding `S¹`-retract refutes `AmbientTowerDomain a` for EVERY finite collar
   family `a : I → Collar V` (with unconditional witness on `U_model = {p | p.2 ≠ 0}` and direct
   instantiation on `T6.W`).

6. **Section 6 — Master Obstruction Bundle (`scoutA_oai_towerDeepening_obstruction_bundle`)**:
   Packages all five findings simultaneously for any `T6 : P1BDirectRerootedSixLevel D H5.U k` with
   `Nonempty T6.tower.Terminal` and a nonzero-winding `S¹`-retract on a terminal circle in `T6.W`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Positive Half of Q1: `TowerModel.Realizable` Holds Inside `T6.W` -/

section RealizablePositive

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma scoutA_t6_near_clear {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) :
    ∀ z ∈ attachingCircle, ∀ᶠ p in 𝓝 z,
      ‖p.1‖ < 1 → T6.Φ (T6.tower.attachingBoundary.chart p) ∉
        T6.collar.collarMap '' outerCollarClosedHalf := by
  intro z hz
  have hz' := attachingCircle_iff.mp hz
  have hrad : max (1 / 2 : ℝ) (2 * T6.t₀) < ‖z.1‖ := by
    rw [hz'.1]; exact max_lt (by norm_num) (by linarith [T6.t₀_lt])
  have hn : ‖z.2‖ < T6.R := by rw [hz'.2, norm_zero]; exact T6.R_pos
  filter_upwards [(continuous_fst.norm.continuousAt.eventually (Ioi_mem_nhds hrad)),
    (continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hn))] with p hp hpn
  intro hlt hb
  let u : Euc2 := (1 / 2 : ℝ) • oaiEuc2Iso.symm p.1
  let v : Euc2 := T6.R⁻¹ • oaiEuc2Iso.symm p.2
  have hu : ‖u‖ = ‖p.1‖ / 2 := by simp [u, norm_smul]; ring
  have hv : ‖v‖ = ‖p.2‖ / T6.R := by
    rw [show v = T6.R⁻¹ • oaiEuc2Iso.symm p.2 from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr T6.R_pos), LinearIsometryEquiv.norm_map, div_eq_inv_mul]
  let q : outerCollarAnnulus := ⟨(⟨u, mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,
    ⟨v, mem_closedBall_zero_iff.mpr (by rw [hv]; exact (div_le_one T6.R_pos).mpr hpn.le)⟩), by
      change (1 / 4 : ℝ) ≤ ‖u‖
      rw [hu]; linarith [lt_of_le_of_lt (le_max_left (1 / 2 : ℝ) (2 * T6.t₀)) hp]⟩
  have hlo : T6.t₀ ≤ ‖(q.1.1 : Euc2)‖ := by
    change T6.t₀ ≤ ‖u‖; rw [hu]
    linarith [lt_of_le_of_lt (le_max_right (1 / 2 : ℝ) (2 * T6.t₀)) hp]
  have hhi : ‖(q.1.1 : Euc2)‖ < 1 / 2 := by change ‖u‖ < 1 / 2; rw [hu]; linarith
  have h1 : (2 : ℝ) • oaiEuc2Iso q.1.1.1 = p.1 := by
    change (2 : ℝ) • oaiEuc2Iso ((1 / 2 : ℝ) • oaiEuc2Iso.symm p.1) = p.1
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul]; norm_num
  have h2 : T6.R • oaiEuc2Iso q.1.2.1 = p.2 := by
    change T6.R • oaiEuc2Iso (T6.R⁻¹ • oaiEuc2Iso.symm p.2) = p.2
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ T6.R_pos.ne', one_smul]
  have h := T6.product_eq q hlo hhi.le
  dsimp only at h
  rw [h1, h2] at h
  rw [h.2] at hb
  obtain ⟨r', hr', hrq⟩ := hb
  exact hhi.not_ge (T6.collar.isEmbedding.injective hrq ▸ hr')

/-- **Positive Half of Q1 (`scoutA_t6_exists_realizable_avoiding`)**:
Every `T6 : P1BDirectRerootedSixLevel D H5.U k` admits an open inward neighborhood `U ⊆ T6.W`
satisfying OAI's `TowerModel.Realizable T6.tower U` while avoiding the outer collar, `OG.obstacleWExt`,
and every foreign room `H5.U l` (`l ≠ k`). -/
theorem scoutA_t6_exists_realizable_avoiding {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k) :
    ∃ U : Set complexTwoSpace,
      U ⊆ T6.W ∧
      TowerModel.Realizable T6.tower U ∧
      Disjoint (T6.Φ '' U) (T6.collar.collarMap '' outerCollarClosedHalf) ∧
      Disjoint (T6.Φ '' U) OG.obstacleWExt ∧
      (∀ l, l ≠ k → Disjoint (T6.Φ '' U) (H5.U l)) := by
  let B : Set M := T6.collar.collarMap '' outerCollarClosedHalf
  have hB_cl : IsClosed B :=
    (isCompact_outerCollarClosedHalf.image T6.collar.isEmbedding.continuous).isClosed
  obtain ⟨U, hUo, hUW, hUint, hUin, hUdisj⟩ :=
    swarm_inward_neighborhood_avoiding T6.tower T6.admissible T6.openW
      (subset_union_left.trans T6.base_sub) T6.Φ T6.smooth.continuousOn
      B hB_cl T6.base_clear (scoutA_t6_near_clear T6)
  have hU_H5 : T6.Φ '' U ⊆ H5.U k := (image_mono hUW).trans T6.image_sub
  refine ⟨U, hUW, ⟨hUo, T6.admissible, hUint, hUin⟩, hUdisj, ?_, fun l hlk => ?_⟩
  · exact disjoint_compl_left.mono_left (hU_H5.trans (H5.U_sub_ext k))
  · exact (H5.U_pw hlk.symm).mono_left hU_H5

end RealizablePositive

/-! ## Section 2 — Obstruction 1: `TowerModel.Realizable x U` Refutes `HasInessentialNeighborhood U x.support` -/

section RealizableInessentialMismatch

/-- **Obstruction 1 (`scoutA_realizable_not_hasInessentialNeighborhood`)**:
For ANY `x : Tower` and ANY `U : Set complexTwoSpace`, `TowerModel.Realizable x U` and
`HasInessentialNeighborhood U x.support` are logically incompatible: `InwardBoundary` forces every
attaching-circle point `x.attachingBoundary.chart p` to lie OUTSIDE `U`, whereas
`HasInessentialNeighborhood U x.support` forces `x.support ⊆ U`. -/
theorem scoutA_realizable_not_hasInessentialNeighborhood
    (x : Tower) (U : Set complexTwoSpace)
    (hR : TowerModel.Realizable x U) :
    ¬ HasInessentialNeighborhood U x.support := by
  rintro ⟨A, _, hxA, hAU, _⟩
  have hp : ((1 : ℂ), (0 : ℂ)) ∈ attachingCircle :=
    attachingCircle_iff.mpr ⟨by simp, rfl⟩
  have hmem : x.attachingBoundary.chart ((1 : ℂ), (0 : ℂ)) ∈ U :=
    hAU (hxA (x.inlet_subset ⟨((1 : ℂ), (0 : ℂ)), hp, rfl⟩))
  exact OAIBridge.attachingBoundary_notMem_of_inward hR.inward hp hmem

/-- Corollary for any `T6 : P1BDirectRerootedSixLevel`: `TowerModel.Realizable T6.tower U`
and `HasInessentialNeighborhood U T6.tower.support` can NEVER hold for the same `U`. -/
theorem scoutA_t6_realizable_not_hasInessentialNeighborhood
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (U : Set complexTwoSpace) (hR : TowerModel.Realizable T6.tower U) :
    ¬ HasInessentialNeighborhood U T6.tower.support :=
  scoutA_realizable_not_hasInessentialNeighborhood T6.tower U hR

end RealizableInessentialMismatch

/-! ## Section 3 — Obstruction 2: Genuine Topological / `π₁` Obstruction on Chart `W ⊇ T.support` -/

section TopologicalPi1Obstruction

/-- **General `S¹`-Retract Obstruction (`scoutA_not_hasInessentialNeighborhood_of_circleRetract`)**:
If `K ⊆ complexTwoSpace` contains a continuous circle `f : unitCircle → complexTwoSpace` and `V`
admits a continuous `π : C(V, unitCircle)` mapping `f` with nonzero integer winding degree `n ≠ 0`,
then `K` CANNOT have an inessential neighborhood in `V`. -/
theorem scoutA_not_hasInessentialNeighborhood_of_circleRetract
    {V K : Set complexTwoSpace} {f : unitCircle → complexTwoSpace}
    (hf_cont : Continuous f) (hf_K : range f ⊆ K)
    (proj : C(V, unitCircle)) (n : ℤ) (hn : n ≠ 0)
    (hwind : ∀ u : unitCircle, ∀ hu : f u ∈ V, proj ⟨f u, hu⟩ = OAIBridge.circlePow n u) :
    ¬ HasInessentialNeighborhood V K := by
  intro hIness
  have htr : TrivialBoundaryTransport V f :=
    hIness.trivial_boundary_transport ⟨hf_cont, fun u => hf_K (mem_range_self u)⟩
  obtain ⟨d, hd⟩ := htr.exists_spanningDisk
  have hd_sub : Continuous (fun z : closedBall (0 : ℂ) 1 => (⟨d z.1, hd.mapsTo z.2⟩ : V)) :=
    (continuousOn_iff_continuous_domRestrict.mp hd.continuousOn).subtype_mk _
  let g : C(closedBall (0 : ℂ) 1, unitCircle) :=
    ⟨fun z => (proj ⟨d z.1, hd.mapsTo z.2⟩)⁻¹, continuous_inv.comp (proj.continuous.comp hd_sub)⟩
  have hn0 : n = 0 := swarm_disk_rotation_no_nonzero_turn g n fun u => by
    have hdu : d u.val = f u := congrFun hd.boundary_eq u
    have huV : f u ∈ V := hdu ▸ hd.mapsTo (mem_closedUnitDisk_iff.mpr u.unit.le)
    have hEq : (⟨d u.val, hd.mapsTo (mem_closedUnitDisk_iff.mpr u.unit.le)⟩ : V) = ⟨f u, huV⟩ :=
      Subtype.ext hdu
    change (proj ⟨d u.val, hd.mapsTo (mem_closedUnitDisk_iff.mpr u.unit.le)⟩)⁻¹ * OAIBridge.circlePow n u = 1
    rw [hEq, hwind u huV, inv_mul_cancel]
  exact hn hn0

/-- **Tower Terminal-Circle Obstruction (`scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract`)**:
For ANY `T : Tower`, ANY `W : Set complexTwoSpace`, and ANY terminal `t : T.Terminal`, if `W`
admits a continuous `proj : C(W, unitCircle)` with nonzero winding degree on `(T.terminalBoundary t).circle`,
then `¬ HasInessentialNeighborhood W T.support`. Applies directly to `T6.tower` in `T6.W` as well as
to any Stage-1 child tower `dec.h₁ i₁` in any open `V ⊆ T6.W`. -/
theorem scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract
    {T : Tower} {W : Set complexTwoSpace} (t : T.Terminal)
    (proj : C(W, unitCircle)) (n : ℤ) (hn : n ≠ 0)
    (hwind : ∀ u : unitCircle, ∀ hu : (T.terminalBoundary t).circle u ∈ W,
      proj ⟨(T.terminalBoundary t).circle u, hu⟩ = OAIBridge.circlePow n u) :
    ¬ HasInessentialNeighborhood W T.support := by
  refine scoutA_not_hasInessentialNeighborhood_of_circleRetract
    (T.terminalBoundary t).continuous_circle ?_ proj n hn hwind
  rw [← (T.terminalBoundary t).image_eq_range_circle]
  exact T.outlet_subset t

/-- Model open neighborhood `U_model := {p : ℂ² | p.2 ≠ 0}` of the Stage-6 model torus + `.first` cap. -/
def scoutA_modelOpen : Set complexTwoSpace := {p : complexTwoSpace | p.2 ≠ 0}

/-- Model Stage-6 punctured torus `S¹ × S¹` union its embedded `.first` cap `D² × {1}` inside `U_model`. -/
def scoutA_modelStage6Base : Set complexTwoSpace :=
  {p : complexTwoSpace | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1} ∪
  {p : complexTwoSpace | ‖p.1‖ ≤ 1 ∧ p.2 = 1}

/-- Continuous `S¹`-retract `p ↦ p.2 / ‖p.2‖` on `scoutA_modelOpen`. -/
def scoutA_modelRetract : C(scoutA_modelOpen, unitCircle) :=
  ⟨fun p => radialDirection p.1.2, by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact ContinuousAt.comp (g := radialDirection) (f := fun q : scoutA_modelOpen => q.1.2)
      (SmoothAt.radialDirection_smoothAt p.2).continuousAt
      (continuous_snd.comp continuous_subtype_val).continuousAt⟩

private lemma scoutA_modelSecondChart_localDiffeo (p : complexTwoSpace) :
    LocalDiffeoAt (fun q : complexTwoSpace => (1 + q.2, q.1)) p := by
  let e : complexTwoSpace ≃L[ℝ] complexTwoSpace := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have heq : (fun q : complexTwoSpace => (1 + q.2, q.1)) =
      fun q => ((1 : ℂ), (0 : ℂ)) + e q := by
    ext q <;> simp [e]
  refine LocalDiffeoAt.of_iso (by fun_prop) ?_
  have hderiv : differential (fun q : complexTwoSpace => (1 + q.2, q.1)) p =
      e.toContinuousLinearMap := by
    rw [heq, differential_eq_fderiv]
    exact (((hasFDerivAt_const ((1 : ℂ), (0 : ℂ)) p).add e.hasFDerivAt).fderiv).trans (zero_add _)
  rw [hderiv]
  exact ⟨e, rfl⟩

/-- Affine swap chart `(z, w) ↦ (1 + w, z)` realizing the `.second` circle `u ↦ (1, u)` as an actual
OAI `FramedCircle` inside `scoutA_modelOpen`. -/
def scoutA_modelSecondCircle : FramedCircle where
  chart := fun p => (1 + p.2, p.1)
  diffeoOn := by
    refine ⟨fun p _ => scoutA_modelSecondChart_localDiffeo p, fun p _ q _ h => ?_⟩
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext h2 (add_left_cancel h1)
  nullFrameLoop :=
    (show FramedDisk (fun q : complexTwoSpace => (1 + q.2, q.1)) univ from
      ⟨fun p _ => scoutA_modelSecondChart_localDiffeo p, fun _ _ => trivial⟩).nullFrameLoop

/-- **Concrete Unconditional Witness (`scoutA_concrete_modelTower_not_hasInessentialNeighborhood`)**:
In `ℂ²`, the open neighborhood `scoutA_modelOpen = {p | p.2 ≠ 0}` contains the entire Stage-6 model
torus + `.first` cap (`scoutA_modelStage6Base`) AND the admissible OAI tower
`T_mod := Tower.terminal scoutA_modelSecondCircle` realizing its `.second` terminal circle `u ↦ (1, u)`,
yet NEITHER `scoutA_modelStage6Base` NOR `T_mod.support` admits an inessential neighborhood in
`scoutA_modelOpen`. -/
theorem scoutA_concrete_modelTower_not_hasInessentialNeighborhood :
    let T_mod : Tower := Tower.terminal scoutA_modelSecondCircle
    IsOpen scoutA_modelOpen ∧
    scoutA_modelStage6Base ⊆ scoutA_modelOpen ∧
    T_mod.Admissible ∧
    T_mod.support ⊆ scoutA_modelOpen ∧
    ¬ HasInessentialNeighborhood scoutA_modelOpen scoutA_modelStage6Base ∧
    ¬ HasInessentialNeighborhood scoutA_modelOpen T_mod.support := by
  intro T_mod
  have hUo : IsOpen scoutA_modelOpen := isOpen_ne.preimage continuous_snd
  have hBase_sub : scoutA_modelStage6Base ⊆ scoutA_modelOpen := by
    rintro ⟨z, w⟩ (⟨_, hw⟩ | ⟨_, rfl⟩)
    · intro h0; rw [h0, norm_zero] at hw; norm_num at hw
    · exact one_ne_zero
  have hT_sub : T_mod.support ⊆ scoutA_modelOpen := by
    rintro _ ⟨⟨z, w⟩, hzw, rfl⟩
    have hz : ‖z‖ = 1 := (attachingCircle_iff.mp hzw).1
    change z ≠ 0
    intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hcirc : ∀ u : unitCircle, scoutA_modelSecondCircle.circle u = (1, u.val) := fun u => by
    change (1 + (0 : ℂ), u.val) = (1, u.val)
    simp
  have hwind : ∀ u : unitCircle, ∀ hu : scoutA_modelSecondCircle.circle u ∈ scoutA_modelOpen,
      scoutA_modelRetract ⟨scoutA_modelSecondCircle.circle u, hu⟩ = OAIBridge.circlePow 1 u := by
    intro u hu
    change radialDirection (scoutA_modelSecondCircle.circle u).2 = OAIBridge.circlePow 1 u
    rw [hcirc u, radialDirection_at u]
    apply Subtype.ext; simp [OAIBridge.circlePow]
  have hNotBase : ¬ HasInessentialNeighborhood scoutA_modelOpen scoutA_modelStage6Base := by
    refine scoutA_not_hasInessentialNeighborhood_of_circleRetract
      scoutA_modelSecondCircle.continuous_circle ?_ scoutA_modelRetract 1 one_ne_zero hwind
    rintro _ ⟨u, rfl⟩
    rw [hcirc u]
    exact Or.inl ⟨by simp, unitSphere.unit u⟩
  have hNotT : ¬ HasInessentialNeighborhood scoutA_modelOpen T_mod.support :=
    scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract (T := T_mod) ()
      scoutA_modelRetract 1 one_ne_zero hwind
  exact ⟨hUo, hBase_sub, trivial, hT_sub, hNotBase, hNotT⟩

end TopologicalPi1Obstruction

/-! ## Section 4 — Obstruction 3: Exact Pattern / 1-vs-2 `.partiallyCapped` Pinch in Q2 -/

section PatternAndPairedPinch

/-- If `T : Tower` has at least one terminal circle (`Nonempty T.Terminal`), then `T.HasLevels`
uniquely determines its level list. -/
theorem scoutA_hasLevels_unique_of_nonempty_terminal
    {T : Tower} (hne : Nonempty T.Terminal) {l₁ l₂ : List StageType}
    (h₁ : T.HasLevels l₁) (h₂ : T.HasLevels l₂) : l₁ = l₂ := by
  induction T generalizing l₁ l₂ with
  | terminal g =>
    rw [Tower.depth_leaf_iff] at h₁ h₂
    exact h₁.trans h₂.symm
  | @attach m r h ih =>
    obtain ⟨⟨i, ti⟩⟩ := hne
    obtain ⟨k₁, rfl, hk₁⟩ := h₁
    obtain ⟨k₂, rfl, hk₂⟩ := h₂
    exact congrArg (m :: ·) (ih i ⟨ti⟩ (hk₁ i) (hk₂ i))

/-- Every tower with `AllUncappedNonempty T` whose levels are all `.uncapped` automatically has
`Nonempty T.Terminal`. -/
lemma scoutA_allUncappedNonempty_terminal_nonempty
    {T : Tower} {l : List StageType}
    (hL : T.HasLevels l) (hU : AllUncappedNonempty T)
    (hall : ∀ s ∈ l, s = .uncapped) :
    Nonempty T.Terminal := by
  induction T generalizing l with
  | terminal _ => exact ⟨()⟩
  | @attach m r h ih =>
    obtain ⟨k, rfl, hk⟩ := hL
    have hm : m = .uncapped := hall m (List.mem_cons_self)
    subst hm
    obtain ⟨i⟩ := hU.outlet_nonempty
    obtain ⟨ti⟩ := ih i (hk i) (hU.2 i) (fun s hs => hall s (List.mem_cons_of_mem _ hs))
    exact ⟨⟨i, ti⟩⟩

/-- **Obstruction 3 (`scoutA_sixLevel_not_oai_deepening_patterns`)**:
For ANY 6-level tower `T` (`T.HasLevels p1bSixLevelBodyPattern`) with `Nonempty T.Terminal`
(i.e. at least one Stage-6 handle / Stage-5 cap double point — the entire nontrivial regime of `3A`),
`T` CANNOT satisfy ANY of OAI's tower-deepening or disk-filling input patterns:
1. `Tower.cappingPattern` (`CommonExterior.fill_tower_disk` / `OAIBridge.LocalTowerDisk`),
2. `TowerModel.paddedPattern d` (`TowerModel.SupportsTower` / `arbitraryDepth_of_compressionCriterion`),
3. `l ++ TowerModel.terminalPattern` (`TowerModel.exists_realization_at_depth`),
4. `.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped])`
   (`Tower.Admissible.extend_over_pair`). -/
theorem scoutA_sixLevel_not_oai_deepening_patterns
    {T : Tower} (h6 : T.HasLevels p1bSixLevelBodyPattern) (hne : Nonempty T.Terminal) :
    ¬ T.HasLevels Tower.cappingPattern ∧
    (¬ ∃ d : List StageType, T.HasLevels (TowerModel.paddedPattern d)) ∧
    (¬ ∃ (l : List StageType) (n : ℕ),
      TowerModel.RealizesDepth l n ∧ T.HasLevels (l ++ TowerModel.terminalPattern)) ∧
    (¬ ∃ ps : List StageType,
      T.HasLevels (.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped]))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcap
    have heq := scoutA_hasLevels_unique_of_nonempty_terminal hne h6 hcap
    have hlen := congrArg List.length heq
    simp [p1bSixLevelBodyPattern, Tower.cappingPattern] at hlen
  · rintro ⟨d, hd⟩
    have heq := congrArg List.reverse (scoutA_hasLevels_unique_of_nonempty_terminal hne h6 hd)
    simp [p1bSixLevelBodyPattern, TowerModel.paddedPattern] at heq
  · rintro ⟨l, n, _, hl⟩
    have heq := congrArg List.reverse (scoutA_hasLevels_unique_of_nonempty_terminal hne h6 hl)
    simp [p1bSixLevelBodyPattern, TowerModel.terminalPattern, TowerModel.paddedPattern] at heq
  · rintro ⟨ps, hps⟩
    have heq := congrArg List.reverse (scoutA_hasLevels_unique_of_nonempty_terminal hne h6 hps)
    simp [p1bSixLevelBodyPattern] at heq

/-- **Truncated-Pinch Obstruction (`scoutA_uncapped_not_admissibleCaps_pattern`)**:
If you truncate the sole `.partiallyCapped` stage (Stage 6) of a 6-level tower via
`Tower.Admissible.inessentialNeighborhood_truncate` to obtain an all-`.uncapped` subtower `y`
(with `Nonempty y.Terminal`), then `y` CANNOT match `CollaredTower.exists_admissibleCaps`'s input
pattern `(.uncapped :: l) ++ [.partiallyCapped]` (nor any pattern ending in `.partiallyCapped`). -/
theorem scoutA_uncapped_not_admissibleCaps_pattern
    {y : Tower} {k : List StageType}
    (hL : y.HasLevels k) (hne : Nonempty y.Terminal)
    (hall : ∀ s ∈ k, s = .uncapped) :
    ¬ ∃ l : List StageType, y.HasLevels (l ++ [.partiallyCapped]) := by
  rintro ⟨l, hl⟩
  have heq := scoutA_hasLevels_unique_of_nonempty_terminal hne hL hl
  have hmem : StageType.partiallyCapped ∈ k := by
    rw [heq]
    exact List.mem_append_right l List.mem_cons_self
  have hc := hall .partiallyCapped hmem
  cases hc

/-- **Exact 1-vs-2 `.partiallyCapped` Pinch on Any Stage-1 Child of `T6` (`scoutA_t6_paired_pinch`)**:
For any `T6 : P1BDirectRerootedSixLevel D H5.U k` with `dec : SixLevelTowerDecomp T6.tower` and any
Stage-1 child `h₁ := dec.h₁ i₁` inside an open `V ⊆ T6.W` containing `h₁.support`:
- **(A) Truncating Stage 6** (`y` with `HasLevels [.uncapped, .uncapped, .uncapped, .uncapped]`)
  succeeds in producing `HasInessentialNeighborhood V y.support`, **BUT** destroys the sole
  `.partiallyCapped` stage so `y` CANNOT satisfy `CollaredTower.exists_admissibleCaps`'s
  `(.uncapped :: l) ++ [.partiallyCapped]` hypothesis (when `AllUncappedNonempty y`).
- **(B) Keeping Stage 6** (`h₁` itself) preserves `[.uncapped, .uncapped, .uncapped, .uncapped, .partiallyCapped]`,
  **BUT** `HasInessentialNeighborhood V h₁.support` FAILS whenever any terminal circle of `h₁` admits
  a nonzero-winding `S¹`-retract on `V`! -/
theorem scoutA_t6_paired_pinch
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    {V : Set complexTwoSpace} (hVo : IsOpen V) (hSub : (dec.h₁ i₁).support ⊆ V) :
    (∃ y : Tower,
      y.Admissible ∧
      SameBoundaryGerm y.attachingBoundary.chart (dec.h₁ i₁).attachingBoundary.chart ∧
      y.HasLevels [.uncapped, .uncapped, .uncapped, .uncapped] ∧
      y.support ⊆ (dec.h₁ i₁).support ∧
      HasInessentialNeighborhood V y.support ∧
      (AllUncappedNonempty y → ¬ ∃ l : List StageType, y.HasLevels ((.uncapped :: l) ++ [.partiallyCapped]))) ∧
    (∀ (t : (dec.h₁ i₁).Terminal) (proj : C(V, unitCircle)) (n : ℤ), n ≠ 0 →
      (∀ u : unitCircle, ∀ hu : ((dec.h₁ i₁).terminalBoundary t).circle u ∈ V,
        proj ⟨((dec.h₁ i₁).terminalBoundary t).circle u, hu⟩ = OAIBridge.circlePow n u) →
      ¬ HasInessentialNeighborhood V (dec.h₁ i₁).support) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hlev₁ : (dec.h₁ i₁).HasLevels ([.uncapped, .uncapped, .uncapped, .uncapped] ++ [.partiallyCapped]) := by
    have h6 : (Tower.attach dec.r₁ dec.h₁).HasLevels p1bSixLevelBodyPattern := dec.eq₁ ▸ T6.levels
    exact (Tower.depth_attach.mp h6).2 i₁
  obtain ⟨y, hy_adm, hy_germ, hy_lev, hy_sub, _, hy_iness⟩ :=
    (ha₁.sub i₁).inessentialNeighborhood_truncate hlev₁ (by simp) hVo hSub
  refine ⟨⟨y, hy_adm, hy_germ, hy_lev, hy_sub, hy_iness, fun hU => ?_⟩,
    fun t proj n hn hwind => scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract t proj n hn hwind⟩
  have hne : Nonempty y.Terminal :=
    scoutA_allUncappedNonempty_terminal_nonempty hy_lev hU (by simp)
  rintro ⟨l, hl⟩
  exact scoutA_uncapped_not_admissibleCaps_pattern hy_lev hne (by simp) ⟨.uncapped :: l, hl⟩

end PatternAndPairedPinch

/-! ## Section 5 — Obstruction 4: `AmbientTowerDomain.exists_tower_family` Obstructions in Q2 -/

section AmbientTowerDomainObstructions

/-- **Simple-Connectivity Obstruction (`scoutA_ambientTowerDomain_not_of_circleRetract`)**:
`AmbientTowerDomain a` requires `InessentialIn V V`, which forces every loop in `V` to have
`HasInessentialNeighborhood V (range f)`. Hence ANY open `V ⊆ complexTwoSpace` carrying a continuous
loop `f : unitCircle → V` with a nonzero-winding `S¹`-retract `π : C(V, unitCircle)` CANNOT support
ANY `AmbientTowerDomain a` for ANY finite collar family `a : I → Collar V`. -/
theorem scoutA_ambientTowerDomain_not_of_circleRetract
    {I : Type} [Finite I] {V : Set complexTwoSpace} (a : I → Collar V)
    {f : unitCircle → complexTwoSpace}
    (hf_cont : Continuous f) (hf_V : range f ⊆ V)
    (proj : C(V, unitCircle)) (n : ℤ) (hn : n ≠ 0)
    (hwind : ∀ u : unitCircle, ∀ hu : f u ∈ V, proj ⟨f u, hu⟩ = OAIBridge.circlePow n u) :
    ¬ AmbientTowerDomain a := by
  intro hATD
  have hIness : HasInessentialNeighborhood V (range f) :=
    ⟨V, hATD.openDomain, hf_V, Subset.rfl, hATD.inessential⟩
  exact scoutA_not_hasInessentialNeighborhood_of_circleRetract hf_cont Subset.rfl proj n hn hwind hIness

/-- **Combined `AmbientTowerDomain` Obstructions (`scoutA_ambientTowerDomain_obstructions`)**:
1. **Compact-collar obstruction** (re-exporting `OAIBridge.ambientTowerDomain_not_compact_collar`):
   NO `AmbientTowerDomain a` can use a compact collar `(a i).support` (ruling out `T6.L` directly).
2. **Concrete model-domain obstruction**: on `scoutA_modelOpen = {p | p.2 ≠ 0}`, NO finite collar
   family `a : I → Collar scoutA_modelOpen` can satisfy `AmbientTowerDomain a`.
3. **`T6.W` terminal-retract obstruction**: for ANY `T6 : P1BDirectRerootedSixLevel D H5.U k` and ANY
   open `V ⊆ T6.W` containing a terminal circle `(T6.tower.terminalBoundary t).support` with a
   nonzero-winding `S¹`-retract on `V`, NO finite collar family `a : I → Collar V` can satisfy
   `AmbientTowerDomain a`. -/
theorem scoutA_ambientTowerDomain_obstructions :
    (∀ {I : Type} [Finite I] {V : Set complexTwoSpace} (a : I → Collar V),
      AmbientTowerDomain a → ∀ i : I, ¬ IsCompact (a i).support) ∧
    (∀ {I : Type} [Finite I] (a : I → Collar scoutA_modelOpen),
      ¬ AmbientTowerDomain a) ∧
    (∀ {ε : ControlRadius}
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
      {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
      {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
      {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
      {V : Set complexTwoSpace} (t : T6.tower.Terminal)
      (_hSub : (T6.tower.terminalBoundary t).support ⊆ V)
      (proj : C(V, unitCircle)) (n : ℤ) (_hn : n ≠ 0)
      (_hwind : ∀ u : unitCircle, ∀ hu : (T6.tower.terminalBoundary t).circle u ∈ V,
        proj ⟨(T6.tower.terminalBoundary t).circle u, hu⟩ = OAIBridge.circlePow n u)
      {I : Type} [Finite I] (a : I → Collar V),
      ¬ AmbientTowerDomain a) := by
  refine ⟨fun a hATD i => OAIBridge.ambientTowerDomain_not_compact_collar hATD i, ?_, ?_⟩
  · intro I _ a
    have hcirc : ∀ u : unitCircle, scoutA_modelSecondCircle.circle u = (1, u.val) := fun u => by
      change (1 + (0 : ℂ), u.val) = (1, u.val); simp
    have hrange : range scoutA_modelSecondCircle.circle ⊆ scoutA_modelOpen := by
      rintro _ ⟨u, rfl⟩
      rw [hcirc u]
      change u.val ≠ 0
      intro h0
      have hu := unitSphere.unit u
      rw [h0, norm_zero] at hu
      norm_num at hu
    refine scoutA_ambientTowerDomain_not_of_circleRetract a
      scoutA_modelSecondCircle.continuous_circle hrange scoutA_modelRetract 1 one_ne_zero fun u hu => ?_
    change radialDirection (scoutA_modelSecondCircle.circle u).2 = OAIBridge.circlePow 1 u
    rw [hcirc u, radialDirection_at u]
    apply Subtype.ext; simp [OAIBridge.circlePow]
  · intro ε M _ _ _ _ r δ_geom K ι P OG D H5 k T6 V t hSub proj n hn hwind I _ a
    refine scoutA_ambientTowerDomain_not_of_circleRetract a
      (T6.tower.terminalBoundary t).continuous_circle ?_ proj n hn hwind
    rw [← (T6.tower.terminalBoundary t).image_eq_range_circle]
    exact hSub

end AmbientTowerDomainObstructions

/-! ## Section 6 — Master Obstruction Bundle for Msg 22 Questions 1 & 2 -/

section MasterObstructionBundle

/-- **Master Scout A Obstruction Theorem (`scoutA_oai_towerDeepening_obstruction_bundle`)**:
For ANY `T6 : P1BDirectRerootedSixLevel D H5.U k` possessing a terminal circle `t : T6.tower.Terminal`
(i.e. at least one Stage-6 handle) that admits a nonzero-winding `S¹`-retract on `T6.W`:
1. `T6.tower` DOES possess an obstacle/collar-avoiding inward open `U ⊆ T6.W` with
   `TowerModel.Realizable T6.tower U`;
2. NO open `U` can satisfy BOTH `TowerModel.Realizable T6.tower U` and
   `HasInessentialNeighborhood U T6.tower.support`;
3. Even on the full chart domain `T6.W ⊇ T6.tower.support`, `¬ HasInessentialNeighborhood T6.W T6.tower.support`;
4. `T6.tower` fails EVERY OAI tower-deepening / disk-filling pattern (`cappingPattern`,
   `paddedPattern d`, `l ++ terminalPattern`, and `extend_over_pair`);
5. NO finite collar family `a : I → Collar T6.W` can satisfy `AmbientTowerDomain a`. -/
theorem scoutA_oai_towerDeepening_obstruction_bundle
    {ε : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (t : T6.tower.Terminal)
    (proj : C(T6.W, unitCircle)) (n : ℤ) (hn : n ≠ 0)
    (hwind : ∀ u : unitCircle, ∀ hu : (T6.tower.terminalBoundary t).circle u ∈ T6.W,
      proj ⟨(T6.tower.terminalBoundary t).circle u, hu⟩ = OAIBridge.circlePow n u) :
    (∃ U : Set complexTwoSpace,
      U ⊆ T6.W ∧
      TowerModel.Realizable T6.tower U ∧
      Disjoint (T6.Φ '' U) (T6.collar.collarMap '' outerCollarClosedHalf) ∧
      Disjoint (T6.Φ '' U) OG.obstacleWExt ∧
      (∀ l, l ≠ k → Disjoint (T6.Φ '' U) (H5.U l))) ∧
    (∀ U : Set complexTwoSpace,
      TowerModel.Realizable T6.tower U → ¬ HasInessentialNeighborhood U T6.tower.support) ∧
    (¬ HasInessentialNeighborhood T6.W T6.tower.support) ∧
    (¬ T6.tower.HasLevels Tower.cappingPattern ∧
      (¬ ∃ d : List StageType, T6.tower.HasLevels (TowerModel.paddedPattern d)) ∧
      (¬ ∃ (l : List StageType) (m : ℕ),
        TowerModel.RealizesDepth l m ∧ T6.tower.HasLevels (l ++ TowerModel.terminalPattern)) ∧
      (¬ ∃ ps : List StageType,
        T6.tower.HasLevels (.uncapped :: ((.uncapped :: ps ++ [.partiallyCapped]) ++ [.partiallyCapped])))) ∧
    (∀ {I : Type} [Finite I] (a : I → Collar T6.W), ¬ AmbientTowerDomain a) := by
  have ht_sub : (T6.tower.terminalBoundary t).support ⊆ T6.W :=
    (T6.tower.outlet_subset t).trans (subset_union_left.trans T6.base_sub)
  exact ⟨scoutA_t6_exists_realizable_avoiding T6,
    fun U hR => scoutA_realizable_not_hasInessentialNeighborhood T6.tower U hR,
    scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract t proj n hn hwind,
    scoutA_sixLevel_not_oai_deepening_patterns T6.levels ⟨t⟩,
    fun a => scoutA_ambientTowerDomain_obstructions.2.2 T6 t ht_sub proj n hn hwind a⟩

end MasterObstructionBundle

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.scoutA_t6_exists_realizable_avoiding
#print axioms Poincare4DModern.Core.scoutA_realizable_not_hasInessentialNeighborhood
#print axioms Poincare4DModern.Core.scoutA_not_hasInessentialNeighborhood_of_circleRetract
#print axioms Poincare4DModern.Core.scoutA_tower_not_hasInessentialNeighborhood_of_terminalRetract
#print axioms Poincare4DModern.Core.scoutA_concrete_modelTower_not_hasInessentialNeighborhood
#print axioms Poincare4DModern.Core.scoutA_hasLevels_unique_of_nonempty_terminal
#print axioms Poincare4DModern.Core.scoutA_sixLevel_not_oai_deepening_patterns
#print axioms Poincare4DModern.Core.scoutA_uncapped_not_admissibleCaps_pattern
#print axioms Poincare4DModern.Core.scoutA_t6_paired_pinch
#print axioms Poincare4DModern.Core.scoutA_ambientTowerDomain_not_of_circleRetract
#print axioms Poincare4DModern.Core.scoutA_ambientTowerDomain_obstructions
#print axioms Poincare4DModern.Core.scoutA_oai_towerDeepening_obstruction_bundle
