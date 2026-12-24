import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01_V3BSub32ToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B4_CapDataOffBaseDiscs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01B5_StagePathSupplyToHP1A_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_01H_FiniteWallRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Path Alpha `CdxAstraV3B_01` ↔ Swarm `V3B` Bridge (`SwV3BGlue_01`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_01_SwarmToAstraV3BBridge4D`)

Zero-impedance bridge between our Swarm's 4-field `V3B` stage-clear contract
(`SwAlphaBodyV3BStageClear` / `Sub24V3BStageClearAt` / `Sub24SealV3BStageClear` /
`SwRootWireV3BBranchOk`) and Flagship Codex #2's compiled `CdxAstraV3B_01*` pipeline
(`CdxAstraV3BStagePaths` in `01B4`, `CdxAstraV3BBodyPaths`/`CdxAstraV3BWitness`/`CdxAstraV3BSupply`/
`CdxAstraV3BPass2Supply` in `01_V3BSub32ToHP1A_4D`, and `01H_FiniteWallRooms4D`):

1. **Section 1 — 4-Field `CdxAstraV3BStagePaths` Constructors & Converters**:
   - `swV3BGlue_stagePaths_of_fields`: constructs `CdxAstraV3BStagePaths` (at `3/4 ≤ ‖u‖ < 1`)
     from ANY `R_out ≤ 3/4` 4-field invariant (covering `1/2`, `3/4`, and parameterized structs).
   - `swV3BGlue_stagePaths_seam_clear`: derives puncture-seam clearance via `st.seam_glue`.
   - `swV3BGlue_stagePaths_of_isPathConnected` & `swV3BGlue_isPathConnected_of_stagePaths`:
     exact equivalence with `SwRootWireV3BBranchOk`'s `IsPathConnected` condition.
   - `swV3BGlue_stagePaths_of_v3`: upgrades any classical `V3` stage (and every `.localFill` branch).
   - `swV3BGlue_stagePaths_of_local_wall_rooms`: glues finitely many isolated interior `K_bB`-patches
     inside `{‖u‖ < 3/4}` into `CdxAstraV3BStagePaths` via compiled `01H.cdxAstraV3B_joinedIn_off_local_walls`.
2. **Section 2 — Direct Bridge to Compiled `CdxAstraV3B_01` (`CdxAstraV3BBodyPaths` / `CdxAstraV3BSupply`)**:
   - `swV3BGlue_bodyPaths_of_stagePaths`: proves `IsClosed obstacle → CdxAstraV3BStagePaths G.stage obstacle →
     CdxAstraV3BBodyPaths G obstacle anchor` (for any `anchor : BoundaryS1`).
   - `swV3BGlue_astraWitness_of_stagePaths` & `swV3BGlue_astraSupply_of_stagePathsSupply`.
3. **Section 3 — Direct `SwV3BGlueStagePathsSupply → Poincare4DModern.Core.hP1A_v3` Endgame Endpoint**:
   - `SwV3BGlueStagePathsSupply`, `SwV3BGlueStagePathsToPass2`,
     `swV3BGlue_finWhitney_of_stagePaths_and_pass2`, and
     `swV3BGlue_hP1A_v3_of_stagePathsSupply_and_pass2`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with ZERO `sorry`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: 4-Field `CdxAstraV3BStagePaths` Constructors & Converters -/

section StagePathsConverters

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Construct `CdxAstraV3BStagePaths` (at `3/4 ≤ ‖u‖ < 1`) from ANY `R_out ≤ 3/4` 4-field
`V3B` stage invariant (matches `SwAlphaBodyV3BStageClear`, `Sub24V3BStageClearAt`,
`Sub24SealV3BStageClear`, and `SwRootWireV3BBranchOk` with zero impedance). -/
theorem swV3BGlue_stagePaths_of_fields
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M}
    {R_out : ℝ} (hRout : R_out ≤ 3 / 4)
    (hTor : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hOuter : ∀ (u : Euc 2) (v : ClosedD2), R_out ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    (hFiber : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
          st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hPath : ∀ (u₀ u₁ : Euc 2),
      u₀ ∈ cdxAstraV3BOpenBase st.toThickened.genus →
      u₁ ∈ cdxAstraV3BOpenBase st.toThickened.genus →
      st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB →
      st.baseMap (euc2ProdToEuc4 (u₁, 0)) ∉ K_bB →
      ∃ α : C(unitInterval, Euc 2),
        α 0 = u₀ ∧ α 1 = u₁ ∧
        ∀ s : unitInterval,
          α s ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
          st.baseMap (euc2ProdToEuc4 (α s, 0)) ∉ K_bB) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := hTor
  hOuter_clear := fun u v hlo hhi => hOuter u v (hRout.trans hlo) hhi
  hFiber_iff := hFiber
  hPath_clear := hPath

/-- Automatic puncture-seam clearance from `CdxAstraV3BStagePaths.hTor_clear` + `st.seam_glue`
(discharges `SwRootWireV3BBranchOk.hSeam_clear_bB` for free). -/
lemma swV3BGlue_stagePaths_seam_clear
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M}
    (F : CdxAstraV3BStagePaths st K_bB)
    (j₂ : Fin st.toThickened.genus) {u : Euc 2}
    (hseam : ‖u - punctureCenter st.toThickened.genus j₂‖ = punctureRadius st.toThickened.genus)
    (v : ClosedD2) :
    st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB := by
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  let e_rad : BoundaryS1 := ⟨ρ⁻¹ • (u - punctureCenter g j₂), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le), hseam, inv_mul_cancel₀ hρ0.ne']⟩
  have hu_eq : punctureCenter g j₂ + ρ • e_rad.1 = u := by
    change punctureCenter g j₂ + ρ • (ρ⁻¹ • (u - punctureCenter g j₂)) = u
    rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, add_sub_cancel]
  let pat : attachingRegion := ⟨(boundaryS1ToD2 e_rad, v), e_rad.2⟩
  have hgl := st.seam_glue j₂ pat
  change st.baseMap (euc2ProdToEuc4 (punctureCenter g j₂ + ρ • e_rad.1, v.1)) =
    st.torusMap j₂ (torusThickMap (st.seamParam j₂ e_rad).1.1.1 (st.seamParam j₂ e_rad).1.2.1 v.1) at hgl
  rw [← hu_eq, hgl]
  exact Set.disjoint_left.mp (F.hTor_clear j₂)
    ⟨_, ⟨((st.seamParam j₂ e_rad).1, v), ⟨le_of_eq (st.seamParam j₂ e_rad).2.symm, trivial⟩, rfl⟩, rfl⟩

/-- Every point with `3/4 ≤ ‖u‖ < 1` lies in `cdxAstraV3BOpenBase g` (since all puncture balls
lie strictly inside `‖u‖ < 1/4`). -/
lemma swV3BGlue_outer34_mem_openBase {g : ℕ} (hg : 0 < g) {u : Euc 2}
    (hlo : (3 / 4 : ℝ) ≤ ‖u‖) (hhi : ‖u‖ < 1) : u ∈ cdxAstraV3BOpenBase g := by
  refine ⟨hhi, fun j => ?_⟩
  by_contra! hle
  linarith [punctureBall_norm_lt_quarter hg j hle]

/-- Convert `IsPathConnected` on `{u ∈ cdxAstraV3BOpenBase g | baseMap(u, 0) ∉ K_bB}`
(matching `SwRootWireV3BBranchOk.hPath_clear_bB`) directly into `CdxAstraV3BStagePaths`. -/
theorem swV3BGlue_stagePaths_of_isPathConnected
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M}
    {R_out : ℝ} (hRout : R_out ≤ 3 / 4)
    (hTor : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hOuter : ∀ (u : Euc 2) (v : ClosedD2), R_out ≤ ‖u‖ → ‖u‖ < 1 →
      st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB)
    (hFiber : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
          st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hPC : IsPathConnected {u : Euc 2 | u ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB}) :
    CdxAstraV3BStagePaths st K_bB :=
  swV3BGlue_stagePaths_of_fields hRout hTor hOuter hFiber fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    obtain ⟨p, hp⟩ := hPC.joinedIn u₀ ⟨hu₀, h0⟩ u₁ ⟨hu₁, h1⟩
    exact ⟨p.toContinuousMap, p.source, p.target, hp⟩

/-- Reverse conversion: `CdxAstraV3BStagePaths` implies `IsPathConnected` on the `K_bB`-clear
open punctured base (matching `SwRootWireV3BBranchOk.hPath_clear_bB`). -/
theorem swV3BGlue_isPathConnected_of_stagePaths
    {K' : Set M} {b : FramedDiskBoundary M K'}
    {st : SmoothModelSurfaceStage4D b} {K_bB : Set M}
    (F : CdxAstraV3BStagePaths st K_bB) :
    IsPathConnected {u : Euc 2 | u ∈ cdxAstraV3BOpenBase st.toThickened.genus ∧
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ K_bB} := by
  let u₀ : Euc 2 := (7 / 8 : ℝ) • s32cOrthoS1.1
  have hu₀_norm : ‖u₀‖ = 7 / 8 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eq_one_of_boundaryS1, mul_one]
  have hu₀_open : u₀ ∈ cdxAstraV3BOpenBase st.toThickened.genus :=
    swV3BGlue_outer34_mem_openBase st.genus_pos (by linarith) (by linarith)
  have hu₀_clear : st.baseMap (euc2ProdToEuc4 (u₀, 0)) ∉ K_bB :=
    F.hOuter_clear u₀ ⟨0, mem_closedBall_self zero_le_one⟩ (by linarith) (by linarith)
  refine ⟨u₀, ⟨hu₀_open, hu₀_clear⟩, fun u hu => ?_⟩
  obtain ⟨α, h0, h1, hα⟩ := F.hPath_clear u₀ u hu₀_open hu.1 hu₀_clear hu.2
  exact ⟨⟨α, h0, h1⟩, hα⟩

/-- Any classical `V3` stage (`Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB`),
including every `.localFill` branch, unconditionally satisfies `CdxAstraV3BStagePaths`. -/
theorem swV3BGlue_stagePaths_of_v3
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    (hV3 : Disjoint (st.toThickened.thickening \ Set.range b.map) K_bB) :
    CdxAstraV3BStagePaths st K_bB := by
  have hBaseClear : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2, st.baseMap (euc2ProdToEuc4 (u, v.1)) ∉ K_bB := by
    intro u hu hret v
    let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩, v)
    have hp_pb : p ∈ puncturedDiscBase st.toThickened.genus st.genus_pos := hret
    have hp_th : st.baseMap (handleToEuc4 p) ∈ st.toThickened.thickening := by
      rw [st.thickening_eq]; exact Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, rfl⟩
    exact Set.disjoint_left.mp hV3 ⟨hp_th, bdyV2_stage_basePt_not_bdry' st hp_pb hu⟩
  refine
    { hTor_clear := fun j₂ => Set.disjoint_left.mpr (by
        rintro _ ⟨z, hz, rfl⟩ hkb
        exact Set.disjoint_left.mp hV3
          ⟨by rw [st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, z, hz, rfl⟩),
           bdyV2_stage_torusPt_not_bdry' st j₂ hz⟩ hkb)
      hOuter_clear := fun u v hlo hhi =>
        hBaseClear u hhi (fun j₂ => ((swV3BGlue_outer34_mem_openBase st.genus_pos hlo hhi).2 j₂).le) v
      hFiber_iff := fun u hu hret v =>
        ⟨fun h => (hBaseClear u hu hret v h).elim,
         fun h => (hBaseClear u hu hret ⟨0, mem_closedBall_self zero_le_one⟩ h).elim⟩
      hPath_clear := fun u₀ u₁ hu₀ hu₁ _ _ => ?_ }
  obtain ⟨α, h0, h1, hα⟩ := s32c_puncturedDisk_path_avoiding_balls
    (fun _ => punctureRadius_pos st.genus_pos)
    (fun j => (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j).trans (by norm_num))
    (fun _ _ hij => by linarith [punctureCenter_sep st.genus_pos hij, punctureRadius_pos st.genus_pos])
    hu₀.1 hu₁.1 hu₀.2 hu₁.2
  exact ⟨α, h0, h1, fun s => ⟨hα s, hBaseClear (α s) (hα s).1
    (fun j₂ => ((hα s).2 j₂).le) ⟨0, mem_closedBall_self zero_le_one⟩⟩⟩

/-- **Multi-Crossing Isolated Wall-Room Constructor (`swV3BGlue_stagePaths_of_local_wall_rooms`)**:
Given finitely many isolated interior rooms `closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase g`
with `W i ⊆ closedBall (c i) (d i) ⊆ ball 0 (3/4)` covering all base `K_bB`-hits and locally
clear-connected complements `ball (c i) (D i) \ W i`, invokes compiled
`01H.cdxAstraV3B_joinedIn_off_local_walls` to build `CdxAstraV3BStagePaths st K_bB` in one call! -/
theorem swV3BGlue_stagePaths_of_local_wall_rooms
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (st : SmoothModelSurfaceStage4D b) {K_bB : Set M}
    {n : ℕ} (c : Fin n → Euc 2) (d D : Fin n → ℝ) (W : Fin n → Set (Euc 2))
    (hd : ∀ i, 0 ≤ d i) (hD : ∀ i, d i < D i)
    (hRoom : ∀ i, closedBall (c i) (D i) ⊆ cdxAstraV3BOpenBase st.toThickened.genus)
    (hsep : ∀ i j, i ≠ j → Disjoint (closedBall (c i) (D i)) (closedBall (c j) (d j)))
    (hwall : ∀ i, W i ⊆ closedBall (c i) (d i))
    (hwall_34 : ∀ i, ∀ u ∈ W i, ‖u‖ < 3 / 4)
    (hlocal : ∀ i, ∀ x ∈ ball (c i) (D i) \ W i, ∀ y ∈ ball (c i) (D i) \ W i,
      JoinedIn (ball (c i) (D i) \ W i) x y)
    (hTor : ∀ j₂ : Fin st.toThickened.genus,
      Disjoint (st.torusMap j₂ '' modelPuncturedTorus4D) K_bB)
    (hFiber : ∀ (u : Euc 2), ‖u‖ < 1 →
      (∀ j₂ : Fin st.toThickened.genus,
        punctureRadius st.toThickened.genus ≤ ‖u - punctureCenter st.toThickened.genus j₂‖) →
      ∀ v : ClosedD2,
        st.baseMap (euc2ProdToEuc4 (u, v.1)) ∈ K_bB ↔
          st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB)
    (hHit_iff : ∀ u ∈ cdxAstraV3BOpenBase st.toThickened.genus,
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∈ K_bB ↔ u ∈ ⋃ i, W i) :
    CdxAstraV3BStagePaths st K_bB where
  hTor_clear := hTor
  hOuter_clear := fun u v hlo hhi hkb => by
    have hu_open := swV3BGlue_outer34_mem_openBase st.genus_pos hlo hhi
    have h0 := (hFiber u hhi (fun j₂ => (hu_open.2 j₂).le) v).mp hkb
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((hHit_iff u hu_open).mp h0)
    linarith [hwall_34 i u hi]
  hFiber_iff := hFiber
  hPath_clear := fun u₀ u₁ hu₀ hu₁ h0 h1 => by
    have hU : ∀ x ∈ cdxAstraV3BOpenBase st.toThickened.genus,
        ∀ y ∈ cdxAstraV3BOpenBase st.toThickened.genus,
          JoinedIn (cdxAstraV3BOpenBase st.toThickened.genus) x y := fun x hx y hy => by
      obtain ⟨α, ha, hb, hα⟩ := s32c_puncturedDisk_path_avoiding_balls
        (fun _ => punctureRadius_pos st.genus_pos)
        (fun j => (punctureCenter_norm_add_radius_lt_quarter st.genus_pos j).trans (by norm_num))
        (fun _ _ hij => by linarith [punctureCenter_sep st.genus_pos hij, punctureRadius_pos st.genus_pos])
        hx.1 hy.1 hx.2 hy.2
      exact ⟨⟨α, ha, hb⟩, hα⟩
    have hx : u₀ ∈ cdxAstraV3BOpenBase st.toThickened.genus \ ⋃ i, W i :=
      ⟨hu₀, fun hm => h0 ((hHit_iff u₀ hu₀).mpr hm)⟩
    have hy : u₁ ∈ cdxAstraV3BOpenBase st.toThickened.genus \ ⋃ i, W i :=
      ⟨hu₁, fun hm => h1 ((hHit_iff u₁ hu₁).mpr hm)⟩
    obtain ⟨p, hp⟩ := cdxAstraV3B_joinedIn_off_local_walls hU c d D W hd hD hRoom hsep hwall hlocal hx hy
    exact ⟨p.toContinuousMap, p.source, p.target, fun s =>
      ⟨(hp s).1, fun hkb => (hp s).2 ((hHit_iff (p s) (hp s).1).mp hkb)⟩⟩

end StagePathsConverters

/-! ## Section 2: Direct Bridge to Compiled `CdxAstraV3B_01` (`CdxAstraV3BBodyPaths` / `CdxAstraV3BSupply`) -/

section BodyPathsBridge

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **4-Field `CdxAstraV3BStagePaths` → Compiled `CdxAstraV3BBodyPaths`**:
Every height-1 Stage-2 grope satisfying the 4-field `CdxAstraV3BStagePaths` invariant against a
closed obstacle (in particular `v6StepDKbB Qv`) unconditionally satisfies `CdxAstraV3BBodyPaths`
at ANY boundary anchor `anchor : BoundaryS1`! -/
theorem swV3BGlue_bodyPaths_of_stagePaths
    {L : Set M} {b : FramedDiskBoundary M L}
    (G : SmoothModelGrope4D b 1) {obstacle : Set M} (hObs_cl : IsClosed obstacle)
    (anchor : BoundaryS1) (F : CdxAstraV3BStagePaths G.stage obstacle) :
    CdxAstraV3BBodyPaths G obstacle anchor := by
  let st := G.stage
  let g := st.toThickened.genus
  let ρ := punctureRadius g
  let c := punctureCenter g
  have hρ0 : 0 < ρ := punctureRadius_pos st.genus_pos
  have hBodyEq : G.bodyCarrier = st.toThickened.thickening :=
    bdyV2_height1_bodyCarrier_eq G
  let S_ok : Set M := (G.bodyCarrier \ Set.range b.map) \ obstacle
  refine ⟨⟨1 / 4, by norm_num, le_rfl, fun u v hlo hhi => F.hOuter_clear u v (by linarith) hhi⟩,
    ⟨1 / 4, by norm_num, le_rfl, fun t ht0 ht1 x hx => ?_⟩⟩
  let u_anc : Euc 2 := (1 - t) • anchor.1
  have hu_anc_norm : ‖u_anc‖ = 1 - t := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
  have hu_anc_open : u_anc ∈ cdxAstraV3BOpenBase g :=
    swV3BGlue_outer34_mem_openBase st.genus_pos (by linarith) (by linarith)
  have hu_anc_clear : st.baseMap (euc2ProdToEuc4 (u_anc, 0)) ∉ obstacle :=
    F.hOuter_clear u_anc ⟨0, mem_closedBall_self zero_le_one⟩ (by linarith) (by linarith)
  -- Helper 1: any clear open-base point `(u, v)` joins to `(u_anc, 0)` inside `S_ok`.
  have hBaseJoin : ∀ (u : Euc 2) (v : ClosedD2), u ∈ cdxAstraV3BOpenBase g →
      st.baseMap (euc2ProdToEuc4 (u, 0)) ∉ obstacle →
      JoinedIn S_ok (st.baseMap (euc2ProdToEuc4 (u, v.1)))
        (st.baseMap (euc2ProdToEuc4 (u_anc, 0))) := by
    intro u v hu h0
    have hFib : JoinedIn S_ok (st.baseMap (euc2ProdToEuc4 (u, v.1)))
        (st.baseMap (euc2ProdToEuc4 (u, 0))) := by
      let γ_f : unitInterval → Euc4 := fun s => euc2ProdToEuc4 (u, (1 - s.1) • v.1)
      have hv_mem : ∀ s : unitInterval, (1 - s.1) • v.1 ∈ ClosedD2 := fun s => by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2])]
        have hv1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v.2
        nlinarith [s.2.1, s.2.2, norm_nonneg v.1]
      have hγf_pb : ∀ s : unitInterval,
          ∃ p : StandardHandle, p ∈ puncturedDiscBase g st.genus_pos ∧
            handleToEuc4 p = γ_f s ∧ ‖(p.1 : Euc 2)‖ < 1 := fun s =>
        ⟨(⟨u, mem_closedBall_zero_iff.mpr hu.1.le⟩, ⟨(1 - s.1) • v.1, hv_mem s⟩),
          fun j => (hu.2 j).le, rfl, hu.1⟩
      have hγf_c : Continuous (fun s : unitInterval => st.baseMap (γ_f s)) :=
        st.contMDiffOn_baseMap.continuousOn.comp_continuous
          (euc2ProdToEuc4CLM.continuous.comp
            (continuous_const.prodMk ((continuous_const.sub continuous_subtype_val).smul continuous_const)))
          (fun s => by obtain ⟨p, hp, hpe, _⟩ := hγf_pb s; exact st.base_subset_dom ⟨p, hp, hpe⟩)
      refine ⟨⟨⟨_, hγf_c⟩, ?_, ?_⟩, fun s => ?_⟩
      · change st.baseMap (euc2ProdToEuc4 (u, (1 - (0 : ℝ)) • v.1)) = _; simp
      · change st.baseMap (euc2ProdToEuc4 (u, (1 - (1 : ℝ)) • v.1)) = _; simp
      · obtain ⟨p, hp, hpe, hlt⟩ := hγf_pb s
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [hBodyEq, st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp, hpe⟩, rfl⟩
        · change st.baseMap (γ_f s) ∉ Set.range b.map
          rw [← hpe]; exact bdyV2_stage_basePt_not_bdry' st hp hlt
        · intro hobs
          change st.baseMap (euc2ProdToEuc4 (u, (1 - s.1) • v.1)) ∈ obstacle at hobs
          exact h0 ((F.hFiber_iff u hu.1 (fun j => (hu.2 j).le) ⟨(1 - s.1) • v.1, hv_mem s⟩).mp hobs)
    obtain ⟨α, hα0, hα1, hαok⟩ := F.hPath_clear u u_anc hu hu_anc_open h0 hu_anc_clear
    have hBasePath : JoinedIn S_ok (st.baseMap (euc2ProdToEuc4 (u, 0)))
        (st.baseMap (euc2ProdToEuc4 (u_anc, 0))) := by
      let γ_b : unitInterval → Euc4 := fun s => euc2ProdToEuc4 (α s, 0)
      have hγb_pb : ∀ s : unitInterval,
          ∃ p : StandardHandle, p ∈ puncturedDiscBase g st.genus_pos ∧
            handleToEuc4 p = γ_b s ∧ ‖(p.1 : Euc 2)‖ < 1 := fun s =>
        ⟨(⟨α s, mem_closedBall_zero_iff.mpr (hαok s).1.1.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
          fun j => ((hαok s).1.2 j).le, rfl, (hαok s).1.1⟩
      have hγb_c : Continuous (fun s : unitInterval => st.baseMap (γ_b s)) :=
        st.contMDiffOn_baseMap.continuousOn.comp_continuous
          (euc2ProdToEuc4CLM.continuous.comp (α.continuous.prodMk continuous_const))
          (fun s => by obtain ⟨p, hp, hpe, _⟩ := hγb_pb s; exact st.base_subset_dom ⟨p, hp, hpe⟩)
      refine ⟨⟨⟨_, hγb_c⟩, ?_, ?_⟩, fun s => ?_⟩
      · change st.baseMap (euc2ProdToEuc4 (α 0, 0)) = _; rw [hα0]
      · change st.baseMap (euc2ProdToEuc4 (α 1, 0)) = _; rw [hα1]
      · obtain ⟨p, hp, hpe, hlt⟩ := hγb_pb s
        exact ⟨⟨by rw [hBodyEq, st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp, hpe⟩, rfl⟩,
          by change st.baseMap (γ_b s) ∉ Set.range b.map; rw [← hpe]; exact bdyV2_stage_basePt_not_bdry' st hp hlt⟩,
          (hαok s).2⟩
    exact hFib.trans hBasePath
  -- Helper 2: any point `st.torusMap j₂ z` (`z ∈ modelPuncturedTorus4D`) joins to `(u_anc, 0)`.
  have hTorJoin : ∀ (j₂ : Fin g) (z : Euc4), z ∈ modelPuncturedTorus4D →
      JoinedIn S_ok (st.torusMap j₂ z) (st.baseMap (euc2ProdToEuc4 (u_anc, 0))) := by
    intro j₂ z hz
    rcases hz with ⟨⟨⟨θ₀, φ₀⟩, v₀⟩, ⟨hθφ, _⟩, rfl⟩
    have hTorInSok : ∀ w ∈ modelPuncturedTorus4D, st.torusMap j₂ w ∈ S_ok := fun w hw =>
      ⟨⟨by rw [hBodyEq, st.thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j₂, w, hw, rfl⟩),
        bdyV2_stage_torusPt_not_bdry' st j₂ hw⟩,
       Set.disjoint_left.mp (F.hTor_clear j₂) ⟨w, hw, rfl⟩⟩
    obtain ⟨_, _, _, γ, _, _, _, _, _, _, _, _, _, hγ0, hγ1, hγ2d⟩ :=
      s32c_puncturedTorus_path_to_seam θ₀ φ₀ hθφ
    let e_rad : BoundaryS1 := (st.seamParam j₂).symm ⟨γ 1, hγ1⟩
    have he_eq : (st.seamParam j₂ e_rad).1 = γ 1 :=
      congrArg Subtype.val ((st.seamParam j₂).apply_symm_apply ⟨γ 1, hγ1⟩)
    let u_s : Euc 2 := c j₂ + ρ • e_rad.1
    -- Step 2a: contract fiber `v₀ → 0` and slide along `γ` inside `modelPuncturedTorus4D` to seam `(γ 1, 0)`.
    have hToSeam : JoinedIn S_ok (st.torusMap j₂ (torusThickMap θ₀.1 φ₀.1 v₀.1))
        (st.baseMap (euc2ProdToEuc4 (u_s, 0))) := by
      let φ_t : unitInterval → Euc4 := fun s =>
        torusThickMap (γ s).1.1 (γ s).2.1 ((1 - s.1) • v₀.1)
      have hφt_mem : ∀ s : unitInterval, φ_t s ∈ modelPuncturedTorus4D := fun s => by
        have hv_mem : (1 - s.1) • v₀.1 ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [s.2.2])]
          have hv1 : ‖v₀.1‖ ≤ 1 := mem_closedBall_zero_iff.mp v₀.2
          nlinarith [s.2.1, s.2.2, norm_nonneg v₀.1]
        exact ⟨(γ s, ⟨(1 - s.1) • v₀.1, hv_mem⟩), ⟨hγ2d s, trivial⟩, rfl⟩
      have hφt_c : Continuous (fun s : unitInterval => st.torusMap j₂ (φ_t s)) :=
        (st.contMDiffOn_torusMap j₂).continuousOn.comp_continuous
          (s32c_torusThickMap_continuous.comp
            (((continuous_subtype_val.comp (continuous_fst.comp γ.continuous)).prodMk
              (continuous_subtype_val.comp (continuous_snd.comp γ.continuous))).prodMk
              ((continuous_const.sub continuous_subtype_val).smul continuous_const)))
          (fun s => st.torus_subset_dom j₂ (hφt_mem s))
      have hEnd : st.torusMap j₂ (φ_t 1) = st.baseMap (euc2ProdToEuc4 (u_s, 0)) := by
        let pat : attachingRegion :=
          ⟨(boundaryS1ToD2 e_rad, ⟨0, mem_closedBall_self zero_le_one⟩), e_rad.2⟩
        have hgl := st.seam_glue j₂ pat
        change st.baseMap (euc2ProdToEuc4 (u_s, 0)) =
          st.torusMap j₂ (torusThickMap (st.seamParam j₂ e_rad).1.1.1 (st.seamParam j₂ e_rad).1.2.1 0) at hgl
        rw [hgl, he_eq]; dsimp only [φ_t]; simp
      refine ⟨⟨⟨_, hφt_c⟩, ?_, hEnd⟩, fun s => hTorInSok _ (hφt_mem s)⟩
      dsimp only [φ_t]; simp [hγ0]
    -- Step 2b: radial step `u_s → u_s + τ₀ • e_rad.1` into `cdxAstraV3BOpenBase g` off `obstacle`.
    have hRayGeom : ∀ τ : ℝ, 0 ≤ τ → τ ≤ ρ →
        ‖u_s + τ • e_rad.1‖ < 1 ∧ ‖(u_s + τ • e_rad.1) - c j₂‖ = ρ + τ ∧
        ∀ j₃ : Fin g, j₃ ≠ j₂ → ρ < ‖(u_s + τ • e_rad.1) - c j₃‖ := fun τ hτ0 hτle => by
      have hEq : u_s + τ • e_rad.1 = c j₂ + (ρ + τ) • e_rad.1 := by
        dsimp only [u_s]; rw [add_smul, add_assoc]
      have h1 : ‖c j₂‖ + ρ < 1 / 4 := punctureCenter_norm_add_radius_lt_quarter st.genus_pos j₂
      have hnorm : ‖u_s + τ • e_rad.1‖ < 1 := by
        rw [hEq]
        calc ‖c j₂ + (ρ + τ) • e_rad.1‖ ≤ ‖c j₂‖ + ‖(ρ + τ) • e_rad.1‖ := norm_add_le _ _
          _ = ‖c j₂‖ + (ρ + τ) := by
            rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one]
          _ < 1 := by linarith [norm_nonneg (c j₂)]
      have hself : ‖(u_s + τ • e_rad.1) - c j₂‖ = ρ + τ := by
        rw [hEq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith),
          norm_eq_one_of_boundaryS1, mul_one]
      refine ⟨hnorm, hself, fun j₃ hne => ?_⟩
      have hsep := punctureCenter_sep st.genus_pos hne.symm
      change 4 * ρ ≤ ‖c j₂ - c j₃‖ at hsep
      have htri := norm_sub_norm_le (c j₂ - c j₃) (-((ρ + τ) • e_rad.1))
      rw [sub_neg_eq_add, show (c j₂ - c j₃) + (ρ + τ) • e_rad.1 = (c j₂ + (ρ + τ) • e_rad.1) - c j₃ by abel,
        norm_neg, norm_smul, Real.norm_of_nonneg (by linarith), norm_eq_one_of_boundaryS1, mul_one] at htri
      rw [hEq]; linarith
    have hus_seam : ‖u_s - c j₂‖ = ρ := by
      simpa using (hRayGeom 0 le_rfl hρ0.le).2.1
    have hus_clear : st.baseMap (euc2ProdToEuc4 (u_s, 0)) ∉ obstacle :=
      swV3BGlue_stagePaths_seam_clear F j₂ hus_seam ⟨0, mem_closedBall_self zero_le_one⟩
    have hus_dom : euc2ProdToEuc4 (u_s, 0) ∈ st.baseOpenDom := by
      have hpb : (⟨u_s, mem_closedBall_zero_iff.mpr (by simpa using (hRayGeom 0 le_rfl hρ0.le).1.le)⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩) ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
        by_cases h : j₃ = j₂
        · subst h; exact hus_seam.ge
        · have hgt : ρ < ‖u_s - c j₃‖ := by simpa using (hRayGeom 0 le_rfl hρ0.le).2.2 j₃ h
          exact hgt.le
      exact st.base_subset_dom ⟨_, hpb, rfl⟩
    let U_ray : Set ℝ :=
      (fun τ : ℝ => euc2ProdToEuc4 (u_s + τ • e_rad.1, 0)) ⁻¹' (st.baseOpenDom ∩ st.baseMap ⁻¹' obstacleᶜ)
    have hUray_open : IsOpen U_ray :=
      (st.contMDiffOn_baseMap.continuousOn.isOpen_inter_preimage st.isOpen_baseOpenDom hObs_cl.isOpen_compl).preimage
        (euc2ProdToEuc4CLM.continuous.comp
          ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const))
    have h0_mem : (0 : ℝ) ∈ U_ray := by
      change euc2ProdToEuc4 (u_s + (0 : ℝ) • e_rad.1, 0) ∈ st.baseOpenDom ∩ st.baseMap ⁻¹' obstacleᶜ
      simpa using And.intro hus_dom hus_clear
    obtain ⟨δ_r, hδr0, hδr_sub⟩ := Metric.isOpen_iff.mp hUray_open 0 h0_mem
    let τ₀ : ℝ := min ρ (δ_r / 2)
    have hτ₀_pos : 0 < τ₀ := lt_min hρ0 (half_pos hδr0)
    have hτ₀_le_ρ : τ₀ ≤ ρ := min_le_left _ _
    have hRayIn : ∀ s : unitInterval, s.1 * τ₀ ∈ U_ray := fun s =>
      hδr_sub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg s.2.1 hτ₀_pos.le)]
        have h1 : s.1 * τ₀ ≤ τ₀ := mul_le_of_le_one_left hτ₀_pos.le s.2.2
        linarith [min_le_right ρ (δ_r / 2)])
    have hRayJoin : JoinedIn S_ok (st.baseMap (euc2ProdToEuc4 (u_s, 0)))
        (st.baseMap (euc2ProdToEuc4 (u_s + τ₀ • e_rad.1, 0))) := by
      let γ_r : unitInterval → Euc4 := fun s => euc2ProdToEuc4 (u_s + (s.1 * τ₀) • e_rad.1, 0)
      have hγr_c : Continuous (fun s : unitInterval => st.baseMap (γ_r s)) :=
        st.contMDiffOn_baseMap.continuousOn.comp_continuous
          (euc2ProdToEuc4CLM.continuous.comp
            ((continuous_const.add ((continuous_subtype_val.mul continuous_const).smul continuous_const)).prodMk
              continuous_const))
          (fun s => (hRayIn s).1)
      refine ⟨⟨⟨_, hγr_c⟩, ?_, ?_⟩, fun s => ?_⟩
      · dsimp only [γ_r]; simp
      · dsimp only [γ_r]; simp
      · obtain ⟨hn, hds, hfo⟩ := hRayGeom (s.1 * τ₀) (mul_nonneg s.2.1 hτ₀_pos.le)
          ((mul_le_of_le_one_left hτ₀_pos.le s.2.2).trans hτ₀_le_ρ)
        let p : StandardHandle :=
          (⟨u_s + (s.1 * τ₀) • e_rad.1, mem_closedBall_zero_iff.mpr hn.le⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hp_pb : p ∈ puncturedDiscBase g st.genus_pos := fun j₃ => by
          by_cases h : j₃ = j₂
          · subst h; change ρ ≤ ‖(u_s + (s.1 * τ₀) • e_rad.1) - c j₃‖
            linarith [hds, mul_nonneg s.2.1 hτ₀_pos.le]
          · exact (hfo j₃ h).le
        exact ⟨⟨by rw [hBodyEq, st.thickening_eq]; exact Or.inl ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩,
          bdyV2_stage_basePt_not_bdry' st hp_pb hn⟩, (hRayIn s).2⟩
    obtain ⟨hn₀, hds₀, hfo₀⟩ := hRayGeom τ₀ hτ₀_pos.le hτ₀_le_ρ
    have hu_open₀ : u_s + τ₀ • e_rad.1 ∈ cdxAstraV3BOpenBase g :=
      ⟨hn₀, fun j₃ => by
        by_cases h : j₃ = j₂
        · subst h; change ρ < ‖(u_s + τ₀ • e_rad.1) - c j₃‖; linarith
        · exact hfo₀ j₃ h⟩
    have hu_clear₀ : st.baseMap (euc2ProdToEuc4 (u_s + τ₀ • e_rad.1, 0)) ∉ obstacle := by
      have h1 := (hRayIn 1).2; simpa using h1
    exact (hToSeam.trans hRayJoin).trans
      (hBaseJoin (u_s + τ₀ • e_rad.1) ⟨0, mem_closedBall_self zero_le_one⟩ hu_open₀ hu_clear₀)
  -- Main case split on `x ∈ G.bodyCarrier = st.toThickened.thickening`.
  have hx_th : x ∈ st.toThickened.thickening := hBodyEq ▸ hx.1.1
  rw [st.thickening_eq] at hx_th
  rcases hx_th with ⟨_, ⟨p, hp_pb, rfl⟩, rfl⟩ | hTorU
  · have hnorm_lt : ‖(p.1 : Euc 2)‖ < 1 := by
      have hle : ‖(p.1 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
      by_contra hnot
      have heq : ‖(p.1 : Euc 2)‖ = 1 := le_antisymm hle (not_lt.mp hnot)
      let pat : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr heq⟩
      exact hx.1.2 ⟨pat, (st.agrees_b pat).symm⟩
    by_cases hOpen : ∀ j₂ : Fin g, ρ < ‖(p.1 : Euc 2) - c j₂‖
    · have h0 : st.baseMap (euc2ProdToEuc4 (p.1.1, 0)) ∉ obstacle := fun hobs =>
        hx.2 ((F.hFiber_iff p.1.1 hnorm_lt hp_pb p.2).mpr hobs)
      exact hBaseJoin p.1.1 p.2 ⟨hnorm_lt, hOpen⟩ h0
    · push Not at hOpen
      obtain ⟨j₂, hj₂⟩ := hOpen
      have hseam : ‖(p.1 : Euc 2) - c j₂‖ = ρ := le_antisymm hj₂ (hp_pb j₂)
      have hmem_inter : st.baseMap (handleToEuc4 p) ∈
          st.baseMap '' (handleToEuc4 '' puncturedDiscBase g st.genus_pos) ∩
            st.torusMap j₂ '' modelPuncturedTorus4D := by
        rw [st.base_inter_torus j₂]
        exact ⟨_, ⟨p, hseam, rfl⟩, rfl⟩
      rcases hmem_inter.2 with ⟨z, hz, hz_eq⟩
      rw [← hz_eq]
      exact hTorJoin j₂ z hz
  · rcases Set.mem_iUnion.mp hTorU with ⟨j₂, z, hz, rfl⟩
    exact hTorJoin j₂ z hz

variable [SecondCountableTopology M] {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Upgrade bare `W : V0Round1WitnessV2` + 4-field `CdxAstraV3BStagePaths` on `GA` & `GB` into
compiled `CdxAstraV3B_01.CdxAstraV3BWitness`. -/
def swV3BGlue_astraWitness_of_stagePaths
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {S2 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)}
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2)
    (hGA : ∀ l j, CdxAstraV3BStagePaths (S2.GA l j).stage (v6StepDKbB Qv))
    (hGB : ∀ l j, CdxAstraV3BStagePaths (S2.GB l j).stage (v6StepDKbB Qv)) :
    CdxAstraV3BWitness (η_fill := η_fill) Qv hLift S1 S2 :=
  ⟨W,
   fun l j => swV3BGlue_bodyPaths_of_stagePaths (S2.GA l j) (bdyV2_v6StepDKbB_isClosed Qv)
     r2bNegOrthoS1 (hGA l j),
   fun l j => swV3BGlue_bodyPaths_of_stagePaths (S2.GB l j) (bdyV2_v6StepDKbB_isClosed Qv)
     s32cOrthoS1 (hGB l j)⟩

end BodyPathsBridge

/-! ## Section 3: Direct `SwV3BGlueStagePathsSupply → Poincare4DModern.Core.hP1A_v3` Endgame Endpoint -/

section RootBridge

/-- Unified Path Alpha `Sub2.5` producer contract using the exact 4-field `CdxAstraV3BStagePaths`
(`3/4 ≤ ‖u‖`) invariant shared by `SwAlphaBodyV3BStageClear`, `Sub24V3BStageClearAt`,
`Sub24SealV3BStageClear`, `SwRootWireV3BBranchOk`, and `CdxAstraV3B_01B4/01G3/01G5`. -/
def SwV3BGlueStagePathsSupply : Prop :=
  CdxAstraV3BSupplyFor fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift S1 S2 =>
    ∃ _W : V0Round1WitnessV2 η_fill Qv hLift S1 S2,
      (∀ l j, CdxAstraV3BStagePaths (S2.GA l j).stage (v6StepDKbB Qv)) ∧
      (∀ l j, CdxAstraV3BStagePaths (S2.GB l j).stage (v6StepDKbB Qv))

/-- Any `SwV3BGlueStagePathsSupply` immediately implies compiled `CdxAstraV3B_01.CdxAstraV3BSupply`. -/
theorem swV3BGlue_astraSupply_of_stagePathsSupply
    (hSupply : SwV3BGlueStagePathsSupply) :
    CdxAstraV3BSupply := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalf hSep
  obtain ⟨S2, W, hGA, hGB⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalf hSep
  exact ⟨S2, ⟨swV3BGlue_astraWitness_of_stagePaths W hGA hGB⟩⟩

/-- Exact consumer hook for `CdxAstraV3B_01G5.pass2_of_stagePaths` (or `SwV3BSub32_01`):
converts `W : V0Round1WitnessV2` + `S'` (from `Sub3.1`) + 4-field `CdxAstraV3BStagePaths`
into `CdxAstraV3BPass2 W`. -/
def SwV3BGlueStagePathsToPass2 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    (Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall) →
    ∀ (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) →
      SwarmV5.SwarmOblig2BStage1KindClear S1 →
      V0Stage1ExtClear S1 →
      ∀ (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
        (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
        (S' : V0SecondSphereFamilyForeignBase η_fill Qv hLift S1 S2_r1 W.M_B),
        (∀ m k : Qv.Q.S.κ,
          Disjoint (Set.range (S'.sphere m).core)
            (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
             Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)) →
        (∀ l j, CdxAstraV3BStagePaths (S2_r1.GA l j).stage (v6StepDKbB Qv)) →
        (∀ l j, CdxAstraV3BStagePaths (S2_r1.GB l j).stage (v6StepDKbB Qv)) →
        CdxAstraV3BPass2 W

/-- Round-2 finite Whitney family from 4-field `CdxAstraV3BStagePaths` via compiled
`CdxAstraV3B_01.cdxAstraV3B_finWhitney_of_pass2`. -/
theorem swV3BGlue_finWhitney_of_stagePaths_and_pass2
    (hP2 : SwV3BGlueStagePathsToPass2)
    {η_fill : ControlRadius}
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hTorNS : ∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill))
    (W : V0Round1WitnessV2 η_fill Qv hLift S1 S2_r1)
    (hGA : ∀ l j, CdxAstraV3BStagePaths (S2_r1.GA l j).stage (v6StepDKbB Qv))
    (hGB : ∀ l j, CdxAstraV3BStagePaths (S2_r1.GB l j).stage (v6StepDKbB Qv)) :
    Nonempty (BdyV2Round2TubedWhitneyFamily η_fill Qv hLift S1 S2_r1) := by
  obtain ⟨S', hSph_capBdy⟩ :=
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
      η_fill Qv hLift hFull S1 hTorNS S2_r1 W
  exact cdxAstraV3B_finWhitney_of_pass2 hFull ownProbe hS1_own hTorNS hKind hExt W
    (hP2 η_fill Qv hLift hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
      ownProbe S1 hS1_own hTorNS hKind hExt S2_r1 W S' hSph_capBdy hGA hGB)

/-- **PATH ALPHA BRIDGE MASTER ENDPOINT (`swV3BGlue_hP1A_v3_of_stagePathsSupply_and_pass2`)**:
Combines ANY 4-field `SwV3BGlueStagePathsSupply` (`3/4 ≤ ‖u‖`) with `SwV3BGlueStagePathsToPass2`
(discharged immediately by `CdxAstraV3B_01G5.pass2_of_stagePaths`!) directly into untouched frozen
**`Poincare4DModern.Core.hP1A_v3`** via compiled `CdxAstraV3B_01.cdxAstraV3B_hP1A_v3_of_pass2_supply`! -/
theorem swV3BGlue_hP1A_v3_of_stagePathsSupply_and_pass2
    (hSupply : SwV3BGlueStagePathsSupply)
    (hP2 : SwV3BGlueStagePathsToPass2) :
    Poincare4DModern.Core.hP1A_v3 := by
  apply cdxAstraV3B_hP1A_v3_of_pass2_supply
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalf hSep
  obtain ⟨S2, W, hGA, hGB⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalf hSep
  obtain ⟨ownProbe, hS1_own⟩ := hClear.1.2.2.2
  obtain ⟨S', hSph_capBdy⟩ :=
    swarmP1AF3_V0_sub3_1_secondSphereFactoryV2_v2_capBdyClear_extraFull
      η_fill Qv hLift hFull S1 hClear.1.1.2.1 S2 W
  exact ⟨S2, W, hP2 η_fill Qv hLift hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint
    ownProbe S1 hS1_own hClear.1.1.2.1 hClear.1.1.2.2.1 hClear.1.2.1 S2 W S' hSph_capBdy hGA hGB⟩

/-- **UNCONDITIONAL PATH ALPHA MASTER BRIDGE (`swV3BGlue_hP1A_v3_of_stagePathsSupply`)**:
Directly wires ANY 4-field `SwV3BGlueStagePathsSupply` (`3/4 ≤ ‖u‖`) into compiled
`CdxAstraV3B_01B5.cdxAstraV3B_hP1A_v3_of_controlled_supply` → untouched frozen
**`Poincare4DModern.Core.hP1A_v3`**! -/
theorem swV3BGlue_hP1A_v3_of_stagePathsSupply
    (hSupply : SwV3BGlueStagePathsSupply) :
    Poincare4DModern.Core.hP1A_v3 := by
  refine cdxAstraV3B_hP1A_v3_of_controlled_supply ?_
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull oc probe ε hε hεA S1 hClear hHalf hSep
  obtain ⟨S2, W, hGA, hGB⟩ :=
    hSupply η_fill Qv hLift hFull oc probe hε hεA S1 hClear hHalf hSep
  refine ⟨S2, ⟨W⟩, ?_⟩
  rintro ⟨l, j | j⟩
  · exact hGA l j
  · exact hGB l j

end RootBridge

#print axioms swV3BGlue_stagePaths_of_fields
#print axioms swV3BGlue_stagePaths_seam_clear
#print axioms swV3BGlue_stagePaths_of_isPathConnected
#print axioms swV3BGlue_isPathConnected_of_stagePaths
#print axioms swV3BGlue_stagePaths_of_v3
#print axioms swV3BGlue_stagePaths_of_local_wall_rooms
#print axioms swV3BGlue_bodyPaths_of_stagePaths
#print axioms swV3BGlue_astraWitness_of_stagePaths
#print axioms swV3BGlue_astraSupply_of_stagePathsSupply
#print axioms swV3BGlue_finWhitney_of_stagePaths_and_pass2
#print axioms swV3BGlue_hP1A_v3_of_stagePathsSupply_and_pass2
#print axioms swV3BGlue_hP1A_v3_of_stagePathsSupply

end Poincare4DModern.Core
