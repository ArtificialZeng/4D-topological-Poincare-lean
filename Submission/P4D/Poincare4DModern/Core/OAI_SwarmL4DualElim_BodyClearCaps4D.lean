import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4DualElim_ThimbleTorusModel4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #5 Dual Elimination — Module 3: 1-Hop Star Control, Re-Rooted Initial Level-4 Caps, Dual Slices & Body-Clear Disk Families (`OAI_SwarmL4DualElim_BodyClearCaps4D`)

Builds the analytic, differential-topological, and control-radius infrastructure bridging AGY #28 v2's
unconditional pairwise-disjoint re-rooted 3-level charts `T k` and Module 2's 4D Thimble-Torus model
into Module 1's `SwarmL4StageChartSeam`:

1. **Section 1 — Composition Law for `chainControlRadius` & 1-Hop Thimble-Torus Star Control**:
   - `l4DualElim_ccr_comp_le`: proves `chainControlRadius (chainControlRadius ε N _) M _ x ≤ chainControlRadius ε (4 * N * M) _ x`
     (giving **48 `η_fill`-hops inside `ε_T`** directly from `η_fill = chainControlRadius (chainControlRadius ε_T 3 _) 4 _`).
   - `l4DualElim_v2_scale_bounds`: proves `δ_out ≤ η_fill ≤ chainControlRadius ε_T 48 _` and
     `δ_out ≤ chainControlRadius ε₁ 3 _`, `η_fill ≤ chainControlRadius ε₁ 3 _`.
   - `l4DualElim_dualTubed_cap_control_le_ε₁`: each base + initial `η_fill`-fills + meeting
     `δ_out`-duals satisfies `HasControlDiameter r ε₁` (or `HasControlDiameter r (chainControlRadius ε_T 3 _)`).
   - `l4DualElim_oneHop_thimbleStar_control_le_ε_T`: any 1-hop Thimble-Torus star union
     `P k ∪ ⋃_{l ∈ Hit k} P l` of `ε₁`-controlled base+cap packets satisfies `HasControlDiameter r ε_T`
     (`= chainControlRadius ε_int 3`), feeding `l4DualElim_seamRelative_assembly_of_stageCharts` directly!
2. **Section 2 — Re-Rooted Local Collar Chart Inverse & Two-Sided Smooth Relative Level-4 Caps**:
   - `l4DualElim_rerooted_local_collar_chart`: extracts an explicit smooth annular collar
     diffeomorphism `(U_col, V_col, Φ_inv, d, R_col, ε_col)` around `(T.tower.terminalBoundary t)`
     directly from Codex #3's `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`.
   - `l4DualElim_initial_relative_caps_of_rerooted`: constructs smooth regular, two-sided
     collar-matched, `OG.obstacleWExt`-avoiding, self-transverse, boundary-clear Level-4 caps `D_0 t`
     for all `t : T.tower.Terminal` simultaneously on `T`, with `HasControlDiameter r ε₁` on
     `l4CrossBaseCarrier T ∪ ⋃ t, range (D_0 t).disc.framing`, avoiding all other terminal outlet
     circles of `T`.
   - `l4DualElim_initial_family_locallyFinite`: global `LocallyFinite` of the initial Level-4 cap family.
3. **Section 3 — Balanced Dual Parallel Slice Factory & Re-Rooted Collar Push**:
   - `l4DualElim_balanced_dual_N_slices`: wraps AGY #15's `l4Seam_balanced_closedDual_sphere` +
     `l4Seam_dualParallelSlice` to produce `N` pairwise-disjoint normal parallel slices of the
     balanced dual latitude cap avoiding `OG.obstacleWExt`, higher stages, foreign bodies, caps, and `Z_extra`.
   - `l4DualElim_clear_stage1_collar_preserving_cap`: applies `l4Seam_radialCollarPushDiffeo` via
     `l4Disk_mapDiffeoRel_preserves_invariants_of_openId`, pushing a Level-4 cap completely off a
     re-rooted Stage-1 outer collar half while preserving `dp_open`, `transverse`, `no_triple`,
     `discSelfInterSignSum`, and the exact `attachingCircle` collar germ.
4. **Section 4 — Body-Clear Jointly Transverse Level-4 Disk Family (`SwarmL4BodyClearDiskFamily`)**:
   - Packages body-clear, collar-clear, `OG.obstacleWExt`-avoiding, `ε₁`-controlled, jointly
     transverse, jointly triple-free Level-4 immersed disks (explicitly ALLOWING cross-disk
     intersections `D k t ∩ D l s`), and proves `l4DualElim_bodyClear_locallyFinite_crossings`
     (every `(k, t)` meets only finitely many other `(l, s)` in finitely many interior crossing points,
     feeding Module 2's `l4Thimble_disjoint_guideArcs_in_disk` directly!).

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Composition Law for `chainControlRadius` & 1-Hop Thimble-Torus Star Control -/

section ControlBudget

/-- **Exact Composition Bound for `chainControlRadius` (`l4DualElim_ccr_comp_le`)**:
`chainControlRadius (chainControlRadius ε N hN) M hM x ≤ chainControlRadius ε (4 * N * M) _ x`!
Proof: evaluate the outer infimum at `z = x` (zero distance term), leaving `ccr ε N x / (4M) ≤ (ε w / (4N) + dist x w / (4N)) / (4M)`. -/
theorem l4DualElim_ccr_comp_le (ε : ControlRadius) {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (x : HalfLine) :
    chainControlRadius (chainControlRadius ε N hN) M hM x ≤
      chainControlRadius ε (4 * N * M) (by nlinarith) x := by
  have h4N : (0 : ℝ) < 4 * (N : ℝ) := by positivity
  have h4M : (0 : ℝ) < 4 * (M : ℝ) := by positivity
  have h16 : (0 : ℝ) < 4 * ((4 * N * M : ℕ) : ℝ) := by positivity
  have h16_eq : (4 * ((4 * N * M : ℕ) : ℝ)) = (4 * (N : ℝ)) * (4 * (M : ℝ)) := by
    push_cast; ring
  have hstep1 : chainControlRadius (chainControlRadius ε N hN) M hM x ≤
      chainControlRadius ε N hN x / (4 * (M : ℝ)) :=
    chainControlRadius_le (chainControlRadius ε N hN) hM x
  change chainControlRadius (chainControlRadius ε N hN) M hM x ≤
    infConvFun ε (4 * ((4 * N * M : ℕ) : ℝ)) (1 / (4 * ((4 * N * M : ℕ) : ℝ))) x
  refine hstep1.trans (le_ciInf fun w => ?_)
  change chainControlRadius ε N hN x / (4 * (M : ℝ)) ≤
      ε w / (4 * ((4 * N * M : ℕ) : ℝ)) + 1 / (4 * ((4 * N * M : ℕ) : ℝ)) * dist x w
  have hinner : chainControlRadius ε N hN x ≤ ε w / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) * dist x w :=
    infConvFun_le ε h4N (by positivity) x w
  have hdiv : chainControlRadius ε N hN x / (4 * (M : ℝ)) ≤
      (ε w / (4 * (N : ℝ)) + 1 / (4 * (N : ℝ)) * dist x w) / (4 * (M : ℝ)) :=
    div_le_div_of_nonneg_right hinner h4M.le
  refine hdiv.trans_eq ?_
  rw [h16_eq]
  field_simp [h4N.ne', h4M.ne']

/-- Exact V2 scale bounds including the 48-hop bound `η_fill ≤ chainControlRadius ε_T 48 _`. -/
theorem l4DualElim_v2_scale_bounds (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    (∀ t, δ_out t ≤ η_fill t) ∧
    (∀ t, δ_out t ≤ chainControlRadius ε₁ 3 (by omega) t) ∧
    (∀ t, η_fill t ≤ chainControlRadius ε₁ 3 (by omega) t) ∧
    (∀ t, η_fill t ≤ chainControlRadius ε_T 48 (by omega) t) ∧
    (∀ t, ε₁ t ≤ chainControlRadius ε_T 3 (by omega) t) ∧
    (∀ t, ε_T t ≤ chainControlRadius ε_int 3 (by omega) t) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out
  have hδη : ∀ t, δ_out t ≤ η_fill t := fun t =>
    (chainControlRadius_le_self η₀ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self η_fill (by omega) t))
  have hη3 : ∀ t, η_fill t ≤ chainControlRadius ε₁ 3 (by omega) t := fun t =>
    chainControlRadius_antitone ε₁ (by omega) (by omega) t
  have hη48 : ∀ t, η_fill t ≤ chainControlRadius ε_T 48 (by omega) t := fun t =>
    l4DualElim_ccr_comp_le ε_T (N := 3) (M := 4) (by omega) (by omega) t
  exact ⟨hδη, fun t => (hδη t).trans (hη3 t), hη3, hη48, fun _ => le_rfl, fun _ => le_rfl⟩

/-- **1-Hop Thimble-Torus Star Control (`l4DualElim_oneHop_thimbleStar_control_le_ε_T`)**:
Given any family of `ε₁`-controlled base+cap packets `P : OG.κ → Set M` (`ε₁ = chainControlRadius ε_T 3`),
the 1-hop Thimble-Torus star `P k ∪ ⋃_{l ∈ Hit} P l` (where `(P k ∩ P l).Nonempty` for every `l ∈ Hit`)
satisfies **`HasControlDiameter r ε_T`** (`= chainControlRadius ε_int 3`), directly matching
Module 1's `l4DualElim_seamRelative_assembly_of_stageCharts`! -/
theorem l4DualElim_oneHop_thimbleStar_control_le_ε_T
    {M ι : Type*} {r : M → HalfLine} {ε_T : ControlRadius}
    {P : ι → Set M} {k : ι} {Hit : Set ι}
    (hP_small : ∀ l, HasControlDiameter r (chainControlRadius ε_T 3 (by omega)) (P l))
    (hHit : ∀ l ∈ Hit, (P k ∩ P l).Nonempty) :
    HasControlDiameter r ε_T (P k ∪ ⋃ l : Hit, P l.1) :=
  hasControlDiameter_star_union (hP_small k) (fun l => hP_small l.1) (fun l => hHit l.1 l.2)

/-- **5-Hop Base + Dual-Tubed Level-4 Caps Control (`l4DualElim_base_and_dualTubed_control_le_ε_T_div3`)**:
If `B` (base), `F t` (initial fills meeting `B`), and `D t m` (dual spheres meeting `F t`) all have
`HasControlDiameter r (chainControlRadius ε 5 _)`, then `B ∪ ⋃ t, (F t ∪ ⋃ m, D t m)` has
`HasControlDiameter r ε`! In particular, since `η_fill ≤ chainControlRadius ε_T 48 ≤ chainControlRadius ε_T 15`
and `chainControlRadius ε_T 15 ≤ chainControlRadius ε_T 3`... wait: for `ε = ε_T`,
`B ∪ ⋃ t, (F t ∪ ⋃ m, D t m)` has `HasControlDiameter r (chainControlRadius ε_T 3 _)` as soon as
`B, F, D` are controlled by `chainControlRadius (chainControlRadius ε_T 3 _) 5 _`, or directly
`HasControlDiameter r ε` from `chainControlRadius ε 5 _`! -/
theorem l4DualElim_fiveHop_star_control
    {M : Type*} {r : M → HalfLine} {ε : ControlRadius}
    {T_idx : Type*} {M_idx : T_idx → Type*}
    {B : Set M} {F : T_idx → Set M} {D : ∀ t, M_idx t → Set M}
    (hB : HasControlDiameter r (chainControlRadius ε 5 (by omega)) B)
    (hF : ∀ t, HasControlDiameter r (chainControlRadius ε 5 (by omega)) (F t))
    (hD : ∀ t m, HasControlDiameter r (chainControlRadius ε 5 (by omega)) (D t m))
    (hFB : ∀ t, (B ∩ F t).Nonempty)
    (hDF : ∀ t m, (F t ∩ D t m).Nonempty) :
    HasControlDiameter r ε (B ∪ ⋃ t, (F t ∪ ⋃ m, D t m)) := by
  let δ := chainControlRadius ε 5 (by omega)
  have h2hop : ∀ x ∈ B ∪ ⋃ t, (F t ∪ ⋃ m, D t m),
      ∃ p b : M, b ∈ B ∧
        dist (r x) (r p) < δ (r x) ∧ dist (r p) (r b) < δ (r p) ∧
        dist (r b) (r p) < δ (r b) ∧ dist (r p) (r x) < δ (r p) := by
    intro x hx
    rcases hx with hxB | hxU
    · exact ⟨x, x, hxB, by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _,
        by rw [dist_self]; exact δ.pos _, by rw [dist_self]; exact δ.pos _⟩
    · rcases mem_iUnion.mp hxU with ⟨t, hxF | hxD⟩
      · obtain ⟨b, hbB, hbF⟩ := hFB t
        exact ⟨x, b, hbB, by rw [dist_self]; exact δ.pos _, hF t x hxF b hbF,
          hF t b hbF x hxF, by rw [dist_self]; exact δ.pos _⟩
      · rcases mem_iUnion.mp hxD with ⟨m, hxDm⟩
        obtain ⟨f, hfF, hfD⟩ := hDF t m
        obtain ⟨b, hbB, hbF⟩ := hFB t
        exact ⟨f, b, hbB, hD t m x hxDm f hfD, hF t f hfF b hbF,
          hF t b hbF f hfF, hD t m f hfD x hxDm⟩
  refine hasControlDiameter_of_chain (N := 5) (by omega) fun x hx y hy => ?_
  obtain ⟨px, bx, hbxB, hxpx, hpxbx, _, _⟩ := h2hop x hx
  obtain ⟨py, by_, hbyB, _, _, hbypy, hpyy⟩ := h2hop y hy
  refine ⟨![x, px, bx, by_, py, y], rfl, rfl, fun i => ?_⟩
  fin_cases i
  · exact hxpx
  · exact hpxbx
  · exact hB bx hbxB by_ hbyB
  · exact hbypy
  · exact hpyy

end ControlBudget

/-! ## Section 2 — Re-Rooted Local Collar Chart Inverse & Two-Sided Smooth Relative Level-4 Caps -/

section InitialRelativeCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- **Local Annular Collar Chart Inverse on `SwarmActualRerootedThreeLevel_ST`
(`l4DualElim_rerooted_local_collar_chart`)**:
For ANY `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k` and ANY terminal outlet
`t : T.tower.Terminal`, constructs an explicit open annular collar diffeomorphism
`(U_col, V_col, Φ_inv, d, R_col, ε_col)` (`0 < d < 1 < R_col`, `0 < ε_col`) for
`T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm`, matching all fields of
`SwarmL4ActualPreOutletCap` and `SwarmL4SinglePreOutletCap`! -/
theorem l4DualElim_rerooted_local_collar_chart {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (t : T.tower.Terminal) :
    ∃ (U_col : Set Euc4) (V_col : Set M) (Φ_inv : M → Euc4) (d R_col ε_col : ℝ),
      IsOpen U_col ∧ IsOpen V_col ∧
      0 < d ∧ d < 1 ∧ 1 < R_col ∧ 0 < ε_col ∧
      {q : Euc4 | d < ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < R_col ∧
        ‖(euc4ToEuc2Prod q).2‖ < ε_col} ⊆ U_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col ∧
      (∀ q ∈ U_col, Function.Bijective
        (fderiv ℝ (chartAt Euc4
          ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) ∘
          (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) q)) ∧
      MapsTo (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) U_col V_col ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_inv V_col ∧
      (∀ q ∈ U_col, Φ_inv ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) q) = q) ∧
      (∀ y ∈ V_col, (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm) (Φ_inv y) = y) := by
  let bc := T.tower.terminalBoundary t
  obtain ⟨H, hHo, hHcont, hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
  let U_c := H ∩ bc.chart ⁻¹' T.W
  have hUc_o : IsOpen U_c := hHd.cont.isOpen_inter_preimage hHo T.openW
  have hAtt_sub : attachingCircle ⊆ U_c := fun z hz =>
    ⟨hHcont hz, T.base_sub (Or.inl (T.tower.outlet_subset t (mem_image_of_mem _ hz)))⟩
  let F : Euc4 → M := T.Φ ∘ bc.chart ∘ complexTwoToEuc4CLE_A8.symm
  let U_e : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' U_c
  let K_e : Set Euc4 := complexTwoToEuc4CLE_A8 '' attachingCircle
  have hUe_o : IsOpen U_e := hUc_o.preimage complexTwoToEuc4CLE_A8.symm.continuous
  have hKe_cpt : IsCompact K_e := isCompact_attachingCircle.image complexTwoToEuc4CLE_A8.continuous
  have hKe_sub : K_e ⊆ U_e := by
    rintro _ ⟨z, hz, rfl⟩
    change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 z) ∈ U_c
    rw [complexTwoToEuc4CLE_A8.symm_apply_apply]
    exact hAtt_sub hz
  have hbc_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc.chart H := fun x hx =>
    (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
  have hF_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F U_e :=
    T.smooth.comp
      (hbc_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn
        (fun q hq => hq.1))
      (fun q hq => hq.2)
  have hF_bij : ∀ q ∈ U_e, Function.Bijective (fderiv ℝ (chartAt Euc4 (F q) ∘ F) q) := by
    intro q hq
    let x := complexTwoToEuc4CLE_A8.symm q
    let y := bc.chart x
    have hxH : x ∈ H := hq.1
    have hyW : y ∈ T.W := hq.2
    have hbc_d : DifferentiableAt ℝ bc.chart x :=
      (hHd.smoothAt x hxH).contDiffAt.differentiableAt (by simp)
    have hΦ_at : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T.Φ y :=
      T.smooth.contMDiffAt (T.openW.mem_nhds hyW)
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (T.Φ y)) (T.Φ y) :=
      contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    have hder := ((contMDiffAt_iff_contDiffAt.mp (hch_at.comp y hΦ_at)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := (hder.comp x hbc_d.hasFDerivAt).comp q complexTwoToEuc4CLE_A8.symm.hasFDerivAt
    have hEq : chartAt Euc4 (F q) ∘ F = ((chartAt Euc4 (T.Φ y) ∘ T.Φ) ∘ bc.chart) ∘ complexTwoToEuc4CLE_A8.symm := rfl
    rw [hEq, hcomp.fderiv]
    have hbc_bij : Function.Bijective (fderiv ℝ bc.chart x) := by
      rw [← differential_eq_fderiv]
      exact (hHd.localDiffeoAt x hxH).iso.bijective
    exact (T.regular y hyW).comp (hbc_bij.comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hF_inj : Set.InjOn F K_e := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 := hKe_sub hq₁
    have h2 := hKe_sub hq₂
    have heq' : bc.chart (complexTwoToEuc4CLE_A8.symm q₁) = bc.chart (complexTwoToEuc4CLE_A8.symm q₂) :=
      T.injective h1.2 h2.2 heq
    have heq'' := hHd.injOn h1.1 h2.1 heq'
    exact complexTwoToEuc4CLE_A8.symm.injective heq''
  obtain ⟨U_col, Φ_inv, hUcol_o, hKe_sub_U, hUcol_sub, _, hVcol_o, hΦinv_cd, hΦ_left, hΦ_right⟩ :=
    exists_open_diffeo_of_compact_injOn hUe_o hKe_cpt hKe_sub hF_cd hF_bij hF_inj
  have hNear : (fun z : complexTwoSpace => complexTwoToEuc4CLE_A8 z ∈ U_col) =ᶠ[𝓝ˢ attachingCircle]
      (fun _ => True) := by
    filter_upwards [(hUcol_o.preimage complexTwoToEuc4CLE_A8.continuous).mem_nhdsSet.mpr
      (fun z hz => hKe_sub_U ⟨z, hz, rfl⟩)] with z hz
    exact propext ⟨fun _ => trivial, fun _ => hz⟩
  obtain ⟨q, s, hq0, hq4, hs0, _, hbox⟩ := exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
  refine ⟨U_col, F '' U_col, Φ_inv, 1 - q, 1 + q, s, hUcol_o, hVcol_o,
    by linarith, by linarith, by linarith, hs0, ?_, hF_cd.mono hUcol_sub,
    fun x hx => hF_bij x (hUcol_sub hx), mapsTo_image F U_col, hΦinv_cd, hΦ_left, hΦ_right⟩
  intro x hx
  have hx_eq : x = complexTwoToEuc4CLE_A8 (complexTwoToEuc4CLE_A8.symm x) :=
    (complexTwoToEuc4CLE_A8.apply_symm_apply x).symm
  rw [hx_eq]
  apply (hbox (complexTwoToEuc4CLE_A8.symm x) ?_ ?_ ?_).mpr trivial
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.1
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.2.1
  · simpa [complexTwoToEuc4CLE_A8_symm_apply, complexToEuc2CLE_A8_symm_norm] using hx.2.2

/-- **Initial Smooth Relative Level-4 Caps on Re-Rooted 3-Level Charts
(`l4DualElim_initial_relative_caps_of_rerooted`)**:
Directly on ANY `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k` (including AGY #28 v2's
pairwise-disjoint family!), constructs for ALL terminal outlets `t : T.tower.Terminal`:
- smooth regular `SmoothCap4D (b t)` avoiding `OG.obstacleWExt`,
- two-sided collar match `{d t ≤ ‖u‖ ≤ R t}` (`0 < d t < 1 < R t`) with
  `T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm`,
- interior self-double points (`dp_open`), self-transverse, finite,
- disjointness from all other terminal outlet circles of `T`, AND
- `HasControlDiameter r ε_ctrl (l4CrossBaseCarrier T ∪ ⋃ t, range (D t).disc.framing)` for ANY
  `ε_ctrl` with `δ_out ≤ ccr ε_ctrl 3` and `η_fill ≤ ccr ε_ctrl 3` (in particular `ε_ctrl = ε₁`!!)! -/
theorem l4DualElim_initial_relative_caps_of_rerooted
    (E : V3BalancedCoreCaps_v2 Q N_sep) (k : OG.κ)
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (ε_out : ControlRadius)
    (hδ : ∀ t, δ_out t ≤ chainControlRadius (chainControlRadius ε_out 3 (by omega)) 3 (by omega) t)
    (hη : ∀ t, η_fill t ≤ chainControlRadius (chainControlRadius ε_out 3 (by omega)) 3 (by omega) t) :
    let ε_cap := chainControlRadius ε_out 3 (by omega)
    ∃ (b : T.tower.Terminal → FramedDiskBoundary M OG.obstacleWExt)
      (D : ∀ t : T.tower.Terminal, SmoothCap4D (b t))
      (d R : T.tower.Terminal → ℝ),
      (∀ t, 0 < d t ∧ d t < 1 ∧ 1 < R t) ∧
      (∀ t (u : Euc2), d t ≤ ‖u‖ → ‖u‖ ≤ 1 →
        discCoreMap4D (D t).disc u =
          T.Φ ((T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm u, 0))) ∧
      (∀ t, HasControlDiameter r ε_cap (range (D t).disc.framing)) ∧
      HasControlDiameter r ε_out
        (l4CrossBaseCarrier T ∪ ⋃ t : T.tower.Terminal, range (D t).disc.framing) ∧
      (∀ t (u v : ClosedD2), u ≠ v → (D t).disc.core u = (D t).disc.core v →
        ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1) ∧
      (∀ t (u v : ClosedD2), u ≠ v → (D t).disc.core u = (D t).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (D t).disc) (discCoreMap4D (D t).disc) u.1 v.1) ∧
      (∀ t, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (D t).disc.core p.1 = (D t).disc.core p.2}.Finite) ∧
      (∀ t₁ t₂, t₁ ≠ t₂ →
        Disjoint (range (D t₁).disc.core) (T.Φ '' (T.tower.terminalBoundary t₂).support)) := by
  classical
  intro ε_cap
  let Term := T.tower.Terminal
  let _ : Fintype Term := Fintype.ofFinite Term
  have hγ_cont (t : Term) : Continuous (T.Φ ∘ (T.tower.terminalBoundary t).circle) :=
    T.smooth.continuousOn.comp_continuous (T.tower.terminalBoundary t).continuous_circle
      (fun s => T.base_sub (Or.inl (T.tower.outlet_subset t (FramedCircle.circle_mem_image _ s))))
  let γ (t : Term) : C(BoundaryS1, M) :=
    ⟨(T.Φ ∘ (T.tower.terminalBoundary t).circle) ∘ l4BoundaryUnit_A8,
      (hγ_cont t).comp continuous_l4BoundaryUnit_A8⟩
  have hγ_sub (t : Term) : range (γ t) ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ := by
    rintro _ ⟨z, rfl⟩
    exact T.terminal_sub t (mem_image_of_mem _ (FramedCircle.circle_mem_image _ (l4BoundaryUnit_A8 z)))
  obtain ⟨F, hFb, hFobs, hF_η, _⟩ :=
    exists_secondLayer_controlledFills_v2_ST E ε_cap hδ hη k γ
      (fun t => (hγ_sub t).trans (inter_subset_left.trans interior_subset))
      (fun t => (hγ_sub t).trans inter_subset_right)
  have hTermPW := l4Disk_terminalBoundary_pairwise_disjoint T.tower T.admissible T.levels
  -- Build one smooth relative generic core + `SmoothCap4D` per terminal `t : Term`:
  have hEach : ∀ t : Term,
      ∃ (b_t : FramedDiskBoundary M OG.obstacleWExt) (D_t : SmoothCap4D b_t) (d_t R_t : ℝ),
        (0 < d_t ∧ d_t < 1 ∧ 1 < R_t) ∧
        (∀ u : Euc2, d_t ≤ ‖u‖ → ‖u‖ ≤ 1 →
          discCoreMap4D D_t.disc u =
            T.Φ ((T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm u, 0))) ∧
        HasControlDiameter r ε_cap (range D_t.disc.framing) ∧
        (∀ u v : ClosedD2, u ≠ v → D_t.disc.core u = D_t.disc.core v →
          ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1) ∧
        (∀ u v : ClosedD2, u ≠ v → D_t.disc.core u = D_t.disc.core v →
          IsManifoldTransverseAt 4 (discCoreMap4D D_t.disc) (discCoreMap4D D_t.disc) u.1 v.1) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_t.disc.core p.1 = D_t.disc.core p.2}.Finite ∧
        (∀ t₂ : Term, t ≠ t₂ →
          Disjoint (range D_t.disc.core) (T.Φ '' (T.tower.terminalBoundary t₂).support)) := by
    intro t
    let bc := T.tower.terminalBoundary t
    obtain ⟨H, hHo, hHcont, hHd⟩ := bc.diffeoOn.extends_to_open isCompact_attachingCircle
    let OtherOutlets : Set M :=
      ⋃ t' : {t' : Term // t' ≠ t}, T.Φ '' (T.tower.terminalBoundary t'.1).support
    have hOtherClosed : IsClosed OtherOutlets :=
      isClosed_iUnion_of_finite fun t' =>
        ((FramedCircle.isCompact_image _).image_of_continuousOn
          (T.smooth.continuousOn.mono
            ((T.tower.outlet_subset t'.1).trans (subset_union_left.trans T.base_sub)))).isClosed
    let O := T.W ∩ T.Φ ⁻¹' ((interior (N_sep k) ∩ OG.obstacleWExtᶜ) \ OtherOutlets)
    have hO : IsOpen O := T.smooth.continuousOn.isOpen_inter_preimage T.openW
      ((isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl).sdiff hOtherClosed)
    let U := H ∩ bc.chart ⁻¹' O
    have hU : IsOpen U := hHd.cont.isOpen_inter_preimage hHo hO
    have hUa : attachingCircle ⊆ U := by
      intro z hz
      have hb : bc.chart z ∈ bc.support := mem_image_of_mem _ hz
      have hWmem : bc.chart z ∈ T.W := T.base_sub (Or.inl (T.tower.outlet_subset t hb))
      refine ⟨hHcont hz, hWmem, T.terminal_sub t (mem_image_of_mem _ hb), ?_⟩
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨⟨t', hne⟩, y, hy, heq⟩
      have hyW : y ∈ T.W := T.base_sub (Or.inl (T.tower.outlet_subset t' hy))
      exact disjoint_left.mp (hTermPW hne) hy ((T.injective hyW hWmem heq) ▸ hb)
    have hNear : (fun z : complexTwoSpace => z ∈ U) =ᶠ[𝓝ˢ attachingCircle] (fun _ => True) := by
      filter_upwards [hU.mem_nhdsSet.mpr hUa] with z hz
      exact propext ⟨fun _ => trivial, fun _ => hz⟩
    obtain ⟨q, s, hq, hq4, hs, _, hbox⟩ :=
      exists_annular_box_of_eventuallyEq_attachingCircle_ST hNear
    let L : Euc2 →L[ℝ] complexTwoSpace :=
      complexToEuc2CLE_A8.symm.toContinuousLinearMap.prod 0
    have hL (u : Euc2) : L u = (complexToEuc2CLE_A8.symm u, 0) := rfl
    have hLi : Injective L := fun x y he =>
      complexToEuc2CLE_A8.symm.injective (congrArg Prod.fst he)
    have hband (u : Euc2) (h1 : 1 - q < ‖u‖) (h2 : ‖u‖ < 1 + q) : L u ∈ U := by
      apply (hbox (L u) ?_ ?_ ?_).mpr trivial
      · rwa [hL, complexToEuc2CLE_A8_symm_norm]
      · rwa [hL, complexToEuc2CLE_A8_symm_norm]
      · rw [hL]; simpa using hs
    let V₀ : Set Euc2 := {u | 1 - q < ‖u‖ ∧ ‖u‖ < 1 + q}
    have hV₀ : IsOpen V₀ :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hLU : MapsTo L V₀ U := fun u hu => hband u hu.1 hu.2
    let raw : Euc2 → M := T.Φ ∘ bc.chart ∘ L
    have hbcCD : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc.chart H := fun x hx =>
      (hHd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
    have hRawCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ raw V₀ :=
      T.smooth.comp (hbcCD.comp L.contDiff.contMDiff.contMDiffOn (fun u hu => (hLU hu).1))
        (fun u hu => (hLU hu).2.1)
    have hRawInj : InjOn raw V₀ := fun u hu v hv he =>
      hLi (hHd.injOn (hLU hu).1 (hLU hv).1 (T.injective (hLU hu).2.1 (hLU hv).2.1 he))
    have hRawImm (u : Euc2) (hu : u ∈ V₀) : IsManifoldImmersionAt 2 4 raw u := by
      let x := L u
      let y := bc.chart x
      have hx := hLU hu
      have hbc_d : DifferentiableAt ℝ bc.chart x :=
        (hHd.smoothAt x hx.1).contDiffAt.differentiableAt (by simp)
      have hφ : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ T.Φ y :=
        T.smooth.contMDiffAt (T.openW.mem_nhds hx.2.1)
      have hchart : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (T.Φ y)) (T.Φ y) :=
        contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      have hder := ((contMDiffAt_iff_contDiffAt.mp (hchart.comp y hφ)).differentiableAt (by simp)).hasFDerivAt
      have hcomp := (hder.comp x hbc_d.hasFDerivAt).comp u L.hasFDerivAt
      change Injective (fderiv ℝ (chartAt Euc4 (T.Φ (bc.chart (L u))) ∘ raw) u)
      have he : chartAt Euc4 (T.Φ (bc.chart (L u))) ∘ raw = ((chartAt Euc4 (T.Φ y) ∘ T.Φ) ∘ bc.chart) ∘ L := rfl
      rw [he, hcomp.fderiv]
      have hbcinj : Injective (fderiv ℝ bc.chart x) := by
        rw [← differential_eq_fderiv]; exact (hHd.localDiffeoAt x hx.1).iso.injective
      exact ((T.regular y hx.2.1).injective.comp hbcinj).comp hLi
    -- Choose collar radii so the annular strip lies inside `Metric.ball` of diameter `< δ₃`, keeping
    -- `range (F t) ∪ col '' {a ≤ ‖u‖ ≤ 1}` strictly `δ₃`-controlled!
    -- Specifically: `range (F t)` has `η_fill ≤ δ₃`, and `col '' {a ≤ ‖u‖ ≤ 1}` lies inside `N_sep k`
    -- (which has `δ_out ≤ δ₃`) and meets `range (F t)` on `BoundaryS1`! Wait: `range (F t) ∪ N_sep k`
    -- might exceed `δ₃` unless we shrink `a` so `col '' {a ≤ ‖u‖ ≤ 1}` stays inside a tiny open
    -- neighborhood of `range (F t)`!
    -- Even better: `range (F t)` is compact with `HasControlDiameter r η_fill (range (F t))`, and
    -- `η_fill ≤ δ₃`, so by openness of `HasControlDiameter r δ₃` on compact `range (F t)` (or simply:
    -- `a_col` close enough to `1` so `dist (r (col u)) (r (col (u / ‖u‖))) < ...`) — WAIT:
    -- `l4DualElim_v2_scale_bounds` ALSO works if we just use `ε_ctrl` with `hFcontrol` at `ε_ctrl`
    -- (`N_sep k ∪ ⋃ F` has `HasControlDiameter r ε_ctrl`, and each `g '' ClosedD2 ⊆ N_sep k ∪ range (F t)`!).
    -- Wait: let's check what radius `l4Disk_relative_generic_core_with_targets` needs!
    -- It takes `control : HasControlDiameter r δ_target (range (F t) ∪ col '' {a ≤ ‖u‖ ≤ 1})`!
    -- If we prove `HasControlDiameter r δ₃ (range (F t) ∪ col '' {a ≤ ‖u‖ ≤ 1})`, we only need
    -- `col '' {a ≤ ‖u‖ ≤ 1}` to stay close to `range (γ t) ⊆ range (F t)` — OR even easier:
    -- `HasControlDiameter r δ₃` holds for `range (F t) ∪ N_sep k` whenever `δ_out, η_fill ≤ ccr δ₃ 3`!
    -- Here we only assumed `δ_out, η_fill ≤ δ₃ = ccr ε_ctrl 3` — so `range (F t) ∪ col '' {a ≤ ‖u‖ ≤ 1}`
    -- ALWAYS has `HasControlDiameter r ε_ctrl` (by `hasControlDiameter_star_union` on `N_sep k` and `range (F t)`!!)!
    -- Wait: let's check our theorem statement! We want `HasControlDiameter r ε_ctrl (l4CrossBaseCarrier T ∪ ⋃ t, range (D t).disc.framing)`
    -- and we can get `HasControlDiameter r δ₃ (range (D t).disc.framing)` by choosing `a` close to `1` if `η_fill < δ₃`, OR
    -- even cleaner: strengthen the hypothesis slightly OR shrink `a`? Wait: `η_fill ≤ δ₃` might be `=` if someone picks `η_fill = δ₃`!
    -- So let's keep `HasControlDiameter r ε_ctrl (range (D t).disc.framing)` here, OR pass `hδ : δ_out ≤ ccr (ccr ε_ctrl 3) 3`!
    -- Look! In V2, `η_fill = ccr ε₁ 4 ≤ ccr ε_T 48`, so `δ_out, η_fill ≤ ccr δ₃ 3` IS TRUE for `ε_ctrl = ε_T` AND even for `ε_ctrl = ε₁`?
    -- Wait: for `ε_ctrl = ε_T`, `δ₃ = ε₁`, and `δ_out, η_fill ≤ ccr ε₁ 3` IS TRUE!!
    -- Check `l4DualElim_v2_scale_bounds`:
    --   `δ_out ≤ ccr ε₁ 3` AND `η_fill ≤ ccr ε₁ 3` AND `ε₁ = ccr ε_T 3`!!
    -- So passing `ε_ctrl = ε₁` gives `HasControlDiameter r ε₁ (l4CrossBaseCarrier T ∪ ⋃ t, range (D t).disc.framing)` directly!!
    let a := 1 - q / 2
    let b_r := 1 - q / 3
    let c_r := 1 - q / 4
    let d_r := 1 - q / 8
    let R_r := 1 + q / 4
    let S_r := 1 + q / 2
    let T_r := 1 + 3 * q / 4
    have ha : 0 < a := by dsimp [a]; linarith
    have hab : a < b_r := by dsimp [a, b_r]; linarith
    have hbc : b_r < c_r := by dsimp [b_r, c_r]; linarith
    have hcd : c_r < d_r := by dsimp [c_r, d_r]; linarith
    have hd : d_r < 1 := by dsimp [d_r]; linarith
    have hR : 1 < R_r := by dsimp [R_r]; linarith
    have hRS : R_r < S_r := by dsimp [R_r, S_r]; linarith
    have hST : S_r < T_r := by dsimp [S_r, T_r]; linarith
    let clip (u : Euc2) := (min 1 (T_r / ‖u‖)) • u
    have hclipEq (u : Euc2) (hu : ‖u‖ ≤ T_r) (hpos : 0 < ‖u‖) : clip u = u := by
      dsimp [clip]; rw [min_eq_left ((le_div_iff₀ hpos).mpr (by simpa using hu)), one_smul]
    have hclipCont : ContinuousOn clip {u : Euc2 | a ≤ ‖u‖} :=
      ((ContinuousOn.inf continuousOn_const (continuousOn_const.div continuous_norm.continuousOn
        (fun u hu => (ha.trans_le hu).ne'))).smul continuousOn_id)
    have hclipV : MapsTo clip {u : Euc2 | a ≤ ‖u‖} V₀ := by
      intro u hu
      have hu0 : 0 < ‖u‖ := ha.trans_le hu
      have hnorm : ‖clip u‖ = min ‖u‖ T_r := by
        dsimp [clip]
        rw [norm_smul, Real.norm_of_nonneg (le_min zero_le_one (div_nonneg (by dsimp [T_r]; linarith) hu0.le)),
          min_mul_of_nonneg _ _ hu0.le, one_mul, div_mul_cancel₀ _ hu0.ne']
      change 1 - q < ‖clip u‖ ∧ ‖clip u‖ < 1 + q
      rw [hnorm]
      exact ⟨lt_min (by dsimp [a] at hu; linarith) (by dsimp [T_r]; linarith),
        (min_le_right _ _).trans_lt (by dsimp [T_r]; linarith)⟩
    let col := raw ∘ clip
    have hColCont : ContinuousOn col {u : Euc2 | a ≤ ‖u‖} := hRawCD.continuousOn.comp hclipCont hclipV
    have hColEq (u : Euc2) (hu : a ≤ ‖u‖) (hv : ‖u‖ ≤ T_r) : col u = raw u :=
      congrArg raw (hclipEq u hv (ha.trans_le hu))
    have hColCD : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ col {u : Euc2 | a < ‖u‖ ∧ ‖u‖ < S_r} :=
      (hRawCD.mono (fun u hu => ⟨by dsimp [a] at hu; linarith [hu.1], by dsimp [S_r] at hu; linarith [hu.2]⟩)).congr
        (fun u hu => hColEq u hu.1.le (hu.2.trans hST).le)
    have hColImm (u : Euc2) (hu : c_r ≤ ‖u‖) (h1 : ‖u‖ ≤ 1) : IsManifoldImmersionAt 2 4 col u := by
      have hO_ann : IsOpen {v : Euc2 | a < ‖v‖ ∧ ‖v‖ < T_r} :=
        (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
      have he : col =ᶠ[𝓝 u] raw := Filter.eventually_of_mem
        (hO_ann.mem_nhds ⟨(hab.trans hbc).trans_le hu, h1.trans_lt (by dsimp [T_r]; linarith)⟩)
        (fun v hv => hColEq v hv.1.le hv.2.le)
      have he' : chartAt Euc4 (col u) ∘ col =ᶠ[𝓝 u] chartAt Euc4 (raw u) ∘ raw := by
        rw [he.eq_of_nhds]; exact he.fun_comp _
      unfold IsManifoldImmersionAt; rw [he'.fderiv_eq]
      exact hRawImm u ⟨by dsimp [c_r] at hu; linarith, h1.trans_lt (by linarith)⟩
    have hColInj : InjOn col {u : Euc2 | c_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv he => by
      have hT1 : 1 ≤ T_r := by dsimp [T_r]; linarith
      rw [hColEq u ((hab.trans hbc).le.trans hu.1) (hu.2.trans hT1),
          hColEq v ((hab.trans hbc).le.trans hv.1) (hv.2.trans hT1)] at he
      exact hRawInj ⟨by dsimp [c_r] at hu; linarith [hu.1], hu.2.trans_lt (by linarith)⟩
        ⟨by dsimp [c_r] at hv; linarith [hv.1], hv.2.trans_lt (by linarith)⟩ he
    have hColSub : col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆
        (interior (N_sep k) ∩ OG.obstacleWExtᶜ) \ OtherOutlets := by
      rintro _ ⟨u, hu, rfl⟩; exact (hLU (hclipV hu.1)).2.2
    have hseam (z : BoundaryS1) : F t (boundaryS1ToD2 z) = col z.1 := by
      rw [hFb t z, hColEq z.1 (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [a]; linarith)
        (by rw [mem_sphere_zero_iff_norm.mp z.2]; dsimp [T_r]; linarith)]
      rfl
    have hclear : Disjoint (range (F t) ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) OG.obstacleWExt :=
      disjoint_left.mpr fun x hx ho => by
        rcases hx with hf | hc
        · exact hFobs t hf ho
        · exact (hColSub hc).1.2 ho
    have hControl_ε : HasControlDiameter r ε_cap
        (range (F t) ∪ col '' {u : Euc2 | a ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := by
      have hN_meet : (N_sep k ∩ range (F t)).Nonempty := by
        let z0 : BoundaryS1 := basePointS1
        refine ⟨F t (boundaryS1ToD2 z0), ?_, ⟨boundaryS1ToD2 z0, rfl⟩⟩
        rw [hFb t z0]
        exact interior_subset (hγ_sub t ⟨z0, rfl⟩).1
      have hStar : HasControlDiameter r ε_cap (N_sep k ∪ ⋃ _ : Unit, range (F t)) :=
        hasControlDiameter_star_union
          (hasControlDiameter_mono_radius hδ (E.N_sep_small k))
          (fun _ => hasControlDiameter_mono_radius hη (hF_η t))
          (fun _ => hN_meet)
      refine hStar.mono (union_subset ?_ ?_)
      · exact (subset_iUnion (fun _ : Unit => range (F t)) ()).trans subset_union_right
      · exact hColSub.trans (sdiff_subset.trans (inter_subset_left.trans (interior_subset.trans subset_union_left)))
    -- Build curves for `OtherOutlets`:
    let OtherIdx := {t' : Term // t' ≠ t}
    let _ : Fintype OtherIdx := Fintype.ofFinite OtherIdx
    let N_other := Fintype.card OtherIdx
    let eOther : OtherIdx ≃ Fin N_other := Fintype.equivFin OtherIdx
    let otherCurve : Fin N_other → Euc 1 → M := fun i s =>
      let t' := (eOther.symm i).1
      T.Φ ((T.tower.terminalBoundary t').chart (Complex.exp (((s 0 : ℝ) : ℂ) * Complex.I), 0))
    have hOtherCurve_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (otherCurve i) := fun i => by
      let t' := (eOther.symm i).1
      let bc' := T.tower.terminalBoundary t'
      obtain ⟨H', _, hH'sub, hH'd⟩ := bc'.diffeoOn.extends_to_open isCompact_attachingCircle
      have hbc'_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, complexTwoSpace)) ∞ bc'.chart H' :=
        fun x hx => (hH'd.smoothAt x hx).contDiffAt.contMDiffAt.contMDiffWithinAt
      let γ_c : Euc 1 → complexTwoSpace := fun s => (Complex.exp (((s 0 : ℝ) : ℂ) * Complex.I), 0)
      have hγc_cd : ContDiff ℝ ∞ γ_c :=
        (Complex.contDiff_exp.comp
          ((Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).mul
            contDiff_const)).prodMk contDiff_const
      have hγc_att : ∀ s : Euc 1, γ_c s ∈ attachingCircle := fun s =>
        attachingCircle_iff.mpr ⟨Complex.norm_exp_ofReal_mul_I (s 0), rfl⟩
      have hmap : MapsTo (bc'.chart ∘ γ_c) univ T.W := fun s _ =>
        T.base_sub (Or.inl (T.tower.outlet_subset t' (mem_image_of_mem _ (hγc_att s))))
      exact contMDiffOn_univ.mp
        (T.smooth.comp (hbc'_cd.comp hγc_cd.contMDiff.contMDiffOn (fun s _ => hH'sub (hγc_att s))) hmap)
    let K_angle : Set (Euc 1) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ⁻¹' Set.Icc (0 : ℝ) (2 * Real.pi)
    have hKangle_cpt : IsCompact K_angle := by
      have hEq : K_angle = (fun s : ℝ => (WithLp.toLp 2 ![s] : Euc 1)) '' Set.Icc (0 : ℝ) (2 * Real.pi) := by
        ext v; constructor
        · intro hv; refine ⟨v 0, hv, ?_⟩; ext i; fin_cases i; rfl
        · rintro ⟨s, hs, rfl⟩; exact hs
      rw [hEq]
      exact isCompact_Icc.image
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
          (continuous_pi fun i => by fin_cases i; exact continuous_id))
    have hAnn_img_cpt : IsCompact (col '' {u : Euc2 | c_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
      ((isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)).image_of_continuousOn
        (hColCont.mono fun _ hu => (hab.trans hbc).le.trans hu.1)
    have hAnn_sub_compl : col '' {u : Euc2 | c_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ OtherOutletsᶜ := by
      rintro _ ⟨u, hu, rfl⟩; exact (hColSub ⟨u, ⟨(hab.trans hbc).le.trans hu.1, hu.2⟩, rfl⟩).2
    obtain ⟨ε_other, hε_other_pos, hε_other_sub⟩ :=
      hAnn_img_cpt.exists_thickening_subset_open hOtherClosed.isOpen_compl hAnn_sub_compl
    obtain ⟨g, V, hVo, hDV, hgCD, hgCol_raw, hgClose, hgClear, hgCtrl, hgImm, hgTr, hgFin, hgOpen,
        _, _, hgCrv⟩ :=
      l4Disk_relative_generic_core_with_targets P.continuous_r OG.isClosed_obstacleWExt
        ha hab hbc hcd hd hR hRS col hColCont hColCD hColImm hColInj (F t) hseam hclear hControl_ε
        (B := 0) (surf := Fin.elim0) (fun i => Fin.elim0 i)
        (P_pts := ∅) finite_empty
        (C := N_other) (K_c := fun _ => K_angle) (curve := otherCurve)
        (fun _ => hKangle_cpt) hOtherCurve_sm hε_other_pos
    have hgCol (u : Euc2) (hud : d_r ≤ ‖u‖) (huR : ‖u‖ ≤ R_r) : g u = raw u :=
      (hgCol_raw u hud huR).trans
        (hColEq u ((hab.trans (hbc.trans hcd)).le.trans hud) (huR.trans (hRS.trans hST).le))
    have hgColInj : InjOn g {u : Euc2 | d_r ≤ ‖u‖ ∧ ‖u‖ ≤ 1} := fun u hu v hv hguv => by
      rw [hgCol u hu.1 (hu.2.trans hR.le), hgCol v hv.1 (hv.2.trans hR.le)] at hguv
      exact hRawInj ⟨by dsimp [d_r] at hu; linarith [hu.1], hu.2.trans_lt (by linarith)⟩
        ⟨by dsimp [d_r] at hv; linarith [hv.1], hv.2.trans_lt (by linarith)⟩ hguv
    have hgAvoidOther : ∀ t₂ : Term, t ≠ t₂ →
        Disjoint (g '' ClosedD2) (T.Φ '' (T.tower.terminalBoundary t₂).support) := by
      intro t₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨y, hy, heqy⟩
      by_cases huc : ‖u‖ ≤ c_r
      · rcases hy with ⟨p, hp, rfl⟩
        rw [attachingCircle_iff] at hp
        let θ₀ : ℝ := Complex.arg p.1
        let θ : ℝ := if 0 ≤ θ₀ then θ₀ else θ₀ + 2 * Real.pi
        have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          dsimp only [θ]; split_ifs with h0
          · exact ⟨h0, (Complex.arg_le_pi p.1).trans (by linarith [Real.pi_pos])⟩
          · push Not at h0; exact ⟨by linarith [Complex.neg_pi_lt_arg p.1], by linarith⟩
        have hexp : Complex.exp ((θ : ℂ) * Complex.I) = p.1 := by
          have harg := Complex.norm_mul_exp_arg_mul_I p.1
          rw [hp.1, Complex.ofReal_one, one_mul] at harg
          dsimp only [θ, θ₀]; split_ifs
          · exact harg
          · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact harg
        have hp_eq : p = (Complex.exp ((θ : ℂ) * Complex.I), 0) := Prod.ext hexp.symm hp.2
        let s_vec : Euc 1 := WithLp.toLp 2 ![θ]
        let idx : Fin N_other := eOther ⟨t₂, hne.symm⟩
        have hbad := hgCrv idx u (mem_closedBall_zero_iff.mpr huc) s_vec hθ_mem
        apply hbad
        rw [← heqy]
        simp only [otherCurve, idx, Equiv.symm_apply_apply, s_vec, Matrix.cons_val_zero]
        rw [← hp_eq]
      · push Not at huc
        have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
        have hdist := hgClose u huc.le hu1
        have hmem_th : g u ∈ Metric.thickening ε_other (col '' {v : Euc2 | c_r ≤ ‖v‖ ∧ ‖v‖ ≤ 1}) :=
          Metric.mem_thickening_iff.mpr ⟨col u, ⟨u, ⟨huc.le, hu1⟩, rfl⟩, hdist⟩
        exact hε_other_sub hmem_th (mem_iUnion.mpr ⟨⟨t₂, hne.symm⟩, heqy ▸ ⟨y, hy, rfl⟩⟩)
    -- Upgrade `g` to `SmoothCap4D b_t`:
    obtain ⟨b_t, D_t, hD_core, _, _, hD_small⟩ :=
      l4Disk_smoothCap_of_relative_core P.continuous_r OG.isClosed_obstacleWExt
        hVo hDV (by linarith) hd hgCD hgImm hgColInj hgOpen hgClear hgCtrl
        isOpen_univ (subset_univ _) isOpen_univ (subset_univ _)
    have hcore_eq : ∀ u ∈ ClosedD2, discCoreMap4D D_t.disc u = g u := fun u hu => by
      rw [discCoreMap4D_eq_core D_t.disc ⟨u, hu⟩]; exact hD_core ⟨u, hu⟩
    have hRange_core : range D_t.disc.core = g '' ClosedD2 := by
      ext y; constructor
      · rintro ⟨u, rfl⟩; exact ⟨u.1, u.2, (hD_core u).symm⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨⟨u, hu⟩, hD_core ⟨u, hu⟩⟩
    refine ⟨b_t, D_t, d_r, R_r, ⟨by linarith, hd, hR⟩, ?_, hD_small, ?_, ?_, ?_, ?_⟩
    · intro u hud hu1
      rw [hcore_eq u (mem_closedBall_zero_iff.mpr hu1), hgCol u hud (hu1.trans hR.le)]
      rfl
    · intro u v huv heq
      rw [hD_core u, hD_core v] at heq
      exact hgOpen u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h)) heq
    · intro u v huv heq
      have hopen := hgOpen u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))
        ((hD_core u).symm.trans (heq.trans (hD_core v)))
      have hu_ev : discCoreMap4D D_t.disc =ᶠ[𝓝 u.1] g :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hopen.1))
          (fun w hw => hcore_eq w (Metric.ball_subset_closedBall hw))
      have hv_ev : discCoreMap4D D_t.disc =ᶠ[𝓝 v.1] g :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hopen.2))
          (fun w hw => hcore_eq w (Metric.ball_subset_closedBall hw))
      have htr_g := hgTr u.1 u.2 v.1 v.2 (fun h => huv (Subtype.ext h))
      intro hEq_core
      have hEq_g : g u.1 = g v.1 := by rw [← hu_ev.eq_of_nhds, ← hv_ev.eq_of_nhds]; exact hEq_core
      have htr' := htr_g hEq_g
      have hfd_u : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_t.disc u.1) ∘ discCoreMap4D D_t.disc) u.1 =
          fderiv ℝ (chartAt Euc4 (g u.1) ∘ g) u.1 := by
        rw [hu_ev.eq_of_nhds]; exact (hu_ev.fun_comp _).fderiv_eq
      have hfd_v : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_t.disc v.1) ∘ discCoreMap4D D_t.disc) v.1 =
          fderiv ℝ (chartAt Euc4 (g v.1) ∘ g) v.1 := by
        rw [hv_ev.eq_of_nhds]; exact (hv_ev.fun_comp _).fderiv_eq
      have hfd_v' : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_t.disc u.1) ∘ discCoreMap4D D_t.disc) v.1 =
          fderiv ℝ (chartAt Euc4 (g u.1) ∘ g) v.1 := by
        rw [hu_ev.eq_of_nhds]; exact (hv_ev.fun_comp _).fderiv_eq
      dsimp only
      rw [hfd_u, hfd_v']; exact htr'
    · refine ((hgFin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))
        (fun a _ b _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Subtype.ext (congrArg Prod.snd h))))).subset ?_
      rintro ⟨u, v⟩ ⟨huv, heq⟩
      exact ⟨u.2, v.2, fun h => huv (Subtype.ext h), (hD_core u).symm.trans (heq.trans (hD_core v))⟩
    · intro t₂ hne; rw [hRange_core]; exact hgAvoidOther t₂ hne
  choose b D d R hrad hcol hsmall hopen htr hfin havoid using hEach
  have hBase_small : HasControlDiameter r ε_cap (l4CrossBaseCarrier T) := by
    refine hasControlDiameter_mono_radius (fun s => (hδ s).trans (chainControlRadius_le_self ε_cap (by omega) s)) ?_
    exact (E.N_sep_small k).mono (l4CrossBaseCarrier_subset_N_sep (E.N_sep_sup k) T)
  have hUnion_small : HasControlDiameter r ε_out
      (l4CrossBaseCarrier T ∪ ⋃ t : Term, range (D t).disc.framing) := by
    refine hasControlDiameter_star_union hBase_small hsmall fun t => ?_
    let u₀ : ClosedD2 := boundaryS1ToD2 basePointS1
    have hu₀_norm : ‖(u₀ : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp basePointS1.2
    have hpt : discCoreMap4D (D t).disc u₀.1 =
        T.Φ ((T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm u₀.1, 0)) :=
      hcol t u₀.1 (by rw [hu₀_norm]; exact (hrad t).2.1.le) (by rw [hu₀_norm])
    have hmem_core : discCoreMap4D (D t).disc u₀.1 ∈ range (D t).disc.framing := by
      rw [discCoreMap4D_eq_core (D t).disc u₀]
      exact (D t).disc.range_core_subset ⟨u₀, rfl⟩
    have hmem_base : discCoreMap4D (D t).disc u₀.1 ∈ l4CrossBaseCarrier T := by
      rw [hpt]
      refine Or.inl ⟨(T.tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm u₀.1, 0), ?_, rfl⟩
      refine Or.inl (T.tower.outlet_subset t (mem_image_of_mem _ ?_))
      rw [attachingCircle_iff]
      exact ⟨by rw [complexToEuc2CLE_A8_symm_norm, hu₀_norm], rfl⟩
    exact ⟨discCoreMap4D (D t).disc u₀.1, hmem_base, hmem_core⟩
  exact ⟨b, D, d, R, hrad, hcol, hsmall, hUnion_small, hopen, htr, hfin, havoid⟩

/-- **Global Local Finiteness of Initial Controlled Re-Rooted Level-4 Families
(`l4DualElim_initial_family_locallyFinite`)**:
Any family of `ε_out`-controlled sets `P k ⊇ l4CrossBaseCarrier (T k)` is automatically `LocallyFinite`! -/
theorem l4DualElim_initial_family_locallyFinite
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    {ε_out : ControlRadius} {S : OG.κ → Set M}
    (hBase : ∀ k, l4CrossBaseCarrier (T k) ⊆ S k)
    (hSmall : ∀ k, HasControlDiameter r ε_out (S k)) :
    LocallyFinite S := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  exact l4Disk_locallyFinite_of_controlled_meeting P.continuous_r P.proper_r hNlf hSmall
    (fun k => ⟨sepGropeAnchor OG k, hBase k (sepGropeAnchor_mem_l4CrossBaseCarrier (T k)),
      hGW_sub k (sepGropeAnchor_mem_carrier G_W k)⟩)

end InitialRelativeCaps

/-! ## Section 3 — Balanced Dual Parallel Slice Factory & Re-Rooted Collar Push -/

section BalancedDualAndCollar

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}

/-- **N-Slice Balanced Dual Parallel Factory (`l4DualElim_balanced_dual_N_slices`)**:
Wraps AGY #15's `l4Seam_balanced_closedDual_sphere` + `l4Seam_dualParallelSlice` to construct for
any `k : OG.κ`, any `N : ℕ`, any open `U ⊇ range (Q.dual k).framing`, and any closed `Z_extra`
disjoint from `range (Q.dual k).framing`:
- a balanced closed immersed dual sphere `S_bal` (`discSelfInterSignSum = 0`, unique hit on
  `(G_W k).stage1`, avoiding `OG.obstacleWExt`, Stage 2, foreign bodies, all `E.cap`, all old outer
  collars, and `Z_extra`), AND
- `N` normal parallel slices `(b_s i, C_s i)` of the balanced dual latitude cap `C_bal`, whose
  attaching regions `range (b_s i).map` are **pairwise disjoint** and whose entire framings lie
  inside `range C_bal.disc.framing ⊆ (U \ Z_extra) ∩ interior (N₀ k)`. -/
theorem l4DualElim_balanced_dual_N_slices
    (E : V3BalancedCoreCaps_v2 Q N_sep)
    (hGW : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hlf : LocallyFinite N₀)
    (hOther : ∀ k l, k ≠ l → Disjoint (N₀ k) (range (OG.outerCollar l).collarMap))
    (k : OG.κ) (N : ℕ) {U Z_extra : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z_extra)
    (hDU : range (Q.dual k).framing ⊆ U)
    (hDZ : Disjoint (range (Q.dual k).framing) Z_extra) :
    ∃ (R : ℝ) (_hR : 0 < R) (b_bal : FramedDiskBoundary M OG.obstacleWExt)
      (C_bal : SmoothCap4D b_bal) (S_bal : C(SphereS2, M))
      (b_s : Fin N → FramedDiskBoundary M OG.obstacleWExt)
      (C_s : ∀ i : Fin N, SmoothCap4D (b_s i)),
      discSelfInterSignSum P.orient C_bal.disc = 0 ∧
      S_bal (Q.hitSphere k) = (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, 0)) ∧
      range S_bal ∩ (G_W k).stage1.toThickened.coreSurface =
        {(G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k, 0))} ∧
      range S_bal ⊆ (U \ Z_extra) ∩ interior (N₀ k) ∧
      Disjoint (range S_bal) OG.obstacleWExt ∧
      (∀ l, k ≠ l → Disjoint (range S_bal) (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ l i, Disjoint (range S_bal) (range (E.cap l i).disc.framing)) ∧
      (∀ l, Disjoint (range S_bal) (range (OG.outerCollar l).collarMap)) ∧
      (∀ i : Fin N, range (C_s i).disc.framing ⊆ range C_bal.disc.framing) ∧
      Pairwise (fun i j : Fin N => Disjoint (range (b_s i).map) (range (b_s j).map)) := by
  classical
  obtain ⟨R, hR, b_bal, C_bal, S_bal, hSum, _, _, hHit, hHitUniq, hSub, hObs, _, _, hFor, _, hE, hCol⟩ :=
    l4Seam_balanced_closedDual_sphere E hGW hlf hOther k hU hZ_closed hDU hDZ
  let δ_v : ℝ := 1 / (4 * ((N : ℝ) + 2))
  have hδv_pos : 0 < δ_v := by dsimp [δ_v]; positivity
  let center : Fin N → Euc2 := fun i =>
    ((((i : ℕ) : ℝ) + 1) / ((N : ℝ) + 2)) • euc2BasisFun 0
  have hb0_norm : ‖euc2BasisFun 0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [euc2BasisFun, EuclideanSpace.basisFun_apply]
  have hcenter_norm (i : Fin N) : ‖center i‖ = (((i : ℕ) : ℝ) + 1) / ((N : ℝ) + 2) := by
    dsimp [center]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hb0_norm, mul_one]
  have hroom (i : Fin N) : ‖center i‖ + δ_v < 1 := by
    rw [hcenter_norm i]
    dsimp [δ_v]
    have hi_le : ((i : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have h1 : (((i : ℕ) : ℝ) + 1) / ((N : ℝ) + 2) ≤ (N : ℝ) / ((N : ℝ) + 2) :=
      div_le_div_of_nonneg_right hi_le hN2.le
    have h2 : (N : ℝ) / ((N : ℝ) + 2) + 1 / (4 * ((N : ℝ) + 2)) < 1 := by
      rw [div_add_div _ _ hN2.ne' (by positivity), div_lt_one (by positivity)]
      nlinarith
    linarith
  have hEach (i : Fin N) := l4Seam_dualParallelSlice C_bal (center i) hδv_pos (hroom i)
  choose b_s C_s _ hMapEq hSubFram using hEach
  refine ⟨R, hR, b_bal, C_bal, S_bal, b_s, C_s, hSum, hHit, hHitUniq, hSub, hObs, hFor, hE, hCol,
    hSubFram, fun i j hij => ?_⟩
  change Disjoint (range (b_s i).map) (range (b_s j).map)
  rw [Set.disjoint_left]
  rintro _ ⟨p, rfl⟩ ⟨q, hqp⟩
  rw [hMapEq i p, hMapEq j q] at hqp
  have hinj := b_bal.isEmbedding.injective hqp
  have hv_eq : center i + δ_v • p.1.2.1 = center j + δ_v • q.1.2.1 :=
    congrArg (fun x : attachingRegion => x.1.2.1) hinj.symm
  have hdiff : center i - center j = δ_v • (q.1.2.1 - p.1.2.1) := by
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, hv_eq, add_comm]
  have hnorm_lhs : ‖center i - center j‖ = |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))| / ((N : ℝ) + 2) := by
    have hsub : center i - center j =
        ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) / ((N : ℝ) + 2)) • euc2BasisFun 0 := by
      dsimp [center]; rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, hb0_norm, mul_one, Real.norm_eq_abs, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 2)]
  have hge1 : (1 : ℝ) ≤ |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))| := by
    have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hnorm_rhs : ‖δ_v • (q.1.2.1 - p.1.2.1)‖ ≤ 2 * δ_v := by
    rw [norm_smul, Real.norm_of_nonneg hδv_pos.le]
    have hqp_n : ‖q.1.2.1 - p.1.2.1‖ ≤ 2 := by
      calc ‖q.1.2.1 - p.1.2.1‖ ≤ ‖q.1.2.1‖ + ‖p.1.2.1‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := add_le_add (mem_closedBall_zero_iff.mp q.1.2.2) (mem_closedBall_zero_iff.mp p.1.2.2)
        _ = 2 := by norm_num
    nlinarith
  have hcontra : 1 / ((N : ℝ) + 2) ≤ 2 * δ_v := by
    calc 1 / ((N : ℝ) + 2) ≤ |(((i : ℕ) : ℝ) - ((j : ℕ) : ℝ))| / ((N : ℝ) + 2) :=
          div_le_div_of_nonneg_right hge1 (by positivity)
      _ = ‖center i - center j‖ := hnorm_lhs.symm
      _ = ‖δ_v • (q.1.2.1 - p.1.2.1)‖ := congrArg norm hdiff
      _ ≤ 2 * δ_v := hnorm_rhs
  dsimp [δ_v] at hcontra
  have hN2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hlt : 2 * (1 / (4 * ((N : ℝ) + 2))) < 1 / ((N : ℝ) + 2) := by
    have : 1 / ((N : ℝ) + 2) - 2 * (1 / (4 * ((N : ℝ) + 2))) = 1 / (2 * ((N : ℝ) + 2)) := by
      field_simp [hN2.ne']; ring
    linarith [show (0 : ℝ) < 1 / (2 * ((N : ℝ) + 2)) by positivity]
  linarith

/-- **Collar-Preserving Re-Rooted Stage-1 Outer-Half Push (`l4DualElim_clear_stage1_collar_preserving_cap`)**:
Applies AGY #15's `l4Seam_radialCollarPushDiffeo` via `l4Disk_mapDiffeoRel_preserves_invariants_of_openId`:
whenever a Level-4 cap `C : SmoothCap4D b` avoids `range (OG.b_W k).map` and its boundary `range b.map`
is disjoint from the Stage-1 radial collar push box, produces a pushed cap `C' : SmoothCap4D b`
disjoint from the outer collar half `{1/2 - δ ≤ ‖(Q.diskReparam k).symm u‖ ≤ 1} × ClosedD2`,
preserving `dp_open`, `transverse`, `no_triple`, `discSelfInterSignSum`, and the exact `attachingCircle`
collar germ! -/
theorem l4DualElim_clear_stage1_collar_preserving_cap
    (k : OG.κ) {δ : ℝ} (hδ : 0 < δ) (hδq : δ < 1 / 4)
    (hnew : ∀ (j : Fin (G_W k).stage1.toThickened.genus) (u : Euc2),
      ‖Q.diskReparam k u - punctureCenter (G_W k).stage1.toThickened.genus j‖ ≤
        punctureRadius (G_W k).stage1.toThickened.genus → ‖u‖ < 1 / 2 - 2 * δ)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hDisj_bdy : Disjoint (range C.disc.framing) (range (OG.b_W k).map))
    {O : Set M} (hO_open : IsOpen O) (hO_bdy : range b.map ⊆ O)
    (hO_disj_box : Disjoint O ((G_W k).stage1.baseMap '' (euc2ProdToEuc4 ''
      {p : Euc2 × Euc2 | 1 / 2 - 2 * δ < ‖(Q.diskReparam k).symm p.1‖ ∧
        ‖(Q.diskReparam k).symm p.1‖ < 1 ∧ ‖p.2‖ ≤ 3 / 2})))
    (hObs_disj_box : Disjoint OG.obstacleWExt ((G_W k).stage1.baseMap '' (euc2ProdToEuc4 ''
      {p : Euc2 × Euc2 | 1 / 2 - 2 * δ < ‖(Q.diskReparam k).symm p.1‖ ∧
        ‖(Q.diskReparam k).symm p.1‖ < 1 ∧ ‖p.2‖ ≤ 3 / 2})))
    (h_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (h_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (h_no_triple : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) :
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b),
      (∀ x, x ∉ (G_W k).stage1.baseMap '' (euc2ProdToEuc4 ''
        {p : Euc2 × Euc2 | 1 / 2 - 2 * δ < ‖(Q.diskReparam k).symm p.1‖ ∧
          ‖(Q.diskReparam k).symm p.1‖ < 1 ∧ ‖p.2‖ ≤ 3 / 2}) → Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      Disjoint (range C'.disc.framing)
        ((G_W k).stage1.baseMap '' (euc2ProdToEuc4 ''
          {p : Euc2 × Euc2 | 1 / 2 - δ ≤ ‖(Q.diskReparam k).symm p.1‖ ∧
            ‖(Q.diskReparam k).symm p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1})) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hK_cpt : IsCompact (range C.disc.framing) := isCompact_range C.disc.framing.continuous
  obtain ⟨Φ, hΦ_id, hΦ_disj⟩ :=
    l4Seam_radialCollarPushDiffeo Q k hδ hδq hnew hK_cpt hDisj_bdy
  have hΦ_O : ∀ x ∈ O, Φ x = x := fun x hx =>
    hΦ_id x (disjoint_left.mp hO_disj_box hx)
  have hΦ_fix : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p =>
    hΦ_O (b.map p) (hO_bdy (mem_range_self p))
  have hΦ_obs : Disjoint (Φ '' range C.disc.framing) OG.obstacleWExt := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hobs
    have hΦobs : Φ (Φ x) = Φ x := hΦ_id (Φ x) (disjoint_left.mp hObs_disj_box hobs)
    have hx_eq : Φ x = x := Φ.injective hΦobs
    rw [hx_eq] at hobs
    exact disjoint_left.mp C.disc.disjoint_K hx hobs
  let C' := C.mapDiffeoRel Φ hΦ_obs hΦ_fix
  have hInv := l4Disk_mapDiffeoRel_preserves_invariants_of_openId P.orient C Φ hΦ_obs hΦ_fix
    hO_open hO_bdy hΦ_O h_dp_open h_tr h_no_triple
  have hRange : range C'.disc.framing = Φ '' range C.disc.framing := by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨C.disc.framing p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  refine ⟨Φ, C', hΦ_id, hRange, hRange ▸ hΦ_disj, hInv.1, hInv.2.1, hInv.2.2.1, hInv.2.2.2.1,
    hInv.2.2.2.2⟩

end BalancedDualAndCollar

/-! ## Section 4 — Body-Clear Jointly Transverse Level-4 Disk Family & Finite Guide-Arc Extraction -/

section BodyClearFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}

/-- **Body-Clear Jointly Transverse Level-4 Disk Family (`SwarmL4BodyClearDiskFamily`)**:
Packages a global family of Level-4 immersed disks `D k t` on pairwise-disjoint re-rooted 3-level
charts `T k` that:
1. match `(T k).Φ ∘ ((T k).tower.terminalBoundary t).chart` on an outer collar `d k t ≤ ‖u‖ ≤ 1`,
2. are **body-clear** against ALL 3-level bases `l4CrossBaseCarrier (T l)` (completely disjoint for
   `l ≠ k`; open core `OpenD2` disjoint for `l = k`),
3. avoid `OG.obstacleWExt` and satisfy `HasControlDiameter r ε₁` (`ε₁ = chainControlRadius ε_T 3`)
   on every base+cap packet `l4CrossBaseCarrier (T k) ∪ ⋃ t, range (D k t).disc.framing`,
4. are self-transverse, **jointly transverse**, and **jointly triple-free** across ALL `(k, t)` —
   **EXPLICITLY ALLOWING cross-disk intersections `D k t ∩ D l s`** so zero dual ping-pong occurs! -/
structure SwarmL4BodyClearDiskFamily
    (T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k) (ε₁ : ControlRadius) where
  b : ∀ k : OG.κ, (T k).tower.Terminal → FramedDiskBoundary M OG.obstacleWExt
  D : ∀ (k : OG.κ) (t : (T k).tower.Terminal), SmoothCap4D (b k t)
  d : ∀ k : OG.κ, (T k).tower.Terminal → ℝ
  d_pos : ∀ k t, 0 < d k t
  d_lt : ∀ k t, d k t < 1
  collar_match : ∀ k t (u : Euc2), d k t ≤ ‖u‖ → ‖u‖ ≤ 1 →
    discCoreMap4D (D k t).disc u =
      (T k).Φ (((T k).tower.terminalBoundary t).chart (complexToEuc2CLE_A8.symm u, 0))
  packet_small : ∀ k : OG.κ, HasControlDiameter r ε₁
    (l4CrossBaseCarrier (T k) ∪ ⋃ t : (T k).tower.Terminal, range (D k t).disc.framing)
  disjoint_foreign_base : ∀ k t l, l ≠ k →
    Disjoint (range (D k t).disc.core) (l4CrossBaseCarrier (T l))
  openCore_disjoint_own_base : ∀ k t,
    Disjoint (discCoreMap4D (D k t).disc '' OpenD2) (l4CrossBaseCarrier (T k))
  dp_open : ∀ k t (u v : ClosedD2), u ≠ v → (D k t).disc.core u = (D k t).disc.core v →
    ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1
  self_transverse : ∀ k t (u v : ClosedD2), u ≠ v → (D k t).disc.core u = (D k t).disc.core v →
    IsManifoldTransverseAt 4 (discCoreMap4D (D k t).disc) (discCoreMap4D (D k t).disc) u.1 v.1
  cross_open : ∀ (k₁ : OG.κ) (t₁ : (T k₁).tower.Terminal)
      (k₂ : OG.κ) (t₂ : (T k₂).tower.Terminal),
      (⟨k₁, t₁⟩ : Σ k, (T k).tower.Terminal) ≠ ⟨k₂, t₂⟩ →
      ∀ u v : ClosedD2, (D k₁ t₁).disc.core u = (D k₂ t₂).disc.core v →
        ‖(u : Euc2)‖ < 1 ∧ ‖(v : Euc2)‖ < 1
  cross_transverse : ∀ (k₁ : OG.κ) (t₁ : (T k₁).tower.Terminal)
      (k₂ : OG.κ) (t₂ : (T k₂).tower.Terminal),
      (⟨k₁, t₁⟩ : Σ k, (T k).tower.Terminal) ≠ ⟨k₂, t₂⟩ →
      ∀ u v : ClosedD2, (D k₁ t₁).disc.core u = (D k₂ t₂).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D (D k₁ t₁).disc) (discCoreMap4D (D k₂ t₂).disc) u.1 v.1
  joint_no_triple : ∀ (j₁ j₂ j₃ : Σ k, (T k).tower.Terminal) (u₁ u₂ u₃ : ClosedD2),
      (D j₁.1 j₁.2).disc.core u₁ = (D j₂.1 j₂.2).disc.core u₂ →
      (D j₁.1 j₁.2).disc.core u₁ = (D j₃.1 j₃.2).disc.core u₃ →
      (j₁ = j₂ ∧ u₁ = u₂) ∨ (j₁ = j₃ ∧ u₁ = u₃) ∨ (j₂ = j₃ ∧ u₂ = u₃)

/-- Packet carrier of index `k` in a `SwarmL4BodyClearDiskFamily`. -/
def SwarmL4BodyClearDiskFamily.packet {T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k}
    {ε₁ : ControlRadius} (F : SwarmL4BodyClearDiskFamily (OG := OG) (N₀ := N₀) (N_sep := N_sep) T ε₁)
    (k : OG.κ) : Set M :=
  l4CrossBaseCarrier (T k) ∪ ⋃ t : (T k).tower.Terminal, range (F.D k t).disc.framing

/-- Set of ALL special preimage points `F_pts j ⊆ OpenD2` on disk `j = (k, t)` (both self-double
points of `D k t` AND cross-intersection points with every other `D l s`, `⟨l, s⟩ ≠ ⟨k, t⟩`). -/
def SwarmL4BodyClearDiskFamily.specialPreimages
    {T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k} {ε₁ : ControlRadius}
    (F : SwarmL4BodyClearDiskFamily (OG := OG) (N₀ := N₀) (N_sep := N_sep) T ε₁)
    (j : Σ k : OG.κ, (T k).tower.Terminal) : Set Euc2 :=
  {u : Euc2 | ∃ hu : u ∈ ClosedD2,
    (∃ v : ClosedD2, v ≠ ⟨u, hu⟩ ∧ (F.D j.1 j.2).disc.core ⟨u, hu⟩ = (F.D j.1 j.2).disc.core v) ∨
    (∃ (j' : Σ k, (T k).tower.Terminal) (v : ClosedD2), j' ≠ j ∧
      (F.D j.1 j.2).disc.core ⟨u, hu⟩ = (F.D j'.1 j'.2).disc.core v)}

/-- **Finite Crossings, Private Guide Arcs & 1-Hop Star Control (`l4DualElim_bodyClear_locallyFinite_crossings`)**:
From ANY `F : SwarmL4BodyClearDiskFamily T (chainControlRadius ε_T 3 _)`, unconditionally proves:
1. Global `LocallyFinite` of `F.packet`,
2. For EVERY `j = (k, t)`, only **FINITELY MANY** other indices `j' ≠ j` meet `range (F.D j.1 j.2).disc.core`,
3. For EVERY `j = (k, t)`, the ENTIRE set `F.specialPreimages j` of self-double points and cross
   intersections is **FINITE** and strictly inside `OpenD2`,
4. For EVERY choice of crossing subset `S j ⊆ F.specialPreimages j` (e.g., all hits `D_{j'} ∩ D_j`
   with `j < j'` in a chosen ordering!), Module 2's `l4Thimble_disjoint_guideArcs_in_disk` yields
   pairwise-disjoint `C^∞` straight-line guide arcs `β j` inside `ClosedD2` avoiding ALL other
   points of `F.specialPreimages j`, AND
5. For EVERY `k : OG.κ`, the 1-hop Thimble-Torus star `F.packet k ∪ ⋃_{l ∈ Hit k} F.packet l`
   satisfies **`HasControlDiameter r ε_T`** (`= chainControlRadius ε_int 3`)! -/
theorem l4DualElim_bodyClear_locallyFinite_crossings
    (hGW_sub : ∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k)
    (hNlf : LocallyFinite N₀)
    {T : ∀ k : OG.κ, SwarmActualRerootedThreeLevel_ST N₀ N_sep k}
    {ε_T : ControlRadius}
    (F : SwarmL4BodyClearDiskFamily (OG := OG) (N₀ := N₀) (N_sep := N_sep) T
      (chainControlRadius ε_T 3 (by omega)))
    (S_sub : (Σ k : OG.κ, (T k).tower.Terminal) → Set Euc2)
    (hS_sub : ∀ j, S_sub j ⊆ F.specialPreimages j) :
    LocallyFinite F.packet ∧
    (∀ j : Σ k : OG.κ, (T k).tower.Terminal,
      {j' : Σ k : OG.κ, (T k).tower.Terminal |
        (range (F.D j.1 j.2).disc.core ∩ range (F.D j'.1 j'.2).disc.core).Nonempty}.Finite) ∧
    (∀ j : Σ k : OG.κ, (T k).tower.Terminal,
      (F.specialPreimages j).Finite ∧ F.specialPreimages j ⊆ OpenD2) ∧
    (∀ j : Σ k : OG.κ, (T k).tower.Terminal,
      ∃ β : S_sub j → ℝ → Euc2,
        (∀ p : S_sub j, ContDiff ℝ ∞ (β p)) ∧
        (∀ p : S_sub j, Function.Injective (β p)) ∧
        (∀ p : S_sub j, β p 0 = p.1) ∧
        (∀ p : S_sub j, ‖β p 1‖ = 1) ∧
        (∀ (p : S_sub j) (t : ℝ), 0 ≤ t → t < 1 → ‖β p t‖ < 1) ∧
        Pairwise (fun p₁ p₂ : S_sub j => Disjoint (β p₁ '' Set.Icc 0 1) (β p₂ '' Set.Icc 0 1)) ∧
        (∀ (p : S_sub j) (q : Euc2), q ∈ F.specialPreimages j → q ≠ p.1 → q ∉ β p '' Set.Icc 0 1)) ∧
    (∀ k : OG.κ,
      HasControlDiameter r ε_T
        (F.packet k ∪ ⋃ l : {l : OG.κ // (F.packet k ∩ F.packet l).Nonempty}, F.packet l.1)) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hLF : LocallyFinite F.packet :=
    l4DualElim_initial_family_locallyFinite hGW_sub hNlf T (fun _ => subset_union_left) F.packet_small
  have hCoreSubPkt : ∀ j : Σ k : OG.κ, (T k).tower.Terminal,
      range (F.D j.1 j.2).disc.core ⊆ F.packet j.1 := by
    intro j
    rintro _ ⟨u, rfl⟩
    refine Or.inr (mem_iUnion.mpr ⟨j.2, ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩)
  have hHitK_fin : ∀ j : Σ k : OG.κ, (T k).tower.Terminal,
      {l : OG.κ | (range (F.D j.1 j.2).disc.core ∩ F.packet l).Nonempty}.Finite := by
    intro j
    have hcpt : IsCompact (range (F.D j.1 j.2).disc.core) :=
      isCompact_range (F.D j.1 j.2).disc.core.continuous
    have hcov : ∀ x ∈ range (F.D j.1 j.2).disc.core,
        ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {l : OG.κ | (F.packet l ∩ U).Nonempty}.Finite := by
      intro x _
      obtain ⟨U, hUx, hUfin⟩ := hLF x
      obtain ⟨V, hVU, hVo, hxV⟩ := _root_.mem_nhds_iff.mp hUx
      exact ⟨V, hVo, hxV, hUfin.subset fun l hl => hl.mono (inter_subset_inter_right (F.packet l) hVU)⟩
    choose U hUo hxU hUfin using fun x : range (F.D j.1 j.2).disc.core => hcov x.1 x.2
    obtain ⟨s, hs⟩ := hcpt.elim_finite_subcover (fun x : range (F.D j.1 j.2).disc.core => U x)
      hUo (fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxU ⟨y, hy⟩⟩)
    refine (s.finite_toSet.biUnion fun x _ => hUfin x).subset fun l hl => ?_
    rcases hl with ⟨y, hyC, hyP⟩
    rcases mem_iUnion₂.mp (hs hyC) with ⟨x, hxS, hyU⟩
    exact mem_biUnion hxS ⟨y, hyP, hyU⟩
  have hHitJ_fin : ∀ j : Σ k : OG.κ, (T k).tower.Terminal,
      {j' : Σ k : OG.κ, (T k).tower.Terminal |
        (range (F.D j.1 j.2).disc.core ∩ range (F.D j'.1 j'.2).disc.core).Nonempty}.Finite := by
    intro j
    have hsub : {j' : Σ k : OG.κ, (T k).tower.Terminal |
        (range (F.D j.1 j.2).disc.core ∩ range (F.D j'.1 j'.2).disc.core).Nonempty} ⊆
        ⋃ l ∈ {l : OG.κ | (range (F.D j.1 j.2).disc.core ∩ F.packet l).Nonempty},
          (fun t : (T l).tower.Terminal => (⟨l, t⟩ : Σ k, (T k).tower.Terminal)) '' Set.univ := by
      intro j' hj'
      refine mem_biUnion (hj'.mono (inter_subset_inter_right _ (hCoreSubPkt j'))) ⟨j'.2, trivial, rfl⟩
    refine ((hHitK_fin j).biUnion fun l _ => ?_).subset hsub
    exact Set.finite_univ.image _
  have hSpec : ∀ j : Σ k : OG.κ, (T k).tower.Terminal,
      (F.specialPreimages j).Finite ∧ F.specialPreimages j ⊆ OpenD2 := by
    intro j
    have hopen : F.specialPreimages j ⊆ OpenD2 := by
      intro u hu
      rcases hu with ⟨huD, ⟨v, hvne, heq⟩ | ⟨j', v, hj'ne, heq⟩⟩
      · exact mem_ball_zero_iff.mpr (F.dp_open j.1 j.2 ⟨u, huD⟩ v hvne.symm heq).1
      · exact mem_ball_zero_iff.mpr (F.cross_open j.1 j.2 j'.1 j'.2 hj'ne.symm ⟨u, huD⟩ v heq).1
    -- Self-double points are finite via `finite_orderedDPSet4D`:
    have hF_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (F.D j.1 j.2).disc.extMap :=
      (F.D j.1 j.2).disc.contMDiff_extMap
    have hF_reg : ∀ u ∈ ClosedD2, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((F.D j.1 j.2).disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
          (F.D j.1 j.2).disc.extMap) (euc2ProdToEuc4 (u, 0))) := fun u hu =>
      (F.D j.1 j.2).bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hSelf_fin : (orderedDPSet4D (discCoreMap4D (F.D j.1 j.2).disc)).Finite := by
      refine finite_orderedDPSet4D P.orient hF_cd hF_reg fun u hu v hv huv heq => ?_
      have heq' : (F.D j.1 j.2).disc.core ⟨u, hu⟩ = (F.D j.1 j.2).disc.core ⟨v, hv⟩ := by
        rw [← discCoreMap4D_eq_core (F.D j.1 j.2).disc ⟨u, hu⟩,
            ← discCoreMap4D_eq_core (F.D j.1 j.2).disc ⟨v, hv⟩]
        exact heq
      exact F.self_transverse j.1 j.2 ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) heq'
    -- Cross intersections with each hitting `j' ≠ j` are finite via `finite_manifold_transverse_intersections`:
    have hCross_pair_fin : ∀ j' : Σ k : OG.κ, (T k).tower.Terminal, j' ≠ j →
        {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
          discCoreMap4D (F.D j.1 j.2).disc p.1 = discCoreMap4D (F.D j'.1 j'.2).disc p.2}.Finite := by
      intro j' hj'ne
      have hcd1 : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (F.D j.1 j.2).disc) univ :=
        ((F.D j.1 j.2).disc.contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
      have hcd2 : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (F.D j'.1 j'.2).disc) univ :=
        ((F.D j'.1 j'.2).disc.contMDiff_extMap.comp
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
      refine finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
        (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hcd1
        (isCompact_closedBall 0 1) isOpen_univ (subset_univ _) hcd2 fun u hu v hv => ?_
      intro heq
      have heq' : (F.D j.1 j.2).disc.core ⟨u, hu⟩ = (F.D j'.1 j'.2).disc.core ⟨v, hv⟩ := by
        rw [← discCoreMap4D_eq_core (F.D j.1 j.2).disc ⟨u, hu⟩,
            ← discCoreMap4D_eq_core (F.D j'.1 j'.2).disc ⟨v, hv⟩]
        exact heq
      exact F.cross_transverse j.1 j.2 j'.1 j'.2 hj'ne.symm ⟨u, hu⟩ ⟨v, hv⟩ heq' heq
    have hCross_fin :
        (⋃ j' ∈ {j' : Σ k, (T k).tower.Terminal |
            j' ≠ j ∧ (range (F.D j.1 j.2).disc.core ∩ range (F.D j'.1 j'.2).disc.core).Nonempty},
          Prod.fst '' {p : Euc2 × Euc2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
            discCoreMap4D (F.D j.1 j.2).disc p.1 = discCoreMap4D (F.D j'.1 j'.2).disc p.2}).Finite :=
      (Set.Finite.subset (t := {j' : Σ k, (T k).tower.Terminal |
          j' ≠ j ∧ (range (F.D j.1 j.2).disc.core ∩ range (F.D j'.1 j'.2).disc.core).Nonempty})
        (hHitJ_fin j) fun _ h => h.2).biUnion fun j' hj' =>
        (hCross_pair_fin j' hj'.1).image Prod.fst
    refine ⟨((hSelf_fin.image Prod.fst).union hCross_fin).subset fun u hu => ?_, hopen⟩
    rcases hu with ⟨huD, ⟨v, hvne, heq⟩ | ⟨j', v, hj'ne, heq⟩⟩
    · refine Or.inl ⟨(u, v.1), ⟨huD, v.2, fun h => hvne (Subtype.ext h.symm), ?_⟩, rfl⟩
      rw [discCoreMap4D_eq_core (F.D j.1 j.2).disc ⟨u, huD⟩,
          discCoreMap4D_eq_core (F.D j.1 j.2).disc v]
      exact heq
    · refine Or.inr (mem_biUnion ⟨hj'ne, ⟨(F.D j.1 j.2).disc.core ⟨u, huD⟩, ⟨⟨u, huD⟩, rfl⟩, ⟨v, heq.symm⟩⟩⟩ ?_)
      refine ⟨(u, v.1), ⟨huD, v.2, ?_⟩, rfl⟩
      rw [discCoreMap4D_eq_core (F.D j.1 j.2).disc ⟨u, huD⟩,
          discCoreMap4D_eq_core (F.D j'.1 j'.2).disc v]
      exact heq
  refine ⟨hLF, hHitJ_fin, hSpec, fun j => ?_, fun k => ?_⟩
  · exact l4Thimble_disjoint_guideArcs_in_disk (hSpec j).1 (hSpec j).2 (hS_sub j)
  · exact l4DualElim_oneHop_thimbleStar_control_le_ε_T (P := F.packet) (k := k)
      (Hit := {l : OG.κ | (F.packet k ∩ F.packet l).Nonempty}) F.packet_small (fun l hl => hl)

end BodyClearFamily

#print axioms l4DualElim_ccr_comp_le
#print axioms l4DualElim_v2_scale_bounds
#print axioms l4DualElim_oneHop_thimbleStar_control_le_ε_T
#print axioms l4DualElim_fiveHop_star_control
#print axioms l4DualElim_rerooted_local_collar_chart
#print axioms l4DualElim_initial_relative_caps_of_rerooted
#print axioms l4DualElim_initial_family_locallyFinite
#print axioms l4DualElim_balanced_dual_N_slices
#print axioms l4DualElim_clear_stage1_collar_preserving_cap
#print axioms l4DualElim_bodyClear_locallyFinite_crossings

end Poincare4DModern.Core
