import Poincare4DModern.Core.OAI_SwarmL4LocalDualClose_Obstructions4D
import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_TeardropChart4D
import Poincare4DModern.Core.OAI_SwarmL4BodyPush_SymSlit4D
import Poincare4DModern.Core.OAI_SwarmTower_FinalSeal_Stage3CornerTorus4D
import Poincare4DModern.Core.OAI_SwarmL4HeightRaise_CapSeparation4D

/-!
# Frontier #5 Local Dual Close — Module 3: Stage-3 Arbitrary-Winding Re-Charting, Teardrop Kink Clearance & Corner Tori (`OAI_SwarmL4LocalDualClose_GaugeAndTeardrop4D`)

Bridges AGY #37 (`ObstructionAndHelix4D` / `CapSeparation4D`), `OAI_SwarmL4BodyPush_Stage3Gauge4D`,
`OAI_SwarmL4BodyPush_SymSlit4D`, AGY #17 (`TeardropChart4D`), and `Stage3CornerTorus4D` into
clean, reusable, 0-`sorry` Frontier #5 building blocks:

1. **Section 1 — Base-Carrier-Preserving Re-Charting & Arbitrary-Integer Frame Cancellation**:
   - `l4LDC_baseCarrier_eq_of_rechart`: exact equality `l4CrossBaseCarrier T' = l4CrossBaseCarrier T`
     whenever `T'` agrees with `T` on `tower`, `L`, `collar.collarMap`, and `EqOn T'.Φ T.Φ (support ∪ L)`.
   - `l4LDC_stage3_cancelFrames_preserving_baseCarrier`: wraps `l4BodyPush_twist_rerootedThreeLevel_cancelFrames`
     to simultaneously cancel arbitrary oriented invertible normal-plane transition loops `A` (even OR odd
     integer winding, ZERO spin hypothesis!) on every Stage-3 `.second` terminal outlet while preserving
     `l4CrossBaseCarrier T_tw = l4CrossBaseCarrier T` and `T_tw.Φ '' T_tw.W ⊆ T.Φ '' T.W`.
   - `l4LDC_winding_family_even_plus_parity`: decomposes any family of arbitrary integer windings
     `w : ι → ℤ` into `2 * q t + r t` (`r t ∈ {0, 1}`) cancelled with zero spin hypothesis.
   - `l4LDC_transport_singlePreOutletCap_of_sameGerm`: transports a `SwarmL4SinglePreOutletCap T t`
     to any re-charted `T'` with identical base carrier and terminal chart germ.
2. **Section 2 — Resolved-Kink Symmetric Teardrop Parameters & Framed `.second` Outlet Stage Builder**:
   - `l4LDC_exists_symmetricKinkTeardrop_params`: extracts explicit `r₀ > 0` and `t ∈ (0, min (1/16) (r₀/4))`
     from `localDiffeoAt_fsKinkSymChart σ` for **both** `σ = true` and `σ = false`, certifying
     injectivity on `ball 0 r₀`, involution equivariance, and triple disjointness of `fsSymTeardropInt t`
     from `kinkCoreRaw σ`, the `.first` thimble cap `capParam t '' closedUnitDisk`, and the resolution
     cylinder `resolutionCylinder t '' closedStrip (2 * t)`.
   - `l4LDC_stage3_with_outletDisks_of_posCol1Det`: plugs `l4BodyPush_nullhomotopic_pos_col1_det` into
     `l4BodyPush_exists_towerStage_with_outletDisks` to construct `TowerStage .partiallyCapped` together
     with embedded framed `.second` outlet disks `D_o` whenever the joint normal frame transition has
     positive `(1,1)` entry and positive determinant.
3. **Section 3 — Pairwise-Disjoint Stage-3 Corner-Tori Family on Every Re-Rooted 3-Level Tower `T`**:
   - `l4LDC_rerooted_stage3_cornerTori`: pushes `fs_exists_cornerTori_family_on_surface` forward through
     `T.Φ : T.W → M` to yield `N` globally injective, pairwise-disjoint embedded corner 2-tori
     `c_M : Fin N → twoTorus → M` strictly inside `T.Φ '' T.W ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ`,
     disjoint from `T.Φ '' (r₃ o₁ o₂).surface.image ∪ K_ext`, centered on the `.second` collar.
   - `l4LDC_cornerTorus_killsMeridian_of_commute`: packages `fsCornerTorus_killsMeridian_of_commute`
     directly for the Casson finger-move route.

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

/-! ## Section 1 — Base-Carrier-Preserving Re-Charting & Arbitrary-Winding Frame Cancellation -/

section Stage3RechartAndGauge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- Exact invariance of `l4CrossBaseCarrier` under any chart modification fixing
`T.tower.support ∪ T.L` pointwise and preserving `T.tower`, `T.L`, and `T.collar.collarMap`. -/
theorem l4LDC_baseCarrier_eq_of_rechart {k : OG.κ}
    {T T' : SwarmActualRerootedThreeLevel_ST N₀ N_sep k}
    (ht : T'.tower = T.tower) (hL : T'.L = T.L)
    (hCol : T'.collar.collarMap = T.collar.collarMap)
    (hEq : EqOn T'.Φ T.Φ (T.tower.support ∪ T.L)) :
    l4CrossBaseCarrier T' = l4CrossBaseCarrier T := by
  unfold l4CrossBaseCarrier
  rw [ht, hL, hCol]
  congr 1
  exact image_congr hEq

/-- Simultaneous Stage-3 parent-gauge cancellation of arbitrary oriented invertible normal-plane
transition loops `A` (even **or** odd winding, **no spin hypothesis**) preserving
`l4CrossBaseCarrier T_tw = l4CrossBaseCarrier T` and all foreign/previous-cap disjointness! -/
theorem l4LDC_stage3_cancelFrames_preserving_baseCarrier {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (r₁ : TowerStage .uncapped)
    (r₂ : r₁.Outlet → TowerStage .uncapped)
    (r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped)
    (g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle)
    (hT_eq : T.tower = Tower.attach r₁ (fun o₁ =>
      Tower.attach (r₂ o₁) (fun o₂ =>
        Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))))
    (hL_disj : ∀ o₁ o₂, Disjoint T.L (r₃ o₁ o₂).interiorSupport)
    (A : ∀ o₁, (r₂ o₁).Outlet → ScaledDisk → unitCircle → ℂ →L[ℝ] ℂ)
    (hA : ∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites, Continuous (A o₁ o₂ p))
    (hi : ∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites, ∀ x, (A o₁ o₂ p x).IsInvertible)
    (hpos : ∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites, ∀ x, detSign (A o₁ o₂ p x) = 1) :
    ∃ (T_tw : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
      (h : ∀ o₁ o₂, (r₃ o₁ o₂).surface.sites.ambientSurface → unitCircle)
      (hh : ∀ o₁ o₂, Continuous (h o₁ o₂)),
      T_tw.tower = T.tower ∧
      T_tw.L = T.L ∧
      T_tw.collar.collarMap = T.collar.collarMap ∧
      l4CrossBaseCarrier T_tw = l4CrossBaseCarrier T ∧
      T_tw.W ⊆ T.W ∧
      T_tw.Φ '' T_tw.W ⊆ T.Φ '' T.W ∧
      EqOn T_tw.Φ T.Φ (T.tower.support ∪ T.L) ∧
      T_tw.Φ =ᶠ[𝓝ˢ T.L] T.Φ ∧
      (∀ o₁ o₂, ∀ p ∈ (r₃ o₁ o₂).surface.sites.sites,
        HomotopicOn (fun x => A o₁ o₂ p x ∘L planeRotation
          (h o₁ o₂ ((r₃ o₁ o₂).surface.sites.generatingCircle p .second x)))
          (fun _ => 1) univ (isomorphismLocus ℂ ℂ)) ∧
      (∀ o₁ o₂ (p : (r₃ o₁ o₂).surface.sites.sites),
        (T_tw.Φ ∘ ((r₃ o₁ o₂).surface.outgoingBoundary (p, .second)).chart) =ᶠ[𝓝ˢ attachingCircle]
          (T.Φ ∘ (r₃ o₁ o₂).surface.chart ∘ swarmNormalGauge (h o₁ o₂) (hh o₁ o₂) ∘
            (r₃ o₁ o₂).surface.sites.outletChart p.1 .second 1)) := by
  obtain ⟨T_tw, h, hh, ht, hL, _, hCol, hWsub, hImgSub, hEqOn, hGermL, hCancel, hOutGerm⟩ :=
    l4BodyPush_twist_rerootedThreeLevel_cancelFrames T r₁ r₂ r₃ g hT_eq hL_disj A hA hi hpos
  exact ⟨T_tw, h, hh, ht, hL, hCol, l4LDC_baseCarrier_eq_of_rechart ht hL hCol hEqOn,
    hWsub, hImgSub, hEqOn, hGermL, hCancel, hOutGerm⟩

/-- Helix-slab re-charting preserves `l4CrossBaseCarrier` identically whenever `Ψ` fixes
`T.tower.support ∪ T.L` pointwise. -/
theorem l4LDC_rechart_threeLevel_baseCarrier_eq {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (W' : Set complexTwoSpace) (hW'_open : IsOpen W') (hW'_sub : W' ⊆ T.W)
    (hBase' : T.tower.support ∪ T.L ⊆ W')
    (Ψ Ψ_inv : complexTwoSpace → complexTwoSpace)
    (hΨ_maps : MapsTo Ψ W' W') (hΨinv_maps : MapsTo Ψ_inv W' W')
    (hΨ_left : ∀ z ∈ W', Ψ_inv (Ψ z) = z) (hΨ_right : ∀ z ∈ W', Ψ (Ψ_inv z) = z)
    (hΨ_cd : ContDiffOn ℝ ∞ Ψ W') (hΨinv_cd : ContDiffOn ℝ ∞ Ψ_inv W')
    (hΨ_fix : ∀ z ∈ T.tower.support ∪ T.L, Ψ z = z)
    (hΨ_int : MapsTo Ψ T.tower.interiorSupport T.tower.interiorSupport) :
    let T' := l4HR_rechart_threeLevel T W' hW'_open hW'_sub hBase' Ψ Ψ_inv
      hΨ_maps hΨinv_maps hΨ_left hΨ_right hΨ_cd hΨinv_cd
      (fun z hz => hΨ_fix z (Or.inr hz)) hΨ_int
    l4CrossBaseCarrier T' = l4CrossBaseCarrier T := by
  intro T'
  refine l4LDC_baseCarrier_eq_of_rechart rfl rfl rfl (fun z hz => ?_)
  change T.Φ (Ψ z) = T.Φ z
  rw [hΨ_fix z hz]

/-- Simultaneous arbitrary-integer winding decomposition across any terminal index family `α`
(`w t - r t + 2 * s_D t * m t = 0`, `r t ∈ {0, 1}`, **zero spin assumption**). -/
theorem l4LDC_winding_family_even_plus_parity {α : Type*} (w s_D : α → ℤ)
    (hs : ∀ t, s_D t = 1 ∨ s_D t = -1) :
    ∃ (r m : α → ℤ), ∀ t : α,
      (r t = 0 ∨ r t = 1) ∧ w t - r t + 2 * s_D t * m t = 0 := by
  have h := fun t => l4HR_winding_decomposition_even_plus_parity (w t) (s_D t) (hs t)
  choose r m hrm using h
  exact ⟨r, m, hrm⟩

/-- Direct transport of a `SwarmL4SinglePreOutletCap T t` to any `T'` with identical
base-carrier image, outer collar map, and terminal chart on `C.U_col` (cast-free!). -/
def l4LDC_transport_singlePreOutletCap {k : OG.κ}
    {T T' : SwarmActualRerootedThreeLevel_ST N₀ N_sep k}
    (hBaseImg : T'.Φ '' (T'.tower.support ∪ T'.L) = T.Φ '' (T.tower.support ∪ T.L))
    (hCol : T'.collar.collarMap = T.collar.collarMap)
    {t : T.tower.Terminal} {t' : T'.tower.Terminal} (C : SwarmL4SinglePreOutletCap T t)
    (hEqCol : ∀ q ∈ C.U_col,
      T'.Φ ((T'.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm q)) =
      T.Φ ((T.tower.terminalBoundary t).chart (complexTwoToEuc4CLE_A8.symm q))) :
    SwarmL4SinglePreOutletCap T' t' where
  b_t := C.b_t
  D := C.D
  dp_open := C.dp_open
  transverse := C.transverse
  no_triple := C.no_triple
  openCore_avoid_ownBase := fun u hu hmem => by
    rw [hBaseImg] at hmem; exact C.openCore_avoid_ownBase u hu hmem
  openCore_avoid_ownCollar := fun u hu hmem => by
    rw [hCol] at hmem; exact C.openCore_avoid_ownCollar u hu hmem
  U_col := C.U_col
  V_col := C.V_col ∩ C.Φ_inv ⁻¹' C.U_col
  Φ_inv := C.Φ_inv
  Ucol_open := C.Ucol_open
  Vcol_open := C.Φinv_cd.continuousOn.isOpen_inter_preimage C.Vcol_open C.Ucol_open
  d := C.d
  R_col := C.R_col
  ε_col := C.ε_col
  d_pos := C.d_pos
  d_lt1 := C.d_lt1
  R_col_gt1 := C.R_col_gt1
  ε_col_pos := C.ε_col_pos
  ann_sub_U := C.ann_sub_U
  Φcol_cd := C.Φcol_cd.congr fun q hq => hEqCol q hq
  Φcol_bij := fun q hq => by
    have hev : (chartAt Euc4 ((T'.Φ ∘ (T'.tower.terminalBoundary t').chart ∘
          complexTwoToEuc4CLE_A8.symm) q) ∘
        (T'.Φ ∘ (T'.tower.terminalBoundary t').chart ∘ complexTwoToEuc4CLE_A8.symm)) =ᶠ[𝓝 q]
        (chartAt Euc4 ((T.Φ ∘ (T.tower.terminalBoundary t).chart ∘
          complexTwoToEuc4CLE_A8.symm) q) ∘
        (T.Φ ∘ (T.tower.terminalBoundary t).chart ∘ complexTwoToEuc4CLE_A8.symm)) := by
      filter_upwards [C.Ucol_open.mem_nhds hq] with x hx
      change chartAt Euc4 (T'.Φ ((T'.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm q)))
          (T'.Φ ((T'.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm x))) =
        chartAt Euc4 (T.Φ ((T.tower.terminalBoundary t).chart (complexTwoToEuc4CLE_A8.symm q)))
          (T.Φ ((T.tower.terminalBoundary t).chart (complexTwoToEuc4CLE_A8.symm x)))
      rw [hEqCol q hq, hEqCol x hx]
    rw [hev.fderiv_eq]; exact C.Φcol_bij q hq
  Φcol_maps := fun q hq => by
    refine ⟨?_, ?_⟩
    · change T'.Φ ((T'.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm q)) ∈ C.V_col
      rw [hEqCol q hq]; exact C.Φcol_maps hq
    · change C.Φ_inv (T'.Φ ((T'.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm q))) ∈ C.U_col
      rw [hEqCol q hq]
      have hl : C.Φ_inv (T.Φ ((T.tower.terminalBoundary t).chart (complexTwoToEuc4CLE_A8.symm q))) = q :=
        C.Φ_left q hq
      rw [hl]; exact hq
  Φinv_cd := C.Φinv_cd.mono Set.inter_subset_left
  Φ_left := fun q hq => by
    change C.Φ_inv (T'.Φ ((T'.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm q))) = q
    rw [hEqCol q hq]; exact C.Φ_left q hq
  Φ_right := fun y hy => by
    change T'.Φ ((T'.tower.terminalBoundary t').chart (complexTwoToEuc4CLE_A8.symm (C.Φ_inv y))) = y
    rw [hEqCol _ hy.2]; exact C.Φ_right y hy.1
  core_match := fun u hd hR => by
    have hq : euc2ProdToEuc4 (u, 0) ∈ C.U_col := C.ann_sub_U ⟨by simpa using hd,
      by simpa using hR, by simpa using C.ε_col_pos⟩
    exact (C.core_match u hd hR).trans (hEqCol _ hq).symm
  θ₀ := C.θ₀
  A_det := C.A_det
  θ₀_cd := C.θ₀_cd
  θ₀_cos := C.θ₀_cos
  θ₀_sin := C.θ₀_sin

end Stage3RechartAndGauge

/-! ## Section 2 — Symmetric Kink Teardrop Injectivity & Framed `.second` Outlet Stage Builder -/

section TeardropAndOutletStage

/-- **Unconditional Symmetric Kink Teardrop Parameters (`l4LDC_exists_symmetricKinkTeardrop_params`)**:
Combines AGY #17's `localDiffeoAt_fsKinkSymChart` and `fsSymTeardropInt_disjoint_all` to produce
explicit `r₀ > 0` and rounding parameter `t > 0` (`t < 1 / 16`, `4 * t < r₀`) for **BOTH** positive
(`σ = true`) and negative (`σ = false`) kinks such that `fsKinkSymChart σ` is injective on
`ball 0 r₀`, `fsKinkSymmetry`-equivariant, and `fsSymTeardropInt t` is simultaneously disjoint from:
1. `range (OAIBridge.kinkCoreRaw σ)`,
2. `fsKinkSymChart σ '' (capParam t '' closedUnitDisk)` (entire `.first` thimble cap!), AND
3. `fsKinkSymChart σ '' (resolutionCylinder t '' closedStrip (2 * t))` (entire resolution cylinder!). -/
theorem l4LDC_exists_symmetricKinkTeardrop_params (σ : Bool) :
    ∃ r₀ t : ℝ, 0 < r₀ ∧ 0 < t ∧ t < 1 / 16 ∧ 4 * t < r₀ ∧
      InjOn (fsKinkSymChart σ) (Metric.ball (0 : complexTwoSpace) r₀) ∧
      (∀ x y : ℂ, fsKinkSymChart σ (starRingEnd ℂ x, starRingEnd ℂ y) =
        fsKinkSymmetry (fsKinkSymChart σ (x, y))) ∧
      Disjoint (fsSymTeardropInt t) (range (OAIBridge.kinkCoreRaw σ)) ∧
      Disjoint (fsSymTeardropInt t) (fsKinkSymChart σ '' (capParam t '' closedUnitDisk)) ∧
      Disjoint (fsSymTeardropInt t)
        (fsKinkSymChart σ '' (resolutionCylinder t '' closedStrip (2 * t))) := by
  obtain ⟨ginv, hinv⟩ := (localDiffeoAt_fsKinkSymChart σ).inverseGerms
  obtain ⟨r₀, hr₀, hleft⟩ := Metric.eventually_nhds_iff.mp hinv.leftInverseNear
  let t : ℝ := min (1 / 32) (r₀ / 8)
  have ht0 : 0 < t := lt_min (by norm_num) (by linarith)
  have ht16 : t < 1 / 16 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htr : 4 * t < r₀ := by
    have : t ≤ r₀ / 8 := min_le_right _ _
    linarith
  have hInj : InjOn (fsKinkSymChart σ) (Metric.ball (0 : complexTwoSpace) r₀) := by
    intro x hx y hy hxy
    have h1 : ginv (fsKinkSymChart σ x) = x := hleft hx
    have h2 : ginv (fsKinkSymChart σ y) = y := hleft hy
    rw [← h1, hxy, h2]
  obtain ⟨hd1, hd2, hd3⟩ := fsSymTeardropInt_disjoint_all σ hr₀ ht0 ht16 htr hInj
  exact ⟨r₀, t, hr₀, ht0, ht16, htr, hInj, fsKinkSymChart_equivariant σ, hd1, hd2, hd3⟩

/-- **Framed `.partiallyCapped` Stage with Embedded `.second` Outlet Disks `D_o` via Positive `(1,1)`
& Positive Determinant (`l4LDC_stage3_with_outletDisks_of_posCol1Det`)**:
Directly combines `l4BodyPush_exists_towerStage_with_outletDisks` and
`l4BodyPush_nullhomotopic_pos_col1_det` (discharging `NullhomotopicIn (isomorphismLocus ℂ ℂ)`
automatically!). -/
theorem l4LDC_stage3_with_outletDisks_of_posCol1Det
    {f : modelSphere → complexTwoSpace} {U : Set complexTwoSpace} {C : HandleSites}
    {g : C.ambientSurface → complexTwoSpace}
    {d₁ d₂ : ScaledDisk → ℂ → complexTwoSpace}
    (b : EmbeddedCaps f U g d₁)
    {j : modelSphere × ℂ → complexTwoSpace}
    (hj_thick : ∀ x ∈ complementaryDisk, ThickeningAt j f x)
    (hj_null : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id))
    (hd2_emb : ∀ p ∈ C.sites, EmbeddingOn (d₂ p) closedUnitDisk)
    (hd2_pair : C.sites.PairwiseDisjoint (fun p => d₂ p '' ball (0 : ℂ) 1))
    (hd2_disj_surf : ∀ p ∈ C.sites, Disjoint (d₂ p '' ball (0 : ℂ) 1) (g '' C.surface))
    (hd2_disj_cap : ∀ p ∈ C.sites, ∀ q ∈ C.sites,
      Disjoint (d₂ p '' ball (0 : ℂ) 1) (d₁ q '' closedUnitDisk))
    (hjoint : ∀ p ∈ C.sites, ∃ (s : C.ambientSurface × ℂ → complexTwoSpace) (w₂ : ambientSelfMap),
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .first u)) ∧
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .second u)) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .first (radialDirection z), (1 - ‖z‖ : ℂ)) = d₁ p z) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .second (radialDirection z),
          (TorusFactor.second.signedDistance (1 - ‖z‖) : ℂ)) = d₂ p z) ∧
      (∀ z ∈ closedUnitDisk, ThickeningAt w₂ (d₂ p) z) ∧
      Continuous (fun u : unitCircle => frameTransition (s ∘ C.outletChart p .second 1) w₂ u.val) ∧
      (∀ u : unitCircle,
        0 < (frameTransition (s ∘ C.outletChart p .second 1) w₂ u.val 1).re) ∧
      (∀ u : unitCircle,
        let M := frameTransition (s ∘ C.outletChart p .second 1) w₂ u.val
        0 < (M 1).re * (M Complex.I).im - (M 1).im * (M Complex.I).re)) :
    ∃ (st : TowerStage .partiallyCapped) (D_o : st.Outlet → ambientSelfMap),
      st.surface.sites = C ∧
      SameBoundaryGerm st.surface.attachingBoundary.chart (j ∘ Prod.map splitSphere.stereographic id) ∧
      st.interiorSupport ⊆ U ∧
      (∀ i, DiffeoOn (D_o i) (zeroSlice closedUnitDisk)) ∧
      (∀ i, SameBoundaryGerm (D_o i) (st.outletCircle i).chart) ∧
      (∀ i, D_o i '' zeroSlice (ball (0 : ℂ) 1) = d₂ i.1.1 '' ball (0 : ℂ) 1) ∧
      (∀ i, Disjoint (D_o i '' zeroSlice (ball (0 : ℂ) 1)) st.support) ∧
      Pairwise (fun i₁ i₂ => Disjoint (D_o i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_o i₂ '' zeroSlice (ball (0 : ℂ) 1))) :=
  l4BodyPush_exists_towerStage_with_outletDisks b hj_thick hj_null hd2_emb hd2_pair hd2_disj_surf
    hd2_disj_cap (fun p hp => by
      obtain ⟨s, w₂, hs1, hs2, hd1, hd2, hw₂, hMc, h11, hdet⟩ := hjoint p hp
      exact ⟨s, w₂, hs1, hs2, hd1, hd2, hw₂,
        l4BodyPush_nullhomotopic_pos_col1_det hMc h11 hdet⟩)

end TeardropAndOutletStage

/-! ## Section 3 — Pairwise-Disjoint Stage-3 Corner-Tori Family on Every Re-Rooted Tower `T` -/

section Stage3CornerToriOnManifold

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ N_sep : OG.κ → Set M}

/-- **Manifold-Level Pairwise-Disjoint Stage-3 Corner-Tori Family (`l4LDC_rerooted_stage3_cornerTori`)**:
On **ANY** re-rooted 3-level tower `T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k`, any Stage-3
handle `(o₁, o₂, p)`, any finite count `N : ℕ`, and any closed obstacle `K_ext ⊆ M` avoiding the
`N` slice circles on Stage-3 surface `r₃ o₁ o₂`:
pushes `fs_exists_cornerTori_family_on_surface` forward through `T.Φ : T.W → M` to produce `N`
**continuous, globally injective, pairwise-disjoint embedded 2-tori** `c_M : Fin N → twoTorus → M`
strictly inside `T.Φ '' T.W ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ`, completely disjoint from
`T.Φ '' (r₃ o₁ o₂).surface.image ∪ K_ext`, each centered right on the `.second` collar at
`((1 - rad) • circleParam (fsCornerParamFin N j), 0)`! -/
theorem l4LDC_rerooted_stage3_cornerTori {k : OG.κ}
    (T : SwarmActualRerootedThreeLevel_ST N₀ N_sep k)
    (r₁ : TowerStage .uncapped)
    (r₂ : r₁.Outlet → TowerStage .uncapped)
    (r₃ : ∀ o₁, (r₂ o₁).Outlet → TowerStage .partiallyCapped)
    (g : ∀ o₁ o₂, (r₃ o₁ o₂).Outlet → FramedCircle)
    (hT_eq : T.tower = Tower.attach r₁ (fun o₁ =>
      Tower.attach (r₂ o₁) (fun o₂ =>
        Tower.attach (r₃ o₁ o₂) (fun o₃ => Tower.terminal (g o₁ o₂ o₃)))))
    (o₁ : r₁.Outlet) (o₂ : (r₂ o₁).Outlet)
    {p : ScaledDisk} (hp : p ∈ (r₃ o₁ o₂).surface.sites.sites)
    (N : ℕ) {K_ext : Set M} (hKc : IsClosed K_ext)
    (hDisjSlice : ∀ j : Fin N, Disjoint K_ext
      (T.Φ '' ((r₃ o₁ o₂).surface.chart '' ((fun u : unitCircle =>
        ((r₃ o₁ o₂).surface.sites.torusInclusion p (u, circleParam (fsCornerParamFin N j)),
          (0 : ℂ))) '' univ)))) :
    ∃ (rad : ℝ) (c_mod : Fin N → twoTorus → complexTwoSpace),
      0 < rad ∧ rad < 1 ∧
      (∀ j, range (c_mod j) ⊆ T.W) ∧
      (∀ j, Injective (T.Φ ∘ c_mod j)) ∧
      (∀ j, Continuous (T.Φ ∘ c_mod j)) ∧
      Pairwise (fun i j => Disjoint (range (T.Φ ∘ c_mod i)) (range (T.Φ ∘ c_mod j))) ∧
      (∀ j, range (T.Φ ∘ c_mod j) ⊆ T.Φ '' T.W) ∧
      (∀ j, range (T.Φ ∘ c_mod j) ⊆ interior (N_sep k) ∩ OG.obstacleWExtᶜ) ∧
      (∀ j, Disjoint (range (T.Φ ∘ c_mod j)) (T.Φ '' (r₃ o₁ o₂).surface.image ∪ K_ext)) ∧
      (∀ j, T.Φ (torusCenter (c_mod j)) =
        T.Φ ((r₃ o₁ o₂).surface.chart ((r₃ o₁ o₂).surface.sites.outletChart p .second 1
          ((1 - rad) • (circleParam (fsCornerParamFin N j)).val, 0)))) := by
  let surf := (r₃ o₁ o₂).surface
  have hSurf_sub_W : surf.image ⊆ T.W := by
    have h1 : surf.image ⊆ (r₃ o₁ o₂).support := subset_union_left
    have h2 : (r₃ o₁ o₂).support ⊆ T.tower.support := by
      rw [hT_eq]
      let t3 := fun a b => Tower.attach (r₃ a b) (fun o₃ => Tower.terminal (g a b o₃))
      have ha : (r₃ o₁ o₂).support ⊆ (t3 o₁ o₂).support := Tower.stage _
      have hb : (t3 o₁ o₂).support ⊆ (Tower.attach (r₂ o₁) (t3 o₁)).support :=
        Tower.child_subset (t3 o₁) o₂
      have hc : (Tower.attach (r₂ o₁) (t3 o₁)).support ⊆
          (Tower.attach r₁ (fun a => Tower.attach (r₂ a) (t3 a))).support :=
        Tower.child_subset (fun a => Tower.attach (r₂ a) (t3 a)) o₁
      exact ha.trans (hb.trans hc)
    exact (h1.trans h2).trans (subset_union_left.trans T.base_sub)
  have hVgood_open : IsOpen (T.W ∩ (T.Φ ⁻¹' K_ext)ᶜ) := by
    simpa only [Set.preimage_compl] using
      T.smooth.continuousOn.isOpen_inter_preimage T.openW hKc.isOpen_compl
  -- Instead pass `V := T.W` and `K_mod := closure (T.W ∩ T.Φ ⁻¹' K_ext)` — even simpler, intersect open!
  -- Actually `hDisjSlice` avoids `K_ext` on slice circles, so take `K_mod := (T.W ∩ (T.Φ ⁻¹' K_ext)ᶜ)ᶜ`!
  let K_mod : Set complexTwoSpace := (T.W ∩ (T.Φ ⁻¹' K_ext)ᶜ)ᶜ
  have hKmod_cl : IsClosed K_mod := hVgood_open.isClosed_compl
  have hDisj_mod : ∀ j : Fin N, Disjoint K_mod
      (surf.chart '' ((fun u : unitCircle =>
        (surf.sites.torusInclusion p (u, circleParam (fsCornerParamFin N j)), (0 : ℂ))) '' univ)) := by
    intro j; rw [Set.disjoint_left]
    rintro z hz ⟨_, ⟨u, _, rfl⟩, rfl⟩
    apply hz
    refine ⟨hSurf_sub_W ?_, fun hK =>
      Set.disjoint_left.mp (hDisjSlice j) hK ⟨_, ⟨_, ⟨u, trivial, rfl⟩, rfl⟩, rfl⟩⟩
    exact ⟨_, fsCornerParam_mem_surface hp (fsCornerParamFin_mem N j) u, rfl⟩
  obtain ⟨rad, hrad0, hrad1, hInj, hSm, hPw, hSubW, hDisj, hCtr⟩ :=
    fs_exists_cornerTori_family_on_surface surf hp N T.openW hKmod_cl hSurf_sub_W hDisj_mod
  let c_mod : Fin N → twoTorus → complexTwoSpace :=
    fun j => surf.chart ∘ fsCornerTorus surf.sites p (circleParam (fsCornerParamFin N j)) rad
  refine ⟨rad, c_mod, hrad0, hrad1, hSubW, ?_, ?_, ?_, ?_, ?_, ?_, fun j => congrArg T.Φ (hCtr j)⟩
  · intro j x y hEq
    exact hInj j (T.injective (hSubW j ⟨x, rfl⟩) (hSubW j ⟨y, rfl⟩) hEq)
  · intro j
    have hc_mod : Continuous (c_mod j) :=
      continuous_iff_continuousAt.mpr fun q => (hSm j q).continuousAt
    exact T.smooth.continuousOn.comp_continuous hc_mod (fun q => hSubW j ⟨q, rfl⟩)
  · intro i j hij; rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hEq⟩
    have hxy := T.injective (hSubW i ⟨x, rfl⟩) (hSubW j ⟨y, rfl⟩) hEq.symm
    exact Set.disjoint_left.mp (hPw hij) ⟨x, rfl⟩ ⟨y, hxy.symm⟩
  · rintro j _ ⟨x, rfl⟩; exact mem_image_of_mem T.Φ (hSubW j ⟨x, rfl⟩)
  · rintro j _ ⟨x, rfl⟩; exact T.image_sub (mem_image_of_mem T.Φ (hSubW j ⟨x, rfl⟩))
  · intro j; rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ (⟨z, hz, hEq⟩ | hK)
    · have hzx := T.injective (hSurf_sub_W hz) (hSubW j ⟨x, rfl⟩) hEq
      exact Set.disjoint_left.mp (hDisj j) ⟨x, rfl⟩ (Or.inl (hzx ▸ hz))
    · apply Set.disjoint_left.mp (hDisj j) ⟨x, rfl⟩
      exact Or.inr (fun hgood => hgood.2 hK)

/-- Direct export of OAI's commutator meridian-killing criterion on corner tori
(connecting Casson finger moves on `c_mod j` to `HasTrivialMeridian`). -/
theorem l4LDC_cornerTorus_killsMeridian_of_commute
    {V W A : Set complexTwoSpace} {c : twoTorus → complexTwoSpace}
    (hP : PuncturedSquareData V W c)
    (hA : A ∈ 𝓝 (torusCenter c)) (hMaps : MapsTo (centeredTorusChart c) centeredSquare A)
    (hComm : ∀ {G : Type} [Group G] {H : (timeParameter → complexTwoSpace) → G},
      IsPathTransport (A \ W) H →
      Commute (H (circlePath (fun u => c (u, 1)))) (H (circlePath (fun w => c (1, w))))) :
    HasTrivialMeridian A W (torusCenter c) :=
  fsCornerTorus_killsMeridian_of_commute hP hA hMaps hComm

end Stage3CornerToriOnManifold

#print axioms l4LDC_baseCarrier_eq_of_rechart
#print axioms l4LDC_stage3_cancelFrames_preserving_baseCarrier
#print axioms l4LDC_rechart_threeLevel_baseCarrier_eq
#print axioms l4LDC_winding_family_even_plus_parity
#print axioms l4LDC_transport_singlePreOutletCap
#print axioms l4LDC_exists_symmetricKinkTeardrop_params
#print axioms l4LDC_stage3_with_outletDisks_of_posCol1Det
#print axioms l4LDC_rerooted_stage3_cornerTori
#print axioms l4LDC_cornerTorus_killsMeridian_of_commute

end Poincare4DModern.Core
