import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Revised two-pillar interface. N3: one extra chain-3 loss before the Prop. 16.1
output radius. A4: the separate clean transverse sphere is not an input to the
local filling route. All other geometric handover clauses are retained. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Topology unitInterval Manifold ContDiff BigOperators

def hP1A_v2 : Prop :=
      ∀ (η_fill : ControlRadius),
        let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
        let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
        ∃ (δ_geom : ControlRadius),
          ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
            [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
            (r : M → HalfLine) (K : Set M) (ι : Type)
            (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι),
            ∃ (OG : TwoScaleProp16_1Output P δ_out η_fill)
              (N₀ : OG.κ → Set M)
              (G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)),
              (∀ k, Disjoint (N₀ k) OG.obstacleW) ∧
              (∀ k, HasControlDiameter r (gropeHeightRaisingRadius δ_out) (N₀ k)) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
              (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (OG.b_W k).map ⊆ interior (N₀ k)) ∧
              (∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (N₀ k₁) (Set.range (OG.outerCollar k₂).collarMap)) ∧
              Pairwise (fun k₁ k₂ =>
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.bodyCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k₁ k₂, k₁ ≠ k₂ →
                Disjoint (G_W k₁).toEmbeddedCappedGrope4D.capsCarrier
                  (G_W k₂).toEmbeddedCappedGrope4D.bodyCarrier) ∧
              (∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
                (G_W k).stage1.toThickened.intSet)

def hP1B_v2 : Prop :=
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
            (G_W k).stage1.toThickened.intSet),
          Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε)

/-- Existing flat-interior assembly, re-proved at the smaller output radius. -/
theorem flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2
    (ε : ControlRadius) :
    let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
    let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
    let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
    let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
    let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
    let η₀ : ControlRadius := chainControlRadius (chainControlRadius η_fill 3 (by omega)) 5 (by omega)
    let δ_out : ControlRadius := chainControlRadius η₀ 2 (by omega)
    ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {δ₀ : ControlRadius} {K : Set M} {ι : Type}
      (P : TwoScaleGenuineSmoothCInfDETInput r δ₀ K ι)
      (OG : TwoScaleProp16_1Output P δ_out η_fill)
      (W_int : ∀ k : OG.κ, FlatFramedDiskEmbedding (OG.b_W k))
      (_hWint_pw : Pairwise (fun k₁ k₂ => Disjoint (Set.range (W_int k₁).map) (Set.range (W_int k₂).map)))
      (_hWint_small : ∀ k, HasControlDiameter r ε_int (Set.range (W_int k).map))
      (_hWint_outer : ∀ k₁ k₂, Disjoint ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf)
        (Set.range (W_int k₁).map))
      (_hWint_inner : ∀ k, (OG.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (W_int k).map '' handleInterior),
      Nonempty (FlatFramedDiskFamilyOutput r K ι P.boundary ε) := by
  intro ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ₀ K ι P OG W_int hWint_pw hWint_small
    hWint_outer hWint_inner
  have hδ_le_η₀ : ∀ t : HalfLine, δ_out t ≤ η₀ t := chainControlRadius_le_self η₀ (by omega)
  have hη₀_le_ηf : ∀ t : HalfLine, η₀ t ≤ η_fill t := fun t =>
    (chainControlRadius_le_self (chainControlRadius η_fill 3 (by omega)) (by omega) t).trans
      (chainControlRadius_le_self η_fill (by omega) t)
  have hδ_le_ηf : ∀ t : HalfLine, δ_out t ≤ η_fill t := fun t => (hδ_le_η₀ t).trans (hη₀_le_ηf t)
  have hηf_le_ε₁ : ∀ t : HalfLine, η_fill t ≤ ε₁ t := chainControlRadius_le_self ε₁ (by omega)
  have hε₁_le_εT : ∀ t : HalfLine, ε₁ t ≤ ε_T t := chainControlRadius_le_self ε_T (by omega)
  have hεT_le_εint : ∀ t : HalfLine, ε_T t ≤ ε_int t := chainControlRadius_le_self ε_int (by omega)
  have hεint_le_εW : ∀ t : HalfLine, ε_int t ≤ ε_W t := chainControlRadius_le_self ε_W (by omega)
  have hδ_le_εint : ∀ t : HalfLine, δ_out t ≤ ε_int t := fun t =>
    ((hδ_le_ηf t).trans (hηf_le_ε₁ t)).trans ((hε₁_le_εT t).trans (hεT_le_εint t))
  have hδ_le_εW : ∀ t : HalfLine, δ_out t ≤ ε_W t := fun t => (hδ_le_εint t).trans (hεint_le_εW t)
  have hlc : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hWint_lf : LocallyFinite (fun k => Set.range (W_int k).map) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r OG.whitney_lf ?_
    intro R
    let K_hl : Set HalfLine := (Subtype.val : HalfLine → ℝ) ⁻¹' Set.Icc (0 : ℝ) (max 0 R)
    have hK_hl_cpt : IsCompact K_hl :=
      (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    obtain ⟨B, hB⟩ := hK_hl_cpt.exists_bound_of_continuousOn ε_int.continuous_toFun.continuousOn
    refine ⟨max 0 R + max 0 B, fun k x hxW hrx => ?_⟩
    let p₀ : attachingRegion := ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
    let y₀ : M := (OG.b_W k).map p₀
    have hy₀_whit : y₀ ∈ Set.range (OG.whitney k).framing := ⟨p₀.1, (OG.whitney k).agrees_boundary p₀⟩
    have hy₀_W : y₀ ∈ Set.range (W_int k).map := ⟨p₀.1, (W_int k).agrees_boundary p₀⟩
    have hdist : dist (r x) (r y₀) < ε_int (r x) := hWint_small k x hxW y₀ hy₀_W
    have hrx_mem : r x ∈ K_hl := ⟨(r x).2, hrx.trans (le_max_right _ _)⟩
    have hεB : ε_int (r x) ≤ B := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB (r x) hrx_mem)
    have hsub : |(r x).1 - (r y₀).1| < ε_int (r x) := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
    have hy_le : (r y₀).1 ≤ max 0 R + max 0 B := by
      have h1 := (abs_lt.mp hsub).1
      have hR0 : R ≤ max 0 R := le_max_right _ _
      have hB0 : B ≤ max 0 B := le_max_right _ _
      linarith
    exact ⟨y₀, hy₀_whit, hy_le⟩
  obtain ⟨Ext⟩ := OG.collar_extension_of_flat_interior ε hδ_le_εint W_int
    (fun k => (W_int k).disjoint_obstacle)
    hWint_outer hWint_inner hWint_pw hWint_lf hWint_small
  exact flatFramedDiskFamilyOutput_of_immersed_discs_and_disjoint_flat_whitney_discs
    P.continuous_r P.proper_r P.boundary OG.disc'
    (fun i => hasControlDiameter_mono_radius hδ_le_εW (OG.disc'_small i))
    OG.disc'_lf OG.framing_open_on_interior
    Ext.b_W_K Ext.W_full Ext.W_full_pw Ext.W_full_lf Ext.W_full_small Ext.W_full_avoid_bdy
    Ext.movingDisc Ext.movingPatch Ext.movingPatch_open Ext.movingPatch_maps Ext.movingPatch_fr
    Ext.outside_emb Ext.moving_inj Ext.moving_A' Ext.stationary_B Ext.stationary_inj

/-- The revised pillar pair still implies the frozen DET consumer. -/
theorem twoScaleGenuineSmoothCInfDETStatement_of_v2
    (hA : hP1A_v2) (hB : hP1B_v2) :
    TwoScaleGenuineSmoothCInfDETStatement := by
  intro ε
  let ε_W : ControlRadius := chainControlRadius ε 3 (by omega)
  let ε_int : ControlRadius := chainControlRadius ε_W 3 (by omega)
  let ε_T : ControlRadius := chainControlRadius ε_int 3 (by omega)
  let ε₁ : ControlRadius := chainControlRadius ε_T 3 (by omega)
  let η_fill : ControlRadius := chainControlRadius ε₁ 4 (by omega)
  obtain ⟨δ_geom, h16⟩ := hA η_fill
  refine ⟨δ_geom, fun r K ι P => ?_⟩
  obtain ⟨OG, N₀, G_W, hN₀_disj, hN₀_small, hGW_sub, hGW_int,
    hN₀_outer, hN₀_other, hBody_pw, hCapBody_cross, hInner_GW⟩ := h16 r K ι P
  exact hB ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
    hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.twoScaleGenuineSmoothCInfDETStatement_of_v2
#print axioms Poincare4DModern.Core.flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2
