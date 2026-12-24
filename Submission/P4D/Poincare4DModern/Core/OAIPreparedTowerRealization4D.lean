import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAIHeight2GropeReduction4D
import Submission.P4D.Poincare4DModern.Core.OAIControlledCapPreparation4D
import Submission.P4D.Poincare4DModern.Core.OAIFixedProductCollar4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The geometric producer remaining after the proved controlled upper
contraction, cross-body avoidance, local finiteness, relative exterior
π₁-nullity and variable-radius collar construction. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-- Only a fixed common product collar is produced, not the whole
variable-radius family. Actual contracted caps and relative inessential
neighborhoods are supplied by the caller. Cap-cap resolution,
local tower chartability and the fixed collar geometry remain. -/
def P1BPreparedTowerRealization : Prop :=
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
          (CA : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisA j))
          (CB : ∀ (k : OG.κ) (j : Fin (G_W k).stage1.toThickened.genus),
            SmoothCap4D ((G_W k).stage1.toThickened.basisB j))
          (_hCA_sub : ∀ k j, range (CA k j).disc.framing ⊆ N₀ k)
          (_hCB_sub : ∀ k j, range (CB k j).disc.framing ⊆ N₀ k)
          (_hCA_disj : ∀ k j, Disjoint
            ((CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCB_disj : ∀ k j, Disjoint
            ((CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
            (G_W k).stage1.toThickened.thickening)
          (_hCA_int : ∀ k j, (CA k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCB_int : ∀ k j, (CB k j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}
            ⊆ interior (N₀ k))
          (_hCA_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CA k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hCB_cross : ∀ k l, k ≠ l → ∀ j, Disjoint (range (CB k j).disc.framing)
            (G_W l).toEmbeddedCappedGrope4D.bodyCarrier)
          (_hNlf : LocallyFinite N₀)
          (_hRelative : ∀ k, HasInessentialNeighborhood OG.obstacleWExtᶜ
            ((G_W k).toEmbeddedCappedGrope4D.carrier \ range (OG.b_W k).map)),
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            ∃ C : OG.κ → OAIInwardTowerChart M,
              (∀ k, (C k).V ⊆ A k) ∧
              (∀ k, Nonempty (OAIWhitneyFixedCollar (OG.b_W k) (A k)
                ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) (C k)))

/-- Discharge the geometric preparation and all variable-radius collars. -/
theorem P1BLocalTowerRealization_of_prepared
    (h : P1BPreparedTowerRealization) : P1BLocalTowerRealization := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
  obtain ⟨CA,CB,hCA,hCB,hCAd,hCBd,hCAi,hCBi,hCAx,hCBx⟩ :=
    exists_controlled_upperCaps_avoiding_otherBodies OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
      hBody_pw hCapBody_cross
  have hlf := gropeNeighborhoods_locallyFinite OG N₀ hN₀_small G_W hGW_sub
  have hrel k := height2Grope_hasInessentialNeighborhood_exterior OG N₀ hN₀_disj hN₀_small G_W
    hGW_int hN₀_outer hN₀_other k
  obtain ⟨A,hApw,hAsub,hAsmall,C,hC,hfixed⟩ := h ε P OG N₀ hN₀_disj hN₀_small
    G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW
    CA CB hCA hCB hCAd hCBd hCAi hCBi hCAx hCBx hlf hrel
  exact ⟨A,hApw,hAsub,hAsmall,fun k => ⟨(Classical.choice (hfixed k)).toTowerModel (hC k)⟩⟩

theorem hP1B_v2_of_preparedTowerRealization
    (h : P1BPreparedTowerRealization) : hP1B_v2 :=
  hP1B_v2_of_localTowerRealization (P1BLocalTowerRealization_of_prepared h)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BLocalTowerRealization_of_prepared
#print axioms Poincare4DModern.Core.hP1B_v2_of_preparedTowerRealization
