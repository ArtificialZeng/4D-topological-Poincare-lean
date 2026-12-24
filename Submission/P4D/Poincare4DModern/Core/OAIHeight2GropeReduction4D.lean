import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAITowerWhitneyBridge4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The residual geometric producer for Pillar 1B. It produces separated
chart/tower models and annular adapters, not locally flat disks or Whitney
moves. The latter are derived by the OAI disk theorem and the rebased
Prop.16.1 consumer. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- Produce the OAI local models from the height-2 grope family. Supports
may expand into the open exterior but must preserve the old collar exclusions
and remain control-small. This is the remaining mathematical producer. -/
def P1BLocalTowerRealization : Prop :=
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
          ∃ A : OG.κ → Set M,
            Pairwise (fun i j => Disjoint (A i) (A j)) ∧
            (∀ k, A k ⊆ N₀ k ∪ OG.obstacleWExtᶜ) ∧
            (∀ k, HasControlDiameter r ε_int (A k)) ∧
            (∀ k, Nonempty (OAIWhitneyTowerModel (OG.b_W k) (A k)
              ((OG.outerCollar k).collarMap '' outerCollarInnerOpen)))

/-- Control and obstacle preservation for the permitted enlargement of each
grope neighborhood. -/
lemma oaiSupport_avoids
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (OG : TwoScaleProp16_1Output P δ_out η_fill)
    (N₀ : OG.κ → Set M)
    (hN₀_disj : ∀ k, Disjoint (N₀ k) OG.obstacleW)
    (hN₀_outer : ∀ k₁ k₂, Disjoint (N₀ k₁) ((OG.outerCollar k₂).collarMap '' outerCollarOuterHalf))
    {k : OG.κ} {A : Set M} (hsub : A ⊆ N₀ k ∪ OG.obstacleWExtᶜ) :
    Disjoint A OG.obstacleW ∧
      ∀ j, Disjoint ((OG.outerCollar j).collarMap '' outerCollarOuterHalf) A := by
  constructor
  · rw [Set.disjoint_left]
    intro x hx hobs
    rcases hsub hx with hN | hExt
    · exact Set.disjoint_left.mp (hN₀_disj k) hN hobs
    · exact hExt (Or.inl hobs)
  · intro j
    rw [Set.disjoint_left]
    intro x hout hx
    rcases hsub hx with hN | hExt
    · exact Set.disjoint_left.mp (hN₀_outer k j) hN hout
    · rcases hout with ⟨p, hp, rfl⟩
      have hp' : p ∈ outerCollarClosedHalf := le_of_lt (show (1/2 : ℝ) < ‖(p.1.1 : Euc2)‖ from hp)
      exact hExt (Or.inr (Set.mem_iUnion.mpr ⟨j,p,hp',rfl⟩))

/-- The OAI route reduces the entire revised second pillar to the local
geometric realization above. -/
theorem hP1B_v2_of_localTowerRealization
    (hTower : P1BLocalTowerRealization) : hP1B_v2 := by
  intro ε ε_W ε_int ε_T ε₁ η_fill η₀ δ_out M _ _ _ _ r δ_geom K ι P OG
    N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int hN₀_outer hN₀_other hBody_pw
    hCapBody_cross hInner_GW
  obtain ⟨A,hA_pw,hA_sub,hA_small,hModel⟩ :=
    hTower ε P OG N₀ hN₀_disj hN₀_small G_W hGW_sub hGW_int
      hN₀_outer hN₀_other hBody_pw hCapBody_cross hInner_GW
  have hav k := oaiSupport_avoids OG N₀ hN₀_disj hN₀_outer (hA_sub k)
  have hex k := (Classical.choice (hModel k)).exists_flat_framed (hav k).1
  choose W_int hW_sub hW_inner using hex
  exact flatFramedDiskFamilyOutput_of_twoScaleProp16_1_and_flat_interior_discs_v2 ε P OG W_int
    (fun i j hij => (hA_pw hij).mono (hW_sub i) (hW_sub j))
    (fun k => (hA_small k).mono (hW_sub k))
    (fun k j => ((hav k).2 j).mono_right (hW_sub k))
    hW_inner

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.hP1B_v2_of_localTowerRealization
