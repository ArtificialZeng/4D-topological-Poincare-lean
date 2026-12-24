import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_37_RichKeepObstacle4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_17_PlusPushRooms4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000

noncomputable section
noncomputable section
namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

/-- A closed buffer missing the base is enough to construct simultaneous
precompact moving rooms containing the entire respective positive
subtree, with both levels of closure clearance. These rooms are in the
old tower chart, avoid every exterior height-3 grope room, and have the
original H5.U scale. No abstract room fitting condition is assumed. -/
theorem cdxUltra3A_rich_buffered_rooms
    (B : Set M) (hB : IsClosed B)
    (hBase : Disjoint B (⋃ k, (P1.T6₁ k).baseCarrier)) :
    let H := P181S3PlusHdl P1.T6₁ P1.dec₁
    ∃ (U R : H → Set M),
      (∀ h, IsOpen (U h)) ∧ (∀ h, IsOpen (R h)) ∧
      (∀ h, (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U h) ∧
      (∀ h, closure (U h) ⊆ R h) ∧
      (∀ h, IsCompact (closure (R h))) ∧
      (∀ h, closure (R h) ⊆ H5.U h.1 ∩ (P1.T6₁ h.1).Φ '' (P1.T6₁ h.1).W) ∧
      (∀ h, Disjoint (closure (R h)) B) ∧
      (∀ h j, Disjoint (closure (R h)) (closure (P1.U_A1 j))) ∧
      Pairwise (fun h j => Disjoint (closure (R h)) (closure (R j))) ∧
      LocallyFinite (fun h => closure (R h)) := by
  classical
  intro H
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hWhLf : LocallyFinite P1.W_h :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      (fun k h => P1.W_h ⟨k,h⟩)
      (fun k h _ hx => p1bStep3_mixedChain_of_mem_H5U (P1.T6₁ k) (P1.hWh_sub_H5U ⟨k,h⟩ hx))
  let Z := ⋃ h, closure (P1.U_A1 h)
  have hZ : IsClosed Z :=
    (hWhLf.subset fun h => (P1.hUA1_cl_sub h).trans sdiff_subset).isClosed_iUnion
      fun _ => isClosed_closure
  obtain ⟨V,hVo,hCV,hVU,hVpw,hVlf⟩ := cdxS2P2_rich_plus_subtree_rooms P1
  let Ω (h : H) := (V h ∩ (P1.T6₁ h.1).Φ '' (P1.T6₁ h.1).W) \ (Z ∪ B)
  have hΩo (h : H) : IsOpen (Ω h) :=
    ((hVo h).inter (P1.T6₁ h.1).openV).sdiff (hZ.union hB)
  have hW (h : H) : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).W := by
    let d := P1.dec₁ h.1
    have hh : (d.h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
      (congrArg Tower.support (d.eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1).trans
        (congrArg Tower.support d.eq₁ ▸ Tower.child_subset _ h.2.1)
    exact hh.trans (subset_union_left.trans (P1.T6₁ h.1).base_sub)
  have hEach (h : H) : ∃ U R : Set M, IsOpen U ∧ IsOpen R ∧
      (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ U ∧
      closure U ⊆ R ∧ IsCompact (closure R) ∧ closure R ⊆ Ω h := by
    let C := (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support
    have hC : IsCompact C :=
      ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).compact_support.image_of_continuousOn
        ((P1.T6₁ h.1).smooth.continuousOn.mono (hW h))
    have hCbase : C ⊆ (P1.T6₁ h.1).baseCarrier := cdxUltra3A_rich_h2_img_sub_base P1 h
    have hCΩ : C ⊆ Ω h := by
      intro x hx
      refine ⟨⟨hCV h hx,image_mono (hW h) hx⟩,?_⟩
      rintro (hz | hb)
      · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
        by_cases hEq : j = h
        · subst j
          exact (P1.hUA1_cl_sub h hj).2 (hCbase hx)
        · exact disjoint_left.mp (P1.hWh_disj_other_h2 j h hEq) (P1.hUA1_cl_sub j hj).1 hx
      · exact disjoint_left.mp hBase hb (mem_iUnion.mpr ⟨h.1,hCbase hx⟩)
    obtain ⟨R,hRo,hCR,hRΩ,hRc⟩ := exists_open_between_and_isCompact_closure hC (hΩo h) hCΩ
    obtain ⟨U,hUo,hCU,hUR,_⟩ := exists_open_between_and_isCompact_closure hC hRo hCR
    exact ⟨U,R,hUo,hRo,hCU,hUR,hRc,hRΩ⟩
  choose U R hUo hRo hCU hUR hRc hRΩ using hEach
  have hRV (h : H) : closure (R h) ⊆ V h := (hRΩ h).trans (sdiff_subset.trans inter_subset_left)
  refine ⟨U,R,hUo,hRo,hCU,hUR,hRc,?_,?_,?_,?_,hVlf.subset hRV⟩
  · intro h
    exact subset_inter ((hRV h).trans (hVU h)) ((hRΩ h).trans (sdiff_subset.trans inter_subset_right))
  · intro h
    exact disjoint_left.mpr fun x hx hb => (hRΩ h hx).2 (Or.inr hb)
  · intro h j
    exact disjoint_left.mpr fun x hx hj => (hRΩ h hx).2 (Or.inl (mem_iUnion.mpr ⟨j,hj⟩))
  · intro h j hn
    exact (hVpw hn).mono (hRV h) (hRV j)
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_rich_buffered_rooms
