import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_15_GraftHandleIndex4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global assembly of the Stage-6 replacement charts

The private ambient regions of distinct handles are separated by the
given handle rooms. Within one handle, only its own finite family of
replacement charts needs pairwise separation.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Handlewise

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-- Fresh open subdomains can be obtained precisely when the prescribed
parent model disk already misses the protected source compactum. -/
theorem cdxS1_source_guard_subdomains
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ) :
    (∀ j, Disjoint
      (S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1))
      (cdxS1_protectedDomain P0 k)) ↔
    ∃ U : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false} → Set complexTwoSpace,
      (∀ j, IsOpen (U j)) ∧
      (∀ j, U j ⊆ S0.U_priv k j) ∧
      (∀ j, Disjoint (U j) (cdxS1_protectedDomain P0 k)) ∧
      (∀ j, S0.D_parent k j '' zeroSlice (ball (0 : ℂ) 1) ⊆ U j) := by
  constructor
  · intro h
    let U (j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}) :=
      S0.U_priv k j \ cdxS1_protectedDomain P0 k
    refine ⟨U,fun j => (S0.U_priv_open k j).sdiff
      (cdxS1_protectedDomain_compact P0 k).isClosed,fun _ => sdiff_subset,
      fun _ => disjoint_left.mpr fun _ hx => hx.2,fun j _ hx => ?_⟩
    exact ⟨S0.D_parent_in_U k j hx,disjoint_left.mp (h j) hx⟩
  · rintro ⟨U,_,_,hD,hSub⟩ j
    exact (hD j).mono_left (hSub j)

theorem cdxS1_handlewise_private_disjoint {T : Tower} (dec : SixLevelTowerDecomp T)
    {X : Type*}
    (W : CdxS1PosHandle dec → Set X)
    (V : {j : dec.Stage5Idx // dec.isPlus5 j = false} → Set X)
    (hW : Pairwise fun h h' => Disjoint (W h) (W h'))
    (hV : ∀ h q, V (cdxS1_posHandleStage5Equiv dec ⟨h,q⟩) ⊆ W h)
    (hLocal : ∀ h, Pairwise fun q q' : CdxS1Stage5Tail dec h.1
        (p1bStep3_dualStage2Outlet dec h.2.1) =>
      Disjoint (V (cdxS1_posHandleStage5Equiv dec ⟨h,q⟩))
        (V (cdxS1_posHandleStage5Equiv dec ⟨h,q'⟩))) :
    Pairwise fun j j' => Disjoint (V j) (V j') := by
  let E := cdxS1_posHandleStage5Equiv dec
  intro j j' hne
  obtain ⟨a,rfl⟩ := E.surjective j
  obtain ⟨b,rfl⟩ := E.surjective j'
  rcases a with ⟨h,q⟩
  rcases b with ⟨h',q'⟩
  by_cases he : h = h'
  · subst h'
    exact hLocal h (fun eq => hne (by subst q'; rfl))
  · exact (hW he).mono (hV h q) (hV h' q')

/-- Per-negative-Stage-5 chart packet, separate from the global
pairwise-separation requirement. -/
structure CdxS1GraftAt (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = false}) where
  U_priv : Set complexTwoSpace
  hU_open : IsOpen U_priv
  hU_sub : U_priv ⊆ S0.U_priv k j
  hU_extra : Disjoint U_priv (cdxS1_protectedDomain P0 k)
  V_priv : Set M
  hV_open : IsOpen V_priv
  hV_sub : V_priv ⊆ P0.U_clean k j.1.1
  hV_keep : Disjoint V_priv
    ((C1.T6 k).Φ '' (S0.K_keep k) ∪ range (C1.T6 k).collar.collarMap)
  stage_new : TowerStage .partiallyCapped
  W_new : Set complexTwoSpace
  Φ_new : complexTwoSpace → M
  D_st : stage_new.Outlet → ambientSelfMap
  hW_open : IsOpen W_new
  hStage_W : stage_new.support ⊆ W_new
  hStage_U : stage_new.interiorSupport ⊆ U_priv
  hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_new W_new
  hΦ_inj : InjOn Φ_new W_new
  hΦ_bij : ∀ y ∈ W_new, Bijective (fderiv ℝ (chartAt Euc4 (Φ_new y) ∘ Φ_new) y)
  hΦ_clean : Φ_new '' W_new ⊆ P0.U_clean k j.1.1
  hΦ_int : Φ_new '' stage_new.interiorSupport ⊆ V_priv
  hΦ_germ : Φ_new =ᶠ[𝓝ˢ ((S0.dec k).stage5OutletCircle j.1).support] (C1.T6 k).Φ
  hStage_germ : SameBoundaryGerm stage_new.surface.attachingBoundary.chart
    ((S0.dec k).stage5OutletCircle j.1).chart
  hD_dif : ∀ o, DiffeoOn (D_st o) (zeroSlice closedUnitDisk)
  hD_germ : ∀ o, SameBoundaryGerm (D_st o) (stage_new.outletCircle o).chart
  hD_U : ∀ o, D_st o '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv
  hD_avoid : ∀ o, Disjoint (D_st o '' zeroSlice (ball (0 : ℂ) 1)) stage_new.support
  hD_pw : Pairwise fun o₁ o₂ =>
    Disjoint (D_st o₁ '' zeroSlice (ball (0 : ℂ) 1)) (D_st o₂ '' zeroSlice (ball (0 : ℂ) 1))

/-- Assemble the literal graft input from handlewise separated data. -/
def cdxS1_graftInput_of_handlewise
    (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (W : CdxS1PosHandle (S0.dec k) → Set M)
    (A : ∀ j, CdxS1GraftAt P0 k j)
    (hW : Pairwise fun h h' => Disjoint (W h) (W h'))
    (hV : ∀ h q, (A (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨h,q⟩)).V_priv ⊆ W h)
    (hLocal : ∀ h, Pairwise fun q q' : CdxS1Stage5Tail (S0.dec k) h.1
        (p1bStep3_dualStage2Outlet (S0.dec k) h.2.1) =>
      Disjoint (A (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨h,q⟩)).V_priv
        (A (cdxS1_posHandleStage5Equiv (S0.dec k) ⟨h,q'⟩)).V_priv) :
    CdxS1GraftInput P0 k where
  U_priv := fun j => (A j).U_priv
  hU_open := fun j => (A j).hU_open
  hU_sub := fun j => (A j).hU_sub
  hU_extra := fun j => (A j).hU_extra
  V_priv := fun j => (A j).V_priv
  hV_open := fun j => (A j).hV_open
  hV_sub := fun j => (A j).hV_sub
  hV_keep := fun j => (A j).hV_keep
  hV_pw := cdxS1_handlewise_private_disjoint (S0.dec k) W (fun j => (A j).V_priv) hW hV hLocal
  stage_new := fun j => (A j).stage_new
  W_new := fun j => (A j).W_new
  Φ_new := fun j => (A j).Φ_new
  D_st := fun j => (A j).D_st
  hW_open := fun j => (A j).hW_open
  hStage_W := fun j => (A j).hStage_W
  hStage_U := fun j => (A j).hStage_U
  hΦ_cd := fun j => (A j).hΦ_cd
  hΦ_inj := fun j => (A j).hΦ_inj
  hΦ_bij := fun j => (A j).hΦ_bij
  hΦ_clean := fun j => (A j).hΦ_clean
  hΦ_int := fun j => (A j).hΦ_int
  hΦ_germ := fun j => (A j).hΦ_germ
  hStage_germ := fun j => (A j).hStage_germ
  hD_dif := fun j => (A j).hD_dif
  hD_germ := fun j => (A j).hD_germ
  hD_U := fun j => (A j).hD_U
  hD_avoid := fun j => (A j).hD_avoid
  hD_pw := fun j => (A j).hD_pw

end Handlewise
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_source_guard_subdomains
#print axioms Poincare4DModern.Core.cdxS1_handlewise_private_disjoint
#print axioms Poincare4DModern.Core.cdxS1_graftInput_of_handlewise
