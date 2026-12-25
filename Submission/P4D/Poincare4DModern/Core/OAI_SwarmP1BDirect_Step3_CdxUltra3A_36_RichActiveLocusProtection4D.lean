import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_35_RichCap7Protection4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rich protected carriers versus the active push-down locus

Positive terminal cap cores can be kept fixed during tower push-down:
their intersections with the tower are terminal boundaries, disjoint
from every active internal locus. Exterior duals and live slots on the
active handle meet the base only on its regular root surface.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private fplus06c2_regularInterior_disj_towerAboveRoot from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

section RichActiveLocusProtection

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

variable (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)

def cdxUltra3A_richActive (h : CdxUltra3ARichHdl P1) : Set M :=
  (P1.T6₁ h.1).Φ '' p1bStep2_towerActiveAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1)

theorem cdxUltra3A_rich_h2_sub_tower (h : CdxUltra3ARichHdl P1) :
    ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).tower.support := by
  have h1 : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ ((P1.dec₁ h.1).h₁ h.2.1).support :=
    congrArg Tower.support ((P1.dec₁ h.1).eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1
  exact h1.trans (congrArg Tower.support ((P1.dec₁ h.1).eq₁) ▸ Tower.child_subset _ h.2.1)

theorem cdxUltra3A_rich_h2_adm (h : CdxUltra3ARichHdl P1) :
    ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).Admissible := by
  let dec := P1.dec₁ h.1
  have h1 : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ (P1.T6₁ h.1).admissible
  have h2 : (Tower.attach (dec.r₂ h.2.1) (dec.h₂ h.2.1)).Admissible := dec.eq₂ h.2.1 ▸ h1.sub h.2.1
  exact h2.sub h.2.2.1

theorem cdxUltra3A_richActive_sub_h2 (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_richActive P1 h ⊆ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support :=
  image_mono ((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (cdxUltra3A_rich_h2_adm P1 h)).trans
    ((p1bStep2_towerAboveRoot_sub_interior (cdxUltra3A_rich_h2_adm P1 h)).trans (Tower.nostrict _)))

theorem cdxUltra3A_richActive_sub_base (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_richActive P1 h ⊆ (P1.T6₁ h.1).baseCarrier := by
  intro x hx
  rcases cdxUltra3A_richActive_sub_h2 P1 h hx with ⟨z,hz,rfl⟩
  exact Or.inl ⟨z,Or.inl (cdxUltra3A_rich_h2_sub_tower P1 h hz),rfl⟩

theorem cdxUltra3A_richActive_sub_nonReg (h : CdxUltra3ARichHdl P1) :
    cdxUltra3A_richActive P1 h ⊆ (P1.T6₁ h.1).baseCarrier \
      (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior) := by
  intro x hx
  refine ⟨cdxUltra3A_richActive_sub_base P1 h hx, ?_⟩
  rcases hx with ⟨z,hz,rfl⟩
  rintro ⟨w,hw,hEq⟩
  let dec := P1.dec₁ h.1
  have hAdm : (Tower.attach (dec.r₃ h.2.1 h.2.2.1) (dec.h₃ h.2.1 h.2.2.1)).Admissible :=
    dec.eq₃ h.2.1 h.2.2.1 ▸ cdxUltra3A_rich_h2_adm P1 h
  have hzA := p1bStep2_towerActiveAboveRoot_sub_aboveRoot (cdxUltra3A_rich_h2_adm P1 h) hz
  have hzT : z ∈ (P1.T6₁ h.1).tower.support := cdxUltra3A_rich_h2_sub_tower P1 h
    ((p1bStep2_towerAboveRoot_sub_interior (cdxUltra3A_rich_h2_adm P1 h)).trans (Tower.nostrict _) hzA)
  have hwT : w ∈ (P1.T6₁ h.1).tower.support := cdxUltra3A_rich_h2_sub_tower P1 h (by
    rw [dec.eq₃ h.2.1 h.2.2.1]
    exact Tower.stage _ ((dec.r₃ h.2.1 h.2.2.1).body (image_mono (by exact fun _ hy => hy.1.1) hw)))
  have hwz := (P1.T6₁ h.1).injective ((P1.T6₁ h.1).base_sub (Or.inl hwT))
    ((P1.T6₁ h.1).base_sub (Or.inl hzT)) hEq
  have hz' : z ∈ p1bStep2_towerAboveRoot (Tower.attach (dec.r₃ h.2.1 h.2.2.1) (dec.h₃ h.2.1 h.2.2.1)) :=
    dec.eq₃ h.2.1 h.2.2.1 ▸ hzA
  exact disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot _ _ hAdm) hw (hwz.symm ▸ hz')

/-- The active locus is nested into that of the original tower. -/
theorem cdxUltra3A_rich_h2_active_sub_full (h : CdxUltra3ARichHdl P1) :
    p1bStep2_towerActiveAboveRoot ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1) ⊆
      p1bStep2_towerActiveAboveRoot (P1.T6₁ h.1).tower := by
  let dec := P1.dec₁ h.1
  have h1 : p1bStep2_towerActiveAboveRoot (dec.h₂ h.2.1 h.2.2.1) ⊆
      p1bStep2_towerActiveAboveRoot (dec.h₁ h.2.1) := by
    intro x hx
    rw [dec.eq₂ h.2.1,p1bStep2_towerActiveAboveRoot]
    exact Or.inl (mem_iUnion.mpr ⟨h.2.2.1, Or.inr hx⟩)
  have h2 : p1bStep2_towerActiveAboveRoot (dec.h₁ h.2.1) ⊆
      p1bStep2_towerActiveAboveRoot (P1.T6₁ h.1).tower := by
    intro x hx
    rw [dec.eq₁,p1bStep2_towerActiveAboveRoot]
    exact Or.inl (mem_iUnion.mpr ⟨h.2.1, Or.inr hx⟩)
  exact h1.trans h2

theorem cdxUltra3A_richCap7_disj_active
    (a : CdxUltra3APlusTerm P1) (h : CdxUltra3ARichHdl P1) :
    Disjoint (range (P1.cap7_pos a.1 a.2).disc.disc.core) (cdxUltra3A_richActive P1 h) := by
  by_cases hne : a.1 = h.1
  · rcases a with ⟨l,t⟩
    dsimp only at hne
    subst l
    rw [disjoint_left]
    rintro _ ⟨u,rfl⟩ hy
    have hB := cdxUltra3A_richActive_sub_base P1 h hy
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hc := (P1.cap7_pos h.1 t).disc.disc.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)
      exact cdxUltra3A_richCap7_open_own P1 ⟨h.1,t⟩ u.1 hu (hc.symm ▸ hB)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hb : (P1.cap7_pos h.1 t).disc.disc.core u ∈
          (P1.T6₁ h.1).Φ '' ((P1.T6₁ h.1).tower.terminalBoundary t.1).support := by
        rw [← p1bStep3_outletDisk_core_bdy_eq (P1.cap7_pos h.1 t)]
        exact ⟨u,hu1,rfl⟩
      rcases hb with ⟨z,hz,hzEq⟩
      rcases hy with ⟨w,hw,hwEq⟩
      have hzW : z ∈ (P1.T6₁ h.1).W := (P1.T6₁ h.1).base_sub (Or.inl ((P1.T6₁ h.1).tower.outlet_subset t.1 hz))
      have hwW : w ∈ (P1.T6₁ h.1).W := (P1.T6₁ h.1).base_sub (Or.inl
        (cdxUltra3A_rich_h2_sub_tower P1 h
          (((p1bStep2_towerActiveAboveRoot_sub_aboveRoot (cdxUltra3A_rich_h2_adm P1 h)).trans
            ((p1bStep2_towerAboveRoot_sub_interior (cdxUltra3A_rich_h2_adm P1 h)).trans (Tower.nostrict _))) hw)))
      have hzw := (P1.T6₁ h.1).injective hzW hwW (hzEq.trans hwEq.symm)
      exact disjoint_left.mp (p1bStep2_terminalBoundary_disj_activeAboveRoot (P1.T6₁ h.1).admissible t.1)
        (hzw ▸ hz) (cdxUltra3A_rich_h2_active_sub_full P1 h hw)
  · exact (cdxUltra3A_richCap7_foreign_base P1 a h.1 hne).mono_right (cdxUltra3A_richActive_sub_base P1 h)

theorem cdxUltra3A_richRooms_disj_active
    (h : CdxUltra3ARichHdl P1) :
    (∀ q, Disjoint (closure (P1.U_A1 q)) (cdxUltra3A_richActive P1 h)) ∧
    (∀ q, Disjoint (range (P1.D_pos3 q).disc.core) (cdxUltra3A_richActive P1 h)) ∧
    (∀ q, Disjoint (P1.slot_r3 q).closedCarrier (cdxUltra3A_richActive P1 h)) := by
  refine ⟨fun q => ?_,fun q => ?_,fun q => ?_⟩
  · by_cases he : q = h
    · subst q
      exact disjoint_left.mpr fun _ hx hy => (P1.hUA1_cl_sub h hx).2 (cdxUltra3A_richActive_sub_base P1 h hy)
    · exact (P1.hWh_disj_other_h2 q h he).mono ((P1.hUA1_cl_sub q).trans sdiff_subset)
        (cdxUltra3A_richActive_sub_h2 P1 h)
  · by_cases he : q = h
    · subst q
      exact (cdxUltra3A_richDpos3_disj_base_nonReg P1 h).mono_right (cdxUltra3A_richActive_sub_nonReg P1 h)
    · exact (P1.hWh_disj_other_h2 q h he).mono
        ((P1.D_pos3 q).disc.range_core_subset.trans ((P1.hDpos3_sub_Vext q).trans (P1.hVext_sub_W q)))
        (cdxUltra3A_richActive_sub_h2 P1 h)
  · by_cases he : q = h
    · subst q
      exact (p1bStep3_uniDual_03D2_slot_disj_base_nonReg (P1.slot_r3 h)).mono_right (cdxUltra3A_richActive_sub_nonReg P1 h)
    · exact (P1.hWh_disj_other_h2 q h he).mono (P1.slot_r3 q).closedCarrier_sub_U (cdxUltra3A_richActive_sub_h2 P1 h)

end RichActiveLocusProtection
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_rich_h2_sub_tower
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_h2_adm
#print axioms Poincare4DModern.Core.cdxUltra3A_richActive_sub_h2
#print axioms Poincare4DModern.Core.cdxUltra3A_richActive_sub_base
#print axioms Poincare4DModern.Core.cdxUltra3A_richActive_sub_nonReg
#print axioms Poincare4DModern.Core.cdxUltra3A_rich_h2_active_sub_full
#print axioms Poincare4DModern.Core.cdxUltra3A_richCap7_disj_active
#print axioms Poincare4DModern.Core.cdxUltra3A_richRooms_disj_active
