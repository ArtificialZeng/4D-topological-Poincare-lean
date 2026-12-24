import Submission.P4D.Port436
import Submission.P4D.ClosedIntervalAdjoining
import Submission.P4D.SourceChartDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Transport actual local shell germs back through the original chart.
All spatial and interval carriers remain literal original sets. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms
open LashofRegularGermSSet (Parameter)
namespace LashofOriginalShellAdjoining

variable {E N M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace N] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E N] [ChartedSpace E M] [ChartedSpace E Q]
  [TopologicalSpace.MetrizableSpace N] [TopologicalSpace.MetrizableSpace M]

omit [TopologicalSpace.MetrizableSpace N] [TopologicalSpace.MetrizableSpace M] in
private theorem regular_pullback_restrict {P : Type} [TopologicalSpace P]
    {X C : Set N} {Y K : Set M} (e : OpenPartialHomeomorph N M)
    (hXC : X ⊆ C) (hYK : Y ⊆ K) (hC : C ⊆ e.source)
    (hXY : MapsTo e X Y) (hCK : MapsTo e C K)
    (f : LashofRegularGerms.Germ P M Q K) :
    LashofRegularSourceChart.pullbackTo e (hXC.trans hC) hXY
      (LashofLocalGermRestriction.restrict hYK f) =
    LashofLocalGermRestriction.restrict hXC
      (LashofRegularSourceChart.pullbackTo e hC hCK f) := by
  induction f using Quotient.inductionOn with
  | h f => rfl

omit [TopologicalSpace.MetrizableSpace N] [TopologicalSpace.MetrizableSpace M] in
private theorem formal_pullback_restrict {P : Type} [TopologicalSpace P]
    {X C : Set N} {Y K : Set M} (e : OpenPartialHomeomorph N M)
    (hXC : X ⊆ C) (hYK : Y ⊆ K) (hC : C ⊆ e.source)
    (hXY : MapsTo e X Y) (hCK : MapsTo e C K)
    (f : FormalGerm (E := E) P M Q K) :
    LashofFormalSourceChart.pullbackTo e (hXC.trans hC) hXY (LashofFormalSpatialGerms.restrict hYK f) =
      LashofFormalSpatialGerms.restrict hXC (LashofFormalSourceChart.pullbackTo e hC hCK f) := by
  induction f using Quotient.inductionOn with
  | h f => rfl

/-- The actual returned local germs have image-carrier germs with the same
original two endpoints and trace restrictions. No local inverse or derivative
naturality law is supplied by the caller. -/
theorem transport_actual_shell_germs
    (e : OpenPartialHomeomorph N M) {X S C : Set N} {A K : Set M}
    (hXS : X ⊆ S) (hSC : S ⊆ C) (hC : C ⊆ e.source)
    (hXA : MapsTo e X A) (hCK : MapsTo e C K)
    (fOld : LashofRegularGerms.Germ (Parameter ⦋0⦌) M Q A)
    (φ : FormalGerm (E := E) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalGerm (E := E) unitInterval M Q A)
    (f : LashofRegularGerms.Germ (Parameter ⦋0⦌) N Q S)
    (H : FormalGerm (E := E) unitInterval N Q S)
    (hf : LashofLocalGermRestriction.restrict hXS f =
      LashofRegularSourceChart.pullbackTo e (hXS.trans (hSC.trans hC)) hXA fOld)
    (h₀ : reparam H (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
      regularDifferential (E := E) f)
    (h₁ : reparam H (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
      LashofFormalSpatialGerms.restrict hSC (LashofFormalSourceChart.pullbackTo e hC hCK φ))
    (hH : LashofFormalSpatialGerms.restrict hXS H =
      LashofFormalSourceChart.pullbackTo e (hXS.trans (hSC.trans hC)) hXA hOld) :
    ∃ (F : LashofRegularGerms.Germ (Parameter ⦋0⦌) M Q (e '' S))
      (G : FormalGerm (E := E) unitInterval M Q (e '' S)),
      LashofLocalGermRestriction.restrict (image_mono hXS) F =
        LashofLocalGermRestriction.restrict (by rintro y ⟨x,hx,rfl⟩; exact hXA hx) fOld ∧
      reparam G (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval)) =
        regularDifferential (E := E) F ∧
      reparam G (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval)) =
        LashofFormalSpatialGerms.restrict (by rintro y ⟨x,hx,rfl⟩; exact hCK (hSC hx)) φ ∧
      LashofFormalSpatialGerms.restrict (image_mono hXS) G =
        LashofFormalSpatialGerms.restrict (by rintro y ⟨x,hx,rfl⟩; exact hXA hx) hOld := by
  have hS : S ⊆ e.source := hSC.trans hC
  have hX : X ⊆ e.source := hXS.trans hS
  have hY : e '' S ⊆ e.symm.source := by
    rintro y ⟨x,hx,rfl⟩
    exact e.map_source (hS hx)
  have hT : e '' X ⊆ e.symm.source := (image_mono hXS).trans hY
  have hSY : MapsTo e S (e '' S) := fun _ hx => mem_image_of_mem e hx
  have hYS : MapsTo e.symm (e '' S) S := by
    rintro y ⟨x,hx,rfl⟩
    simpa only [e.left_inv (hS hx)] using hx
  have hXT : MapsTo e X (e '' X) := fun _ hx => mem_image_of_mem e hx
  have hTX : MapsTo e.symm (e '' X) X := by
    rintro y ⟨x,hx,rfl⟩
    simpa only [e.left_inv (hX hx)] using hx
  have hTA : e '' X ⊆ A := by
    rintro y ⟨x,hx,rfl⟩
    exact hXA hx
  have hYK : e '' S ⊆ K := by
    rintro y ⟨x,hx,rfl⟩
    exact hCK (hSC hx)
  let F := LashofRegularSourceChart.pullbackTo e.symm hY hYS f
  let G := LashofFormalSourceChart.pullbackTo e.symm hY hYS H
  have hFG : LashofRegularSourceChart.pullbackTo e hS hSY F = f :=
    LashofRegularSourceChart.pullbackTo_symm e hS hY hSY hYS f
  have hGG : LashofFormalSourceChart.pullbackTo e hS hSY G = H :=
    LashofFormalSourceChart.pullbackTo_symm e.symm hY hS hYS hSY H
  refine ⟨F,G,?_,?_,?_,?_⟩
  · have h := regular_pullback_restrict e hXS (image_mono hXS) hS hXT hSY F
    rw [hFG,hf] at h
    have hOldEq : LashofRegularSourceChart.pullbackTo e hX hXT
        (LashofLocalGermRestriction.restrict hTA fOld) =
        LashofRegularSourceChart.pullbackTo e hX hXA fOld := by
      induction fOld using Quotient.inductionOn with
      | h r => rfl
    have hh := congrArg (LashofRegularSourceChart.pullbackTo e.symm hT hTX)
      (h.trans hOldEq.symm)
    exact (LashofRegularSourceChart.pullbackTo_symm e.symm hT hX hTX hXT _).symm.trans
      (hh.trans (LashofRegularSourceChart.pullbackTo_symm e.symm hT hX hTX hXT _))
  · dsimp only [G,F]
    exact (LashofFormalSourceChart.pullbackTo_reparam e.symm hY hYS H _).symm.trans
      ((congrArg (LashofFormalSourceChart.pullbackTo e.symm hY hYS) h₀).trans
        (LashofSourceChartDifferential.pullbackTo_regularDifferential e.symm hY hYS f))
  · dsimp only [G]
    have heq : LashofFormalSpatialGerms.restrict hSC (LashofFormalSourceChart.pullbackTo e hC hCK φ) =
        LashofFormalSourceChart.pullbackTo e hS hSY (LashofFormalSpatialGerms.restrict hYK φ) := by
      induction φ using Quotient.inductionOn with
      | h r => rfl
    exact (LashofFormalSourceChart.pullbackTo_reparam e.symm hY hYS H _).symm.trans
      ((congrArg (LashofFormalSourceChart.pullbackTo e.symm hY hYS) (h₁.trans heq)).trans
        (LashofFormalSourceChart.pullbackTo_symm e hS hY hSY hYS _))
  · have h := formal_pullback_restrict e hXS (image_mono hXS) hS hXT hSY G
    rw [hGG,hH] at h
    have hOldEq : LashofFormalSourceChart.pullbackTo e hX hXT
        (LashofFormalSpatialGerms.restrict hTA hOld) = LashofFormalSourceChart.pullbackTo e hX hXA hOld := by
      induction hOld using Quotient.inductionOn with
      | h r => rfl
    have hh := congrArg (LashofFormalSourceChart.pullbackTo e.symm hT hTX)
      (h.trans hOldEq.symm)
    exact (LashofFormalSourceChart.pullbackTo_symm e hX hT hXT hTX _).symm.trans
      (hh.trans (LashofFormalSourceChart.pullbackTo_symm e hX hT hXT hTX _))

/-- Pull back the original old representatives, preserving their actual
endpoint equations for the local whole-cell-formal-input producer. -/
theorem pullback_original_old_endpoints
    (e : OpenPartialHomeomorph N M) {X C : Set N} {A K : Set M}
    (hXC : X ⊆ C) (hC : C ⊆ e.source) (hAK : A ⊆ K)
    (hXA : MapsTo e X A) (hCK : MapsTo e C K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q A)
    (φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalRepresentative (E := E) unitInterval M Q A)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := E) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hAK φ)) :
    let fX := LashofRegularSourceChart.pullbackRepresentative e (hXC.trans hC) hXA fOld
    let φC := LashofFormalSourceChart.pullbackRepresentativeTo e hC hCK φ
    let HX := LashofFormalSourceChart.pullbackRepresentativeTo e (hXC.trans hC) hXA hOld
    germ (HX.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := E) fX) ∧
    germ (HX.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hXC φC) := by
  constructor
  · exact (LashofFormalSourceChart.pullbackTo_reparam e (hXC.trans hC) hXA
        (germ hOld) _).symm.trans
      ((congrArg (LashofFormalSourceChart.pullbackTo e (hXC.trans hC) hXA) h₀).trans
        (LashofSourceChartDifferential.pullbackTo_regularDifferential e (hXC.trans hC) hXA
          (LashofRegularGerms.germ fOld)))
  · exact (LashofFormalSourceChart.pullbackTo_reparam e (hXC.trans hC) hXA
        (germ hOld) _).symm.trans
      (congrArg (LashofFormalSourceChart.pullbackTo e (hXC.trans hC) hXA) h₁)

#print axioms pullback_original_old_endpoints

#print axioms regular_pullback_restrict
#print axioms formal_pullback_restrict
#print axioms transport_actual_shell_germs
end LashofOriginalShellAdjoining
