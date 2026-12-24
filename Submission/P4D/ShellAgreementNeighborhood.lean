import Submission.P4D.Port436
import Submission.P4D.SourceChartDifferential
import Submission.P4D.IntervalCoordinateMaps

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Enlarge only the spatial carrier of existing representatives, using the
actual open endpoint-agreement witnesses. Their domains/maps are unchanged. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Simplicial ContinuousMap
open LashofFormalSpatialGerms
open LashofRegularGermSSet (Parameter)
namespace LashofOriginalShellComparison

variable {E P M Q : Type} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] [ChartedSpace E M] [ChartedSpace E Q]
  {X Y : Set M}

def formalCarrier (F : FormalRepresentative (E := E) P M Q X)
    (hY : Y ⊆ F.domain) : FormalRepresentative (E := E) P M Q Y :=
  {F with contains := hY}

def regularCarrier (f : LashofRegularGerms.Representative P M Q X)
    (hY : Y ⊆ f.domain) : LashofRegularGerms.Representative P M Q Y :=
  {f with contains := hY}

@[simp] theorem restrict_formalCarrier (F : FormalRepresentative (E := E) P M Q X)
    (hY : Y ⊆ F.domain) (hXY : X ⊆ Y) :
    restrict hXY (germ (formalCarrier F hY)) = germ F := rfl

@[simp] theorem restrict_regularCarrier (f : LashofRegularGerms.Representative P M Q X)
    (hY : Y ⊆ f.domain) (hXY : X ⊆ Y) :
    LashofLocalGermRestriction.restrict hXY
      (LashofRegularGerms.germ (regularCarrier f hY)) = LashofRegularGerms.germ f := rfl

variable [TopologicalSpace.MetrizableSpace M] {A C : Set M}

theorem exists_old_agreement_neighborhood (hAC : A ⊆ C)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q A)
    (Φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q C)
    (hOld : FormalRepresentative (E := E) unitInterval M Q A)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := E) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hAC Φ)) :
    ∃ (V : TopologicalSpace.Opens M) (_hAV : A ⊆ V)
      (hfV : (V : Set M) ⊆ fOld.domain)
      (hhV : (V : Set M) ⊆ hOld.domain)
      (hΦV : (V : Set M) ⊆ Φ.domain),
      germ ((formalCarrier hOld hhV).reparam
        (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
          regularDifferential (E := E) (LashofRegularGerms.germ (regularCarrier fOld hfV)) ∧
      germ ((formalCarrier hOld hhV).reparam
        (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
          germ (formalCarrier Φ hΦV) := by
  obtain ⟨W₀,hA₀,h₀H,h₀f,S₀,hS₀,hs₀,he₀⟩ := (germ_eq_iff _ _).mp h₀
  obtain ⟨W₁,hA₁,h₁H,h₁Φ,S₁,hS₁,hs₁,he₁⟩ := (germ_eq_iff _ _).mp h₁
  let V := W₀ ⊓ W₁
  have hfV : (V : Set M) ⊆ fOld.domain := fun _ hx => h₀f hx.1
  have hhV : (V : Set M) ⊆ hOld.domain := fun _ hx => h₀H hx.1
  have hΦV : (V : Set M) ⊆ Φ.domain := fun _ hx => h₁Φ hx.2
  refine ⟨V,(fun _ hx => ⟨hA₀ hx,hA₁ hx⟩),hfV,hhV,hΦV,?_,?_⟩
  · apply Quotient.sound
    exact ⟨W₀,inf_le_left,h₀H,h₀f,S₀,hS₀,hs₀,he₀⟩
  · apply Quotient.sound
    exact ⟨W₁,inf_le_right,h₁H,h₁Φ,S₁,hS₁,hs₁,he₁⟩

#print axioms formalCarrier
#print axioms regularCarrier
#print axioms restrict_formalCarrier
#print axioms restrict_regularCarrier
#print axioms exists_old_agreement_neighborhood
end LashofOriginalShellComparison
