import Submission.P4D.Port436
import Submission.P4D.RegularDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Initial protected carriers must be chosen inside an actual common germ
neighborhood. This constructs that neighborhood from the original endpoint
equalities, preserving the actual representatives and whole interval source. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Simplicial ContinuousMap
open LashofRegularGermSSet (Parameter)
open LashofFormalSpatialGerms

namespace LashofInitialCarrierRepresentatives

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] {D A : Set M}

/-- Only the distinguished carrier and its containment proof change. -/
def regularOnCarrier (f : LashofRegularGerms.Representative P M Q D)
    (hA : A ⊆ f.domain) : LashofRegularGerms.Representative P M Q A :=
  ⟨f.domain, hA, f.family⟩

theorem restrict_regularOnCarrier (hDA : D ⊆ A)
    (f : LashofRegularGerms.Representative P M Q D) (hA : A ⊆ f.domain) :
    LashofLocalGermRestriction.restrict hDA (LashofRegularGerms.germ (regularOnCarrier f hA)) =
      LashofRegularGerms.germ f := rfl

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [ChartedSpace E M] [ChartedSpace E Q]

/-- In particular the original physical total-space source is not enlarged. -/
def formalOnCarrier (F : FormalRepresentative (E := E) P M Q D)
    (hA : A ⊆ F.domain) : FormalRepresentative (E := E) P M Q A :=
  ⟨F.domain, hA, F.base, F.map⟩

theorem restrict_formalOnCarrier (hDA : D ⊆ A)
    (F : FormalRepresentative (E := E) P M Q D) (hA : A ⊆ F.domain) :
    restrict hDA (germ (formalOnCarrier F hA)) = germ F := rfl

variable [TopologicalSpace.MetrizableSpace M] {K : Set M}

/-- Both old endpoint equations hold on every initial carrier inside one
produced open neighborhood. The actual regular representative, formal datum,
and full interval homotopy are changed only in their contains proof. -/
theorem exists_initial_carrier_neighborhood (hDK : D ⊆ K)
    (fOld : LashofRegularGerms.Representative (Parameter ⦋0⦌) M Q D)
    (φ : FormalRepresentative (E := E) (Parameter ⦋0⦌) M Q K)
    (hOld : FormalRepresentative (E := E) unitInterval M Q D)
    (h₀ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
      germ (regularDifferentialRepresentative (E := E) fOld))
    (h₁ : germ (hOld.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
      germ (restrictRepresentative hDK φ)) :
    ∃ (V : TopologicalSpace.Opens M) (_hDV : D ⊆ V)
      (hVf : V ≤ fOld.domain) (hVφ : V ≤ φ.domain) (hVH : V ≤ hOld.domain),
      ∀ (A₀ : Set M) (hDA : D ⊆ A₀) (hAV : A₀ ⊆ V),
        let fA := regularOnCarrier fOld (hAV.trans hVf)
        let φA := formalOnCarrier φ (hAV.trans hVφ)
        let HA := formalOnCarrier hOld (hAV.trans hVH)
        germ (HA.reparam (ContinuousMap.const (Parameter ⦋0⦌) (0 : unitInterval))) =
            germ (regularDifferentialRepresentative (E := E) fA) ∧
        germ (HA.reparam (ContinuousMap.const (Parameter ⦋0⦌) (1 : unitInterval))) =
            germ φA ∧
        LashofLocalGermRestriction.restrict hDA (LashofRegularGerms.germ fA) =
            LashofRegularGerms.germ fOld ∧
        restrict hDA (germ φA) = germ (restrictRepresentative hDK φ) ∧
        restrict hDA (germ HA) = germ hOld := by
  obtain ⟨W₀,hDW₀,hW₀H,hW₀f,S₀,hS₀,hs₀,he₀⟩ := (germ_eq_iff _ _).mp h₀
  obtain ⟨W₁,hDW₁,hW₁H,hW₁φ,S₁,hS₁,hs₁,he₁⟩ := (germ_eq_iff _ _).mp h₁
  let V : TopologicalSpace.Opens M := W₀ ⊓ W₁
  have hV₀ : V ≤ W₀ := inf_le_left
  have hV₁ : V ≤ W₁ := inf_le_right
  have hVf : V ≤ fOld.domain := hV₀.trans hW₀f
  have hVφ : V ≤ φ.domain := hV₁.trans hW₁φ
  have hVH : V ≤ hOld.domain := hV₀.trans hW₀H
  refine ⟨V, (fun x hx => ⟨hDW₀ hx,hDW₁ hx⟩), hVf, hVφ, hVH, ?_⟩
  intro A₀ hDA hAV
  dsimp only
  refine ⟨?_, ?_, rfl, rfl, rfl⟩
  · apply (germ_eq_iff _ _).mpr
    exact ⟨W₀,hAV.trans hV₀,hW₀H,hW₀f,S₀,hS₀,hs₀,he₀⟩
  · apply (germ_eq_iff _ _).mpr
    exact ⟨W₁,hAV.trans hV₁,hW₁H,hW₁φ,S₁,hS₁,hs₁,he₁⟩

end LashofInitialCarrierRepresentatives
#print axioms LashofInitialCarrierRepresentatives.regularOnCarrier
#print axioms LashofInitialCarrierRepresentatives.restrict_regularOnCarrier
#print axioms LashofInitialCarrierRepresentatives.formalOnCarrier
#print axioms LashofInitialCarrierRepresentatives.restrict_formalOnCarrier
#print axioms LashofInitialCarrierRepresentatives.exists_initial_carrier_neighborhood
