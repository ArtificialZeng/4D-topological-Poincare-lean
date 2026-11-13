import ActualAlphaTreeTarget

/-! Recognition for the branch-dependent standard-handle design, with the SAME
chosen disk family as the geometric design realization. Statement only. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAlphaDesign
open Set Topology
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree)
open Poincare4D.IdealDesign (Step)
open Poincare4D.IdealHandleModel
open Poincare4D.IdealWholeModel (MajorantNearHomeomorphismRel)

abbrev DesignQuotient (S : CantorTreeCode) (θ : List Bool → List Step → ℝ × ℝ → ℝ) :=
  HandleAlphaQuotient (pathDesignOf S) θ

def alphaProjection (S : CantorTreeCode) (θ : List Bool → List Step → ℝ × ℝ → ℝ) :
    Handle → DesignQuotient S θ := handleAlphaProjection (pathDesignOf S) θ

def IsAlphaQuotient (S : CantorTreeCode) (θ : List Bool → List Step → ℝ × ℝ → ℝ)
    {Y : Type} [TopologicalSpace Y] (q : Handle → Y) : Prop :=
  IsHandleAlphaQuotient (pathDesignOf S) θ q

/-- Full ideal conclusion specialized to the selected branch code. The last
clause is link8's alpha approximant with an exact equation on a SUPPLIED collar
parametrization whose image lies in the protected model collar. No actual CH,
beta map, full-collar extension or actual geometric association is assumed. -/
def actualAlphaRecognitionTarget : Prop :=
  ∀ T : LevelTree, NoTerminalVertices T →
    ∀ S : CantorTreeCode, IsCantorTreeCode T S →
    ∀ θ : List Bool → List Step → ℝ × ℝ → ℝ, AdmissibleDesign (pathDesignOf S) θ →
      (∃ (Y : Type) (_ : MetricSpace Y) (q : Handle → Y), IsAlphaQuotient S θ q) ∧
      (∃ h : Handle ≃ₜ DesignQuotient S θ,
        ∀ x ∈ protectedCollar, h x = alphaProjection S θ x) ∧
      ∀ {Y : Type} [MetricSpace Y] (q : Handle → Y), IsAlphaQuotient S θ q →
        IsProperMap q ∧ MajorantNearHomeomorphismRel q protectedCollar ∧
        ∀ (C : Type) (i : C → Handle), range i ⊆ protectedCollar →
          ∃ a : Handle ≃ₜ Y, ∀ c : C, a (i c) = q (i c)

end Poincare4D.ActualAlphaDesign
