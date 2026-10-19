import CommonStageAttachment

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteCommonCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

def commonGapStart {n : ℕ} {values radii : Fin n→ℝ}
    (a : ℝ) (C : ∀i, CommonCrossing F (values i) (radii i)) (k : Fin (n+1)) : ℝ :=
  if h : k.val=0 then a else (C ⟨k.val-1,by have hk:=k.isLt; omega⟩).upperCut

def commonGapEnd {n : ℕ} {values radii : Fin n→ℝ}
    (b : ℝ) (C : ∀i, CommonCrossing F (values i) (radii i)) (k : Fin (n+1)) : ℝ :=
  if h : k.val<n then (C ⟨k.val,h⟩).lowerCut else b

/-- Finite complete crossings and actual regular-gap transports. All fields
are internally produced from the original data in the final theorem. -/
structure CommonFiniteData (F : JointFamily U g f₀ f₁ u v N) (a b : ℝ) where
  n : ℕ
  values : Fin n→ℝ
  radii : Fin n→ℝ
  crossing : ∀i, CommonCrossing F (values i) (radii i)
  gap : ∀k : Fin (n+1), RegularTransport U g
    (commonGapStart a crossing k) (commonGapEnd b crossing k)

namespace CommonFiniteData
variable {a b : ℝ} (D : CommonFiniteData F a b)
abbrev gapIndex := Fin (D.n+1)
abbrev gapStart := commonGapStart a D.crossing
abbrev gapEnd := commonGapEnd b D.crossing

@[simp] theorem gapStart_zero : D.gapStart 0=a := by simp [commonGapStart]
@[simp] theorem gapStart_succ (i : Fin D.n) : D.gapStart i.succ=(D.crossing i).upperCut := by
  simp [commonGapStart]
@[simp] theorem gapEnd_castSucc (i : Fin D.n) : D.gapEnd i.castSucc=(D.crossing i).lowerCut := by
  simp [commonGapEnd,i.isLt]
@[simp] theorem gapEnd_last : D.gapEnd (Fin.last D.n)=b := by simp [commonGapEnd]
end CommonFiniteData
end Poincare4D.FiniteCommonCriticalAttachments
