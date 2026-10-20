import FreeFaceFixedCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Topology

namespace Poincare4D.ActualCornerModelFixedCoordinates
open NativeArcNormalLift ActualActiveSlotCoordinates ActualFootCornerStraightening
  ActualFootCornerPullback ActualHalfhandleFreeFaceCharts

section SourceChange
variable {E F X : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace X]

/-- A genuine chart precomposition by the produced inverse homeomorphism. -/
def changeSource (h : E≃ₜF) (φ : OpenPartialHomeomorph E X) : OpenPartialHomeomorph F X :=
  h.symm.toOpenPartialHomeomorph.trans φ

@[simp] theorem changeSource_apply (h : E≃ₜF) (φ : OpenPartialHomeomorph E X) (y : F) :
    changeSource h φ y=φ (h.symm y) := rfl

@[simp] theorem changeSource_symm_apply (h : E≃ₜF) (φ : OpenPartialHomeomorph E X) (x : X) :
    (changeSource h φ).symm x=h (φ.symm x) := rfl

@[simp] theorem changeSource_source (h : E≃ₜF) (φ : OpenPartialHomeomorph E X) (y : F) :
    y∈(changeSource h φ).source ↔ h.symm y∈φ.source := by
  change (y∈(univ:Set F) ∧ h.symm y∈φ.source) ↔ h.symm y∈φ.source
  simp only [mem_univ,true_and]

@[simp] theorem changeSource_target (h : E≃ₜF) (φ : OpenPartialHomeomorph E X) :
    (changeSource h φ).target=φ.target := by
  ext x
  change (x∈φ.target ∧ φ.symm x∈(univ:Set E)) ↔ x∈φ.target
  simp only [mem_univ,and_true]

end SourceChange

variable {X : Type*} [TopologicalSpace X]
variable (r : ℝ) (hr : 0<r) (z₀ : ArcEndParameters)

def fixedCornerChart (φ : OpenPartialHomeomorph (CornerParameters r z₀) X) :
    OpenPartialHomeomorph FixedRealModel X := changeSource (cornerToFixed r hr z₀) φ

/-- The existing corner union-cut law is transported to an actual fixed Real5
chart on precisely the SAME target, without weakening its set membership. -/
theorem fixedCornerChart_cut (φ : OpenPartialHomeomorph (CornerParameters r z₀) X)
    (S : Set X) (hS : ∀y∈φ.source,φ y∈S ↔ y.1.1≤0) :
    (fixedCornerChart r hr z₀ φ).target=φ.target ∧
      ∀y∈(fixedCornerChart r hr z₀ φ).source,
        fixedCornerChart r hr z₀ φ y∈S ↔ y.1≤0 := by
  refine ⟨changeSource_target _ _,?_⟩
  intro y hy
  have hy' := (changeSource_source (cornerToFixed r hr z₀) φ y).mp hy
  change φ ((cornerToFixed r hr z₀).symm y)∈S ↔ y.1≤0
  rw [hS _ hy',cornerToFixed_symm_cut]

def fixedBoundaryCornerChart (hroof : none∉ActiveFoot.active r z₀)
    (φ : OpenPartialHomeomorph (BoundaryCornerParameters r z₀ hroof) X) :
    OpenPartialHomeomorph FixedBoundaryModel X :=
  changeSource (boundaryCornerToFixed r hr z₀ hroof) φ

/-- BOTH the adjoining-union cut and literal physical zero-clock locus of an
existing boundary corner chart survive on the actual fixed halfspace model. -/
theorem fixedBoundaryCornerChart_laws (hroof : none∉ActiveFoot.active r z₀)
    (φ : OpenPartialHomeomorph (BoundaryCornerParameters r z₀ hroof) X)
    (S B : Set X)
    (hS : ∀y∈φ.source,φ y∈S ↔ y.val.1.1≤0)
    (hB : ∀y∈φ.source,φ y∈B ↔ y.val.2 (inactiveClock r z₀ hroof)=0) :
    (fixedBoundaryCornerChart r hr z₀ hroof φ).target=φ.target ∧
      ∀y∈(fixedBoundaryCornerChart r hr z₀ hroof φ).source,
        (fixedBoundaryCornerChart r hr z₀ hroof φ y∈S ↔ y.1.1≤0) ∧
        (fixedBoundaryCornerChart r hr z₀ hroof φ y∈B ↔ (y.2:ℝ)=0) := by
  refine ⟨changeSource_target _ _,?_⟩
  intro y hy
  have hy' := (changeSource_source (boundaryCornerToFixed r hr z₀ hroof) φ y).mp hy
  constructor
  · change φ ((boundaryCornerToFixed r hr z₀ hroof).symm y)∈S ↔ y.1.1≤0
    rw [hS _ hy',boundaryCornerToFixed_symm_cut]
  · change φ ((boundaryCornerToFixed r hr z₀ hroof).symm y)∈B ↔ (y.2:ℝ)=0
    rw [hB _ hy',boundaryCornerToFixed_symm_clock]

def fixedFreeFaceChart (a : Active r z₀)
    (φ : OpenPartialHomeomorph (FreeFaceParameters r z₀) X) :
    OpenPartialHomeomorph FixedRealModel X := changeSource (freeFaceToFixed r hr z₀ a) φ

/-- An arbitrary genuinely selected active cut is moved to the fixed first
coordinate; no reference-active element is silently substituted. -/
theorem fixedFreeFaceChart_cut (a : Active r z₀)
    (φ : OpenPartialHomeomorph (FreeFaceParameters r z₀) X)
    (S : Set X) (hS : ∀y∈φ.source,φ y∈S ↔ y.2.1 a≤0) :
    (fixedFreeFaceChart r hr z₀ a φ).target=φ.target ∧
      ∀y∈(fixedFreeFaceChart r hr z₀ a φ).source,
        fixedFreeFaceChart r hr z₀ a φ y∈S ↔ y.1≤0 := by
  refine ⟨changeSource_target _ _,?_⟩
  intro y hy
  have hy' := (changeSource_source (freeFaceToFixed r hr z₀ a) φ y).mp hy
  change φ ((freeFaceToFixed r hr z₀ a).symm y)∈S ↔ y.1≤0
  rw [hS _ hy',freeFaceToFixed_symm_cut]

def fixedBoundaryFreeFaceChart (a : Active r z₀) (hroof : none∉ActiveFoot.active r z₀)
    (φ : OpenPartialHomeomorph (BoundaryFreeFaceParameters r z₀ hroof) X) :
    OpenPartialHomeomorph FixedBoundaryModel X :=
  changeSource (boundaryFreeFaceToFixed r hr z₀ a hroof) φ

/-- The genuine free-face cut and the distinct inactive physical clock are
transported simultaneously, with the entire original target unchanged. -/
theorem fixedBoundaryFreeFaceChart_laws (a : Active r z₀) (hroof : none∉ActiveFoot.active r z₀)
    (φ : OpenPartialHomeomorph (BoundaryFreeFaceParameters r z₀ hroof) X)
    (S B : Set X)
    (hS : ∀y∈φ.source,φ y∈S ↔ y.val.2.1 a≤0)
    (hB : ∀y∈φ.source,φ y∈B ↔ y.val.2.2 (inactiveClock r z₀ hroof)=0) :
    (fixedBoundaryFreeFaceChart r hr z₀ a hroof φ).target=φ.target ∧
      ∀y∈(fixedBoundaryFreeFaceChart r hr z₀ a hroof φ).source,
        (fixedBoundaryFreeFaceChart r hr z₀ a hroof φ y∈S ↔ y.1.1≤0) ∧
        (fixedBoundaryFreeFaceChart r hr z₀ a hroof φ y∈B ↔ (y.2:ℝ)=0) := by
  refine ⟨changeSource_target _ _,?_⟩
  intro y hy
  have hy' := (changeSource_source (boundaryFreeFaceToFixed r hr z₀ a hroof) φ y).mp hy
  constructor
  · change φ ((boundaryFreeFaceToFixed r hr z₀ a hroof).symm y)∈S ↔ y.1.1≤0
    rw [hS _ hy',boundaryFreeFaceToFixed_symm_cut]
  · change φ ((boundaryFreeFaceToFixed r hr z₀ a hroof).symm y)∈B ↔ (y.2:ℝ)=0
    rw [hB _ hy',boundaryFreeFaceToFixed_symm_clock]

end Poincare4D.ActualCornerModelFixedCoordinates
