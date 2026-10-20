import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section
set_option autoImplicit false
open Set Topology unitInterval

namespace Poincare4D.InstantPushPathComponents
variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- A genuine path from each point to its actual positive-time image. -/
def pushPath (H : C(I × A,A)) (hzero : ∀x, H (0,x)=x) (x : A) :
    Path x (H (1,x)) where
  toFun := fun t => H (t,x)
  continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
  source' := hzero x
  target' := rfl

/-- Actual paths exist in every intrinsic component, even though no local
path connectedness of the CLOSED space A is assumed. -/
theorem joined_of_mem_connectedComponent [LocallyPathConnectedSpace B]
    (hBA : B ⊆ A) (H : C(I × A,A)) (hzero : ∀x, H (0,x)=x)
    (hpositive : ∀ t : I, 0<(t:ℝ) → ∀x, (H (t,x)).val∈B)
    {x y : A} (hy : y∈connectedComponent x) : Joined x y := by
  let F : A → B := fun z => ⟨(H (1,z)).val, hpositive 1 (by norm_num) z⟩
  have hF : Continuous F :=
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _
  have hyF : F y∈connectedComponent (F x) := hF.mapsTo_connectedComponent x hy
  have hjoinB : Joined (F x) (F y) := by
    change F y∈pathComponent (F x)
    rw [pathComponent_eq_connectedComponent]
    exact hyF
  let i : B → A := fun z => ⟨z.val,hBA z.property⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hmiddle : Joined (H (1,x)) (H (1,y)) := hjoinB.map hi
  exact (show Joined x (H (1,x)) from ⟨pushPath H hzero x⟩).trans
    (hmiddle.trans (show Joined y (H (1,y)) from ⟨pushPath H hzero y⟩).symm)

/-- The path itself stays in the original intrinsic component. -/
theorem isPathConnected_connectedComponent [LocallyPathConnectedSpace B]
    (hBA : B ⊆ A) (H : C(I × A,A)) (hzero : ∀x, H (0,x)=x)
    (hpositive : ∀ t : I, 0<(t:ℝ) → ∀x, (H (t,x)).val∈B)
    (x : A) : IsPathConnected (connectedComponent x) := by
  refine ⟨x,mem_connectedComponent,?_⟩
  intro y hy
  obtain ⟨p⟩ := joined_of_mem_connectedComponent hBA H hzero hpositive hy
  refine ⟨p,?_⟩
  intro t
  have ht : t∈connectedComponent (0:I) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  have hp := p.continuous.mapsTo_connectedComponent (0:I) ht
  simpa only [p.source] using hp

end Poincare4D.InstantPushPathComponents
