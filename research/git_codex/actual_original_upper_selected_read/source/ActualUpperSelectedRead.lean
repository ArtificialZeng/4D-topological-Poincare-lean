import UpperSelectedReadTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalUpperSelectedRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε t : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

omit [T2Space P] in
theorem upperDiscarded_mem_iff (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (y : ({x : CappedCylinder (U:Set P) | g x≤t}:Set _)) :
    y∈upperDiscarded T a p ↔ a.symm y∈discardedStrata T p := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    simpa only [a.symm_apply_apply] using hz
  · intro hy
    exact ⟨a.symm y,hy,a.apply_symm_apply y⟩

def selectedUpperOpen (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) :
    Opens ({x : CappedCylinder (U:Set P) | g x≤t}:Set _) :=
  ⟨a.symm ⁻¹' (selectedAdjunctionOpen T p hg : Set T.adjunction),
    (selectedAdjunctionOpen T p hg).isOpen.preimage a.symm.continuous⟩

def adjunctionUpperOpenHomeomorph (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) :
    selectedAdjunctionOpen T p hg ≃ₜ selectedUpperOpen T a p hg :=
  a.subtype (fun z=>by
    change z∈selectedAdjunctionOpen T p hg ↔ a.symm (a z)∈selectedAdjunctionOpen T p hg
    rw [a.symm_apply_apply])

def actualSelectedUpperChart (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) : OpenCore × ClosedCell 3 ≃ₜ selectedUpperOpen T a p hg :=
  (actualSelectedAdjunctionChart T p h₂ hg).trans (adjunctionUpperOpenHomeomorph T a p hg)

theorem selectedUpperOpen_set (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) :
    (selectedUpperOpen T a p hg : Set _)=(upperDiscarded T a p)ᶜ := by
  ext y
  change a.symm y∈(selectedAdjunctionOpen T p hg : Set T.adjunction) ↔ y∉upperDiscarded T a p
  rw [selectedAdjunctionOpen_set]
  exact not_congr (upperDiscarded_mem_iff T a p y).symm

theorem actualSelectedUpperChart_value (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (w : OpenCore × ClosedCell 3) :
    (actualSelectedUpperChart T a p h₂ hg w).val=
      upperSelectedPoint T a p h₂ (interiorHandle w) := by
  change a (actualSelectedAdjunctionChart T p h₂ hg w).val=
    a (selectedPoint T p h₂ (interiorHandle w))
  exact congrArg a (actualSelectedAdjunctionChart_value T p h₂ hg w)

/-- The actual continuous read on the ENTIRE original upper sublevel. -/
def actualUpperSelectedRead (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) :
    C(({x : CappedCylinder (U:Set P) | g x≤t}:Set _),OnePoint OpenCore) :=
  ⟨fun y=>selectedAdjunctionRead T p h₂ hg (a.symm y),
    (selectedAdjunctionRead T p h₂ hg).continuous.comp a.symm.continuous⟩

theorem actualUpperSelectedRead_infty_iff (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (y : ({x : CappedCylinder (U:Set P) | g x≤t}:Set _)) :
    actualUpperSelectedRead T a p h₂ hg y=OnePoint.infty ↔ y∈upperDiscarded T a p := by
  change selectedAdjunctionRead T p h₂ hg (a.symm y)=OnePoint.infty ↔ _
  rw [selectedAdjunctionRead_infty_iff]
  exact (upperDiscarded_mem_iff T a p y).symm

theorem actualUpperSelectedRead_closed_cell (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (q : ClosedCell 2) (b : ClosedCell 3) :
    actualUpperSelectedRead T a p h₂ hg (upperSelectedPoint T a p h₂ (q,b))=closedDiskRead q := by
  change selectedAdjunctionRead T p h₂ hg (a.symm (a (selectedPoint T p h₂ (q,b))))=_
  rw [a.symm_apply_apply]
  exact selectedAdjunctionRead_closed_cell T p h₂ hg q b

theorem actualUpperSelectedRead_fibre (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (q : OpenCore) :
    actualUpperSelectedRead T a p h₂ hg ⁻¹' {(q : OnePoint OpenCore)}=
      range (fun b : ClosedCell 3=>upperSelectedPoint T a p h₂ (closedCore q,b)) := by
  ext y
  constructor
  · intro hy
    have hy' : a.symm y∈selectedAdjunctionRead T p h₂ hg ⁻¹' {(q : OnePoint OpenCore)} := hy
    rw [selectedAdjunctionRead_fibre] at hy'
    rcases hy' with ⟨b,hb⟩
    refine ⟨b,?_⟩
    exact (congrArg a hb).trans (a.apply_symm_apply y)
  · rintro ⟨b,rfl⟩
    change selectedAdjunctionRead T p h₂ hg
      (a.symm (a (selectedPoint T p h₂ (closedCore q,b))))=(q : OnePoint OpenCore)
    rw [a.symm_apply_apply]
    exact selectedAdjunctionRead_interior T p h₂ hg (q,b)

theorem actualUpperSelectedRead_lower (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (x : T.lowerSet) :
    actualUpperSelectedRead T a p h₂ hg (a (T.lowerCopy x))=OnePoint.infty := by
  apply (actualUpperSelectedRead_infty_iff T a p h₂ hg _).mpr
  exact ⟨T.lowerCopy x,Or.inl ⟨x,rfl⟩,rfl⟩

theorem actualUpperSelectedRead_specification (T : CutFamily F c ε)
    (a : T.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤t}:Set _))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) :
    upperSelectedReadSpecification T a p h₂ (actualUpperSelectedRead T a p h₂ hg) :=
  ⟨⟨selectedUpperOpen T a p hg,actualSelectedUpperChart T a p h₂ hg,
      selectedUpperOpen_set T a p hg,actualSelectedUpperChart_value T a p h₂ hg⟩,
    actualUpperSelectedRead_infty_iff T a p h₂ hg,
    actualUpperSelectedRead_closed_cell T a p h₂ hg,
    actualUpperSelectedRead_fibre T a p h₂ hg,
    actualUpperSelectedRead_lower T a p h₂ hg⟩

theorem actual_upper_selected_read : upperSelectedReadTarget := by
  intro P _ _ _ U g f₀ f₁ u v N F c ε t T a hg p h₂
  exact ⟨actualUpperSelectedRead T a p h₂ hg,actualUpperSelectedRead_specification T a p h₂ hg⟩

end Poincare4D.ActualOriginalUpperSelectedRead
