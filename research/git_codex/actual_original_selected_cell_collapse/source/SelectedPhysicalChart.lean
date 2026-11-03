import SelectedCellPhysical

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalSelectedCellCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualOriginalTwoHandleCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

/-- The full physical carrier, with the actual original lower and ALL original cells. -/
def fullPhysicalCarrier (T : CutFamily F c ε) : Set (CappedCylinder (U:Set P)) :=
  T.lowerSet ∪ range T.allCellMap

/-- Entire complement of the discarded lower and every unselected whole cell. -/
def selectedPhysicalOpen [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) :
    Opens (fullPhysicalCarrier T) :=
  ⟨Subtype.val ⁻¹' (discardedPhysical T p)ᶜ,
    (discardedPhysical_isClosed T p hg).isOpen_compl.preimage continuous_subtype_val⟩

/-- Sigma-cell injection excludes every other ENTIRE original physical cell. -/
theorem selectedPhysical_not_unselected (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : StandardHandle 2 3) : selectedPhysical T p h₂ q∉unselectedPhysical T p := by
  intro hm
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
  obtain ⟨r,hr⟩ := hj
  apply j.property
  have hσ : (⟨j.val,r⟩ : T.cells)=⟨.inl p,selectedCellParameters F p h₂ q⟩ :=
    T.allCellMap_injective hr
  exact congrArg (fun z : T.cells=>z.1) hσ

theorem selectedInterior_not_discarded (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (w : OpenCore × ClosedCell 3) :
    selectedPhysical T p h₂ (interiorHandle w)∉discardedPhysical T p := by
  rintro (hl|hu)
  · have hn := (selectedPhysical_lower_iff T p h₂ (interiorHandle w)).mp hl
    have hlt : ‖w.1.val‖<1 := by
      simpa only [OpenCore,Metric.mem_ball,dist_zero_right] using w.1.property
    exact (ne_of_lt hlt) hn
  · exact selectedPhysical_not_unselected T p h₂ (interiorHandle w) hu

def selectedPhysicalOpenPoint [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (w : OpenCore × ClosedCell 3) : selectedPhysicalOpen T p hg :=
  ⟨⟨selectedPhysical T p h₂ (interiorHandle w),Or.inr
    ⟨⟨.inl p,selectedCellParameters F p h₂ (interiorHandle w)⟩,rfl⟩⟩,
    selectedInterior_not_discarded T p h₂ w⟩

theorem selectedPhysicalOpenPoint_embedding [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) : IsEmbedding (selectedPhysicalOpenPoint T p h₂ hg) := by
  have he := (selectedPhysical_embedding T p h₂).isEmbedding.comp isEmbedding_interiorHandle
  exact (he.codRestrict (fullPhysicalCarrier T) (fun w=>Or.inr
    ⟨⟨.inl p,selectedCellParameters F p h₂ (interiorHandle w)⟩,rfl⟩)).codRestrict
    (selectedPhysicalOpen T p hg) (selectedInterior_not_discarded T p h₂)

/-- Every point of the entire complement lies in the selected open core times
the ENTIRE closed cocore. No nonempty-other-cell hypothesis is introduced. -/
theorem selectedPhysicalOpenPoint_surjective [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) : Surjective (selectedPhysicalOpenPoint T p h₂ hg) := by
  intro y
  have hy : y.val.val∉discardedPhysical T p := y.property
  rcases y.val.property with hl|⟨⟨j,q⟩,hq⟩
  · exact (hy (Or.inl hl)).elim
  · by_cases hj : j=.inl p
    · subst j
      let r : StandardHandle 2 3 := (selectedCellParameters F p h₂).symm q
      have hr : selectedPhysical T p h₂ r=y.val.val := by
        change T.cellMap (.inl p) ((selectedCellParameters F p h₂)
          ((selectedCellParameters F p h₂).symm q))=y.val.val
        rw [(selectedCellParameters F p h₂).apply_symm_apply]
        exact hq
      have hn : ‖r.1.val‖≠1 := by
        intro he
        have hl := (selectedPhysical_lower_iff T p h₂ r).mpr he
        rw [hr] at hl
        exact hy (Or.inl hl)
      have hle : ‖r.1.val‖≤1 := r.1.property
      let a : OpenCore := ⟨r.1.val,by
        simpa only [OpenCore,Metric.mem_ball,dist_zero_right] using lt_of_le_of_ne hle hn⟩
      refine ⟨(a,r.2),?_⟩
      apply Subtype.ext
      apply Subtype.ext
      change selectedPhysical T p h₂ (interiorHandle (a,r.2))=y.val.val
      have hi : interiorHandle (a,r.2)=r := by
        apply Prod.ext
        · apply Subtype.ext; rfl
        · rfl
      rw [hi]
      exact hr
    · apply (hy (Or.inr ?_)).elim
      exact Set.mem_iUnion.mpr ⟨⟨j,hj⟩,⟨q,hq⟩⟩

/-- Actual full selected-cell physical chart; inverse continuity comes from
the existing actual cell embedding, retaining its original reparameterization. -/
def actualSelectedPhysicalChart [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) : OpenCore × ClosedCell 3 ≃ₜ selectedPhysicalOpen T p hg :=
  (selectedPhysicalOpenPoint_embedding T p h₂ hg).toHomeomorphOfSurjective
    (selectedPhysicalOpenPoint_surjective T p h₂ hg)

theorem actualSelectedPhysicalChart_value [T2Space P] (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (w : OpenCore × ClosedCell 3) :
    (actualSelectedPhysicalChart T p h₂ hg w).val.val=
      selectedPhysical T p h₂ (interiorHandle w) := rfl

end Poincare4D.ActualOriginalSelectedCellCollapse

#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.fullPhysicalCarrier
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysicalOpen
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysical_not_unselected
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedInterior_not_discarded
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysicalOpenPoint
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysicalOpenPoint_embedding
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedPhysicalOpenPoint_surjective
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedPhysicalChart
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.actualSelectedPhysicalChart_value
