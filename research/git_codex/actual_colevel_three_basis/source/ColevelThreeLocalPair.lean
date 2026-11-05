import ColevelThreeBasisTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelThreeBasis
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualAllStrataLocalTwoPair ActualOriginalHandleBoundary
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

def handleIndexThreeCore (k l : ℕ) (hk : k=3) : C(CoreDisk,StandardHandle k l) :=
  let e := closedCellThreeIndexHomeomorph k hk
  ⟨fun q => (e q,diskZero l),e.continuous.prodMk continuous_const⟩

theorem handleIndexThreeCore_maps (k l : ℕ) (hk : k=3) :
    MapsTo (handleIndexThreeCore k l hk) coreBoundary (handleFace k l) := by
  intro q hq
  change ‖(closedCellThreeIndexHomeomorph k hk q).val‖=1
  rw [closedCellThreeIndexHomeomorph_norm]
  exact hq

theorem handleIndexThreeCore_relative_bijective (k l : ℕ) (hk : k=3) :
    Bijective (integralRelativeHomologyMap 3 (handleIndexThreeCore k l hk)
      (handleIndexThreeCore_maps k l hk)) := by
  subst k
  exact handleCore_relative_bijective 3 l 3

def halfHandleIndexThreeCore (k l : ℕ) (hk : k=3) :
    C(CoreDisk,StandardHandle k l × unitInterval) :=
  let e := closedCellThreeIndexHomeomorph k hk
  ⟨fun q => ((e q,diskZero l),0),(e.continuous.prodMk continuous_const).prodMk continuous_const⟩

theorem halfHandleIndexThreeCore_maps (k l : ℕ) (hk : k=3) :
    MapsTo (halfHandleIndexThreeCore k l hk) coreBoundary (halfHandleFace k l) := by
  intro q hq
  change ‖(closedCellThreeIndexHomeomorph k hk q).val‖=1
  rw [closedCellThreeIndexHomeomorph_norm]
  exact hq

theorem halfHandleIndexThreeCore_relative_bijective (k l : ℕ) (hk : k=3) :
    Bijective (integralRelativeHomologyMap 3 (halfHandleIndexThreeCore k l hk)
      (halfHandleIndexThreeCore_maps k l hk)) := by
  subst k
  exact halfHandleCore_relative_bijective 3 l 3

/-- Actual local H3 vanishing in EVERY negative dimension off three,
including dimensions zero, one and two, through the existing actual disk map. -/
theorem closedDisk_relative_three_subsingleton (k : ℕ) (hk : k≠3) :
    Subsingleton (integralRelativeHomology 3 (negativeBoundary k)) := by
  have hlocal : Subsingleton (integralLocalHomology 3 (0 : NegativePlane k)) := by
    by_cases hsmall : k<3
    · exact integralLocalHomology_subsingleton_of_finrank_lt 3 (by simpa using hsmall) 0
    · exact integralEuclideanLocalZero_subsingleton (NegativePlane k) (k-2) 3
        (by
          have hd : Module.finrank ℝ (NegativePlane k)=k := by simp [NegativePlane]
          rw [hd]
          omega)
        (by omega)
  let := hlocal
  refine ⟨fun a b => (diskValue_relative_bijective k 3).injective ?_⟩
  exact Subsingleton.elim _ _

theorem handle_relative_three_subsingleton (k l : ℕ) (hk : k≠3) :
    Subsingleton (integralRelativeHomology 3 (handleFace k l)) := by
  let := closedDisk_relative_three_subsingleton k hk
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := (handleCore_relative_bijective k l 3).surjective a
  obtain ⟨y,rfl⟩ := (handleCore_relative_bijective k l 3).surjective b
  exact congrArg (integralRelativeHomologyMap 3 (handleCore k l) (handleCore_maps k l))
    (Subsingleton.elim x y)

theorem halfHandle_relative_three_subsingleton (k l : ℕ) (hk : k≠3) :
    Subsingleton (integralRelativeHomology 3 (halfHandleFace k l)) := by
  let := closedDisk_relative_three_subsingleton k hk
  refine ⟨fun a b => ?_⟩
  obtain ⟨x,rfl⟩ := (halfHandleCore_relative_bijective k l 3).surjective a
  obtain ⟨y,rfl⟩ := (halfHandleCore_relative_bijective k l 3).surjective b
  exact congrArg (integralRelativeHomologyMap 3 (halfHandleCore k l) (halfHandleCore_maps k l))
    (Subsingleton.elim x y)

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ} {N : Set (CappedCylinder (U:Set P))}

theorem allCellCore3_relative_bijective
    (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c) (hj : cellDegree F c j=3) :
    Bijective (integralRelativeHomologyMap 3 (allCellCore3 F c j hj) (allCellCore3_maps F c j hj)) := by
  rcases j with p | (p | p)
  · change F.interior.k p.val=3 at hj
    exact handleIndexThreeCore_relative_bijective (F.interior.k p.val) (5-F.interior.k p.val) hj
  · change F.bottom.k p.val=3 at hj
    exact halfHandleIndexThreeCore_relative_bijective (F.bottom.k p.val) (4-F.bottom.k p.val) hj
  · change F.top.k p.val=3 at hj
    exact halfHandleIndexThreeCore_relative_bijective (F.top.k p.val) (4-F.top.k p.val) hj

theorem allCell_off_three_subsingleton (F : JointFamily U g f₀ f₁ u v N)
    (c : ℝ) (j : Index F c) (hj : cellDegree F c j≠3) :
    Subsingleton (integralRelativeHomology 3 (ActualColevelCellPairExcision.cellFace F c j)) := by
  rcases j with p | (p | p)
  · change F.interior.k p.val≠3 at hj
    exact handle_relative_three_subsingleton (F.interior.k p.val) (5-F.interior.k p.val) hj
  · change F.bottom.k p.val≠3 at hj
    exact halfHandle_relative_three_subsingleton (F.bottom.k p.val) (4-F.bottom.k p.val) hj
  · change F.top.k p.val≠3 at hj
    exact halfHandle_relative_three_subsingleton (F.top.k p.val) (4-F.top.k p.val) hj

#print axioms allCellCore3_relative_bijective
#print axioms allCell_off_three_subsingleton
end Poincare4D.ActualColevelThreeBasis
