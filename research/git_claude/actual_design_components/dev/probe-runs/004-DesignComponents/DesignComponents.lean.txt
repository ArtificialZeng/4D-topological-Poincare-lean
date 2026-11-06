import DesignComponentsTarget

/-!
# CL-ACTUAL-DESIGN-COMPONENTS: proofs (standardness lane, leaf S4)

* `isPreconnected_iInter_nested`: in a Hausdorff space, a decreasing sequence of compact preconnected sets has a
  preconnected intersection.
  - Two disjoint compact pieces of the intersection have disjoint open neighbourhoods.
  - Some term of the sequence lies in their union (`exists_subset_nhds_of_isCompact'`).
  - That term is preconnected, which gives a contradiction.
* Generic components.
  - The class of a residual point is the intersection of the tubes along its path. It is preconnected, so it lies
    in the connected component.
  - Conversely, the component is preconnected. At each depth it lies in the finite disjoint closed union of the
    tubes, so it lies in the tube of the path.
* Applications.
  - The tubes are injective continuous images of the compact `Parameters`, hence closed embedded solid tori.
  - Interiors come from the proved openness of `stdPath D w '' interiorP` (`isOpen_image_interiorP`). Actual tubes
    are transported by the homeomorphism `designMap T (D + 1)`, which carries both depths onto the standard tubes.
  - The S3 homeomorphisms are transported along the equality of relations.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignComponents

open Set Topology Function
open Poincare4D.ActualDesignDecomposition (endRel parameter_isTubeData root_isTubeData rootDecomposition_holds
  parameterDecomposition_holds range_actualPoint range_standardPoint range_actPath_succ range_stdPath_succ
  disjoint_actPath)
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

section Generic

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]

/-- A decreasing sequence of compact preconnected sets has a preconnected intersection. -/
theorem isPreconnected_iInter_nested (K : ℕ → Set Z) (hK : ∀ n, K (n + 1) ⊆ K n) (hc : ∀ n, IsCompact (K n))
    (hp : ∀ n, IsPreconnected (K n)) : IsPreconnected (⋂ n, K n) := by
  rw [isPreconnected_closed_iff]
  intro u v hu hv hsub hsu hsv
  by_contra hne
  have hanti : Antitone K := antitone_nat_of_succ_le hK
  have hLc : IsCompact (⋂ n, K n) :=
    (hc 0).of_isClosed_subset (isClosed_iInter fun n => (hc n).isClosed) (iInter_subset _ 0)
  have hdisj : Disjoint ((⋂ n, K n) ∩ u) ((⋂ n, K n) ∩ v) := by
    rw [Set.disjoint_left]
    rintro z ⟨hzL, hzu⟩ ⟨-, hzv⟩
    exact hne ⟨z, hzL, hzu, hzv⟩
  obtain ⟨U, W, hUo, hWo, hAU, hBW, hUW⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hLc.inter_right hu) (hLc.inter_right hv) hdisj
  have hLUW : (⋂ n, K n) ⊆ U ∪ W := fun z hz =>
    (hsub hz).elim (fun h => Or.inl (hAU ⟨hz, h⟩)) (fun h => Or.inr (hBW ⟨hz, h⟩))
  have : Nonempty ℕ := ⟨0⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := K)
    (fun i j => ⟨max i j, hanti (le_max_left i j), hanti (le_max_right i j)⟩) hc (fun n => (hc n).isClosed)
    ((hUo.union hWo).mem_nhdsSet.2 hLUW)
  obtain ⟨a, haL, hau⟩ := hsu
  obtain ⟨b, hbL, hbv⟩ := hsv
  obtain ⟨z, -, hzU, hzW⟩ := hp n U W hUo hWo hn ⟨a, mem_iInter.1 haL n, hAU ⟨haL, hau⟩⟩
    ⟨b, mem_iInter.1 hbL n, hBW ⟨hbL, hbv⟩⟩
  exact Set.disjoint_left.1 hUW hzU hzW

variable {A : ℕ → Set Z} {V : ℕ → Type} {par : ∀ D, V (D + 1) → V D} {t : ∀ D, V D → Set Z}
  (hτ : IsNestedTubes A par t)
include hτ

omit [T2Space Z] in
theorem tube_unique {D : ℕ} {w w' : V D} {x : Z} (h : x ∈ t D w) (h' : x ∈ t D w') : w = w' := by
  by_contra hne
  exact Set.disjoint_left.1 (hτ.disjoint D w w' hne) h h'

omit [T2Space Z] in
theorem exists_tube {x : Z} (hx : x ∈ ⋂ D, A D) (D : ℕ) : ∃ w, x ∈ t D w := by
  have h := mem_iInter.1 hx D
  rw [hτ.A_eq D] at h
  exact mem_iUnion.1 h

/-- The tube path of a residual point. -/
def path {x : Z} (hx : x ∈ ⋂ D, A D) (D : ℕ) : V D := Classical.choose (exists_tube hτ hx D)

omit [T2Space Z] in
theorem mem_path {x : Z} (hx : x ∈ ⋂ D, A D) (D : ℕ) : x ∈ t D (path hτ hx D) :=
  Classical.choose_spec (exists_tube hτ hx D)

theorem path_eq {x : Z} (hx : x ∈ ⋂ D, A D) {D : ℕ} {w : V D} (h : x ∈ t D w) : path hτ hx D = w :=
  tube_unique hτ (mem_path hτ hx D) h

theorem path_nested {x : Z} (hx : x ∈ ⋂ D, A D) (D : ℕ) : t (D + 1) (path hτ hx (D + 1)) ⊆ t D (path hτ hx D) := by
  have h : par D (path hτ hx (D + 1)) = path hτ hx D :=
    (path_eq hτ hx (hτ.nest D _ (mem_path hτ hx (D + 1)))).symm
  rw [← h]
  exact hτ.nest D _

omit [T2Space Z] in
theorem class_subset {x : Z} (hx : x ∈ ⋂ D, A D) : (⋂ D, t D (path hτ hx D)) ⊆ ⋂ D, A D := fun y hy =>
  mem_iInter.2 fun D => by
    rw [hτ.A_eq D]
    exact mem_iUnion.2 ⟨_, mem_iInter.1 hy D⟩

theorem class_subset_component {x : Z} (hx : x ∈ ⋂ D, A D) :
    (⋂ D, t D (path hτ hx D)) ⊆ connectedComponentIn (⋂ D, A D) x :=
  (isPreconnected_iInter_nested _ (path_nested hτ hx) (fun D => hτ.isCompact D _)
    (fun D => hτ.isPreconnected D _)).subset_connectedComponentIn (mem_iInter.2 (mem_path hτ hx))
    (class_subset hτ hx)

theorem component_subset_tube {x : Z} (hx : x ∈ ⋂ D, A D) (D : ℕ) :
    connectedComponentIn (⋂ D, A D) x ⊆ t D (path hτ hx D) := by
  have := hτ.finite D
  set C := connectedComponentIn (⋂ D, A D) x
  set r : Set Z := ⋃ w : {w : V D // w ≠ path hτ hx D}, t D w.1
  have hr : IsClosed r := isClosed_iUnion_of_finite fun w => (hτ.isCompact D w.1).isClosed
  have hcov : C ⊆ t D (path hτ hx D) ∪ r := by
    intro z hz
    have hzA := mem_iInter.1 (connectedComponentIn_subset _ x hz) D
    rw [hτ.A_eq D] at hzA
    obtain ⟨w, hw⟩ := mem_iUnion.1 hzA
    by_cases hwp : w = path hτ hx D
    · rw [← hwp]; exact Or.inl hw
    · exact Or.inr (mem_iUnion.2 ⟨⟨w, hwp⟩, hw⟩)
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hnr : ¬ (C ∩ r).Nonempty := by
    intro hne
    obtain ⟨z, -, hzt, hzr⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
      (hτ.isCompact D _).isClosed hr hcov ⟨x, hxC, mem_path hτ hx D⟩ hne
    obtain ⟨w, hw⟩ := mem_iUnion.1 hzr
    exact w.2 (tube_unique hτ hw hzt)
  intro z hz
  rcases hcov hz with h | h
  · exact h
  · exact absurd ⟨z, hz, h⟩ hnr

theorem endRel_iff_componentRel (x y : Z) : endRel (⋂ D, A D) t x y ↔ componentRel (⋂ D, A D) x y := by
  constructor
  · rintro (rfl | ⟨hx, hy, hxy⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨hx, hy, connectedComponentIn_eq (class_subset_component hτ hx (mem_iInter.2 fun D => ?_))⟩
      exact (hxy D _).1 (mem_path hτ hx D)
  · rintro (rfl | ⟨hx, hy, hxy⟩)
    · exact Or.inl rfl
    · have hyC : y ∈ connectedComponentIn (⋂ D, A D) x := by
        rw [hxy]; exact mem_connectedComponentIn hy
      refine Or.inr ⟨hx, hy, fun D w => ⟨fun h => ?_, fun h => ?_⟩⟩
      · rw [← path_eq hτ hx h]; exact component_subset_tube hτ hx D hyC
      · rw [← tube_unique hτ (component_subset_tube hτ hx D hyC) h]; exact mem_path hτ hx D

end Generic

/-- **Generic frozen target.** -/
theorem components_holds : componentsTarget := by
  intro Z _ _ A V par t hτ x y
  exact endRel_iff_componentRel hτ x y

/-! ### The original frontier tubes -/

section Original

variable (T : LevelTree)

theorem isPreconnected_univ_parameters : IsPreconnected (univ : Set Parameters) := by
  have h1 : IsPreconnected (univ : Set Real.Angle) := by
    have hr : range ((↑) : ℝ → Real.Angle) = univ :=
      range_eq_univ.2 fun θ => Real.Angle.induction_on θ fun x => ⟨x, rfl⟩
    rw [← hr]
    exact isPreconnected_range Real.Angle.continuous_coe
  have h2 : IsPreconnected (univ : Set (Metric.closedBall (0 : ℂ) 2)) := by
    have hc : IsPreconnected (Metric.closedBall (0 : ℂ) 2) := (convex_closedBall (0 : ℂ) 2).isPreconnected
    have := Subtype.preconnectedSpace hc
    exact isPreconnected_univ
  rw [← univ_prod_univ]
  exact h1.prod h2

theorem isPreconnected_range_of {Y : Type} [TopologicalSpace Y] {f : Parameters → Y} (hf : Continuous f) :
    IsPreconnected (range f) := by
  rw [← image_univ]; exact isPreconnected_univ_parameters.image f hf.continuousOn

theorem solidTorus_of {Y : Type} [TopologicalSpace Y] [T2Space Y] {f : Parameters → Y} (hf : Continuous f)
    (hinj : Injective f) : Nonempty (range f ≃ₜ Parameters) :=
  ⟨(hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.symm⟩

theorem std_nested_tubes : IsNestedTubes (stdTubes T) (fun D (w : Vertex T (D + 1)) => (T.children D w).1)
    (fun D w => range (stdPath T D w)) where
  finite _ := inferInstance
  A_eq _ := rfl
  isCompact D w := isCompact_range (continuous_stdPath T D w)
  isPreconnected D w := isPreconnected_range_of (continuous_stdPath T D w)
  disjoint D _ _ h := disjoint_stdPath T D h
  nest D w := range_stdPath_succ T D w

theorem act_nested_tubes : IsNestedTubes (actualTubes T) (fun D (w : Vertex T (D + 1)) => (T.children D w).1)
    (fun D w => range (actPath T D w)) where
  finite _ := inferInstance
  A_eq _ := rfl
  isCompact D w := isCompact_range (continuous_actPath T D w)
  isPreconnected D w := isPreconnected_range_of (continuous_actPath T D w)
  disjoint D w w' h := disjoint_actPath T D w w' h
  nest D w := range_actPath_succ T D w

theorem rootStd_nested_tubes : IsNestedTubes (rootStdTubes T) (fun D (w : Vertex T (D + 1)) => (T.children D w).1)
    (fun D w => range (standardPoint T D w)) where
  finite _ := inferInstance
  A_eq _ := rfl
  isCompact D w := (root_isTubeData T).isCompact_tS D w
  isPreconnected D w := by
    rw [range_standardPoint]
    exact (isPreconnected_range_of (continuous_stdPath T D w)).image _ (continuous_rootCoface T).continuousOn
  disjoint D w w' h := (root_isTubeData T).disjoint_tS D w w' h
  nest D w := (root_isTubeData T).nest_S D w

theorem rootAct_nested_tubes : IsNestedTubes (rootActualTubes T)
    (fun D (w : Vertex T (D + 1)) => (T.children D w).1) (fun D w => range (actualPoint T D w)) where
  finite _ := inferInstance
  A_eq _ := rfl
  isCompact D w := (root_isTubeData T).isCompact_tA D w
  isPreconnected D w := by
    rw [range_actualPoint]
    exact (isPreconnected_range_of (continuous_actPath T D w)).image _ (continuous_rootCoface T).continuousOn
  disjoint D w w' h := (root_isTubeData T).disjoint_tA D w w' h
  nest D w := (root_isTubeData T).nest_A D w

theorem std_child_interior (D : ℕ) (w : Vertex T (D + 1)) :
    range (stdPath T (D + 1) w) ⊆ interior (range (stdPath T D (T.children D w).1)) := by
  have hopen := isOpen_image_interiorP (continuous_stdPath T D (T.children D w).1)
    (injective_stdPath T D _) (stdPath_interior T D _)
  refine Subset.trans ?_ (interior_maximal (image_subset_range _ _) hopen)
  rintro _ ⟨a, rfl⟩
  exact ⟨_, stdPattern_interior _ _ a, rfl⟩

theorem std_deep_interior (D : ℕ) (w : Vertex T (D + 1)) : range (stdPath T (D + 1) w) ⊆ interiorP := by
  rintro _ ⟨a, rfl⟩
  exact stdPath_interior T D _ _ (stdPattern_interior _ _ a)

theorem act_eq_symm_image (D d : ℕ) (hd : d ≤ D) (w : Vertex T d) :
    range (actPath T d w) = (designMap T D).symm '' range (stdPath T d w) := by
  rw [← (designMap_design T D).setwise d hd w, image_image]
  simp only [Homeomorph.symm_apply_apply, image_id']

theorem act_child_interior (D : ℕ) (w : Vertex T (D + 1)) :
    range (actPath T (D + 1) w) ⊆ interior (range (actPath T D (T.children D w).1)) := by
  rw [act_eq_symm_image T (D + 1) (D + 1) le_rfl w, act_eq_symm_image T (D + 1) D (Nat.le_succ D),
    ← Homeomorph.image_interior]
  exact image_mono (std_child_interior T D w)

theorem act_deep_interior (D : ℕ) (w : Vertex T (D + 1)) : range (actPath T (D + 1) w) ⊆ interiorP := by
  intro a ha
  have h1 : a ∈ actualTubes T 1 := by
    have hD : a ∈ actualTubes T (D + 1) := mem_iUnion.2 ⟨w, ha⟩
    exact (antitone_nat_of_succ_le (actualTubes_succ T)) (Nat.succ_le_succ (Nat.zero_le D)) hD
  have hle : ‖(a.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.mp a.2.2
  rcases lt_or_eq_of_le hle with h | h
  · exact h
  · exact absurd h1 (boundaryP_not_mem_actualTubes_one T a h)

/-- **Freedman p. 394 structure in the coattaching solid torus.** -/
theorem parameterWhiteheadStructure_holds : parameterWhiteheadStructureTarget := by
  intro T
  have hS : componentRel (standardEnds T) = endRel (standardEnds T) (fun D w => range (stdPath T D w)) :=
    funext fun x => funext fun y => propext (endRel_iff_componentRel (std_nested_tubes T) x y).symm
  have hA : componentRel (actualEnds T) = endRel (actualEnds T) (fun D w => range (actPath T D w)) :=
    funext fun x => funext fun y => propext (endRel_iff_componentRel (act_nested_tubes T) x y).symm
  refine ⟨fun D w => solidTorus_of (continuous_stdPath T D w) (injective_stdPath T D w),
    fun D w => solidTorus_of (continuous_actPath T D w) (injective_actPath T D w),
    std_child_interior T, act_child_interior T, std_deep_interior T, act_deep_interior T,
    endRel_iff_componentRel (std_nested_tubes T), endRel_iff_componentRel (act_nested_tubes T), ?_⟩
  rw [hA, hS]
  obtain ⟨-, h, hext, -, -, hend⟩ := parameterDecomposition_holds T
  exact ⟨h, hext, hend⟩

/-- **The same on the ORIGINAL root boundary sphere.** -/
theorem rootComponents_holds : rootComponentsTarget := by
  intro T
  have hS : componentRel (rootStdEnds T) = endRel (rootStdEnds T) (fun D w => range (standardPoint T D w)) :=
    funext fun x => funext fun y => propext (endRel_iff_componentRel (rootStd_nested_tubes T) x y).symm
  have hA : componentRel (rootActualEnds T) = endRel (rootActualEnds T) (fun D w => range (actualPoint T D w)) :=
    funext fun x => funext fun y => propext (endRel_iff_componentRel (rootAct_nested_tubes T) x y).symm
  refine ⟨fun D w => ?_, fun D w => ?_, endRel_iff_componentRel (rootStd_nested_tubes T),
    endRel_iff_componentRel (rootAct_nested_tubes T), ?_⟩
  · have he : standardPoint T D w = rootCoface T ∘ stdPath T D w := rfl
    rw [he]
    exact solidTorus_of ((continuous_rootCoface T).comp (continuous_stdPath T D w))
      ((injective_rootCoface T).comp (injective_stdPath T D w))
  · have he : actualPoint T D w = rootCoface T ∘ actPath T D w := funext (actualPoint_eq T D w)
    rw [he]
    exact solidTorus_of ((continuous_rootCoface T).comp (continuous_actPath T D w))
      ((injective_rootCoface T).comp (injective_actPath T D w))
  · rw [hA, hS]
    obtain ⟨-, h, hext, -, -, hend⟩ := rootDecomposition_holds T
    exact ⟨h, hext, hend⟩

end Original

#print axioms components_holds
#print axioms parameterWhiteheadStructure_holds
#print axioms rootComponents_holds

end Poincare4D.ActualDesignComponents
