import DesignDecomposition

/-!
# CL-ACTUAL-DESIGN-DECOMPOSITION: the original design families are tube data

* **Parameter family** (`designFamily T`). The tubes are the ranges of the original `actPath T D w` and of the
  standard `stdPath T D w`, indexed by `Vertex T D` with parent `(T.children D w).1`.
  - Compactness: continuous images of the compact `Parameters`.
  - Nesting: `actPath_succ`, and the same definitional step for `stdPath`.
  - Standard disjointness: `disjoint_stdPath`. Actual disjointness is transported by the injective `designMap`
    through its setwise law.
  - The per-tube image law at every depth `d ≤ D`: `(designMap_design T D).setwise`.
* **Root boundary-sphere family** (`rootFamily T`). The tubes are the ranges of the ORIGINAL
  `actualPoint T D w = nodeEmbedding T D w ∘ cofaceParam` and of `standardPoint T D w`. Everything is transported by
  the injective continuous `rootCoface`, and the image law by `rootMap_coface`.
* The generic theorem then gives both frozen application targets, with the exterior maps
  `designExteriorHomeomorph T` and `rootExteriorHomeomorph T` unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualDesignDecomposition

open Set Topology Function
open Poincare4D.ActualDesignComplement
open Poincare4D.ActualDepthDesign
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters BoundarySphere)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)

variable (T : LevelTree)

theorem range_actPath_succ (D : ℕ) (w : Vertex T (D + 1)) :
    range (actPath T (D + 1) w) ⊆ range (actPath T D (T.children D w).1) := by
  rw [actPath_succ]; exact range_comp_subset_range _ _

theorem range_stdPath_succ (D : ℕ) (w : Vertex T (D + 1)) :
    range (stdPath T (D + 1) w) ⊆ range (stdPath T D (T.children D w).1) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨stdPattern (T.sign D (T.children D w).1) (T.children D w).2 a, rfl⟩

theorem disjoint_actPath (D : ℕ) (w w' : Vertex T D) (h : w ≠ w') :
    Disjoint (range (actPath T D w)) (range (actPath T D w')) := by
  rw [← disjoint_image_iff (designMap T D).injective, (designMap_design T D).setwise D le_rfl w,
    (designMap_design T D).setwise D le_rfl w']
  exact disjoint_stdPath T D h

/-- **The original parameter family is tube data.** -/
theorem parameter_isTubeData :
    IsTubeData (designFamily T) (fun D (w : Vertex T (D + 1)) => (T.children D w).1)
      (fun D w => range (actPath T D w)) (fun D w => range (stdPath T D w)) where
  finite _ := inferInstance
  A_eq _ := rfl
  S_eq _ := rfl
  isCompact_tA D w := isCompact_range (continuous_actPath T D w)
  isCompact_tS D w := isCompact_range (continuous_stdPath T D w)
  disjoint_tA D w w' h := disjoint_actPath T D w w' h
  disjoint_tS D w w' h := disjoint_stdPath T D h
  nest_A D w := range_actPath_succ T D w
  nest_S D w := range_stdPath_succ T D w
  image D d hd w := (designMap_design T D).setwise d hd w

theorem range_actualPoint (D : ℕ) (w : Vertex T D) :
    range (actualPoint T D w) = rootCoface T '' range (actPath T D w) := by
  rw [← range_comp]
  exact congrArg range (funext (actualPoint_eq T D w))

theorem range_standardPoint (D : ℕ) (w : Vertex T D) :
    range (standardPoint T D w) = rootCoface T '' range (stdPath T D w) := by
  rw [← range_comp]
  rfl

theorem rootMap_image_tube (D d : ℕ) (hd : d ≤ D) (w : Vertex T d) :
    rootMap T D '' range (actualPoint T d w) = range (standardPoint T d w) := by
  rw [range_actualPoint, range_standardPoint, ← image_comp, rootMap_comp, image_comp,
    (designMap_design T D).setwise d hd w]

/-- **The original root boundary-sphere family is tube data**, on the literal `nodeEmbedding` cofaces. -/
theorem root_isTubeData :
    IsTubeData (rootFamily T) (fun D (w : Vertex T (D + 1)) => (T.children D w).1)
      (fun D w => range (actualPoint T D w)) (fun D w => range (standardPoint T D w)) where
  finite _ := inferInstance
  A_eq _ := rfl
  S_eq _ := rfl
  isCompact_tA D w := by
    rw [range_actualPoint]; exact (isCompact_range (continuous_actPath T D w)).image (continuous_rootCoface T)
  isCompact_tS D w := by
    rw [range_standardPoint]; exact (isCompact_range (continuous_stdPath T D w)).image (continuous_rootCoface T)
  disjoint_tA D w w' h := by
    rw [range_actualPoint, range_actualPoint, disjoint_image_iff (injective_rootCoface T)]
    exact disjoint_actPath T D w w' h
  disjoint_tS D w w' h := by
    rw [range_standardPoint, range_standardPoint, disjoint_image_iff (injective_rootCoface T)]
    exact disjoint_stdPath T D h
  nest_A D w := by
    rw [range_actualPoint, range_actualPoint]; exact image_mono (range_actPath_succ T D w)
  nest_S D w := by
    rw [range_standardPoint, range_standardPoint]; exact image_mono (range_stdPath_succ T D w)
  image D d hd w := rootMap_image_tube T D d hd w

/-- **Root boundary-sphere frozen target.** -/
theorem rootDecomposition_holds : rootDecompositionTarget := fun T =>
  ⟨root_isTubeData T, decompositionHomeomorph_holds (rootFamily T) _ _ _ (root_isTubeData T)⟩

/-- **Parameter frozen target.** -/
theorem parameterDecomposition_holds : parameterDecompositionTarget := fun T =>
  ⟨parameter_isTubeData T, decompositionHomeomorph_holds (designFamily T) _ _ _ (parameter_isTubeData T)⟩

#print axioms decompositionHomeomorph_holds
#print axioms rootDecomposition_holds
#print axioms parameterDecomposition_holds

end Poincare4D.ActualDesignDecomposition
