import ActualFrontierRimSections
import DesignDecompositionRoot

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualFrontier
open Set Topology
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex)
open CassonDesignRealization.ArbitraryTree
open ActualSignedRamifiedDesignBridge (Parameters cofaceParam)
open ActualMultiChildFramed (CofacePart cofaceHomeomorph cofaceHomeomorph_apply cofaceParam_normal)
open ActualDepthDesign

/-- The original root coface parametrization with its two subtype fields
collapsed into the single normal-rim predicate. -/
def rimCoordinates (T : LevelTree) : Parameters ≃ₜ normalRim T :=
  (cofaceHomeomorph _).trans
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,Or.inr x.property⟩,x.property⟩
      left_inv := fun _x => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _x => Subtype.ext rfl
      continuous_toFun := ((continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((continuous_subtype_val).subtype_mk _).subtype_mk _ }

theorem rimCoordinates_apply (T : LevelTree) (a : Parameters) :
    (rimCoordinates T a).val = cofaceParam (T.kinkCount 0 (rootVertex T)) a :=
  cofaceHomeomorph_apply _ a

private theorem range_cofaceParam (q : ℕ) : range (cofaceParam q) = nodeNormalRim q := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact cofaceParam_normal q a
  · intro hx
    let y : CofacePart q := ⟨⟨x,Or.inr hx⟩,hx⟩
    obtain ⟨a,ha⟩ := (cofaceHomeomorph q).surjective y
    exact ⟨a,(cofaceHomeomorph_apply q a).symm.trans
      (congrArg (fun z : CofacePart q => z.val.val) ha)⟩

theorem rimCoordinates_image_node (T : LevelTree) (d : ℕ) (v : Vertex T d) :
    rimCoordinates T '' range (actPath T d v) =
      (Subtype.val : normalRim T → RootHandle T) ⁻¹' nodeRimSection T d v := by
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨cofaceParam _ a,cofaceParam_normal _ a,
      (nodeEmbedding_cofaceParam T d v a).trans (rimCoordinates_apply T _).symm⟩
  · rintro ⟨z,hz,he⟩
    rw [← range_cofaceParam] at hz
    obtain ⟨a,rfl⟩ := hz
    exact ⟨actPath T d v a,mem_range_self a,Subtype.ext
      ((rimCoordinates_apply T _).trans ((nodeEmbedding_cofaceParam T d v a).symm.trans he))⟩

theorem rimCoordinates_mem_node (T : LevelTree) (d : ℕ) (v : Vertex T d) (a : Parameters) :
    (rimCoordinates T a).val ∈ nodeRimSection T d v ↔ a ∈ range (actPath T d v) := by
  change rimCoordinates T a ∈ Subtype.val ⁻¹' nodeRimSection T d v ↔ _
  rw [← rimCoordinates_image_node T d v, (rimCoordinates T).injective.mem_set_image]

/-- The same finite simultaneous marked design in the original raw rim. -/
def rimDesignMap (T : LevelTree) (D : ℕ) : normalRim T ≃ₜ normalRim T :=
  (rimCoordinates T).symm.trans ((designMap T D).trans (rimCoordinates T))

theorem rimDesignMap_apply (T : LevelTree) (D : ℕ) (a : Parameters) :
    rimDesignMap T D (rimCoordinates T a) = rimCoordinates T (designMap T D a) := by
  simp [rimDesignMap]

theorem rimDesignMap_outer (T : LevelTree) (D : ℕ) (a : Parameters)
    (ha : ‖(a.2 : ℂ)‖ = 2) : rimDesignMap T D (rimCoordinates T a) = rimCoordinates T a := by
  rw [rimDesignMap_apply, (designMap_design T D).outer a ha]

theorem rimDesignMap_image_node (T : LevelTree) (D d : ℕ) (hd : d ≤ D) (v : Vertex T d) :
    rimDesignMap T D '' ((Subtype.val : normalRim T → RootHandle T) ⁻¹' nodeRimSection T d v) =
      rimCoordinates T '' range (stdPath T d v) := by
  rw [← rimCoordinates_image_node T d v, image_image, ← (designMap_design T D).setwise d hd v,
    image_image]
  exact image_congr (fun a _ => rimDesignMap_apply T D a)

theorem rimDesignMap_marking (T : LevelTree) (D d : ℕ) (hd : d ≤ D) (v : Vertex T d)
    (a : Parameters) (ha : ‖(a.2 : ℂ)‖ = 2) :
    rimDesignMap T D (rimCoordinates T (actPath T d v a)) = rimCoordinates T (stdPath T d v a) := by
  rw [rimDesignMap_apply, (designMap_design T D).marking d hd v a ha]

theorem rimDesignMap_deepest (T : LevelTree) (D : ℕ) (v : Vertex T D) (a : Parameters) :
    rimDesignMap T D (rimCoordinates T (actPath T D v a)) = rimCoordinates T (stdPath T D v a) := by
  rw [rimDesignMap_apply, (designMap_design T D).deepest v a]

theorem rimDesignMap_support (T : LevelTree) (D : ℕ) (x : normalRim T)
    (hx : x ∉ rimCoordinates T '' stdTubes T D) :
    rimDesignMap T (D+1) ((rimDesignMap T D).symm x) = x := by
  obtain ⟨a,rfl⟩ := (rimCoordinates T).surjective x
  have ha : a ∉ stdTubes T D := fun hb => hx ⟨a,hb,rfl⟩
  have eq_inv : (rimDesignMap T D).symm (rimCoordinates T a) =
      rimCoordinates T ((designMap T D).symm a) := by
    apply (rimDesignMap T D).injective
    rw [Homeomorph.apply_symm_apply, rimDesignMap_apply, Homeomorph.apply_symm_apply]
  rw [eq_inv, rimDesignMap_apply, designMap_support T D a ha]

end Poincare4D.ActualFrontier
