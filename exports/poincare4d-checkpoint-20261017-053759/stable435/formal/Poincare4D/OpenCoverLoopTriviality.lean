import Poincare4D.LoopMapTriviality
import DifferentialGeometry.Topology.VanKampen.Based

/-! The genuine based Van Kampen pushout forces a loop map to be trivial
when both actual open-cover restrictions are trivial. Only path connectedness
of the overlap is required; its fundamental group need not vanish. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.AdjunctionGroupGeneration
open Set Topology ContinuousMap CategoryTheory
open DifferentialGeometry.Topology.VanKampen
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

def subsetInclusion (U : Set X) : C(U,X) := ⟨Subtype.val,continuous_subtype_val⟩

theorem killsPi1_at_of_open_cover (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (f : C(X,Y))
    (hfu : KillsPi1 (f.comp (subsetInclusion U)))
    (hfv : KillsPi1 (f.comp (subsetInclusion V))) (x : X) (hx : x ∈ U ∩ V) :
    ∀ a, FundamentalGroup.map f x a = 1 := by
  have hsq := fundamentalGroup_isPushout U V hU hV hcover x hx
  have he : GrpCat.ofHom (FundamentalGroup.map f x) =
      GrpCat.ofHom (1 : FundamentalGroup X x →* FundamentalGroup Y (f x)) := by
    apply hsq.hom_ext
    · apply GrpCat.ext
      intro a
      change FundamentalGroup.map f x ((fundamentalGroupLeftToAmbient U x hx.1).hom a) = 1
      have hi : (fundamentalGroupLeftToAmbient U x hx.1).hom a =
          FundamentalGroup.map (subsetInclusion U) ⟨x,hx.1⟩ a :=
        eq_of_heq (fundamentalGroup_mapOfEq_heq_map (subsetToAmbient U)
          ⟨x,hx.1⟩ x (leftBasepoint_toAmbient U x hx.1) a)
      rw [hi]
      have h := hfu ⟨x,hx.1⟩ a
      rw [fundamentalGroup_map_comp] at h
      exact h
    · apply GrpCat.ext
      intro a
      change FundamentalGroup.map f x ((fundamentalGroupRightToAmbient V x hx.2).hom a) = 1
      have hi : (fundamentalGroupRightToAmbient V x hx.2).hom a =
          FundamentalGroup.map (subsetInclusion V) ⟨x,hx.2⟩ a :=
        eq_of_heq (fundamentalGroup_mapOfEq_heq_map (subsetToAmbient V)
          ⟨x,hx.2⟩ x (rightBasepoint_toAmbient V x hx.2) a)
      rw [hi]
      have h := hfv ⟨x,hx.2⟩ a
      rw [fundamentalGroup_map_comp] at h
      exact h
  intro a
  exact DFunLike.congr_fun (congrArg GrpCat.Hom.hom he) a

theorem pathConnectedSpace_union (U V : Set X) [PathConnectedSpace U] [PathConnectedSpace V]
    (h : (U ∩ V).Nonempty) : PathConnectedSpace (U ∪ V : Set X) :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((isPathConnected_iff_pathConnectedSpace.mpr inferInstance).union
      (isPathConnected_iff_pathConnectedSpace.mpr inferInstance) h)

/-- Actual two-piece open-cover generation, expressed as triviality of the
induced loop map at every basepoint. -/
theorem killsPi1_of_open_cover (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : U ∪ V = univ) [PathConnectedSpace U] [PathConnectedSpace V]
    [PathConnectedSpace (U ∩ V : Set X)] (f : C(X,Y))
    (hfu : KillsPi1 (f.comp (subsetInclusion U)))
    (hfv : KillsPi1 (f.comp (subsetInclusion V))) : KillsPi1 f := by
  let z : (U ∩ V : Set X) := Classical.choice inferInstance
  let : PathConnectedSpace X := by
    have hpc := pathConnectedSpace_union U V ⟨z,z.2⟩
    rw [hcover] at hpc
    let : PathConnectedSpace (univ : Set X) := hpc
    exact (Homeomorph.Set.univ X).pathConnectedSpace
  exact killsPi1_of_at f z (killsPi1_at_of_open_cover U V hU hV hcover f hfu hfv z z.2)



def nestedHomeomorph {U V : Set X} (h : U ⊆ V) :
    (Subtype.val ⁻¹' U : Set V) ≃ₜ U where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem pathConnectedSpace_preimage {U V : Set X} (h : U ⊆ V) [PathConnectedSpace U] :
    PathConnectedSpace (Subtype.val ⁻¹' U : Set V) := (nestedHomeomorph h).symm.pathConnectedSpace

/-- The same two-piece theorem inside the actual union subspace. -/
theorem killsPi1_union (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    [PathConnectedSpace U] [PathConnectedSpace V] [PathConnectedSpace (U ∩ V : Set X)]
    (f : C(X,Y)) (hfu : KillsPi1 (f.comp (subsetInclusion U)))
    (hfv : KillsPi1 (f.comp (subsetInclusion V))) :
    KillsPi1 (f.comp (subsetInclusion (U ∪ V))) := by
  let A : Set (U ∪ V : Set X) := Subtype.val ⁻¹' U
  let B : Set (U ∪ V : Set X) := Subtype.val ⁻¹' V
  let : PathConnectedSpace A := pathConnectedSpace_preimage subset_union_left
  let : PathConnectedSpace B := pathConnectedSpace_preimage subset_union_right
  let : PathConnectedSpace (A ∩ B : Set (U ∪ V : Set X)) := by
    change PathConnectedSpace (Subtype.val ⁻¹' U ∩ Subtype.val ⁻¹' V : Set (U ∪ V : Set X))
    rw [← preimage_inter]
    exact pathConnectedSpace_preimage (inter_subset_left.trans subset_union_left)
  apply killsPi1_of_open_cover A B (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (by ext x; exact ⟨fun _ => trivial,fun _ => x.property⟩)
  · exact hfu.precomp ((nestedHomeomorph (subset_union_left : U ⊆ U ∪ V)) : C(A,U))
  · exact hfv.precomp ((nestedHomeomorph (subset_union_right : V ⊆ U ∪ V)) : C(B,V))

end Poincare4D.AdjunctionGroupGeneration
