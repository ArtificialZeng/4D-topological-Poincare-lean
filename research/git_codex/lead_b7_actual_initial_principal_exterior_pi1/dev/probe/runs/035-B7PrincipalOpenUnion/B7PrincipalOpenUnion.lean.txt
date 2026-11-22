import B7PrincipalKernelTransport
import B7PortPathTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7InitialPrincipal
open DifferentialGeometry.Topology.VanKampen
open B7RestrictedPort (mapOfEq_same)

variable {X : Type} [TopologicalSpace X]

abbrev incl {A B : Set X} (h : A ⊆ B) : C(↥A, ↥B) := ContinuousMap.inclusion h

def inclPi1 {A B : Set X} (h : A ⊆ B) (b : ↥A) :
    FundamentalGroup ↥A b →* FundamentalGroup ↥B (incl h b) :=
  FundamentalGroup.map (incl h) b

theorem inclPi1_comp {A B C : Set X} (h : A ⊆ B) (g : B ⊆ C) (b : ↥A) :
    inclPi1 (h.trans g) b = (inclPi1 g (incl h b)).comp (inclPi1 h b) :=
  B7Exterior.pi1_map_comp (incl h) (incl g) b

/-- Open-union filling, on the literal subtypes. The overlap arrow into the
piece being attached is allowed to have a kernel. -/
theorem open_union_left {A B : Set X} (b : ↥(A ∩ B))
    (hA : IsOpen (Subtype.val ⁻¹' A : Set ↥(A ∪ B)))
    (hB : IsOpen (Subtype.val ⁻¹' B : Set ↥(A ∪ B)))
    [PathConnectedSpace ↥A] [PathConnectedSpace ↥B] [PathConnectedSpace ↥(A ∩ B)]
    (hR : Function.Surjective (inclPi1 inter_subset_right b)) :
    let L := inclPi1 (subset_union_left : A ⊆ A ∪ B) (incl inter_subset_left b)
    Function.Surjective L ∧
      L.ker = Subgroup.normalClosure
        (inclPi1 inter_subset_left b '' ((inclPi1 inter_subset_right b).ker :
          Set (FundamentalGroup ↥(A ∩ B) b))) := by
  dsimp only
  let U : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  let V : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  let x : ↥(A ∪ B) := ⟨b.val,Or.inl b.property.1⟩
  have hx : x ∈ U ∩ V := b.property
  let eU : ↥A ≃ₜ ↥U := B7Exterior.relativeHomeo subset_union_left
  let eV : ↥B ≃ₜ ↥V := B7Exterior.relativeHomeo subset_union_right
  let eW : ↥(A ∩ B) ≃ₜ ↥(U ∩ V) := B7Exterior.relativeHomeo
    (inter_subset_left.trans subset_union_left)
  letI : PathConnectedSpace ↥U := eU.pathConnectedSpace
  letI : PathConnectedSpace ↥V := eV.pathConnectedSpace
  letI : PathConnectedSpace ↥(U ∩ V) := eW.pathConnectedSpace
  have hcover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro y
    exact y.property
  let P := fundamentalGroup_isPushout U V hA hB hcover x hx
  let f := fundamentalGroupInterToLeft U V x hx
  let g := fundamentalGroupInterToRight U V x hx
  let i := fundamentalGroupLeftToAmbient U x hx.1
  let hU := FundamentalGroup.map eU.toHomotopyEquiv.toFun (incl inter_subset_left b)
  let hV := FundamentalGroup.map eV.toHomotopyEquiv.toFun (incl inter_subset_right b)
  let hW := FundamentalGroup.map eW.toHomotopyEquiv.toFun b
  have e₁ : g.hom.comp hW = hV.comp (inclPi1 inter_subset_right b) := by
    change (FundamentalGroup.mapOfEq (interToRight U V) rfl).comp hW = _
    rw [mapOfEq_same]
    exact (B7Exterior.pi1_map_comp eW.toHomotopyEquiv.toFun (interToRight U V) b).symm.trans
      (B7Exterior.pi1_map_comp (incl inter_subset_right) eV.toHomotopyEquiv.toFun b)
  have e₂ : f.hom.comp hW = hU.comp (inclPi1 inter_subset_left b) := by
    change (FundamentalGroup.mapOfEq (interToLeft U V) rfl).comp hW = _
    rw [mapOfEq_same]
    exact (B7Exterior.pi1_map_comp eW.toHomotopyEquiv.toFun (interToLeft U V) b).symm.trans
      (B7Exterior.pi1_map_comp (incl inter_subset_left) eU.toHomotopyEquiv.toFun b)
  have e₃ : i.hom.comp hU = inclPi1 (subset_union_left : A ⊆ A ∪ B) (incl inter_subset_left b) := by
    change (FundamentalGroup.mapOfEq (subsetToAmbient U) rfl).comp hU = _
    rw [mapOfEq_same]
    exact (B7Exterior.pi1_map_comp eU.toHomotopyEquiv.toFun (subsetToAmbient U) (incl inter_subset_left b)).symm
  have hsU : Function.Bijective hU := B7Exterior.equiv_pi1 eU.toHomotopyEquiv _
  have hsV : Function.Bijective hV := B7Exterior.equiv_pi1 eV.toHomotopyEquiv _
  have hsW : Function.Bijective hW := B7Exterior.equiv_pi1 eW.toHomotopyEquiv _
  have hg : Function.Surjective g.hom := by
    intro y
    obtain ⟨v,rfl⟩ := hsV.surjective y
    obtain ⟨w,rfl⟩ := hR v
    exact ⟨hW w,DFunLike.congr_fun e₁ w⟩
  have hker : i.hom.ker = Subgroup.normalClosure (f.hom '' (g.hom.ker : Set _)) :=
    pushout_left_kernel P hg
  rw [← e₃]
  refine ⟨(pushout_surjective_left P hg).comp hsU.surjective,?_⟩
  exact transport_left_kernel f.hom g.hom i.hom
    (inclPi1 inter_subset_left b) (inclPi1 inter_subset_right b) hW hU hV
    hsW.surjective hsU hsV.injective e₂ e₁ hker

end Poincare4D.B7InitialPrincipal
