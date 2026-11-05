import ColevelCellPairTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped ContinuousMap

namespace Poincare4D.ActualColevelCellPairExcision
variable {X : Type} [TopologicalSpace X]

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "BASE_HOMOTOPY_BEGIN"
  out.flush

def baseExpansionInclusion (A B : Set X) (hAB : A⊆B) : C(A,B) :=
  ⟨fun q => ⟨q.val,hAB q.property⟩,continuous_subtype_val.subtype_mk _⟩

def baseExpansionRetraction (A B : Set X) (H : C(unitInterval×B,B))
    (hone : ∀q,(H (1,q)).val∈A) : C(B,A) :=
  ⟨fun q => ⟨(H (1,q)).val,hone q⟩,
    (continuous_subtype_val.comp (H.continuous.comp
      (continuous_const.prodMk continuous_id))).subtype_mk _⟩

theorem baseExpansionRetraction_inclusion (A B : Set X) (hAB : A⊆B)
    (H : C(unitInterval×B,B)) (hone : ∀q,(H (1,q)).val∈A)
    (hfix : ∀(t : unitInterval) (q : A),
      H (t,⟨q.val,hAB q.property⟩)=⟨q.val,hAB q.property⟩) (q : A) :
    baseExpansionRetraction A B H hone (baseExpansionInclusion A B hAB q)=q := by
  apply Subtype.ext
  change (H (1,⟨q.val,hAB q.property⟩)).val=q.val
  exact congrArg (fun z : B => z.val) (hfix 1 q)

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "BASE_HOMOTOPY_RETRACTION_POINT_PROVED"
  out.flush

def baseExpansionLeftHomotopy (A B : Set X) (hAB : A⊆B)
    (H : C(unitInterval×B,B)) (hone : ∀q,(H (1,q)).val∈A)
    (hfix : ∀(t : unitInterval) (q : A),
      H (t,⟨q.val,hAB q.property⟩)=⟨q.val,hAB q.property⟩) :
    ((baseExpansionRetraction A B H hone).comp
      (baseExpansionInclusion A B hAB)).Homotopy (ContinuousMap.id A) where
  toFun := Prod.snd
  continuous_toFun := continuous_snd
  map_zero_left q := (baseExpansionRetraction_inclusion A B hAB H hone hfix q).symm
  map_one_left _ := rfl

def baseExpansionRightHomotopy (A B : Set X) (hAB : A⊆B)
    (H : C(unitInterval×B,B)) (hzero : ∀q,H (0,q)=q)
    (hone : ∀q,(H (1,q)).val∈A) :
    (ContinuousMap.id B).Homotopy
      ((baseExpansionInclusion A B hAB).comp (baseExpansionRetraction A B H hone)) where
  toFun := H
  continuous_toFun := H.continuous
  map_zero_left := hzero
  map_one_left _ := Subtype.ext rfl

def baseExpansionHomotopyEquiv (A B : Set X) (hAB : A⊆B)
    (H : C(unitInterval×B,B)) (hzero : ∀q,H (0,q)=q)
    (hone : ∀q,(H (1,q)).val∈A)
    (hfix : ∀(t : unitInterval) (q : A),
      H (t,⟨q.val,hAB q.property⟩)=⟨q.val,hAB q.property⟩) : A ≃ₕ B where
  toFun := baseExpansionInclusion A B hAB
  invFun := baseExpansionRetraction A B H hone
  left_inv := ⟨baseExpansionLeftHomotopy A B hAB H hone hfix⟩
  right_inv := ⟨(baseExpansionRightHomotopy A B hAB H hzero hone).symm⟩

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "BASE_HOMOTOPY_EQUIV_COMPLETE"
  out.flush

#print axioms baseExpansionHomotopyEquiv
end Poincare4D.ActualColevelCellPairExcision
