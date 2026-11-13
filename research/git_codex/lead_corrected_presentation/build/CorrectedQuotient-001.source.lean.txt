import CorrectedRegions

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CorrectedPresentation
open Set Metric Topology
open FiniteBranchingPlumbingTower
open CassonDesignRealization

/-- Equivalent relations on the same topological space have the same quotient topology. -/
def quotientHomeomorph {X : Type*} [TopologicalSpace X] {r s : X → X → Prop}
    (h : ∀ x y, r x y ↔ s x y) : Quot r ≃ₜ Quot s where
  toFun := Quot.map id (fun x y hxy => (h x y).mp hxy)
  invFun := Quot.map id (fun x y hxy => (h x y).mpr hxy)
  left_inv x := by induction x using Quot.ind with | mk x => rfl
  right_inv x := by induction x using Quot.ind with | mk x => rfl
  continuous_toFun := continuous_quot_map _ continuous_id
  continuous_invFun := continuous_quot_map _ continuous_id

/-- Canonical identity-on-root-handle comparison to the revision-3 quotient formula. -/
def quotientComparison (T : LevelTree) : (ArbitraryTree.actualRegions T).Space ≃ₜ Compactification T :=
  quotientHomeomorph (relation_iff T)

@[simp] theorem quotientComparison_apply (T : LevelTree) (x : Handle T) :
    quotientComparison T ((ArbitraryTree.actualRegions T).quotientMap x) = quotientMap T x := rfl

 theorem quotientMap_eq_iff (T : LevelTree) (x y : Handle T) :
    quotientMap T x = quotientMap T y ↔ (ArbitraryTree.actualRegions T).Related x y := by
  rw [← quotientComparison_apply,← quotientComparison_apply,(quotientComparison T).injective.eq_iff]
  exact (ArbitraryTree.actualRegions T).quotientMap_eq_iff x y

 theorem endSet_image (T : LevelTree) :
    quotientComparison T '' (ArbitraryTree.actualRegions T).endSet = endSet T := by
  change quotientComparison T '' ((ArbitraryTree.actualRegions T).quotientMap ''
    (ArbitraryTree.actualRegions T).limitSet) = quotientMap T '' limitSet T
  rw [image_image,limitSet_eq]
  rfl

 def endSetComparison (T : LevelTree) : (ArbitraryTree.actualRegions T).endSet ≃ₜ endSet T :=
  ((quotientComparison T).isEmbedding.homeomorphImage (ArbitraryTree.actualRegions T).endSet).trans
    (Homeomorph.setCongr (endSet_image T))

 def endHomeomorph (T : LevelTree) : CassonGeometricControl.End T ≃ₜ endSet T :=
  (ArbitraryTree.actualRegions T).endHomeomorph.trans (endSetComparison T)

 theorem endHomeomorph_apply (T : LevelTree) (b : CassonGeometricControl.End T) :
    (endHomeomorph T b).val = quotientComparison T ((ArbitraryTree.actualRegions T).endPoint b) := rfl

 theorem quotient_branch_fibre (T : LevelTree) (b : CassonGeometricControl.End T) :
    quotientMap T ⁻¹' {(endHomeomorph T b).val} = (ArbitraryTree.actualRegions T).branchFiber b := by
  ext x
  change quotientMap T x = (endHomeomorph T b).val ↔ _
  rw [endHomeomorph_apply,← quotientComparison_apply,(quotientComparison T).injective.eq_iff]
  exact Set.ext_iff.mp ((ArbitraryTree.actualRegions T).quotient_branch_fiber b) x

 theorem branch_fibre_component (T : LevelTree) (b : CassonGeometricControl.End T) :
    (ArbitraryTree.actualRegions T).branchFiber b =
      connectedComponentIn (limitSet T) ((ArbitraryTree.actualRegions T).branchPoint b) := by
  rw [limitSet_eq]
  exact (ArbitraryTree.actualRegions T).branchFiber_eq_connectedComponentIn (ArbitraryTree.isConnected_region T) b

 theorem quotient_region_basis (T : LevelTree) (b : CassonGeometricControl.End T)
    (U : Set (Compactification T)) (hU : IsOpen U) (hb : (endHomeomorph T b).val ∈ U) :
    ∃ n, quotientMap T '' definingRegion T n (b.val (n+1)) ⊆ U := by
  have hbo : (ArbitraryTree.actualRegions T).endPoint b ∈ quotientComparison T ⁻¹' U := by
    change quotientComparison T ((ArbitraryTree.actualRegions T).endPoint b) ∈ U
    rw [← endHomeomorph_apply]
    exact hb
  obtain ⟨n,hn⟩ := (ArbitraryTree.actualRegions T).quotient_region_basis b
    (hU.preimage (quotientComparison T).continuous) hbo
  refine ⟨n,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hx' : x ∈ (ArbitraryTree.actualRegions T).region n (b.val n) :=
    (ArbitraryTree.actualRegions T).antitone_branch b (Nat.le_succ n) hx
  have hh := hn ⟨x,hx',rfl⟩
  change quotientComparison T ((ArbitraryTree.actualRegions T).quotientMap x) ∈ U at hh
  rw [quotientComparison_apply] at hh
  exact hh

 def quotientEndsData (T : LevelTree) : QuotientEndsData T where
  comparison := quotientComparison T
  comparison_eq := quotientComparison_apply T
  ends := endHomeomorph T
  ends_eq := endHomeomorph_apply T
  fibre := quotient_branch_fibre T
  component := branch_fibre_component T
  basis := quotient_region_basis T

 theorem quotientEndsTarget_holds : quotientEndsTarget := fun T => ⟨quotientEndsData T⟩

/-- Conditional adapter for a full defining datum with these exact regions. -/
def definingDataQuotientComparison {T : LevelTree} (D : PlacementContractR3.SBDefiningData T)
    (hregion : D.region = definingRegion T) : D.K ≃ₜ Compactification T :=
  quotientHomeomorph (fun x y => by rw [definingData_relation_eq D hregion])

 theorem definingDataQuotientComparison_q {T : LevelTree} (D : PlacementContractR3.SBDefiningData T)
    (hregion : D.region = definingRegion T) (x : Handle T) :
    definingDataQuotientComparison D hregion (D.q x) = quotientMap T x := rfl

end Poincare4D.CorrectedPresentation
