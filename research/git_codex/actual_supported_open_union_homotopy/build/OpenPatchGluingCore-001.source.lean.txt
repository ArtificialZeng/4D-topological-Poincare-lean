import SupportedOpenUnionTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSupportedOpenUnionHomotopy
open Set Filter Topology unitInterval

structure GluedOpenPatchFlow {X : Type*} [TopologicalSpace X] {ι : Type*}
    (U : Set X) (patch : ι → Set X) (flow : ∀ i,I × patch i → patch i) where
  homotopy : I × U → U
  joint_continuous : Continuous homotopy
  formula : ∀ i t x (hx : x ∈ patch i) (hU : x ∈ U),
    (homotopy (t,⟨x,hU⟩)).val = (flow i (t,⟨x,hx⟩)).val

/-- Glue joint local homotopies on an actual open cover, including empty covers
when the domain is empty. No global function is supplied as input. -/
theorem glue_open_patch_flows {X : Type*} [TopologicalSpace X] {ι : Type*}
    (U : Set X) (patch : ι → Set X) (flow : ∀ i,I × patch i → patch i)
    (hOpen : ∀ i,IsOpen (patch i)) (hSub : ∀ i,patch i ⊆ U)
    (hCover : ∀ x ∈ U,∃ i,x ∈ patch i)
    (hCont : ∀ i,Continuous (flow i))
    (hAgree : ∀ i j t x (hi : x ∈ patch i) (hj : x ∈ patch j),
      (flow i (t,⟨x,hi⟩)).val = (flow j (t,⟨x,hj⟩)).val) :
    Nonempty (GluedOpenPatchFlow U patch flow) := by
  let pieces : ι → Set (I × U) := fun i => {q | q.2.val ∈ patch i}
  have hPieces : ∀ i,IsOpen (pieces i) := fun i =>
    (hOpen i).preimage (continuous_subtype_val.comp continuous_snd)
  let phi : ∀ i,C(pieces i,U) := fun i => {
    toFun := fun q => ⟨(flow i (q.val.1,⟨q.val.2.val,q.property⟩)).val,
      hSub i (flow i (q.val.1,⟨q.val.2.val,q.property⟩)).property⟩
    continuous_toFun := by
      have hi : Continuous (fun q : pieces i =>
          (q.val.1,(⟨q.val.2.val,q.property⟩ : patch i))) :=
        (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)
      exact ((hCont i).comp hi).subtype_val.subtype_mk _
  }
  have hPhi : ∀ i j x (hi : x ∈ pieces i) (hj : x ∈ pieces j),phi i ⟨x,hi⟩ = phi j ⟨x,hj⟩ := by
    intro i j x hi hj
    exact Subtype.ext (hAgree i j x.1 x.2.val hi hj)
  have hN : ∀ x : I × U,∃ i,pieces i ∈ 𝓝 x := by
    intro x
    obtain ⟨i,hi⟩ := hCover x.2.val x.2.property
    exact ⟨i,(hPieces i).mem_nhds hi⟩
  let G := ContinuousMap.liftCover pieces phi hPhi hN
  exact ⟨{
    homotopy := G
    joint_continuous := G.continuous
    formula := by
      intro i t x hx hU
      exact congrArg Subtype.val (ContinuousMap.liftCover_coe
        (S := pieces) (φ := phi) (hφ := hPhi) (hS := hN)
        (⟨(t,⟨x,hU⟩),hx⟩ : pieces i))
  }⟩

end Poincare4D.ActualSupportedOpenUnionHomotopy
#print axioms Poincare4D.ActualSupportedOpenUnionHomotopy.glue_open_patch_flows
