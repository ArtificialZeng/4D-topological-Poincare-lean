import ActualOffLimitStageDomain

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualOffLimitStage
open Set Topology TopologicalSpace
open FiniteBranchingPlumbingTower (LevelTree)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open PlacementContractR3 (FullHandle)
open CorrectedPresentation
open ActualStableStage (definingData region_eq)

variable {T : LevelTree} (hT : NoTerminalVertices T)

def rawOffLimit : Set (FullHandle T) := ((definingData T hT).limitSet)ᶜ

theorem isOpen_rawOffLimit : IsOpen (rawOffLimit hT) := by
  exact (isClosed_iInter fun n => isClosed_iUnion_of_finite fun v =>
    ((definingData T hT).compact n v).isClosed).isOpen_compl

theorem isOpen_q_image_of_subset_rawOffLimit {V : Set (FullHandle T)} (hV : IsOpen V)
    (hsub : V ⊆ rawOffLimit hT) : IsOpen ((definingData T hT).q '' V) := by
  let D := definingData T hT
  apply (isQuotientMap_quot_mk (r := D.relation)).isCoinducing.isOpen_preimage.mp
  change IsOpen (D.q ⁻¹' (D.q '' V))
  have hpre : D.q ⁻¹' (D.q '' V) = V := by
    apply subset_antisymm
    · rintro x ⟨y,hy,he⟩
      have hxy := (quotient_singleton_off_limit D (region_eq hT) (hsub hy) x).mp he.symm
      exact hxy.symm ▸ hy
    · intro x hx
      exact ⟨x,hx,rfl⟩
  rw [hpre]
  exact hV

/-- Off the literal collapsed fibers the original quotient read is a
homeomorphism, including the entire original normal rim and root marking. -/
def rawOffLimitHomeomorph : rawOffLimit hT ≃ₜ offLimit hT := by
  let D := definingData T hT
  let f : rawOffLimit hT → offLimit hT :=
    fun x => ⟨D.q x.val,(q_mem_offLimit_iff hT x.val).mpr x.property⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact (quotient_singleton_off_limit D (region_eq hT) y.property x.val).mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x,hx⟩ := Quot.exists_rep y.val
    have hqx : D.q x = y.val := hx
    exact ⟨⟨x,(q_mem_offLimit_iff hT x).mp (hqx.symm ▸ y.property)⟩,Subtype.ext hqx⟩
  refine (Equiv.ofBijective f ⟨hinj,hsurj⟩).toHomeomorphOfContinuousOpen ?_ ?_
  · exact (D.q.continuous.comp continuous_subtype_val).subtype_mk _
  · intro V hV
    have he : f '' V = Subtype.val ⁻¹' (D.q '' (Subtype.val '' V)) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,⟨x,hx,rfl⟩,rfl⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
        exact ⟨x,hx,Subtype.ext h⟩
    change IsOpen (f '' V)
    rw [he]
    apply (isOpen_q_image_of_subset_rawOffLimit hT
      ((isOpen_rawOffLimit hT).isOpenMap_subtype_val V hV) ?_).preimage continuous_subtype_val
    rintro _ ⟨x,_,rfl⟩
    exact x.property

theorem rawOffLimitHomeomorph_apply (x : rawOffLimit hT) :
    ((rawOffLimitHomeomorph hT) x).val = (definingData T hT).q x.val := rfl

theorem rawOffLimit_quotient_openEmbedding :
    IsOpenEmbedding (fun x : rawOffLimit hT => (definingData T hT).q x.val) :=
  (isOpen_offLimit hT).isOpenEmbedding_subtypeVal.comp (rawOffLimitHomeomorph hT).isOpenEmbedding

end Poincare4D.ActualOffLimitStage
