import H2KTriadUnion

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace

namespace Poincare4D.H2K
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism

variable {P : Type} [TopologicalSpace P] [T2Space P] {U : Opens P}

def emptyMarking : RelTriad U where
  carrier := ∅
  lower := ∅
  upper := ∅
  side := ∅
  edge := ∅
  boundary := ∅
  compact := isCompact_empty
  lower_compact := isCompact_empty
  upper_compact := isCompact_empty
  side_compact := isCompact_empty
  lower_in := empty_subset _
  upper_in := empty_subset _
  side_in := empty_subset _
  boundary_eq := by simp
  edge_eq := by simp
  side_chart :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := by
        rw [continuous_iff_continuousAt]
        intro x
        exact x.property.elim
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro x
        exact x.1.property.elim }
  side_lower x := x.property.elim
  side_upper x := x.property.elim

variable {F : Type} [TopologicalSpace F] [CompactSpace F]
    (e : C(F × unitInterval,W U)) (he : Injective e)

def bandEnd (t : unitInterval) : Set (W U) := range (fun p => e (p,t))

theorem bandEnd_compact (t : unitInterval) : IsCompact (bandEnd e t) :=
  isCompact_range (e.continuous.comp (continuous_id.prodMk continuous_const))

theorem bandEnd_in (t : unitInterval) : bandEnd e t ⊆ range e := by
  rintro _ ⟨p,rfl⟩
  exact mem_range_self (p,t)

private def bandHomeo : (F × unitInterval) ≃ₜ range e :=
  (e.continuous.isClosedEmbedding he).isEmbedding.toHomeomorph

private def bandEndHomeo : F ≃ₜ bandEnd e 0 := by
  have hi : Injective (fun p : F => e (p,0)) := fun _ _ hp =>
    congrArg Prod.fst (he hp)
  exact ((e.continuous.comp (continuous_id.prodMk continuous_const)).isClosedEmbedding hi).isEmbedding.toHomeomorph

def bandChart : range e ≃ₜ bandEnd e 0 × unitInterval :=
  (bandHomeo e he).symm.trans ((bandEndHomeo e he).prodCongr (Homeomorph.refl _))

theorem bandChart_read (p : F × unitInterval) :
    (bandChart e he ⟨e p,mem_range_self p⟩).2 = p.2 := by
  change (bandChart e he (bandHomeo e he p)).2 = p.2
  simp only [bandChart,Homeomorph.trans_apply,Homeomorph.symm_apply_apply]
  rfl

include he in
theorem bandEnd_iff (p : F × unitInterval) (t : unitInterval) :
    e p ∈ bandEnd e t ↔ p.2 = t := by
  constructor
  · rintro ⟨q,hq⟩
    exact congrArg Prod.snd (he hq).symm
  · intro h
    exact ⟨p.1,by rw [← h]⟩

def productMarking : RelTriad U where
  carrier := range e
  lower := bandEnd e 0
  upper := bandEnd e 1
  side := range e
  edge := bandEnd e 0
  boundary := bandEnd e 0 ∪ range e ∪ bandEnd e 1
  compact := isCompact_range e.continuous
  lower_compact := bandEnd_compact e _
  upper_compact := bandEnd_compact e _
  side_compact := isCompact_range e.continuous
  lower_in := bandEnd_in e _
  upper_in := bandEnd_in e _
  side_in := Subset.rfl
  boundary_eq := rfl
  edge_eq := (inter_eq_right.mpr (bandEnd_in e _)).symm
  side_chart := bandChart e he
  side_lower := by
    rintro ⟨x,⟨p,rfl⟩⟩
    rw [bandChart_read]
    exact bandEnd_iff e he p 0
  side_upper := by
    rintro ⟨x,⟨p,rfl⟩⟩
    rw [bandChart_read]
    exact bandEnd_iff e he p 1

/-- Keep a product side and extend both endpoint marks over the adjoining
horizontal faces. The equalities retain the exact side height at the seams. -/
def extendProduct (S : RelTriad U) {C L H : Set (W U)}
    (hC : IsCompact C) (hL : IsCompact L) (hH : IsCompact H)
    (hSC : S.carrier ⊆ C) (hLC : L ⊆ C) (hHC : H ⊆ C)
    (hLside : ∀ x ∈ S.side, x ∈ L ↔ x ∈ S.lower)
    (hHside : ∀ x ∈ S.side, x ∈ H ↔ x ∈ S.upper) : RelTriad U where
  carrier := C
  lower := L
  upper := H
  side := S.side
  edge := S.edge
  boundary := L ∪ S.side ∪ H
  compact := hC
  lower_compact := hL
  upper_compact := hH
  side_compact := S.side_compact
  lower_in := hLC
  upper_in := hHC
  side_in := S.side_in.trans hSC
  boundary_eq := rfl
  edge_eq := by
    rw [S.edge_eq]
    ext x
    exact ⟨fun h => ⟨h.1,(hLside x h.1).2 h.2⟩,fun h => ⟨h.1,(hLside x h.1).1 h.2⟩⟩
  side_chart := S.side_chart
  side_lower := fun x => (hLside x.val x.property).trans (S.side_lower x)
  side_upper := fun x => (hHside x.val x.property).trans (S.side_upper x)

end Poincare4D.H2K
