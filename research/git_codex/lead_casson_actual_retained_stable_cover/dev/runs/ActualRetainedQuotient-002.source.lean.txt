import ActualRetainedStableCover

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedPresentation
open Set Topology FiniteBranchingPlumbingTower CassonDesignRealization PlacementContractR3 GlobalSelfPlumbing

variable {T : LevelTree} (D : SBDefiningData T)

/-- The raw retained carrier keeps original attaching points and removes
the normal rim and actual limit set. -/
def rawRetained : Set (FullHandle T) :=
  ({x | ‖(x.2 : ℂ)‖ = normalRadius} ∪ D.limitSet)ᶜ

theorem isOpen_rawRetained : IsOpen (rawRetained D) := by
  have rim : IsClosed ({x : FullHandle T | ‖(x.2 : ℂ)‖ = normalRadius}) :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd).norm continuous_const
  have limit : IsClosed D.limitSet :=
    isClosed_iInter fun n => (isClosed_iUnion_of_finite fun v => (D.compact n v).isClosed)
  exact (rim.union limit).isOpen_compl

/-- On the chosen original defining regions, the quotient is Hausdorff. -/
theorem definingQuotientT2 (hregion : D.region = definingRegion T) :
    T2Space D.K :=
  ((definingDataQuotientComparison D hregion).trans (quotientComparison T).symm).isEmbedding.t2Space

theorem mem_retained_iff_raw (hregion : D.region = definingRegion T) (x : FullHandle T) :
    D.q x ∈ D.Retained ↔ x ∈ rawRetained D := by
  constructor
  · intro h hx
    exact h ⟨x, hx, rfl⟩
  · intro hx
    rintro ⟨z, hz, he⟩
    have hzx := (quotient_singleton_off_limit D hregion (fun hl => hx (Or.inr hl)) z).mp he
    exact hx (hzx ▸ hz)

/-- An open subset of the raw retained carrier is saturated and has open
image in the actual quotient, including at retained attaching points. -/
theorem isOpen_q_image_of_subset_rawRetained (hregion : D.region = definingRegion T)
    {U : Set (FullHandle T)} (hU : IsOpen U) (hs : U ⊆ rawRetained D) :
    IsOpen (D.q '' U) := by
  apply (isQuotientMap_quot_mk (r := D.relation)).isCoinducing.isOpen_preimage.mp
  change IsOpen (D.q ⁻¹' (D.q '' U))
  have hsaturate : D.q ⁻¹' (D.q '' U) = U := by
    ext x
    constructor
    · rintro ⟨z, hz, he⟩
      have hn : z ∉ D.limitSet := fun hl => hs hz (Or.inr hl)
      have hzx := (quotient_singleton_off_limit D hregion hn x).mp he.symm
      exact hzx ▸ hz
    · intro h
      exact ⟨x, h, rfl⟩
  rwa [hsaturate]

theorem isOpen_retained (hregion : D.region = definingRegion T) : IsOpen D.Retained := by
  have h : D.q '' rawRetained D = D.Retained := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_retained_iff_raw D hregion x).mpr hx
    · intro hy
      obtain ⟨x, hx⟩ := Quot.exists_rep y
      have hqx : D.q x = y := hx
      exact ⟨x, (mem_retained_iff_raw D hregion x).mp (hqx.symm ▸ hy), hqx⟩
  rw [← h]
  exact isOpen_q_image_of_subset_rawRetained D hregion (isOpen_rawRetained D) subset_rfl

def retainedProjection (hregion : D.region = definingRegion T) :
    rawRetained D → D.Retained :=
  fun x => ⟨D.q x.val, (mem_retained_iff_raw D hregion x.val).mpr x.property⟩

/-- Literal original quotient on the raw open carrier, with a continuous
inverse preserving every actual retained point. -/
def actualRetainedHomeomorph (hregion : D.region = definingRegion T) :
    rawRetained D ≃ₜ D.Retained := by
  let f := retainedProjection D hregion
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    exact (quotient_singleton_off_limit D hregion
      (fun hl => y.property (Or.inr hl)) x.val).mp (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := Quot.exists_rep y.val
    have hqx : D.q x = y.val := hx
    exact ⟨⟨x, (mem_retained_iff_raw D hregion x).mp (hqx.symm ▸ y.property)⟩,
      Subtype.ext hqx⟩
  refine (Equiv.ofBijective f ⟨hinj,hsurj⟩).toHomeomorphOfContinuousOpen ?_ ?_
  · exact (D.q.continuous.comp continuous_subtype_val).subtype_mk _
  · intro U hU
    have himage : f '' U = Subtype.val ⁻¹' (D.q '' (Subtype.val '' U)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨x,hx,rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x,hx,rfl⟩, he⟩
        exact ⟨x,hx,Subtype.ext he⟩
    change IsOpen (f '' U)
    rw [himage]
    apply (isOpen_q_image_of_subset_rawRetained D hregion
      ((isOpen_rawRetained D).isOpenMap_subtype_val U hU) ?_).preimage continuous_subtype_val
    rintro _ ⟨x,_,rfl⟩
    exact x.property

theorem actualRetainedHomeomorph_read (hregion : D.region = definingRegion T)
    (x : rawRetained D) :
    (actualRetainedHomeomorph D hregion x).val = D.q x.val := rfl

theorem finitePoint_succ (n : ℕ) (x : PlacementContractR3.Stage T n) :
    D.finitePoint (n+1) (stageMap T (Nat.le_succ n) x) = D.finitePoint n x :=
  congrArg D.q (D.finite_coherent n x)

theorem retainedFiniteImage_subset_succ (n : ℕ) :
    D.retainedFiniteImage n ⊆ D.retainedFiniteImage (n+1) := by
  rintro y ⟨x, hx⟩
  exact ⟨stageMap T (Nat.le_succ n) x, (finitePoint_succ D n x).trans hx⟩

theorem stableFinitePoint_succ (n : ℕ) (x : PlacementContractR3.Stage T n)
    (h : D.stableFinitePoint n x) : D.stableFinitePoint (n+1) (stageMap T (Nat.le_succ n) x) := by
  obtain ⟨y, he, hi⟩ := h
  exact ⟨y, he.trans (finitePoint_succ D n x).symm,
    interior_mono (retainedFiniteImage_subset_succ D n) hi⟩

end Poincare4D.CorrectedPresentation
