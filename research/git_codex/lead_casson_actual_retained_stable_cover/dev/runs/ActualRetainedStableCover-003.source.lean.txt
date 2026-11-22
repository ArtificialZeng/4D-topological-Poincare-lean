import ActualWholeChildFiniteModel
import CorrectedCarrier

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.CorrectedPresentation
open Set Topology FiniteBranchingPlumbingTower CassonDesignRealization PlacementContractR3

variable {T : LevelTree} (D : SBDefiningData T)

/-- The complement of the actual union of full closed regions at this index. -/
def outsideLevel (n : ℕ) : Set (FullHandle T) := (⋃ v, D.region n v)ᶜ

theorem isOpen_outsideLevel (n : ℕ) : IsOpen (outsideLevel D n) := by
  exact (isClosed_iUnion_of_finite fun v => (D.compact n v).isClosed).isOpen_compl

theorem not_mem_limit_of_outsideLevel {n : ℕ} {x : FullHandle T}
    (hx : x ∈ outsideLevel D n) : x ∉ D.limitSet :=
  fun hl => hx (mem_iInter.mp hl n)

theorem quotient_singleton_off_limit (hregion : D.region = definingRegion T)
    {x : FullHandle T} (hx : x ∉ D.limitSet) (y : FullHandle T) :
    D.q y = D.q x ↔ y = x := by
  rw [definingData_limitSet_eq D hregion, limitSet_eq] at hx
  constructor
  · intro h
    have h' := congrArg (definingDataQuotientComparison D hregion) h
    simp only [definingDataQuotientComparison_q] at h'
    obtain hrel := (quotientMap_eq_iff T y x).mp h'
    exact ((ArbitraryTree.actualRegions T).singleton_off_limit hx y).mp
      (((ArbitraryTree.actualRegions T).quotientMap_eq_iff y x).mpr hrel)
  · rintro rfl
    rfl

theorem preimage_quotient_outsideLevel (hregion : D.region = definingRegion T) (n : ℕ) :
    D.q ⁻¹' (D.q '' outsideLevel D n) = outsideLevel D n := by
  ext x
  constructor
  · rintro ⟨y, hy, he⟩
    have eq := (quotient_singleton_off_limit D hregion
      (not_mem_limit_of_outsideLevel D hy) x).mp he.symm
    exact eq ▸ hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem isOpen_quotient_outsideLevel (hregion : D.region = definingRegion T) (n : ℕ) :
    IsOpen (D.q '' outsideLevel D n) := by
  apply (isQuotientMap_quot_mk (r := D.relation)).isCoinducing.isOpen_preimage.mp
  change IsOpen (D.q ⁻¹' (D.q '' outsideLevel D n))
  rw [preimage_quotient_outsideLevel D hregion]
  exact isOpen_outsideLevel D n

theorem outsideLevel_finitePoint {n : ℕ} {x : FullHandle T}
    (hx : x ∈ outsideLevel D n) : ∃ z : PlacementContractR3.Stage T n, D.finitePoint n z = D.q x := by
  let y : {x : FullHandle T | x ∉ ⋃ v, interior (D.region n v)} :=
    ⟨x, fun hy => by
      obtain ⟨v, hv⟩ := mem_iUnion.mp hy
      exact hx (mem_iUnion.mpr ⟨v, interior_subset hv⟩)⟩
  refine ⟨(D.finiteModel n).symm y, ?_⟩
  change D.q ((D.finiteModel n) ((D.finiteModel n).symm y)).val = D.q x
  rw [Homeomorph.apply_symm_apply]

/-- The actual finite-stage image contains the open image of the complement
of the full closed regions, after restricting to the retained subset. -/
theorem retained_open_part_subset_finiteImage (n : ℕ) :
    Subtype.val ⁻¹' (D.q '' outsideLevel D n) ⊆ D.retainedFiniteImage n := by
  rintro y ⟨x, hx, he⟩
  obtain ⟨z, hz⟩ := outsideLevel_finitePoint D hx
  exact ⟨z, hz.trans he⟩

/-- Every actual retained point occurs at a stable point of a finite stage,
with its literal quotient value. -/
theorem actual_stableFinitePoint_cover (hregion : D.region = definingRegion T)
    (y : D.Retained) :
    ∃ (n : ℕ) (z : PlacementContractR3.Stage T n), y.val = D.finitePoint n z ∧
      y ∈ interior (D.retainedFiniteImage n) := by
  obtain ⟨x, hx⟩ := Quot.exists_rep y.val
  have hxq : D.q x = y.val := hx
  have hxlim : x ∉ D.limitSet := by
    intro h
    exact y.property ⟨x, Or.inr h, hxq⟩
  have hex : ∃ n, x ∈ outsideLevel D n := by
    classical
    by_contra! hall
    apply hxlim
    exact mem_iInter.mpr fun n => not_not.mp (hall n)
  obtain ⟨n, hn⟩ := hex
  obtain ⟨z, hz⟩ := outsideLevel_finitePoint D hn
  refine ⟨n, z, (hz.trans hxq).symm, ?_⟩
  have ho : IsOpen (Subtype.val ⁻¹' (D.q '' outsideLevel D n) : Set D.Retained) :=
    (isOpen_quotient_outsideLevel D hregion n).preimage continuous_subtype_val
  exact interior_maximal (retained_open_part_subset_finiteImage D n) ho ⟨x, hn, hxq⟩

end Poincare4D.CorrectedPresentation
