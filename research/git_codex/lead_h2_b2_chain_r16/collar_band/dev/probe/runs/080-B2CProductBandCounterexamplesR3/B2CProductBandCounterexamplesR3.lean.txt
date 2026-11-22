import B2CProductBandGeometry
import B2CStripBoundaryObstructionR3
import B2CProductInversion
import B2COrderSlabs
import B2CBandedSplitR3
import B2CBandedMovesR3
import B2CNativeWindowOrderR2

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2

/-- Genuine old critical values can sit below a prescribed band even when
the collar itself has exact product data. The band is a condition on the
state in addition to the geometry. -/
theorem product_state_below_bandR3 (B : B2CProductBirthBands) :
    ∃ A : AdmissibleInputR3 productBoundaryR2, ∃ x ∈ Crit B.state, B.state.f x < A.δ :=
  ⟨productCollarBandR3 (3/8) (by norm_num) (by norm_num),
    B.earlyThree,B.early_crit,B.early_height.2⟩

theorem exists_unbanded_product_stateR3 :
    ∃ (A : AdmissibleInputR3 productBoundaryR2) (S : MorseState productBoundaryR2),
      ¬ (∀ x ∈ Crit S, S.f x ∈ Ioo A.δ (1 - A.δ)) := by
  obtain ⟨B⟩ := exists_product_birth_bandsR2
  obtain ⟨A,x,hx,hl⟩ := product_state_below_bandR3 B
  exact ⟨A,B.state,fun h => (not_lt_of_ge hl.le) (h x hx).1⟩

/-- Each numerical low critical value stated in the review is excluded
for its prescribed quarter-width product collar. -/
theorem review_low_critical_values_excludedR3 (S : MorseState productBoundaryR2)
    {x : PW} (hx : x ∈ Crit S)
    (hval : S.f x = 1/16 ∨ S.f x = 1/8 ∨ S.f x = 3/16) :
    ¬ (∀ z ∈ Crit S, S.f z ∈
      Ioo (productCollarBandR3 (1/4) (by norm_num) (by norm_num)).δ
        (1 - (productCollarBandR3 (1/4) (by norm_num) (by norm_num)).δ)) := by
  intro h
  have hlo : (1/4 : ℝ) < S.f x := (h x hx).1
  rcases hval with hv | hv | hv <;> rw [hv] at hlo <;> norm_num at hlo

private theorem compactSpacePW : CompactSpace PW :=
  ⟨productTriadR2.compact⟩

private theorem physical_interior_of_product_height (x : PW)
    (hx : productHeightR2 x ∈ Ioo (0 : ℝ) 1) : nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ nativeModel.boundary PW
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
  rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
  · exact (lt_irrefl 0) hx.1
  · exact (lt_irrefl 1) hx.2

private theorem birth_values_inside_band (B : B2CProductBirthBands) :
    ∀ x ∈ Crit B.state, B.state.f x ∈ Ioo (1/8 : ℝ) (1 - 1/8) := by
  let K : Set PW := productHeightR2 ⁻¹' (Icc (1/4) (3/8) ∪ Icc (5/8) (3/4))
  have hc : Continuous productHeightR2 := productBoundaryR2.smooth.continuous
  have hK : IsClosed K := (isClosed_Icc.union isClosed_Icc).preimage hc
  have hKc : IsCompact K := productTriadR2.compact.of_isClosed_subset hK (subset_univ _)
  have hRange (x : PW) (hx : x ∈ K) : productHeightR2 x ∈ Icc (1/4 : ℝ) (3/4) := by
    change productHeightR2 x ∈ Icc (1/4 : ℝ) (3/8) ∪ Icc (5/8) (3/4) at hx
    rcases hx with h | h
    · exact ⟨h.1,h.2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (1/4 : ℝ) ≤ 5/8).trans h.1,h.2⟩
  have hI (x : PW) (hx : x ∈ K) : nativeModel.IsInteriorPoint x :=
    physical_interior_of_product_height x
      ⟨(by norm_num : (0 : ℝ) < 1/4).trans_le (hRange x hx).1,
        (hRange x hx).2.trans_lt (by norm_num)⟩
  have hsub : productBirthBandsR2 ⊆ K := preimage_mono
    (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hOpen : IsOpen productBirthBandsR2 := (isOpen_Ioo.union isOpen_Ioo).preimage hc
  have hFront (x : PW) (hx : x ∈ K \ interior K) :
      B.state.f x ∈ Icc (1/4 : ℝ) (3/4) := by
    rw [B.height_off (fun h => hx.2 (interior_maximal hsub hOpen h))]
    exact hRange x hx.1
  have hlow := height_ge_of_saddle_slab B.state hKc (subset_univ _) hI
    (fun x hx => (B.saddle x hx).elim (fun h => by rw [h]; decide)
      (fun h => by rw [h]; decide)) (fun x hx => (hFront x hx).1)
  have hhigh := height_le_of_saddle_slab B.state hKc (subset_univ _) hI
    (fun x hx => (B.saddle x hx).elim (fun h => by rw [h]; decide)
      (fun h => by rw [h]; decide)) (fun x hx => (hFront x hx).2)
  intro x hx
  have h := hsub (B.crit_in hx)
  exact ⟨(by norm_num : (1/8 : ℝ) < 1/4).trans_le (hlow x h),
    (hhigh x h).trans_lt (by norm_num)⟩

/-- The cutoff contradiction is tested on an actual admissible state with
separated values and an adjacent inversion. -/
theorem product_admissible_inversion_at_standard_bandR3 :
    ∃ S : AdmissibleState (productCollarBandR3 (1/8) le_rfl (by norm_num)),
      InjOn S.val.f (Crit S.val) ∧ ∃ p q, (p,q) ∈ B2CInversions S.val ∧
        ∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q) := by
  let : CompactSpace PW := compactSpacePW
  obtain ⟨B⟩ := exists_product_birth_bandsR2
  let A := productCollarBandR3 (1/8) le_rfl (by norm_num)
  obtain ⟨T,_,hC,hI,hInj,hBand,hcmp⟩ := split_banded_critical_heights A B.state
    (birth_values_inside_band B) (fun _ hx => state_critical_native_interior B.state hx)
  have hl : B.lateTwo ∈ Crit T := hC.symm ▸ B.late_crit
  have he : B.earlyThree ∈ Crit T := hC.symm ▸ B.early_crit
  have hh : T.f B.earlyThree < T.f B.lateTwo := hcmp _ B.early_crit _ B.late_crit (by
    linarith [B.early_height.2,B.late_height.1])
  have hinv : (B.earlyThree,B.lateTwo) ∈ B2CInversions T :=
    ⟨he,hl,hh,by rw [hI _ hl,hI _ he,B.late_index,B.early_index]; decide⟩
  exact ⟨⟨T,hBand⟩,hInj,b2c_exists_adjacent_inversion T ⟨_,hinv⟩⟩

theorem product_admissible_inversionR3 :
    ∃ A : AdmissibleInputR3 productBoundaryR2, ∃ S : AdmissibleState A,
      InjOn S.val.f (Crit S.val) ∧ ∃ p q, (p,q) ∈ B2CInversions S.val ∧
        ∀ x ∈ Crit S.val, S.val.f x ∉ Ioo (S.val.f p) (S.val.f q) :=
  ⟨productCollarBandR3 (1/8) le_rfl (by norm_num),
    product_admissible_inversion_at_standard_bandR3⟩

theorem literal_band_cutoff_supply_refutedR3 :
    ∃ A : AdmissibleInputR3 productBoundaryR2, ¬ B2CLiteralBandCutoffSupply A := by
  obtain ⟨A,S,hi,p,q,hp,hadj⟩ := product_admissible_inversionR3
  refine ⟨A,fun h => ?_⟩
  obtain ⟨C⟩ := h S hi p q hp hadj
  exact (product_literal_cutoff_emptyR3 S p q).false C

end Poincare4D.B2S
