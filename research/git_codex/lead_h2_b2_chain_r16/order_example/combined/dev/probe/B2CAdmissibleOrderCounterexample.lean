import B2CProductInversion
import B2COrderSlabs
import B2CSanityR2
import B2CNativeSwapAdapter

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2

private local instance : IsManifold fiveModel ∞ PW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ PW
  infer_instance

private theorem time_continuous : Continuous productHeightR2 :=
  productBoundaryR2.smooth.continuous

/-- Protect all of the cylinder outside the two closed birth bands. The
regular region in the gap prevents motion between the two slabs. -/
private def twoBandProtected : Set PW :=
  (productHeightR2 ⁻¹' (Icc (1/4) (3/8) ∪ Icc (5/8) (3/4)))ᶜ

private theorem twoBandProtected_open : IsOpen twoBandProtected :=
  ((isClosed_Icc.union isClosed_Icc).preimage time_continuous).isOpen_compl

private theorem protected_closure_off_births :
    closure twoBandProtected ⊆ productBirthBandsR2ᶜ := by
  refine closure_minimal (compl_subset_compl.mpr ?_)
    ((isOpen_Ioo.union isOpen_Ioo).preimage time_continuous).isClosed_compl
  exact preimage_mono (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self)

private theorem protected_regular (B : B2CProductBirthBands) {x : PW}
    (hx : x ∈ closure twoBandProtected) :
    ¬ IsCriticalPointAt nativeModel B.state.f x := fun hc =>
  protected_closure_off_births hx (B.crit_in ⟨mem_univ x,hc⟩)

private theorem face_time_protected (x : PW) (h : productHeightR2 x = 0 ∨ productHeightR2 x = 1) :
    x ∈ twoBandProtected := by
  rcases h with h | h <;> norm_num [twoBandProtected, h]

private def twoBandBoundary (B : B2CProductBirthBands) : BoundaryData productTriadR2 where
  base := B.state.f
  smooth := B.state.smooth
  N := twoBandProtected
  open_N := twoBandProtected_open
  faces_in := by
    intro x hx
    rw [productTriadR2.boundary_eq] at hx
    rcases hx with (hl | hs) | hu
    · exact face_time_protected x (Or.inl (productBoundaryR2.lower x hl))
    · exact False.elim hs
    · exact face_time_protected x (Or.inr (productBoundaryR2.upper x hu))
  lower := fun x hx =>
    (B.state.fixed (productBoundaryR2.faces_in (by
      rw [productTriadR2.boundary_eq]
      exact Or.inl (Or.inl hx)))).trans (productBoundaryR2.lower x hx)
  upper := fun x hx =>
    (B.state.fixed (productBoundaryR2.faces_in (by
      rw [productTriadR2.boundary_eq]
      exact Or.inr hx))).trans (productBoundaryR2.upper x hx)
  side := fun x => False.elim x.property
  regular := fun _ h => protected_regular B (subset_closure h.1)
  range := B.state.range
  Vref := B.state.V
  Vref_smooth := B.state.V_smooth
  Vref_negative := fun x h => B.state.negative x h.2 (protected_regular B (subset_closure h.1))
  side_tangent := fun _ h => False.elim h.1

private theorem twoBand_admissible (B : B2CProductBirthBands) :
    AdmissibleInput productTriadR2 (twoBandBoundary B) := by
  refine ⟨productLower_nonempty, productUpper_nonempty, ?_, ?_⟩
  · intro x hx
    change x ∈ frontier (univ : Set PW) at hx
    simp at hx
  · intro x hx
    exact B.state.negative x hx.2 (protected_regular B hx.1)

private def twoBandState (B : B2CProductBirthBands) : MorseState (twoBandBoundary B) where
  f := B.state.f
  smooth := B.state.smooth
  fixed := fun _ _ => rfl
  range := B.state.range
  critical := B.state.critical
  nondegenerate := B.state.nondegenerate
  critical_interior := fun x hx hc => ⟨(B.state.critical_interior x hx hc).1, fun hn =>
    protected_regular B (subset_closure hn) hc⟩
  support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl⟩
  V := B.state.V
  V_smooth := B.state.V_smooth
  V_fixed := fun _ _ => rfl
  negative := B.state.negative
  chart := B.state.chart
  model := B.state.model
  joint_support := ⟨∅, ⟨isCompact_empty, empty_subset _⟩, fun _ _ => rfl, fun _ _ => rfl⟩

private def timeSlab (a b : ℝ) : Set PW := productHeightR2 ⁻¹' Icc a b

private theorem timeSlab_compact (a b : ℝ) : IsCompact (timeSlab a b) :=
  productTriadR2.compact.of_isClosed_subset (isClosed_Icc.preimage time_continuous) (subset_univ _)

private theorem timeSlab_boundary {a b : ℝ} {x : PW}
    (h : x ∈ timeSlab a b \ interior (timeSlab a b)) :
    productHeightR2 x = a ∨ productHeightR2 x = b := by
  rcases eq_or_lt_of_le h.1.1 with ha | ha
  · exact Or.inl ha.symm
  rcases eq_or_lt_of_le h.1.2 with hb | hb
  · exact Or.inr hb
  exact (h.2 (interior_maximal (preimage_mono Ioo_subset_Icc_self)
    (isOpen_Ioo.preimage time_continuous) ⟨ha,hb⟩)).elim

private theorem timeSlab_nativeInterior {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {x : PW} (hx : x ∈ timeSlab a b) : nativeModel.IsInteriorPoint x := by
  apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
  change x ∉ nativeModel.boundary PW
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
  have h : productHeightR2 x ∈ Ioo (0 : ℝ) 1 :=
    ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
  rintro (⟨p,rfl⟩ | ⟨p,rfl⟩)
  · exact (lt_irrefl 0) h.1
  · exact (lt_irrefl 1) h.2

private theorem time_of_protected {B : B2CProductBirthBands}
    (T : MorseState (twoBandBoundary B)) {x : PW} (hx : x ∈ twoBandProtected) :
    T.f x = productHeightR2 x :=
  (T.fixed hx).trans (B.height_off (protected_closure_off_births (subset_closure hx)))

/-- Admissible input still allows an untouched regular band between two
separate saddle regions. No supported ordering of their assigned indices
can pass that band while preserving the critical set. -/
theorem not_b2s2_two_band (B : B2CProductBirthBands) : ¬ B2S2 (twoBandBoundary B) := by
  intro h
  let S := twoBandState B
  obtain ⟨T, _, ho, hc, hi⟩ := h S
  have hidx (x : PW) (hx : x ∈ Crit T) : Index T x = 2 ∨ Index T x = 3 := by
    rw [hi x hx]
    exact B.saddle x (hc ▸ hx)
  have hlow : T.f B.earlyThree ≤ 7/16 := by
    apply height_le_of_saddle_slab T (timeSlab_compact (1/8) (7/16))
      (subset_univ _) (fun _ hx => timeSlab_nativeInterior (by norm_num) (by norm_num) hx)
      (fun x hx => (hidx x hx).elim (fun h => by omega) (fun h => by omega))
    · intro x hx
      have htime := timeSlab_boundary hx
      have hN : x ∈ twoBandProtected := by
        rcases htime with hx' | hx' <;> norm_num [twoBandProtected, hx']
      rw [time_of_protected T hN]
      exact hx.1.2
    · exact ⟨(by norm_num : (1/8 : ℝ) ≤ 1/4).trans B.early_position.1.le,
        B.early_position.2.le.trans (by norm_num)⟩
  have hhigh : 9/16 ≤ T.f B.lateTwo := by
    apply height_ge_of_saddle_slab T (timeSlab_compact (9/16) (7/8))
      (subset_univ _) (fun _ hx => timeSlab_nativeInterior (by norm_num) (by norm_num) hx)
      (fun x hx => (hidx x hx).elim (fun h => by omega) (fun h => by omega))
    · intro x hx
      have htime := timeSlab_boundary hx
      have hN : x ∈ twoBandProtected := by
        rcases htime with hx' | hx' <;> norm_num [twoBandProtected, hx']
      rw [time_of_protected T hN]
      exact hx.1.1
    · exact ⟨(by norm_num : (9/16 : ℝ) ≤ 5/8).trans B.late_position.1.le,
        B.late_position.2.le.trans (by norm_num)⟩
  have hp : B.lateTwo ∈ Crit T := hc.symm ▸ B.late_crit
  have hq : B.earlyThree ∈ Crit T := hc.symm ▸ B.early_crit
  have hi2 : Index T B.lateTwo = 2 := (hi _ hp).trans B.late_index
  have hi3 : Index T B.earlyThree = 3 := (hi _ hq).trans B.early_index
  have hf := ho _ hp _ hq (by rw [hi2,hi3]; decide)
  linarith

/-- The unchanged ordering leaf fails on a compact product with admissible
reference data and an actual seed. -/
theorem exists_admissible_not_b2s2_R2 :
    ∃ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D ∧
      Nonempty (MorseState D) ∧ ¬ B2S2 D := by
  obtain ⟨B⟩ := exists_product_birth_bandsR2
  exact ⟨twoBandBoundary B, twoBand_admissible B, ⟨twoBandState B⟩, not_b2s2_two_band B⟩

/-- Every candidate interval containing the inverted heights meets the
protected regular middle slice. The precise native window premise therefore
fails even with admissibility and both critical centers clear. -/
theorem no_clear_window_two_band (B : B2CProductBirthBands) :
    IsEmpty (B2CNativeOrderWindow (twoBandState B) B.earlyThree B.lateTwo) := by
  refine ⟨fun Wn => ?_⟩
  let resident : Sphere4 := Classical.choice inferInstance
  let x := productLiftR2 (resident, ⟨1/2, by constructor <;> norm_num⟩)
  have ht : productHeightR2 x = 1/2 := rfl
  have hxN : x ∈ twoBandProtected := by norm_num [twoBandProtected,ht]
  have hfx := (time_of_protected (twoBandState B) hxN).trans ht
  have hxWindow : (twoBandState B).f x ∈ Ioo Wn.a Wn.b := by
    have hLow : Wn.a < B.state.f B.earlyThree := Wn.hp.1
    have hHigh : B.state.f B.lateTwo < Wn.b := Wn.hq.2
    rw [hfx]
    exact ⟨by linarith [hLow,B.early_height.2],by linarith [hHigh,B.late_height.1]⟩
  exact (Wn.room hxWindow).2 (subset_closure hxN)

theorem not_all_admissible_orderableR2 :
    ¬ (∀ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D → B2S2 D) := by
  intro h
  obtain ⟨D,hA,_,hbad⟩ := exists_admissible_not_b2s2_R2
  exact hbad (h D hA)

end Poincare4D.B2S
