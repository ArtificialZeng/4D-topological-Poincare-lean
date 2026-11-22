import B2CBandFlowR3
import B2CAdmissibleOrderCounterexample

noncomputable section
set_option autoImplicit false
open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2
/- The old rebase is repeated with identical data so that the predecessor's
private construction remains encapsulated. The old obstruction below
checks definitional equality of this boundary and the original one. -/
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

private def bandBoundary (B : B2CProductBirthBands) : BoundaryData productTriadR2 where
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
    AdmissibleInput productTriadR2 (bandBoundary B) := by
  refine ⟨productLower_nonempty, productUpper_nonempty, ?_, ?_⟩
  · intro x hx
    change x ∈ frontier (univ : Set PW) at hx
    simp at hx
  · intro x hx
    exact B.state.negative x hx.2 (protected_regular B hx.1)

private def twoBandState (B : B2CProductBirthBands) : MorseState (bandBoundary B) where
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

/-- The old middle protected component fails the corrected partition.
At half height it must be a side point. Its required product fiber then
passes a missing birth band. -/
theorem protected_band_empty_correctedR3 (B : B2CProductBirthBands) :
    IsEmpty (AdmissibleInputR3 (bandBoundary B)) := by
  constructor
  intro A
  let x := productLiftR2 (Classical.choice (inferInstance : Nonempty Sphere4),
    ⟨1/2, by constructor <;> norm_num⟩)
  have htime : productHeightR2 x = 1/2 := rfl
  have hxN : x ∈ (bandBoundary B).N := by
    change x ∉ productHeightR2 ⁻¹' (Icc (1/4 : ℝ) (3/8) ∪ Icc (5/8) (3/4))
    change ¬ (productHeightR2 x ∈ Icc _ _ ∨ productHeightR2 x ∈ Icc _ _)
    rw [htime]
    norm_num
  have hb : (bandBoundary B).base x = 1/2 :=
    (B.height_off (protected_closure_off_births (subset_closure hxN))).trans htime
  have hxC : x ∈ closure (bandBoundary B).N ∩ productTriadR2.carrier :=
    ⟨subset_closure hxN,mem_univ _⟩
  have hside : x ∈ A.side := by
    have h := A.partition ▸ hxC
    rcases h with (hl | hh) | hs
    · exact (not_lt_of_ge (hb ▸ A.low_height x hl) A.δ_lt_half).elim
    · have hhi := A.high_height x hh
      rw [hb] at hhi
      linarith [A.δ_lt_half]
    · exact hs
  obtain ⟨L,_,htrace,_,ht⟩ := A.side_fiber x hside
  have hs : (3/16 : ℝ) ∈ Icc ((bandBoundary B).base x - 1) ((bandBoundary B).base x) := by
    rw [hb]
    constructor <;> norm_num
  have hC := b2c_side_in_fixed_carrier A (htrace hs)
  have hy := protected_closure_off_births hC.1
  have hyHeight : productHeightR2 (L (3/16)) = 5/16 := by
    rw [← B.height_off hy]
    change (bandBoundary B).base (L (3/16)) = _
    rw [ht _ hs,hb]
    norm_num
  apply hy
  change productHeightR2 (L (3/16)) ∈ Ioo (1/4 : ℝ) (3/8) ∪ Ioo (5/8) (3/4)
  exact Or.inl (by rw [hyHeight]; constructor <;> norm_num)

/-- Any continuous cross-band trajectory, if it exists, encounters the
actual protected middle band. No existence of a connecting orbit is used. -/
theorem old_cross_band_path_hits_protectedR3 (B : B2CProductBirthBands)
    {γ : ℝ → PW} {T : ℝ} (hγ : ContinuousOn γ (uIcc 0 T))
    (h₀ : productHeightR2 (γ 0) ≤ 3/8) (hT : 5/8 ≤ productHeightR2 (γ T)) :
    ∃ t ∈ uIcc 0 T, γ t ∈ (bandBoundary B).N := by
  have hmid : (1/2 : ℝ) ∈ uIcc (productHeightR2 (γ 0)) (productHeightR2 (γ T)) :=
    mem_uIcc_of_le (h₀.trans (by norm_num)) ((by norm_num : (1/2 : ℝ) ≤ 5/8).trans hT)
  obtain ⟨t,ht,he⟩ := intermediate_value_uIcc
    (time_continuous.comp_continuousOn hγ) hmid
  refine ⟨t,ht,?_⟩
  change ¬ (productHeightR2 (γ t) ∈ Icc _ _ ∨ productHeightR2 (γ t) ∈ Icc _ _)
  change productHeightR2 (γ t) = 1/2 at he

  rw [he]
  norm_num

theorem old_band_counterexample_excludedR3 :
    ∃ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D ∧
      Nonempty (MorseState D) ∧ ¬ B2S2 D ∧ IsEmpty (AdmissibleInputR3 D) := by
  obtain ⟨B⟩ := exists_product_birth_bandsR2
  exact ⟨bandBoundary B,twoBand_admissible B,⟨twoBandState B⟩,not_b2s2_two_band B,
    protected_band_empty_correctedR3 B⟩

end Poincare4D.B2S
