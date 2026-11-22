import B2CStatementsR3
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

/-- The original two-band counterexample violates saturation already at the
level of continuous arcs in the fixed set. -/
theorem protected_band_not_admissibleR3 (B : B2CProductBirthBands) :
    ¬ AdmissibleInputR3 productTriadR2 (bandBoundary B) := by
  intro hA
  let x := productLiftR2 (Classical.choice (inferInstance : Nonempty Sphere4),
    ⟨1/2, by constructor <;> norm_num⟩)
  have hx : productHeightR2 x = 1/2 := rfl
  have hxN : x ∈ (bandBoundary B).N := by
    change x ∉ productHeightR2 ⁻¹' (Icc (1/4 : ℝ) (3/8) ∪ Icc (5/8) (3/4))
    change ¬ (productHeightR2 x ∈ Icc _ _ ∨ productHeightR2 x ∈ Icc _ _)
    rw [hx]
    norm_num
  obtain ⟨L⟩ := hA.collar_fibers x ⟨subset_closure hxN,mem_univ _⟩
  let f : ℝ → ℝ := fun t => productHeightR2 (L.line t)
  have hcont : ContinuousOn f (uIcc 0 L.time) :=
    productBoundaryR2.smooth.continuous.comp_continuousOn L.product_field.continuousOn
  have hmid : f 0 = 1/2 := by
    change productHeightR2 (L.line 0) = 1/2
    rw [L.start,hx]
  have hclose : closure (bandBoundary B).N ⊆ productBirthBandsR2ᶜ := by
    apply closure_minimal _ ((isOpen_Ioo.union isOpen_Ioo).preimage
      productBoundaryR2.smooth.continuous).isClosed_compl
    exact compl_subset_compl.mpr (preimage_mono (union_subset_union Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have havoids (s : ℝ) (hs : s ∈ uIcc (f 0) (f L.time))
      (hband : s ∈ Ioo (1/4 : ℝ) (3/8) ∪ Ioo (5/8) (3/4)) : False := by
    obtain ⟨t,ht,rfl⟩ := intermediate_value_uIcc hcont hs
    exact hclose (L.trace ht).1 hband
  rcases L.face with hlo | hhi
  · have he : f L.time = 0 := productBoundaryR2.lower _ hlo
    exact havoids (5/16) (by rw [hmid,he,uIcc_of_ge (by norm_num)]; constructor <;> norm_num)
      (Or.inl (by constructor <;> norm_num))
  · have he : f L.time = 1 := productBoundaryR2.upper _ hhi
    exact havoids (11/16) (by rw [hmid,he,uIcc_of_le (by norm_num)]; constructor <;> norm_num)
      (Or.inr (by constructor <;> norm_num))

theorem old_protected_band_excludedR3 :
    ∃ D : BoundaryData productTriadR2, AdmissibleInput productTriadR2 D ∧
      Nonempty (MorseState D) ∧ ¬ B2S2 D ∧ ¬ AdmissibleInputR3 productTriadR2 D := by
  obtain ⟨B⟩ := exists_product_birth_bandsR2
  exact ⟨bandBoundary B,
    twoBand_admissible B,
    ⟨twoBandState B⟩,
    not_b2s2_two_band B, protected_band_not_admissibleR3 B⟩

end Poincare4D.B2S
