import B2CReferenceRegularEndsR3
import B2CAmbientPairBandR3
import B2CProductBandCounterexamplesR3
import B2CProductBandGeometry
import B2CFiniteWindowR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev PW := W productCapR2

/-- The no-side product supplies the ambient input on each real adjacent
inversion, even when its fixed physical-end restrictions are constant. -/
theorem product_ambient_pair_band_supplyR3 (δ : ℝ) (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    B2CAmbientPairBandSupply (productCollarBandR3 δ hδ hδ') := by
  let A := productCollarBandR3 δ hδ hδ'
  intro S hinj p q hpq hadj
  let T := S.val
  have hFin : {x | T.f x ∈ Icc δ (1-δ) ∧ IsCriticalPointAt nativeModel T.f x}.Finite :=
    T.critical.subset (fun x hx => ⟨mem_univ x,hx.2⟩)
  obtain ⟨a,b,ha,haP,hQb,hb,hreg,hpair⟩ := b2c_exists_finite_pair_substrip hFin
    (fun x hx y hy h => hinj ⟨mem_univ x,hx.2⟩ ⟨mem_univ y,hy.2⟩ h)
    (S.property p hpq.1) (S.property q hpq.2.1) hpq.1.2 hpq.2.1.2
    (fun x _ hc => hadj x ⟨mem_univ x,hc⟩)
  have hroom : T.f ⁻¹' Icc a b ⊆ originalCancellationRoom productBoundaryR2 := by
    intro x hx
    refine ⟨by change x ∈ interior (univ : Set PW); simp,?_⟩
    intro hxN
    have h := b2c_active_fixed_point_side (S := T) A ⟨hxN,mem_univ x⟩ ha hb hx
    exact h
  have hphys (x : PW) (hx : x ∈ T.f ⁻¹' Icc a b) : nativeModel.IsInteriorPoint x := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ nativeModel.boundary PW
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2]
    intro h
    have hz : x ∈ productTriadR2.boundary := h
    exact (hroom hx).2 (subset_closure (productBoundaryR2.faces_in hz))
  have hK : IsCompact (T.f ⁻¹' Icc a b) :=
    productTriadR2.compact.of_isClosed_subset (isClosed_Icc.preimage T.smooth.continuous)
      (subset_univ _)
  have hp : T.f p ∈ Ioo a b := ⟨haP,hpq.2.2.1.trans hQb⟩
  have hq : T.f q ∈ Ioo a b := ⟨haP.trans hpq.2.2.1,hQb⟩
  refine ⟨⟨a,b,ha,hb,hp,hq,hK,hphys,?_⟩⟩
  intro x hx hcrit
  have ha' : T.f x ≠ a := fun h => (hreg x (Or.inl h)) hcrit
  have hb' : T.f x ≠ b := fun h => (hreg x (Or.inr h)) hcrit
  exact hpair x ⟨lt_of_le_of_ne hx.1 ha'.symm,lt_of_le_of_ne hx.2 hb'⟩ hcrit

/-- There is a real inverted admissible state and the normalized active
strip of the alternative method on that very state. -/
theorem product_active_pair_window_witnessR3 :
    ∃ (A : AdmissibleInputR3 productBoundaryR2) (S : AdmissibleState A) (p q : PW),
      (p,q) ∈ B2CInversions S.val ∧ Nonempty (B2CActivePairWindow S p q) := by
  let : CompactSpace PW := ⟨productTriadR2.compact⟩
  let A := productCollarBandR3 (1/8) le_rfl (by norm_num)
  obtain ⟨S,hs,p,q,hpq,hadj⟩ := product_admissible_inversion_at_standard_bandR3
  obtain ⟨Wn⟩ := product_ambient_pair_band_supplyR3 (1/8) le_rfl (by norm_num)
    S hs p q hpq hadj
  exact ⟨A,S,p,q,hpq,active_pair_window_of_ambient_band hpq Wn⟩

/-- All reference-level inputs are inhabited on the actual compact
product. The prior inversion certifies an exercised ordering case. -/
theorem product_reference_ambient_bandR3 (δ : ℝ) (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    B2CReferenceAmbientBand (productCollarBandR3 δ hδ hδ') := by
  have hδ0 : 0 < δ := lt_of_lt_of_le (by norm_num) hδ
  refine ⟨?_,?_,?_,?_⟩
  · exact productTriadR2.compact.of_isClosed_subset
      (isClosed_Icc.preimage productBoundaryR2.smooth.continuous) (subset_univ _)
  · intro x hx
    exact (hx (mem_univ _)).elim
  · intro x hx
    apply productBoundaryR2.faces_in
    have hb := hx.1
    change x ∈ nativeModel.boundary PW at hb
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2] at hb
    exact hb
  · intro x hx
    change x ∈ nativeModel.boundary PW at hx
    rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) productCapR2] at hx
    rintro hf
    change δ ≤ productHeightR2 x ∧ productHeightR2 x ≤ 1 - δ at hf
    rcases hx with ⟨y,rfl⟩ | ⟨y,rfl⟩
    · have hfx : δ ≤ (0 : ℝ) := hf.1
      linarith
    · have hfx : (1 : ℝ) ≤ 1-δ := hf.2
      linarith

def product_reference_regular_ends_bandR3 (δ : ℝ)
    (hδ : (1/8 : ℝ) ≤ δ) (hδ' : δ < 1/2) :
    B2CReferenceRegularEndsBand (productCollarBandR3 δ hδ hδ') :=
  (product_reference_ambient_bandR3 δ hδ hδ').toRegularEnds

end Poincare4D.B2S
