import B2CHalfBirthHeight
import B2CBandedSeedHeightR3b
import B2CUnpairedMinimum

noncomputable section
set_option autoImplicit false
open Set Metric TopologicalSpace Topology
open scoped Manifold ContDiff
namespace Poincare4D.B2S.HalfBirth

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ HW := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ HW
  infer_instance

local notation "Template" => ZeroOne.LiteralSupportedHeight (ball (0:E5) (1/64))
local notation "mid" => originAt (1/2)

private theorem mid_read : readBirth mid = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · rw [readBirth_zero]
    change (1/2:ℝ) - 1/2 = 0
    exact sub_self _
  · change readBirth mid 1 = 0
    rw [readBirth_one]
    change (0:ℝ) - (1/2 - 1/2) = 0
    ring
  · rw [readBirth_read]
    rfl

private theorem mid_carrier : mid ∈ triad.carrier := by
  apply interior_subset (s := triad.carrier)
  apply (small_read_room (x := mid) ?_).1
  rw [mid_read]
  exact mem_ball_self (by norm_num)

private theorem mid_physical : ¬ nativeModel.IsInteriorPoint mid := by
  apply (nativeModel.isBoundaryPoint_iff_not_isInteriorPoint mid).mp
  change mid ∈ nativeModel.boundary HW
  rw [CappedBoundary.boundary_eq_ends (E := Euclidean4) cap]
  exact Or.inl ⟨writeBase (1/2) 0,Subtype.ext rfl⟩

private def stalledField (L : Template) (x : HW) : TangentSpace fiveModel x :=
  (1 - L.bump (readBirth x)) • ref x

private theorem stalledField_eq (L : Template) {x : HW} (hx : readBirth x ∉ L.K) :
    stalledField L x = ref x := by
  unfold stalledField
  rw [L.support hx]
  simp

private theorem stalledField_collar (L : Template) {x : HW} (hx : x ∈ closure boundaryData.N) :
    stalledField L x = ref x :=
  stalledField_eq L (fun hm => (small_read_room (L.inside hm)).2 hx)

private theorem stalledField_mid (L : Template) : stalledField L mid = 0 := by
  obtain ⟨O,_,hO,hB⟩ := L.core
  have h0 : axis 0 = (0:E5) := by funext i; simp [axis]
  have hO0 : (0:E5) ∈ O := h0 ▸ hO (mem_image_of_mem axis ⟨by linarith [L.positive],L.positive.le⟩)
  have hb : L.bump 0 = 1 := hB hO0
  unfold stalledField
  rw [mid_read,hb,sub_self,zero_smul]

private theorem stalledField_rate (L : Template) {x : HW} (he : stalledField L x = ref x) :
    dfV fiveModel baseHeight (stalledField L) x = -1 := by
  unfold dfV
  rw [he]
  exact ref_rate x

private def stalledBoundary (L : Template) : BoundaryData triad :=
  { boundaryData with
    Vref := stalledField L
    Vref_smooth := by
      have hb : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ (fun x => L.bump (readBirth x)) :=
        fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr
          (L.bump_smooth.contMDiff.comp readBirth_smooth)
      exact (contMDiff_const.sub hb).smul_section ref_smooth
    Vref_negative := by
      intro x hx
      change dfV fiveModel baseHeight (stalledField L) x < 0
      exact (stalledField_rate L (stalledField_collar L (subset_closure hx.1))).trans_lt (by norm_num)
    side_tangent := fun _ hx => hx.1.elim }

private theorem marked_piece {x : HW} (hx : x ∈ admissible.low ∪ admissible.high ∪ admissible.side) :
    x ∈ closure boundaryData.N := by
  have hh : x ∈ closure boundaryData.N ∩ triad.carrier := by rwa [admissible.partition]
  exact hh.1

private theorem stalledCurve (L : Template) {g : ℝ → HW} {J : Set ℝ}
    (h : IsMIntegralCurveOn (I := fiveModel) g ref J)
    (hc : MapsTo g J (closure boundaryData.N)) :
    IsMIntegralCurveOn (I := fiveModel) g (stalledField L) J := by
  intro t ht
  rw [stalledField_collar L (hc ht)]
  exact h t ht

private def stalledAdmissible (L : Template) : StandaloneR3b.AdmissibleInputR3 (stalledBoundary L) where
  toAdmissibleInput := {
    lower_nonempty := admissible.toAdmissibleInput.lower_nonempty
    upper_nonempty := admissible.toAdmissibleInput.upper_nonempty
    frontier_descent := by
      intro x hx
      change dfV fiveModel baseHeight (stalledField L) x < 0
      exact (stalledField_rate L
        (stalledField_collar L (subset_closure (admissible.frontier_in hx)))).trans_lt (by norm_num)
    closed_collar_descent := by
      intro x hx
      change dfV fiveModel baseHeight (stalledField L) x < 0
      exact (stalledField_rate L (stalledField_collar L hx.1)).trans_lt (by norm_num) }
  frontier_in := admissible.frontier_in
  δ := admissible.δ
  δ_pos := admissible.δ_pos
  δ_lt_half := admissible.δ_lt_half
  low := admissible.low
  high := admissible.high
  side := admissible.side
  partition := admissible.partition
  low_height := admissible.low_height
  high_height := admissible.high_height
  low_fiber := by
    intro x hx
    obtain ⟨T,hT,g,h0,h1,hL,hV⟩ := admissible.low_fiber x hx
    exact ⟨T,hT,g,h0,h1,hL,stalledCurve L hV
      (fun _ ht => marked_piece (Or.inl (Or.inl (hL ht))))⟩
  high_fiber := by
    intro x hx
    obtain ⟨T,hT,g,h0,h1,hH,hV⟩ := admissible.high_fiber x hx
    exact ⟨T,hT,g,h0,h1,hH,stalledCurve L hV
      (fun _ ht => marked_piece (Or.inl (Or.inr (hH ht))))⟩
  side_fiber := by
    intro x hx
    obtain ⟨g,h0,hS,hV,hRate⟩ := admissible.side_fiber x hx
    exact ⟨g,h0,hS,stalledCurve L hV (fun _ ht => marked_piece (Or.inr (hS ht))),hRate⟩
  side_unit := by
    intro x hx
    change dfV fiveModel baseHeight (stalledField L) x = -1
    exact stalledField_rate L (stalledField_collar L (marked_piece (Or.inr hx)))

private def stalledSeedHeight (L : Template) :
    StandaloneR3b.B2CBandedPhysicalSeedHeight (stalledAdmissible L) where
  f := baseHeight
  smooth := baseHeight_smooth
  range := fun _ hx => hx.1
  K := (halfSeedHeight L).K
  compact := (halfSeedHeight L).compact
  clear := (halfSeedHeight L).clear
  critical_physical := fun x _ hc => (baseHeight_regular x hc).elim
  eq_off := fun _ _ => rfl
  descent_off := by
    intro x _ hx
    change dfV fiveModel baseHeight (stalledField L) x < 0
    exact (stalledField_rate L (stalledField_eq L hx)).trans_lt (by norm_num)
  finite := finite_empty.subset (fun x hx => (baseHeight_regular x hx.2).elim)
  critical_in := fun x _ hc => (baseHeight_regular x hc).elim
  nondegenerate := fun x _ hc => (baseHeight_regular x hc).elim
  middle := fun x _ hc => (baseHeight_regular x hc).elim

/-- The seed exists on an admissible model whose reference stalls at an
unmarked physical point. The earlier support convention excludes that point. -/
theorem exists_seed_without_interior_working_support :
    ∃ (D : BoundaryData triad) (A : StandaloneR3b.AdmissibleInputR3 D),
      StandaloneR3b.B2S1R3b A ∧ IsEmpty (StandaloneR3b.B2CBandedSeedHeightR3b A) := by
  obtain ⟨L⟩ := ZeroOne.literal_supported_height (ball (0:E5) (1/64))
    isOpen_ball (mem_ball_self (by norm_num))
  let : SigmaCompactSpace HW := b2c_ambient_sigmaCompactR3b
  obtain ⟨S,_⟩ := StandaloneR3b.exists_banded_state_of_physical_seed_height (stalledSeedHeight L)
  refine ⟨stalledBoundary L,stalledAdmissible L,⟨S⟩,⟨?_⟩⟩
  intro H
  have hK : mid ∉ H.K := fun h => mid_physical (H.physical mid h)
  have h := H.descent_off mid mid_carrier hK
  change dfV fiveModel baseHeight (stalledField L) mid < 0 at h
  unfold dfV at h
  rw [stalledField_mid L] at h
  simp at h

end Poincare4D.B2S.HalfBirth

open Lean Elab Command in
run_cmd do
  let n := `Poincare4D.B2S.HalfBirth.exists_seed_without_interior_working_support
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let axioms ← collectAxioms n
  unless axioms.all allowed.contains do throwError "Unexpected axioms for {n}: {axioms}"
  logInfo m!"Checked {n}. Axioms {axioms}"
