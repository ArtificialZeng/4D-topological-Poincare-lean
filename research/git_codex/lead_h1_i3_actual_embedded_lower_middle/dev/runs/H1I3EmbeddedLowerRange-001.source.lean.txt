import H1I3EmbeddedLowerAvoidance

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A}

theorem PreparedTipPair.sampleTime_middle_image (T : PreparedTipPair R m b N s L A) :
    (fun t : I => T.sampleTime t) '' Icc T.a T.d =
      Icc (T.sampleTime T.a) (T.sampleTime T.d) := by
  ext u
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨T.sampleTime_mono.monotone ht.1,T.sampleTime_mono.monotone ht.2⟩
  · intro hu
    have ha : (T.a:ℝ) ≤ T.forwardTime u := by
      simpa only [T.forwardTime_sampleTime] using T.forwardTime_mono.monotone hu.1
    have hd : T.forwardTime u ≤ (T.d:ℝ) := by
      simpa only [T.forwardTime_sampleTime] using T.forwardTime_mono.monotone hu.2
    let t : I := ⟨T.forwardTime u,⟨T.a.property.1.trans ha,hd.trans T.d.property.2⟩⟩
    exact ⟨t,⟨ha,hd⟩,T.sampleTime_forwardTime u⟩

theorem PreparedTipPair.sampleTime_middle_width (T : PreparedTipPair R m b N s L A) :
    T.sampleTime T.d - T.sampleTime T.a < 1 := by
  have ha := T.sampleTime_single_turn (t := T.a) ⟨le_rfl,T.a_lt_d.le⟩
  have hd := T.sampleTime_single_turn (t := T.d) ⟨T.a_lt_d.le,le_rfl⟩
  linarith [hd.2,ha.1]

namespace EmbeddedLowerMiddle
variable (D : EmbeddedLowerMiddle T)

theorem lower_nonendpoint_interior (t : I) (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    D.lower t ∈ interiorStratum U := by
  by_cases hi : t ∈ Icc T.a T.d
  · rw [D.middle_read t hi,physical_interior_native]
    exact (D.loop (T.sampleTime t)).property
  · have h : T.lowerHom (1,t) = T.lower t := T.lowerHom.apply_one t
    rw [D.fixed_outer hi,← h]
    exact T.lower_interior 1 t h₀ h₁

theorem lower_in_strict_band (t : I) :
    D.lower t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b := by
  have e : T.lowerHom (1,t) = T.lower t := T.lowerHom.apply_one t
  have hstrict : T.lower t ∈ {w | N.c < N.ρ w} ∩ H1.band R m b :=
    e ▸ T.lower_strict (1,t)
  by_cases ht : t ∈ Icc T.a T.d
  · have hi : T.lowerHom (1,t) ∈ interiorStratum U :=
      T.lower_interior 1 t (fun h => (not_le_of_gt T.a_pos) (h ▸ ht.1))
        (fun h => (not_le_of_gt T.d_lt_one) (h ▸ ht.2))
    have hG : T.lower.toContinuousMap t ∈ strictMiddleRegion R m b N := ⟨e ▸ hi,hstrict⟩
    have hctrl : (t,D.lower t) ∈ T.middle.control.domain := by
      rw [D.middle_read t ht]
      exact D.graph t ht
    have h := T.middle.control.read_mem 1 (t,D.lower t) hctrl hG
    rw [T.middle.finish (t,D.lower t) hctrl ht] at h
    exact h.2
  · rwa [D.fixed_outer ht]

/-- The old upper trace is retained, and the two traces meet exactly at
the original feet. This uses only its side-range field. -/
theorem lower_inter_upper :
    range D.lower ∩ range T.upper = {p,q} := by
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
    by_cases h₀ : t = 0
    · subst t
      rw [D.lower.source]
      exact mem_insert _ _
    by_cases h₁ : t = 1
    · subst t
      rw [D.lower.target]
      exact mem_insert_of_mem _ rfl
    have e : T.upperHom (1,u) = T.upper u := T.upperHom.apply_one u
    have hside : D.lower t ∈ sideSet U s := (e.trans hu) ▸ (T.upper_side (1,u)).1
    exact False.elim (Set.disjoint_left.mp (interiorStratum_disjoint_side s)
      (D.lower_nonendpoint_interior t h₀ h₁) hside)
  · intro hx
    rcases (mem_insert_iff.mp hx) with h | h
    · subst x
      exact ⟨⟨0,D.lower.source⟩,⟨0,T.upper.source⟩⟩
    · have h' : x = q := h
      subst x
      exact ⟨⟨1,D.lower.target⟩,⟨1,T.upper.target⟩⟩

end EmbeddedLowerMiddle
end Poincare4D.H1.Handle.I3SmoothMiddle
