import B2SWholeLyapunovTarget

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

variable {X : OneCrossing C} {B : OriginalCommonRegularTube X}
  {A : OriginalCommonBlendCutoffs B} {R : OriginalCommonCalibratedPatch A}
  {L : OriginalCentralLyapunovPatch R}

namespace WholeLyapunov

theorem orbit_eq_center {x : W U} (hx : x ∈ closure (range X.gamma))
    (hh : S.f x ∈ Ioo B.cp B.cq) : x ∈ range X.gamma ∧ x = commonCenter B (S.f x) := by
  rw [crossing_closure_range X] at hx
  have hg := hx.resolve_right (fun h => by
    rcases (show x = C.p ∨ x = C.q by simpa only [mem_insert_iff,mem_singleton_iff] using h) with rfl | rfl
    · exact B.lower.sectionData.cut_lower.not_ge hh.1.le
    · exact B.upper.cut_lt.not_ge hh.2.le)
  refine ⟨hg,?_⟩
  obtain ⟨t,rfl⟩ := hg
  obtain ⟨u,hu⟩ := commonCenter_on_orbit B (S.f (X.gamma t))
  have he := commonCenter_height B (Ioo_subset_Icc_self hh)
  rw [← hu] at he
  rw [← hu,show t = u from (crossing_height_strictAnti X).injective he.symm]

theorem central_center {s : ℝ} (hs : s ∈ Ioo L.l L.r) : commonCenter B s ∈ L.room := by
  rw [L.room_eq_swept]
  exact ⟨(s,X.gamma B.lower.sectionData.τ),⟨hs,L.anchor_mem,B.lower.sectionData.section_height⟩,rfl⟩

def distanceFromCenter (x : W U) : ℝ :=
  ‖B.pRead x - B.pRead (commonCenter B (S.f x))‖

def middle (L : OriginalCentralLyapunovPatch R) (r : ℝ) : Set (W U) :=
  L.room ∩ {x | distanceFromCenter (B := B) x < r}

theorem open_middle (L : OriginalCentralLyapunovPatch R) (r : ℝ) : IsOpen (middle L r) := by
  -- Continuity uses the actual lower chart read at both arguments.
  have hc : Continuous (commonCenter B ∘ S.f) :=
    (commonCenter_continuous B).comp S.smooth.continuous
  have hm : MapsTo (commonCenter B ∘ S.f) L.room B.lowerExtendedRoom := by
    intro x hx
    exact Or.inr ((central_center (L := L) hx.2.1).1.1.1)
  have hd : ContinuousOn (distanceFromCenter (B := B)) L.room :=
    ((B.lower.extension_smooth.continuousOn.mono (fun _ hx => Or.inr hx.1.1.1)).sub
      (B.lower.extension_smooth.continuousOn.comp hc.continuousOn hm)).norm
  exact hd.isOpen_inter_preimage L.open_room isOpen_Iio

theorem orbit_in_middle {x : W U} (hx : x ∈ closure (range X.gamma))
    (hL : x ∈ L.room) {r : ℝ} (hr : 0 < r) : x ∈ middle L r := by
  have he := (orbit_eq_center hx (B.height_mem hL.1)).2
  refine ⟨hL,?_⟩
  change ‖B.pRead x - B.pRead (commonCenter B (S.f x))‖ < r
  rw [← he,sub_self,norm_zero]
  exact hr

variable (J : OriginalLowerLyapunovPiece L) (Q : OriginalUpperLyapunovPiece B L)
  (E : OriginalUpperSupportedProfiles Q)

/-- At the upper transition both branches are admitted on the same open
pure-q overlap. Away from the transition only the appropriate side is used. -/
def left (r : ℝ) : Set (W U) :=
  (J.room ∪ middle L r) ∩ (S.f ⁻¹' Iio Q.start ∪ Q.overlap)

variable {Q} in
def right (E : OriginalUpperSupportedProfiles Q) : Set (W U) :=
  E.O ∩ (S.f ⁻¹' Ioi Q.start ∪ Q.overlap)

theorem open_left (r : ℝ) : IsOpen (left J Q r) :=
  (J.open_room.union (open_middle L r)).inter
    ((isOpen_Iio.preimage S.smooth.continuous).union Q.overlap_open)

omit [T2Space P] in
theorem open_right : IsOpen (right E) :=
  E.open_O.inter ((isOpen_Ioi.preimage S.smooth.continuous).union Q.overlap_open)

omit [T2Space P] in
theorem upper_overlap {x : W U} {r : ℝ} (hl : x ∈ left J Q r) (hr : x ∈ right E) :
    x ∈ E.O ∩ Q.overlap := by
  refine ⟨hr.1,?_⟩
  rcases hl.2 with h | h
  · exact hr.2.resolve_left (fun h' => lt_asymm (show S.f x < Q.start from h) (show Q.start < S.f x from h'))
  · exact h

theorem orbit_covered {r : ℝ} (hr : 0 < r) :
    closure (range X.gamma) ⊆ left J Q r ∪ right E := by
  intro x hx
  have hmhi : J.m < A.hi := J.order.2.1.trans (J.order.2.2.1.trans
    (J.order.2.2.2.trans A.order.2.2.1))
  have hhstart : A.hi < Q.start := Q.order.1.trans Q.order.2.1
  by_cases hfirst : S.f x ≤ J.m
  · exact Or.inl ⟨Or.inl (J.K_in_room (interior_subset (J.orbit_in_interior ⟨hx,hfirst⟩))),
      Or.inl (hfirst.trans_lt (hmhi.trans hhstart))⟩
  have hlow := lt_of_not_ge hfirst
  rcases lt_trichotomy (S.f x) Q.start with hlo | he | hhi
  · have hL : x ∈ L.room := by
      have hs : S.f x ∈ Ioo L.l L.r :=
        ⟨J.order.1.trans hlow,hlo.trans Q.order.2.2.1⟩
      have hb : S.f x ∈ Ioo B.cp B.cq :=
        ⟨(R.order.1.trans L.order.1.le).trans_lt hs.1,
          hs.2.trans_le (L.order.2.2.2.le.trans R.order.2.2.2)⟩
      rw [(orbit_eq_center hx hb).2]
      exact central_center hs
    exact Or.inl ⟨Or.inr (orbit_in_middle hx hL hr),Or.inl hlo⟩
  · have hq : x ∈ Q.overlap := by
      have hb : S.f x ∈ Ioo B.cp B.cq :=
        ⟨(R.order.1.trans L.order.1.le).trans_lt (J.order.1.trans hlow),
          he.trans_lt (Q.order.2.2.2.1.trans Q.order.2.2.2.2)⟩
      rw [(orbit_eq_center hx hb).2,he]
      exact Q.overlap_center
    exact Or.inr ⟨E.plateau_contains (interior_subset hq.1.2),Or.inr hq⟩
  · exact Or.inr ⟨E.plateau_contains (interior_subset (Q.cover ⟨hx,hhi.le⟩)),Or.inl hhi⟩

end WholeLyapunov
end Poincare4D.B2S
