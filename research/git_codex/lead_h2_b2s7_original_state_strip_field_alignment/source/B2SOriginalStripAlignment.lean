import B2SOriginalFieldSplice

noncomputable section
open Set Function Filter Topology TopologicalSpace Bundle
open scoped ContDiff Manifold Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip NativeRelativeCriticalSwap
open DifferentialGeometry.Topology.Morse.CellAttachment

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C}

omit [T2Space P] in
/-- Sweeping any open seed by the actual complete flow gives an open set.
The proof uses each original time map and its inverse. -/
theorem originalSweep_open (C : NativePair S) (L : ℝ) {O : Set (W U)}
    (hO : IsOpen O) : IsOpen (originalSweep C L O) := by
  have he : originalSweep C L O = ⋃ t ∈ Icc (-L) L, (C.flow.flow (-t)) ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨⟨t,y⟩,⟨ht,hy⟩,rfl⟩
      apply mem_iUnion₂.mpr
      refine ⟨t,ht,?_⟩
      change C.flow.flow (-t) (C.flow.flow t y) ∈ O
      rw [C.flow.add,add_neg_cancel,C.flow.flow_zero]
      exact hy
    · intro hx
      obtain ⟨t,ht,hy⟩ := mem_iUnion₂.mp hx
      exact ⟨(t,C.flow.flow (-t) x),⟨ht,hy⟩,C.flow.flow_flow_neg x t⟩
  rw [he]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ => hO.preimage (C.flow.continuous_flow (-t))

/-- The width restriction is needed only for the old-height descent in the
transition shell. Every point of the room has the original geometric clearance. -/
def originalStripAlignmentRoom {L : ℝ} (R : OriginalSweptRoom X L) : Set (W U) :=
  interior (originalSweep C L (closure R.O)) ∩ S.f ⁻¹' Ioo C.a C.b

omit [T2Space P] in
theorem originalStripAlignmentRoom_open {L : ℝ} (R : OriginalSweptRoom X L) :
    IsOpen (originalStripAlignmentRoom R) :=
  isOpen_interior.inter (isOpen_Ioo.preimage S.smooth.continuous)

omit [T2Space P] in
theorem originalStripAlignmentRoom_safe {L : ℝ} (R : OriginalSweptRoom X L) :
    originalStripAlignmentRoom R ⊆ originalCancellationRoom D :=
  inter_subset_left.trans (interior_subset.trans R.sweep_in)

theorem closedOrbit_in_stripAlignmentRoom {L : ℝ} (R : OriginalSweptRoom X L) :
    closure (range X.gamma) ⊆ originalStripAlignmentRoom R := by
  intro x hx
  have hi : originalSweep C L R.O ⊆ interior (originalSweep C L (closure R.O)) :=
    interior_maximal (originalSweep_mono subset_closure) (originalSweep_open C L R.open_O)
  exact ⟨hi (subset_originalSweep R.L_nonneg R.O (R.orbit_in hx)),
    original_closedOrbit_strictBand X hx⟩

/-- The actual replacement field is the old state field outside compact support
and the strip field on an open neighborhood of the prescribed compact core. -/
abbrev OriginalStripAlignment {L : ℝ} (R : OriginalSweptRoom X L) (E : Set (W U)) :=
  OriginalFieldSplice U E (originalStripAlignmentRoom R)

theorem exists_originalStripAlignment {L : ℝ} (R : OriginalSweptRoom X L)
    {E : Set (W U)} (hE : IsCompact E) (hEO : E ⊆ originalStripAlignmentRoom R) :
    Nonempty (OriginalStripAlignment R E) :=
  exists_originalFieldSplice hE (originalStripAlignmentRoom_open R) hEO

theorem exists_originalCrossingStripAlignment {L : ℝ} (R : OriginalSweptRoom X L) :
    Nonempty (OriginalStripAlignment R (closure (range X.gamma))) :=
  exists_originalStripAlignment R (crossing_closure_compact X) (closedOrbit_in_stripAlignmentRoom R)

namespace OriginalStripAlignment

variable {L : ℝ} {R : OriginalSweptRoom X L} {E : Set (W U)}
  (J : OriginalStripAlignment R E)

abbrev alignedField : OriginalNativeField U := J.field S.V C.strip.V

omit [T2Space P] in
theorem support_admitted :
    InteriorSupport Z D J.changeSupport ∧
      J.changeSupport ⊆ originalSweep C L (closure R.O) ∧
      ∀ x ∈ J.changeSupport, nativeModel.IsInteriorPoint x :=
  ⟨J.relative_support (originalStripAlignmentRoom_safe R),
    fun _ hx => interior_subset (J.support_in hx).1,
    fun x hx => R.sweep_interior x (interior_subset (J.support_in hx).1)⟩

omit [T2Space P] in
theorem smooth_field : originalFieldSmooth J.alignedField :=
  J.field_smooth S.V C.strip.V S.V_smooth C.strip.smooth

omit [T2Space P] in
theorem state_germ {x : W U} (hx : x ∉ originalSweep C L (closure R.O)) :
    ∀ᶠ y in 𝓝 x, J.alignedField y = S.V y :=
  J.outer_germ S.V C.strip.V (fun hy => hx (interior_subset (J.support_in hy).1))

omit [T2Space P] in
theorem strip_germ {x : W U} (hx : x ∈ E) :
    ∀ᶠ y in 𝓝 x, J.alignedField y = C.strip.V y :=
  J.inner_germ S.V C.strip.V hx

omit [T2Space P] in
theorem protected_germ {x : W U}
    (hx : x ∈ closure D.N ∪ (interior Z.carrier)ᶜ) :
    ∀ᶠ y in 𝓝 x, J.alignedField y = S.V y :=
  OriginalFieldSplice.protected_germ J C.strip.V (originalStripAlignmentRoom_safe R) hx

omit [T2Space P] in
theorem side_germ {x : W U} (hx : x ∈ Z.side) :
    ∀ᶠ y in 𝓝 x, J.alignedField y = S.V y := by
  apply J.protected_germ
  left
  apply subset_closure
  apply D.faces_in
  rw [Z.boundary_eq]
  exact Or.inl (Or.inr hx)

omit [T2Space P] in
theorem side_tangent {x : W U} (hx : x ∈ Z.side \ (Z.lower ∪ Z.upper)) :
    ∃ c : ℝ → W U, ContMDiff 𝓘(ℝ,ℝ) fiveModel ∞ c ∧ c 0 = x ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ t, |t| < ε → c t ∈ Z.side) ∧
      mfderiv 𝓘(ℝ,ℝ) fiveModel c 0 1 = J.alignedField x := by
  obtain ⟨c,hs,h0,hε,hd⟩ := D.side_tangent x hx
  have hN : x ∈ D.N := by
    apply D.faces_in
    rw [Z.boundary_eq]
    exact Or.inl (Or.inr hx.1)
  exact ⟨c,hs,h0,hε,hd.trans
    (J.collar_value C.strip.V (originalStripAlignmentRoom_safe R) hN).symm⟩

/-- The old height continues to descend on the same carrier, including the
transition shell. Only the strip negativity in the admitted band is used. -/
theorem old_height_negative {x : W U} (hx : x ∈ Z.carrier)
    (hc : ¬ IsCriticalPointAt nativeModel S.f x) :
    dfV fiveModel S.f J.alignedField x < 0 := by
  by_cases hK : x ∈ J.changeSupport
  · have hB := (J.support_in hK).2
    have hn : x ∉ ({C.p,C.q} : Finset (W U)) := by
      intro h
      rcases (show x = C.p ∨ x = C.q by simpa only [Finset.mem_insert,Finset.mem_singleton] using h)
        with rfl | rfl
      · exact hc C.pcrit.2
      · exact hc C.qcrit.2
    exact J.rate_negative S.V C.strip.V (S.negative x hx hc)
      (C.strip.neg x (Ioo_subset_Icc_self hB) hn)
  · have he : J.alignedField x = S.V x := J.field_outer S.V C.strip.V hK
    unfold dfV
    rw [he]
    exact S.negative x hx hc

omit [T2Space P] in
/-- Both literal original strip endpoint charts retain their exact pushforward
on the admitted aligned plateau, including the original model radius. -/
theorem endpoint_model {p : W U} (hp : p ∈ ({C.p,C.q} : Finset (W U)))
    (y : Fin 5 → ℝ) (hy : morseNorm 5 y < C.strip.rm p hp)
    (hE : (C.strip.chart p hp).χ y ∈ J.plateau) :
    mfderiv fiveModel 𝓘(ℝ,Fin 5 → ℝ) (C.strip.chart p hp).χ.symm
      ((C.strip.chart p hp).χ y) (J.alignedField ((C.strip.chart p hp).χ y)) =
      ModelField.modelField (C.strip.chart p hp).k (C.strip.chart p hp).r₀ y := by
  have he : J.alignedField ((C.strip.chart p hp).χ y) =
      C.strip.V ((C.strip.chart p hp).χ y) := J.field_inner S.V C.strip.V hE
  erw [he]
  exact C.strip.model p hp y hy

end OriginalStripAlignment

end Poincare4D.B2S
