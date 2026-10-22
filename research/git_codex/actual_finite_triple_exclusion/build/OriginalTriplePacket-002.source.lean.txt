import OriginalTripleGeometry

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualLocalTripleExclusion CoreReembedding.WhitneyGeneralPosition
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- All chart, bump and compact buffers are data constructed from an actual
original triple. The two movable points may require a coordinate permutation. -/
structure TripleCoverData (d : ℂ → X) (U : Set ℂ) (q : Triple) where
  order : TripleOrder
  chart : PartialDiffeomorph JFour ICoord X Ambient ∞
  leftBump : ℂ → ℝ
  rightBump : ℂ → ℝ
  buffer : Set Triple
  core : Set Triple
  sourceBuffer : Set ℂ
  smooth_left : ContDiff ℝ ∞ leftBump
  smooth_right : ContDiff ℝ ∞ rightBump
  compact_left : HasCompactSupport leftBump
  compact_right : HasCompactSupport rightBump
  bounds : ∀ t, leftBump t ∈ Icc (0:ℝ) 1 ∧ rightBump t ∈ Icc (0:ℝ) 1
  disjoint : Disjoint (tsupport leftBump) (tsupport rightBump)
  support_left_permitted : tsupport leftBump ⊆ U
  support_right_permitted : tsupport rightBump ⊆ U
  compact_source : IsCompact sourceBuffer
  support_left_buffer : tsupport leftBump ⊆ sourceBuffer
  support_right_buffer : tsupport rightBump ⊆ sourceBuffer
  source_safe : MapsTo d sourceBuffer chart.source
  open_buffer : IsOpen buffer
  compact_core : IsCompact core
  center_core : q ∈ interior core
  core_buffer : MapsTo order.homeomorph core buffer
  first_buffer : MapsTo (fun r : Triple => r.1) buffer sourceBuffer
  second_buffer : MapsTo (fun r : Triple => r.2.1) buffer sourceBuffer
  third_buffer : MapsTo (fun r : Triple => r.2.2) buffer sourceBuffer
  plateau : ∀ r ∈ buffer, leftBump r.1=1 ∧ rightBump r.1=0 ∧
    leftBump r.2.1=0 ∧ rightBump r.2.1=1 ∧ leftBump r.2.2=0 ∧ rightBump r.2.2=0

theorem exists_original_triple_data
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hU : IsOpen U)
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (hprotected : InjOn d (S \ U)) (q : Triple) (hq : q ∈ selfTriples d S) :
    Nonempty (TripleCoverData d U q) := by
  obtain ⟨o,ho1,ho2⟩ := exists_two_movable_order d S U hprotected q hq
  have hqo := (selfTriples_order_iff d S o q).mpr hq
  rcases hqo with ⟨ha,hb,hc,hab,hac,hbc,heab,heac⟩
  let a := o.homeomorph q
  obtain ⟨ρ,η,W,hW⟩ := exists_two_actual_triple_bumps d hd U hU
    a.1 a.2.1 a.2.2 ho1 ho2 hab hac hbc heab heac (hint _ ha)
  let e := nativeInteriorChart (d a.1)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hW.open_region a hW.centre
  let Q : Set Triple := closedBall a (r/2)
  let B : Set Triple := ball a (r/2)
  let A : Set Triple := o.homeomorph ⁻¹' closedBall a (r/4)
  have hQ : IsCompact Q := isCompact_closedBall _ _
  have hQW : Q ⊆ W := by
    intro p hp
    apply hball
    change dist p a ≤ r/2 at hp
    exact lt_of_le_of_lt hp (by linarith)
  have hBQ : B ⊆ Q := ball_subset_closedBall
  let C : Set ℂ := ((tsupport ρ ∪ tsupport η) ∪ (Prod.fst '' Q)) ∪
    ((fun p : Triple => p.2.1) '' Q ∪ (fun p : Triple => p.2.2) '' Q)
  have hC : IsCompact C := ((hW.compact_left.isCompact.union hW.compact_right.isCompact).union
    (hQ.image continuous_fst)).union
    ((hQ.image (continuous_fst.comp continuous_snd)).union
      (hQ.image (continuous_snd.comp continuous_snd)))
  have hA : IsCompact A := by
    have he : A = o.homeomorph.symm '' closedBall a (r/4) := by
      ext p
      constructor
      · intro hp
        exact ⟨o.homeomorph p,hp,o.homeomorph.symm_apply_apply p⟩
      · rintro ⟨t,ht,rfl⟩
        simpa only [A,mem_preimage,Homeomorph.apply_symm_apply] using ht
    rw [he]
    exact (isCompact_closedBall _ _).image o.homeomorph.symm.continuous
  have hqA : q ∈ interior A := by
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset ((isOpen_ball.preimage o.homeomorph.continuous).mem_nhds
      (show o.homeomorph q ∈ ball a (r/4) from by
        change dist (o.homeomorph q) (o.homeomorph q)<r/4
        simpa only [dist_self] using (show 0<r/4 by linarith)))
    exact fun _ h => ball_subset_closedBall h
  have hsafe : MapsTo d C e.source := by
    intro t ht
    rcases ht with ((ht|ht)|⟨p,hp,rfl⟩)|(⟨p,hp,rfl⟩|⟨p,hp,rfl⟩)
    · exact (hW.support_left ht).2
    · exact (hW.support_right ht).2
    · exact (hW.local_data p (hQW hp)).2.2.2.2.2.2.1
    · exact (hW.local_data p (hQW hp)).2.2.2.2.2.2.2.1
    · exact (hW.local_data p (hQW hp)).2.2.2.2.2.2.2.2
  refine ⟨{
    order := o, chart := e, leftBump := ρ, rightBump := η,
    buffer := B, core := A, sourceBuffer := C,
    smooth_left := hW.smooth_left, smooth_right := hW.smooth_right,
    compact_left := hW.compact_left, compact_right := hW.compact_right,
    bounds := hW.bounds, disjoint := hW.disjoint,
    support_left_permitted := fun t ht => (hW.support_left ht).1,
    support_right_permitted := fun t ht => (hW.support_right ht).1,
    compact_source := hC,
    support_left_buffer := fun _ ht => Or.inl (Or.inl (Or.inl ht)),
    support_right_buffer := fun _ ht => Or.inl (Or.inl (Or.inr ht)),
    source_safe := hsafe, open_buffer := isOpen_ball,
    compact_core := hA, center_core := hqA,
    core_buffer := ?_,
    first_buffer := fun p hp => Or.inl (Or.inr ⟨p,hBQ hp,rfl⟩),
    second_buffer := fun p hp => Or.inr (Or.inl ⟨p,hBQ hp,rfl⟩),
    third_buffer := fun p hp => Or.inr (Or.inr ⟨p,hBQ hp,rfl⟩),
    plateau := fun p hp => ?_ }⟩
  · intro p hp
    change dist (o.homeomorph p) a ≤ r/4 at hp
    exact lt_of_le_of_lt hp (by linarith)
  · have h := hW.local_data p (hQW (hBQ hp))
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

/-- Finiteness is derived from the actual original transverse map; the cover
is indexed only after every original triple has a genuine geometric packet. -/
theorem exists_indexed_original_triple_data
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (hS : IsCompact S) (hU : IsOpen U)
    (himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (htrans : NativeSelfTransverse d S) (hprotected : InjOn d (S \ U)) :
    ∃ (n : ℕ) (center : Fin n → Triple) (data : ∀ i, TripleCoverData d U (center i)),
      (∀ i, center i ∈ selfTriples d S) ∧
      selfTriples d S ⊆ ⋃ i, interior (data i).core := by
  have hfin := finite_selfTriples_of_finite_selfPairs d S
    (finiteTransverseSelfPairsTarget_holds X d hd S hS himm hint htrans).2.1
  let T := selfTriples d S
  let : Fintype T := hfin.fintype
  let E : T ≃ Fin (Fintype.card T) := Fintype.equivFin T
  let c : Fin (Fintype.card T) → Triple := fun i => (E.symm i).val
  let a : ∀ i, TripleCoverData d U (c i) := fun i => Classical.choice
    (exists_original_triple_data d hd S U hU hint hprotected _ (E.symm i).property)
  refine ⟨Fintype.card T,c,a,fun i => (E.symm i).property,?_⟩
  intro q hq
  refine mem_iUnion.mpr ⟨E ⟨q,hq⟩,?_⟩
  have hc : c (E ⟨q,hq⟩)=q := by simp only [c,E.symm_apply_apply]
  simpa only [hc] using (a (E ⟨q,hq⟩)).center_core

end Poincare4D.ActualFiniteTripleExclusion
