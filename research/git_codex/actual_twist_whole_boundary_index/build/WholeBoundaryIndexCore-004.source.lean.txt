import PositiveWholeReading
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology unitInterval
open scoped Classical ContDiff
namespace Poincare4D.ActualTwistWholeBoundaryIndex
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch
open ActualIntegerFramingObstruction ActualNegativeLocalWinding ActualWholePatchQuotient
open ActualPositiveBoundaryTwist RectangleExcisionTakeover ActualFramingCoordinateNaturality

theorem planeOf_mem (z : ℂ) :
    planeOf z∈ClosedBoundaryTwistPatch.rectangle ↔ z∈RectangleRadialExcision.rectangle := by
  simp [planeOf, ClosedBoundaryTwistPatch.rectangle, RectangleRadialExcision.rectangle, and_assoc, and_left_comm]

theorem planeOf_center_eq (τ : ℝ) (z : ℂ) :
    planeOf z=(τ,1/4) ↔ z=RectangleRadialExcision.center τ := by
  constructor
  · intro h
    apply Complex.ext
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  · rintro rfl
    rfl

theorem planeOf_small (τ r : ℝ) (z : Circle) :
    planeOf (RectangleRadialExcision.center τ+(r:ℂ)*(z:ℂ))=smallParameter τ r z := by
  ext <;> simp [planeOf,RectangleRadialExcision.center,smallParameter]

theorem conditionalWholeBoundaryIndexTarget_holds : conditionalWholeBoundaryIndexTarget := by
  intro hs
  obtain ⟨τ,h0,h1,ht,hp,R,hR⟩ := wholePatchSelectedTarget_holds
  have ht0 : 0 < τ := by linarith
  have ht1 : τ < 1 := by linarith
  have hRfull := hR
  rcases hR with ⟨hcont,hquot,hnorm,hsec,hzeros,htrans,htranscont,htid,ε,hε,hloops⟩
  let f : ℂ→ℂ := fun z => R (planeOf z) ClosedBoundaryTwistPatch.e1
  have hplane : Continuous planeOf := Complex.continuous_re.prodMk Complex.continuous_im
  have hf : ContinuousOn f RectangleRadialExcision.rectangle :=
    hsec.comp hplane.continuousOn (fun z hz => (planeOf_mem z).mpr hz)
  have hzero : ∀ z∈RectangleRadialExcision.rectangle, f z=0 ↔ z=RectangleRadialExcision.center τ := by
    intro z hz
    exact (hzeros _ ((planeOf_mem z).mpr hz)).trans (planeOf_center_eq τ z)
  let r : ℝ := min ε (1/4)/2
  have hr : 0 < r := div_pos (lt_min hε (by norm_num)) (by norm_num)
  have hre : r < ε := by have := min_le_left ε (1/4); dsimp [r]; linarith
  have hrq : r < (1/4:ℝ) := by have := min_le_right ε (1/4); dsimp [r]; linarith
  have hrτ : r < τ := by linarith
  have hr1 : r < 1-τ := by linarith
  obtain ⟨_hd,cLocal,hcLocal,_hcompare,hLocal⟩ := hloops r hr hre
  obtain ⟨_hg,b,hb,hh⟩ := scalarToFullTarget_holds hs τ ht0 ht1
  obtain ⟨cSmall,cOuter,hSmall,hOuter,_H,hwind⟩ := hh f r hf hzero hr hrτ hr1 hrq
  have he : cSmall=cLocal := by
    ext z
    rw [hSmall z,hcLocal z]
    change R (planeOf (RectangleRadialExcision.center τ+(r:ℂ)*(z:ℂ))) ClosedBoundaryTwistPatch.e1=_
    rw [planeOf_small]
  have hminus : integerWinding cOuter= -1 := hwind.trans (he ▸ hLocal)
  refine ⟨τ,R,mirroredReading R,h0,h1,ht,hp,hRfull,positiveWholeCoordinates hRfull,
    mirroredReading_apply R,orientation_at_zero ht,positive_orientation ht,b,hb,
    cOuter,conjugateLoop cOuter,hOuter,?_,(fun _ => rfl),hminus,?_⟩
  · intro z
    change (starRingEnd ℂ) (cOuter z).val=mirroredReading R (planeOf (b z).val) ClosedBoundaryTwistPatch.e1
    rw [mirroredReading_e1,hOuter z]
  · rw [integerWinding_conjugateLoop,hminus]
    norm_num

#print axioms conditionalWholeBoundaryIndexTarget_holds
end Poincare4D.ActualTwistWholeBoundaryIndex
