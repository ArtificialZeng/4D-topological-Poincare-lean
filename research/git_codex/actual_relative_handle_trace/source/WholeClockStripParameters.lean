import WholeFootAmbientSource
import ActualNativeHalfhandlePhysicalFaces

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualRelativeHandleTrace
open ActualWholeCalibratedHalfhandle ActualWholeHalfhandleAmbientFeet
  ActualWholeHalfhandleNativeExtension NativeArcNormalLift NativeSmoothEndCollar

abbrev ExtendedAxis (ε : ℝ) := Icc (-ε) (1+ε)
abbrev ExtendedBase (r ε : ℝ) := ExtendedAxis ε × Metric.closedBall (0 : Fin 3 → ℝ) r
abbrev ExtendedStrip (r ε : ℝ) := ExtendedBase r ε × I

def stripAmbient {r ε : ℝ} (q : ExtendedStrip r ε) : ArcEndParameters :=
  (((q.1.1 : ℝ),(q.1.2 : Fin 3 → ℝ)),halfClock q.2)

theorem continuous_stripAmbient {r ε : ℝ} : Continuous (stripAmbient (r:=r) (ε:=ε)) :=
  ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).prodMk
      (halfClock_continuous.comp continuous_snd)

/-- The actual half clock is injective; it is not a fresh independent I clock. -/
theorem stripAmbient_injective {r ε : ℝ} : Injective (stripAmbient (r:=r) (ε:=ε)) := by
  intro q p heq
  have ha := congrArg (fun z : ArcEndParameters=>z.1.1) heq
  have hv := congrArg (fun z : ArcEndParameters=>z.1.2) heq
  have hs := congrArg (fun z : ArcEndParameters=>(z.2:ℝ)) heq
  change (1/2:ℝ)*(q.2:ℝ)=(1/2:ℝ)*(p.2:ℝ) at hs
  exact Prod.ext (Prod.ext (Subtype.ext ha) (Subtype.ext hv)) (Subtype.ext (by linarith))

def coreInStrip {r ε : ℝ} (hε : 0≤ε) (q : WholeHalfHandleDomain r) : ExtendedStrip r ε :=
  ((⟨(q.1.1:ℝ),by linarith [q.1.1.property.1],by linarith [q.1.1.property.2]⟩,q.1.2),q.2)

def widenStrip {r ε η : ℝ} (hεη : ε≤η) (q : ExtendedStrip r ε) : ExtendedStrip r η :=
  ((⟨(q.1.1:ℝ),by linarith [q.1.1.property.1],by linarith [q.1.1.property.2]⟩,q.1.2),q.2)

@[simp] theorem stripAmbient_widen {r ε η : ℝ} (hεη : ε≤η) (q : ExtendedStrip r ε) :
    stripAmbient (widenStrip hεη q)=stripAmbient q := rfl

@[simp] theorem stripAmbient_core {r ε : ℝ} (hε : 0≤ε) (q : WholeHalfHandleDomain r) :
    stripAmbient (coreInStrip hε q)=wholeAmbientParameters q := rfl

/-- Compactness of the actual whole closed source supplies a genuine extended
axis strip in any prescribed open source containing that whole source. -/
theorem exists_extended_strip_in_open {r : ℝ} {V : Set ArcEndParameters}
    (hV : IsOpen V) (hwhole : ∀q : WholeHalfHandleDomain r,wholeAmbientParameters q∈V) :
    ∃ε : ℝ,0<ε ∧ ε<(1:ℝ)/4 ∧ ∀q : ExtendedStrip r ε,stripAmbient q∈V := by
  have hzero (y : FootParameters r) : footAmbient 0 y∈V :=
    hwhole (((0:I),y.1),y.2)
  have hone (y : FootParameters r) : footAmbient 1 y∈V :=
    hwhole (((1:I),y.1),y.2)
  obtain ⟨η0,hη0,hη0small,hs0⟩ := exists_uniform_foot_source hV r 0 hzero
  obtain ⟨η1,hη1,_hη1small,hs1⟩ := exists_uniform_foot_source hV r 1 hone
  let ε := min η0 η1
  have hε : 0<ε := lt_min hη0 hη1
  have hε0 : ε≤η0 := min_le_left _ _
  have hε1 : ε≤η1 := min_le_right _ _
  refine ⟨ε,hε,hε0.trans_lt hη0small,?_⟩
  intro q
  by_cases hq0 : (0:ℝ)≤(q.1.1:ℝ)
  · by_cases hq1 : (q.1.1:ℝ)≤1
    · exact hwhole ((⟨q.1.1, hq0,hq1⟩,q.1.2),q.2)
    · apply hs1 (q.1.1:ℝ) ?_ (q.1.2,q.2)
      rw [abs_of_nonneg (by linarith)]
      have hq := q.1.1.property.2
      linarith
  · apply hs0 (q.1.1:ℝ) ?_ (q.1.2,q.2)
    rw [sub_zero,abs_of_nonpos (le_of_not_ge hq0)]
    have hq := q.1.1.property.1
    linarith

end Poincare4D.ActualRelativeHandleTrace
