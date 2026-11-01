import UnitTransitionTrace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCommonOrientation
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualUnitCapNativeBottomCoordinates ActualUnitCapRelativeNormalMatching
open ActualSmoothNormalTrivialization ActualIntegerFramingObstruction
open ActualUnitSourceComplementRetraction ActualFramingCoordinateNaturality
open ActualIntegerFrequencyQuotient ActualIntegerFrequencyTwistPatch ActualUnitPolarTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {C0 : SmoothNormalCoordinateData cap hc UnitDisk}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {caller : ℝ}

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma genuine_transport_comp {x y z : X} (hxy : x=y) (hyz : y=z)
    (v : TangentSpace JFour x) :
    tangentTransport hyz (tangentTransport hxy v)=tangentTransport (hxy.trans hyz) v := by
  cases hxy
  cases hyz
  rfl

lemma bottom_left_source {m : ℤ} (L : UnitCapIntegerInsertionData E m caller)
    (epsilon : ℝ) (he : L.P.epsilon=epsilon) :
    bottomSource L (0 : Arc)=leftSource theta0 epsilon := by
  change unitSource theta0 L.P.epsilon (0,0)=_
  rw [he]
  have ha : Complex.I*((epsilon*((0 : ℝ)-1/2) : ℝ) : ℂ)=
      -Complex.I*(epsilon : ℂ)/2 := by push_cast;ring
  simpa only [unitSource,leftSource,Prod.fst,Prod.snd,mul_zero,Complex.ofReal_zero,
    sub_zero,mul_one] using congrArg (fun z : ℂ=>(theta0 : ℂ)*Complex.exp z) ha

/-- The ACTUAL partial source chart is injective on the whole rectangle.
A point with source u=0 cannot also have 0<u<1. No global log/exp inverse. -/
lemma bottom_left_outside {m : ℤ} (L : UnitCapIntegerInsertionData E m caller) :
    bottomSource L (0 : Arc)∉L.sourceChart '' patchInterior := by
  rintro ⟨q,hq,hval⟩
  have hqr : q∈ClosedBoundaryTwistPatch.rectangle :=
    ⟨⟨hq.1.le,hq.2.1.le⟩,⟨hq.2.2.1,hq.2.2.2.le⟩⟩
  have h0s := L.V_source (L.rectangle_in (bottom_rectangle (0 : Arc)))
  have hqs := L.V_source (L.rectangle_in hqr)
  have h0 : L.sourceChart ((0 : ℝ),0)=bottomSource L (0 : Arc) := L.source_formula _
  have he : q=((0 : ℝ),0) := L.sourceChart.injOn hqs h0s (hval.trans h0.symm)
  have hu : q.1=0 := congrArg Prod.fst he
  linarith [hq.1]

/-- An OLD native coordinate evaluation is indexed by a REAL ambient point
equality, never an unproved identification of different point fibres. -/
def oldLeftReading (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (E : PolarRoom cap c theta0 beta a U) (z : UnitDisk)
    (p : ActualUnitPolarTwistPatch.Four) (hp : E.chart p=cap z)
    (w : ActualUnitPolarTwistPatch.Four) : ℂ :=
  (globalTrivialization C0 ⟨⟨z,C0.room.contains z.property⟩,
    Submodule.Quotient.mk (tangentTransport hp
      (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart p w))⟩).2

lemma oldLeftReading_congr (C0 : SmoothNormalCoordinateData cap hc UnitDisk)
    (E : PolarRoom cap c theta0 beta a U) (z z' : UnitDisk)
    (p p' : ActualUnitPolarTwistPatch.Four) (hz : z=z') (hp : p=p')
    (he : E.chart p=cap z) (he' : E.chart p'=cap z')
    (w : ActualUnitPolarTwistPatch.Four) :
    oldLeftReading C0 E z p he w=oldLeftReading C0 E z' p' he' w := by
  cases hz
  cases hp
  rfl

lemma left_native_old {m : ℤ} (L : UnitCapIntegerInsertionData E m caller)
    (Sec : UnitCapPrescribedSectionData L) (Bot : UnitCapBottomCoordinatesData L Sec)
    (Mat : UnitCapRelativeNormalMatchingData C0 L Sec.sigma) :
    ∃ hp : E.chart (bottomPoint L (0 : Arc))=cap (bottomDisk L (0 : Arc)),
      ∀ w : ActualUnitPolarTwistPatch.Four,
        (Mat.integer.diskCoordinates
          ⟨bottomDisk L (0 : Arc),Submodule.Quotient.mk (Bot.A (0 : Arc) w)⟩).2=
        oldLeftReading C0 E (bottomDisk L (0 : Arc)) (bottomPoint L (0 : Arc)) hp w := by
  obtain ⟨he,hm⟩ := Mat.unchanged_matching (bottomDisk L (0 : Arc)) (bottom_left_outside L)
  let hp := (bottomBaseEq L (0 : Arc)).trans he.symm
  refine ⟨hp,?_⟩
  intro w
  let v : TangentSpace JFour (cap (bottomDisk L (0 : Arc))) :=
    tangentTransport hp (mfderiv ActualUnitPolarTwistPatch.sourceModel JFour E.chart
      (bottomPoint L (0 : Arc)) w)
  have hA : Bot.A (0 : Arc) w=tangentTransport he v := by
    rw [Bot.A_actual]
    dsimp only [v]
    exact (genuine_transport_comp hp he _).symm
  rw [hA]
  exact (hm v).symm

lemma bottomDisk_common (epsilon : ℝ)
    (L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller)
    (he : ∀ m,(L m).P.epsilon=epsilon) (m : ℤ) :
    bottomDisk (L m) (0 : Arc)=bottomDisk (L 0) (0 : Arc) := by
  apply Subtype.ext
  change ActualUnitPolarTwistPatch.unitSource theta0 (L m).P.epsilon (0,0)=
    ActualUnitPolarTwistPatch.unitSource theta0 (L 0).P.epsilon (0,0)
  rw [he m,he 0]

lemma bottomPoint_common (epsilon : ℝ)
    (L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller)
    (he : ∀ m,(L m).P.epsilon=epsilon) (m : ℤ) :
    bottomPoint (L m) (0 : Arc)=bottomPoint (L 0) (0 : Arc) := by
  change ActualUnitPolarTwistPatch.centeredScale (L m).P.epsilon (multiPatch m (0,0))=
    ActualUnitPolarTwistPatch.centeredScale (L 0).P.epsilon (multiPatch 0 (0,0))
  rw [he m,he 0,multi_bottom,multi_bottom]

/-- Equality of the ENTIRE actual left-endpoint matrices, not determinant tags.
The m-independent model reading is used only AFTER every native vector is
identified through genuine old C0 coordinates at the same physical anchor. -/
lemma unitTransition_left_common (epsilon : ℝ)
    (L : ∀ m : ℤ,UnitCapIntegerInsertionData E m caller)
    (he : ∀ m,(L m).P.epsilon=epsilon)
    (Sec : ∀ m,UnitCapPrescribedSectionData (L m))
    (Bot : ∀ m,UnitCapBottomCoordinatesData (L m) (Sec m))
    (Mat : ∀ m,UnitCapRelativeNormalMatchingData C0 (L m) (Sec m).sigma) (m : ℤ) :
    unitTransition (L m) (Sec m) (Bot m) (Mat m) (0 : Arc)=
      unitTransition (L 0) (Sec 0) (Bot 0) (Mat 0) (0 : Arc) := by
  obtain ⟨hm,hvm⟩ := left_native_old (L m) (Sec m) (Bot m) (Mat m)
  obtain ⟨h0,hv0⟩ := left_native_old (L 0) (Sec 0) (Bot 0) (Mat 0)
  apply ContinuousLinearEquiv.ext
  funext z
  obtain ⟨w,hw⟩ := multiReading_surjective 0 ((0 : ℝ),0) (by norm_num) z
  have hn := (hvm w).trans ((oldLeftReading_congr C0 E _ _ _ _
    (bottomDisk_common epsilon L he m) (bottomPoint_common epsilon L he m) hm h0 w).trans
    (hv0 w).symm)
  have hf_m := unitTransition_native (L m) (Sec m) (Bot m) (Mat m) (0 : Arc) w
  have hf_0 := unitTransition_native (L 0) (Sec 0) (Bot 0) (Mat 0) (0 : Arc) w
  change unitTransition (L m) (Sec m) (Bot m) (Mat m) (0 : Arc) z=
    unitTransition (L 0) (Sec 0) (Bot 0) (Mat 0) (0 : Arc) z
  have hh := hf_m.trans (hn.trans hf_0.symm)
  change unitTransition (L m) (Sec m) (Bot m) (Mat m) (0 : Arc) (multiReading m (0,0) w)=
    unitTransition (L 0) (Sec 0) (Bot 0) (Mat 0) (0 : Arc) (multiReading 0 (0,0) w) at hh
  rw [ActualIntegerCommonOrientation.multiReading_anchor m,hw] at hh
  exact hh
end Poincare4D.ActualUnitCapCommonOrientation
#print axioms Poincare4D.ActualUnitCapCommonOrientation.unitTransition_left_common
