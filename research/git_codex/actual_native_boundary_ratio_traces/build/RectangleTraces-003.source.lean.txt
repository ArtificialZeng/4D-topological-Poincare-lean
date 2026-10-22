import NativeFrontierRatio
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeBoundaryRatioTraces
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
open ActualOldBaselineNormalReading ActualNativeQuotientTransition
open ActualTwistWholeBoundaryIndex ActualLoopRatioWinding
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




open ActualNativeRatioTraceSpec

variable {B' : InsertedDisk (X:=X)} {theta : WholeBoundarySection B}
  {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {U : Set X}
  {V : Set ActualBoundaryTwistStrip.Plane}

theorem bottom_mem_frontier (u : unitInterval) : (u:ℂ)∈frontier RectangleRadialExcision.rectangle := by
  constructor
  · apply subset_closure
    exact ⟨u.property.1,u.property.2,by simp,by norm_num⟩
  · intro hi
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hi)
    let z : ℂ := (u:ℂ)-(δ/2:ℝ)*Complex.I
    have hz : z∈Metric.ball (u:ℂ) δ := by
      rw [Metric.mem_ball,dist_eq_norm]
      have he : z-(u:ℂ)= -(δ/2:ℝ)*Complex.I := by dsimp [z]; ring
      rw [he,norm_mul]
      simp only [norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
      rw [abs_of_pos (by linarith)]
      linarith
    have hm := (hball hz).2.2.1
    dsimp [z] at hm
    simp only [Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero] at hm
    linarith

def bottomFrontier : C(unitInterval,frontier RectangleRadialExcision.rectangle) :=
  ⟨fun u=>⟨(u:ℂ),bottom_mem_frontier u⟩,
    (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _⟩

def nativeBottomRatio
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)) : C(unitInterval,Punctured) :=
  (nativeFrontierRatio G e he D D').comp bottomFrontier

@[simp] theorem nativeBottomRatio_value
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he)) (u : unitInterval) :
    (nativeBottomRatio G e he D D' u).val=
      nativeReading G D' (bottomRectanglePoint u) ClosedBoundaryTwistPatch.e1 /
      baselineValue G e he D (bottomRectanglePoint u) := rfl

theorem sourcePoint_patchInterior_iff (hε : 0<ε) (q : ActualBoundaryTwistStrip.Plane) :
    sourcePoint τ ε q∈relativePatchInterior τ ε ↔ 0<q.1 ∧ q.1<1 ∧ 0≤q.2 ∧ q.2<2 := by
  constructor
  · rintro ⟨p,hp,heq⟩
    have he : p=q := (sourceHomeomorph τ ε hε).injective heq
    simpa only [he,Set.mem_ofPred_eq] using hp
  · intro hq
    exact ⟨q,hq,rfl⟩

theorem nativeReading_sides
    (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))
    (hmatch : RelativeCoordinateAgreement G e he D D')
    (q : rectangle) (hs : q.val.1=0 ∨ q.val.1=1 ∨ q.val.2=2) :
    nativeReading G D' q ClosedBoundaryTwistPatch.e1=baselineValue G e he D q := by
  have hz : sourcePoint τ ε q.val∉relativePatchInterior τ ε := by
    rw [sourcePoint_patchInterior_iff G.fitting.1]
    rcases hs with h|h|h <;> rw [h] <;> norm_num
  have hg : q.val.1<1/4 ∨ 3/4<q.val.1 ∨ 1<q.val.2 := by
    rcases hs with h|h|h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  have hp := patch_germ sg q.val hg
  have hc := hmatch ⟨sourcePoint τ ε q.val,G.source_mem _ q.property⟩ hz
    (baselinePush G q ClosedBoundaryTwistPatch.e1)
  have hn : nativeReading G D' q ClosedBoundaryTwistPatch.e1=
      (D'.diskCoordinates ⟨⟨sourcePoint τ ε q.val,G.source_mem _ q.property⟩,
        Submodule.Quotient.mk (tangentSpaceCast JFour (B.beta (sourcePoint τ ε q.val))
          (B'.beta (sourcePoint τ ε q.val)) (baselinePush G q ClosedBoundaryTwistPatch.e1))⟩).2 := by
    unfold nativeReading
    rw [hp]
    rfl
  exact hn.trans hc.symm

variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (D : WholeBoundaryIntegerData B e he theta)
    (D' : ActualIntegerFramingData B'.beta B'.smooth ActualWholeWhitneyBoundarySection.complexLens
      (sameSourceDiskHomeo e) (insertedSigma G e he))

theorem nativeFrontierRatio_sides (hmatch : RelativeCoordinateAgreement G e he D D')
    (q : frontier RectangleRadialExcision.rectangle)
    (hs : q.val.re=0 ∨ q.val.re=1 ∨ q.val.im=2) :
    nativeFrontierRatio G e he D D' q=⟨1,one_ne_zero⟩ := by
  apply Subtype.ext
  change nativeReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
    baselineValue G e he D (frontierRectanglePoint q)=1
  rw [nativeReading_sides G e he D D' hmatch _ hs]
  exact div_self (baselineValue_nonzero G e he D _)

theorem nativeFrontierRatio_bottom
    (q : frontier RectangleRadialExcision.rectangle) (hq : q.val.re∈Icc (0:ℝ) 1)
    (hi : q.val.im=0) : nativeFrontierRatio G e he D D' q=
      nativeBottomRatio G e he D D' ⟨q.val.re,hq⟩ := by
  apply Subtype.ext
  change nativeReading G D' (frontierRectanglePoint q) ClosedBoundaryTwistPatch.e1 /
    baselineValue G e he D (frontierRectanglePoint q)=
      nativeReading G D' (bottomRectanglePoint ⟨q.val.re,hq⟩) ClosedBoundaryTwistPatch.e1 /
    baselineValue G e he D (bottomRectanglePoint ⟨q.val.re,hq⟩)
  have hp : frontierRectanglePoint q=bottomRectanglePoint ⟨q.val.re,hq⟩ :=
    Subtype.ext (Prod.ext rfl hi)
  rw [hp]

theorem nativeBottomRatio_zero (hmatch : RelativeCoordinateAgreement G e he D D') :
    nativeBottomRatio G e he D D' 0=⟨1,one_ne_zero⟩ :=
  nativeFrontierRatio_sides G e he D D' hmatch (bottomFrontier 0) (Or.inl rfl)

theorem nativeBottomRatio_one (hmatch : RelativeCoordinateAgreement G e he D D') :
    nativeBottomRatio G e he D D' 1=⟨1,one_ne_zero⟩ :=
  nativeFrontierRatio_sides G e he D D' hmatch (bottomFrontier 1) (Or.inr (Or.inl rfl))
end Poincare4D.ActualNativeBoundaryRatioTraces
