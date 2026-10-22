import ModelCore
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeQuotientTransition
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualWholeBoundaryInteger
open ActualGlobalBoundaryTwistInsertion ActualNormalQuotientBundle ActualImmersionNormalFrame ActualWholePatchQuotient
open ActualPrescribedFramingConsumerSpec ActualFramingCoordinateNaturality Bundle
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



def nativeBase {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (q : rectangle) : complexLens :=
  ⟨sourceMap τ ε q.val,G.source_mem q.val q.property⟩

def nativePush {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (q : rectangle) :
    ActualBoundaryTwistStrip.Four→L[ℝ] TangentSpace JFour (d (sourceMap τ ε q.val)) :=
  (tangentSpaceCast JFour (nativePatch room τ ε sg q.val) (d (sourceMap τ ε q.val))).toContinuousLinearMap.comp
    ((mfderiv sourceModel JFour room.chart (affine τ ε (patch sg q.val))).comp
      (ε • ContinuousLinearMap.id ℝ ActualBoundaryTwistStrip.Four))

theorem nativePush_bijective {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (q : rectangle) : Bijective (nativePush G q) := by
  have hs : Bijective (fun w : ActualBoundaryTwistStrip.Four=>ε • w) :=
    ⟨smul_right_injective _ G.epsilon_pos.ne',fun y=>⟨ε⁻¹ • y,by simp [smul_smul,G.epsilon_pos.ne']⟩⟩
  exact (tangentSpaceCast JFour (nativePatch room τ ε sg q.val) (d (sourceMap τ ε q.val))).bijective.comp
    (((room_mdifferentiable room).mfderiv_bijective (G.chart_mem q.val q.property)).comp hs)

theorem inverse_derivative_surjective {τ ε : ℝ} (he : 0<ε) (q : ActualBoundaryTwistStrip.Plane) :
    Surjective (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)) := by
  have hd := fderiv_comp q ((inverseSource_smooth τ ε).differentiable (by simp) (x:=sourceMap τ ε q))
    ((sourceMap_smooth τ ε).differentiable (by simp) (x:=q))
  have hid : inverseSource τ ε ∘ sourceMap τ ε=id := funext (inverse_source he)
  rw [hid,fderiv_id] at hd
  intro y; exact ⟨fderiv ℝ (sourceMap τ ε) q y,(DFunLike.congr_fun hd y).symm⟩

theorem actual_derivative_factor {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (q : rectangle) :
    mfderiv IPlane JFour d (sourceMap τ ε q.val)=
      (nativePush G q).comp ((fderiv ℝ (patch sg) q.val).comp
        (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q.val))) := by
  rw [G.derivative_eq q.val q.property,
    fderiv_comp q.val ((affine_smooth τ ε).differentiable (by simp) (x:=patch sg q.val))
      ((ActualNativeTwistFitting.patch_smooth sg).differentiable (by simp) (x:=q.val)),
    (affine_hasFDerivAt τ ε (patch sg q.val)).fderiv]
  ext z; rfl

theorem actual_range {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (q : rectangle) :
    (mfderiv IPlane JFour d (sourceMap τ ε q.val)).range=
      ((nativePush G q).comp (fderiv ℝ (patch sg) q.val)).range := by
  rw [actual_derivative_factor G q]
  ext y; constructor
  · rintro ⟨z,rfl⟩; exact ⟨fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q.val) z,rfl⟩
  · rintro ⟨w,rfl⟩
    obtain ⟨z,hz⟩ := inverse_derivative_surjective G.epsilon_pos q.val w
    exact ⟨z,by change nativePush G q (fderiv ℝ (patch sg) q.val (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q.val) z))=_; rw [hz]; rfl⟩

def nativeLinear {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) : ActualBoundaryTwistStrip.Four→L[ℝ]ℂ := by
  letI := hlin
  let E := e.linearEquivAt ℝ (nativeBase G q) (by rw [he]; trivial)
  exact (E.toLinearMap.comp (((mfderiv IPlane JFour d (sourceMap τ ε q.val)).range.mkQ).comp
    (nativePush G q).toLinearMap)).toContinuousLinearMap

theorem nativeLinear_value {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) (w : ActualBoundaryTwistStrip.Four) :
    nativeLinear G e he hlin q w=nativeValue G e q w := by
  letI := hlin
  exact Trivialization.linearEquivAt_apply (R:=ℝ) e (nativeBase G q) (by rw [he]; trivial) _

theorem nativeLinear_surjective {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) : Surjective (nativeLinear G e he hlin q) := by
  letI := hlin
  exact (e.linearEquivAt ℝ (nativeBase G q) (by rw [he]; trivial)).surjective.comp
    ((Submodule.mkQ_surjective _).comp (nativePush_bijective G q).2)

theorem nativeLinear_kernel {room : NativeRoom A E W F N B} {τ ε : ℝ} {sg : Bool} {d : ℂ→X}
    (G : PatchDisk room τ ε sg d) (e : Trivialization ℂ (π ℂ (NormalFiber d complexLens)))
    (he : e.baseSet=univ) (hlin : e.IsLinear ℝ) (q : rectangle) :
    (nativeLinear G e he hlin q).ker=(modelReading sg q.val).ker := by
  letI := hlin
  let E0 := e.linearEquivAt ℝ (nativeBase G q) (by rw [he]; trivial)
  rw [model_kernel sg q.val q.property.2.1]
  ext w
  change E0 (Submodule.Quotient.mk (nativePush G q w))=0 ↔ _
  rw [←map_zero E0,E0.injective.eq_iff,Submodule.Quotient.mk_eq_zero]
  change nativePush G q w∈(mfderiv IPlane JFour d (sourceMap τ ε q.val)).range ↔ _
  rw [actual_range G q]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,(nativePush_bijective G q).1 hv⟩
  · rintro ⟨v,rfl⟩; exact ⟨v,rfl⟩
end Poincare4D.ActualNativeQuotientTransition
