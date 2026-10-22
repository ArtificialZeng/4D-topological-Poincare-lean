import NativeCoefficientReconstruction

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec

open ActualZeroFramingNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualSmoothNormalTrivialization

open ActualMiddleGermNextSpec

theorem coefficient_segment_nonzero (a b : ℂ) (δ : ℝ) (hδ : 0<δ)
    (ha : 2*δ≤‖a‖) (hab : dist b a<δ) (t : unitInterval) :
    (1-(t:ℝ)) • a+(t:ℝ) • b≠0 := by
  have he : (1-(t:ℝ)) • a+(t:ℝ) • b-a=(t:ℝ) • (b-a) := by
    simp only [sub_smul,one_smul,smul_sub]
    abel
  have hn : ‖(1-(t:ℝ)) • a+(t:ℝ) • b-a‖<δ := by
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2)
      (by simpa only [dist_eq_norm] using hab)
  intro hz
  rw [hz,zero_sub,norm_neg] at hn
  linarith

/-- The original unchanged full boundary-germ target, reconstructed from the
produced coefficient approximation and explicit same-fiber nonzero interpolation.
No full-disk nowhere-zero extension or integer zero is asserted. -/
theorem smoothPrescribedBoundaryGermTarget_holds :
    smoothPrescribedBoundaryGermTarget (X:=X) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B B' theta room τ ε sg U V G e he D'
  obtain ⟨h,hh,hfix,δ,hδ,hmargin,hclose⟩ := actual_relative_smooth_coefficient G D'
  let C := D'.coordinates
  let u := nativeFromCoefficient C h
  let Ω : Set ℂ := (C.room.omega : Set ℂ) ∩ {z | h z≠0}
  have hΩ : IsOpen Ω := C.room.omega.isOpen.inter (isOpen_ne_fun hh.continuous continuous_const)
  have hboundary : ∀ p : Frontier, h (frontierBase p)≠0 := by
    intro p hz
    have hc := hclose p
    rw [hz,dist_zero_left] at hc
    linarith [hmargin p]
  have hcover : ∀ p : Frontier, (frontierBase p : ℂ)∈Ω :=
    fun p => ⟨C.room.contains (frontierBase p).property,hboundary p⟩
  have hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z => (⟨B'.beta z,u z⟩ : TangentBundle JFour X)) Ω := by
    intro z hz
    exact (nativeFromCoefficient_smoothAt C h hh ⟨z,hz.1⟩).contMDiffWithinAt
  have hnonzero : ∀ z∈Ω,(Submodule.Quotient.mk (u z) : DiskNormalQuotient B'.beta z)≠0 := by
    intro z hz he
    have hv := nativeFromCoefficient_value C h ⟨z,hz.1⟩
    rw [he,map_zero] at hv
    exact hz.2 hv.symm
  letI := D'.disk_linear
  let L (p : Frontier) : DiskNormalQuotient B'.beta (frontierBase p) ≃ₗ[ℝ] ℂ :=
    D'.diskCoordinates.linearEquivAt ℝ (frontierBase p) (by rw [D'.disk_baseSet];trivial)
  have hLu : ∀ p : Frontier,L p (Submodule.Quotient.mk (u (frontierBase p)))=h (frontierBase p) := by
    intro p
    change (D'.diskCoordinates ⟨frontierBase p,Submodule.Quotient.mk (u (frontierBase p))⟩).2=_
    rw [D'.coordinate_restrict,globalTrivialization_apply]
    exact nativeFromCoefficient_value C h ⟨frontierBase p,C.room.contains (frontierBase p).property⟩
  have hLp : ∀ p : Frontier,L p (Submodule.Quotient.mk (transportedPrescribedLift B B' theta p))=
      prescribedCoefficient G D' p := fun _ => rfl
  let H : ∀ t : unitInterval, ∀ p : Frontier, DiskNormalQuotient B'.beta (frontierBase p) :=
    fun t p => (L p).symm ((1-(t:ℝ)) • prescribedCoefficient G D' p+(t:ℝ) • h (frontierBase p))
  have hH : Continuous (fun q : unitInterval × Frontier =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NormalTotal B'.beta complexLens)) := by
    have hb : Continuous frontierBase := by
      apply Continuous.subtype_mk
      exact planeCoordinates.symm.continuous.comp continuous_subtype_val
    have ht : Continuous (fun q : unitInterval × Frontier => (q.1:ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hc : Continuous (fun q : unitInterval × Frontier =>
        (1-(q.1:ℝ)) • prescribedCoefficient G D' q.2+(q.1:ℝ) • h (frontierBase q.2)) :=
      (continuous_const.sub ht).smul ((prescribedCoefficient_continuous G D').comp continuous_snd) |>.add
        (ht.smul (hh.continuous.comp ((continuous_subtype_val.comp hb).comp continuous_snd)))
    exact D'.diskCoordinates.continuousOn_symm.comp_continuous ((hb.comp continuous_snd).prodMk hc)
      (fun q => ⟨by rw [D'.disk_baseSet];trivial,mem_univ _⟩)
  refine ⟨Ω,hΩ,hcover,u,hu,hnonzero,H,hH,?_,?_,?_,?_⟩
  · intro t p hz
    have he : L p (H t p)=(1-(t:ℝ)) • prescribedCoefficient G D' p+(t:ℝ) • h (frontierBase p) :=
      (L p).apply_symm_apply _
    rw [hz,map_zero] at he
    exact coefficient_segment_nonzero _ _ δ hδ (hmargin p) (hclose p) t he.symm
  · intro p
    apply (L p).injective
    rw [hLp]
    change L p ((L p).symm _)=_
    rw [LinearEquiv.apply_symm_apply]
    simp
  · intro p
    apply (L p).injective
    rw [hLu]
    change L p ((L p).symm _)=_
    rw [LinearEquiv.apply_symm_apply]
    simp
  · intro p hp t
    apply (L p).injective
    rw [hLp]
    change L p ((L p).symm _)=_
    rw [LinearEquiv.apply_symm_apply,hfix p hp,←add_smul]
    simp

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
