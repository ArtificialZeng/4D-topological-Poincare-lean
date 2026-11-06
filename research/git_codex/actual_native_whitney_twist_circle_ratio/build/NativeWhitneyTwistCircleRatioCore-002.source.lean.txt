import NativeWhitneyTwistCircleRatioTarget
import NativeWhitneyLowerTwistFitCalculus
import PhysicalSourceGeometry

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistCircleRatio
open WholeWhitneyCollar (lens)
open ActualBoundaryTwistStrip (Plane)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitSource_coord lowerTwistFitDomain)
open ActualNativeWhitneyTwistRelativeCoordinates
  (lowerTwistRelativeModelInterior lowerTwistRelativePatchInterior)
open ActualWholeWhitneyBoundarySection
  (Frontier frontierBase lowerFrontier upperFrontier circleFrontier circleFrontier_continuous)
open ActualNativeBoundaryRatioTraces (circleFrontier_lower circleFrontier_upper)
open ActualIntegerFramingObstruction
  (Punctured diskTrivialization diskTrivialization_baseSet diskTrivialization_linear)
open ActualWhitneyBoundaryExtension (coordinate_nonzero)
open ActualWhitneyCircle (circleTime)
open ActualLoopRatioWinding (loopQuotient)
open ActualOriginalBoundaryRatioExcision (oneP)

private def unfittedTime (δ t : ℝ) : ℝ := (t-1/2)/δ+1/2

private theorem unfitted_fit (δ u : ℝ) (hδ : 0 < δ) :
    unfittedTime δ (lowerTwistCircleFitTime δ u) = u := by
  unfold unfittedTime lowerTwistCircleFitTime
  field_simp [hδ.ne']
  ring

private theorem fitted_unfit (δ t : ℝ) (hδ : 0 < δ) :
    lowerTwistCircleFitTime δ (unfittedTime δ t) = t := by
  unfold unfittedTime lowerTwistCircleFitTime
  field_simp [hδ.ne']
  ring

private theorem fitted_time_bounds {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ 1/8)
    (u : unitInterval) :
    0 < lowerTwistCircleFitTime δ u ∧ lowerTwistCircleFitTime δ u < 1 := by
  unfold lowerTwistCircleFitTime
  have h₀ := mul_nonneg hδ.le u.property.1
  have h₁ := mul_nonneg hδ.le (sub_nonneg.mpr u.property.2)
  constructor <;> nlinarith

private theorem frontierBase_coordinates (p : Frontier) :
    planeCoordinates (frontierBase p).val = p.val :=
  planeCoordinates.apply_symm_apply p.val

private theorem lower_outside {δ : ℝ} (hδ : 0 < δ) (t : unitInterval)
    (ht : unfittedTime δ t ≤ 0 ∨ 1 ≤ unfittedTime δ t) :
    (frontierBase (lowerFrontier t)).val ∉ lowerTwistRelativePatchInterior δ := by
  rintro ⟨q,hq,he⟩
  have h := congrArg planeCoordinates he
  rw [lowerTwistFitSource_coord,frontierBase_coordinates] at h
  have htq : lowerTwistCircleFitTime δ q.1 = (t : ℝ) := congrArg Prod.fst h
  have hq' := unfitted_fit δ q.1 hδ
  rw [htq] at hq'
  rw [hq'] at ht
  rcases ht with ht | ht
  · exact (not_le_of_gt hq.1) ht
  · exact (not_le_of_gt hq.2.1) ht

private theorem upper_outside {δ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ 1/8)
    (hSide : ∀ q ∈ lowerTwistFitDomain,
      lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' frontier lens → q.2 = 0)
    (t : unitInterval) :
    (frontierBase (upperFrontier t)).val ∉ lowerTwistRelativePatchInterior δ := by
  rintro ⟨q,hq,he⟩
  have hDomain : q ∈ lowerTwistFitDomain :=
    ⟨⟨by linarith [hq.1],by linarith [hq.2.1]⟩,
      ⟨by linarith [hq.2.2.1],by linarith [hq.2.2.2]⟩⟩
  have hFrontier : lowerTwistFitSource δ q ∈ planeCoordinates ⁻¹' frontier lens := by
    rw [he]
    change planeCoordinates (frontierBase (upperFrontier t)).val ∈ frontier lens
    rw [frontierBase_coordinates]
    exact (upperFrontier t).property
  have hzero := hSide q hDomain hFrontier
  have h := congrArg planeCoordinates he
  rw [lowerTwistFitSource_coord,frontierBase_coordinates] at h
  have htime : lowerTwistCircleFitTime δ q.1 = (t : ℝ) := congrArg Prod.fst h
  have ht := fitted_time_bounds hδ hδr ⟨q.1,⟨hq.1.le,hq.2.1.le⟩⟩
  change 0 < lowerTwistCircleFitTime δ q.1 ∧ lowerTwistCircleFitTime δ q.1 < 1 at ht
  rw [htime] at ht
  have hs : δ*q.2 = (t : ℝ)*(1-(t : ℝ)) := congrArg Prod.snd h
  rw [hzero,mul_zero] at hs
  exact (mul_pos ht.1 (sub_pos.mpr ht.2)).ne' hs.symm

theorem nativeWhitneyTwistCircleRatioTarget_holds : nativeWhitneyTwistCircleRatioTarget := by
  intro X ι _ _ _ _ S g R E i j D Ψ r δ V m hTwist hr β' v Q B' hMatch hQ hNZ
  have hδ := hTwist.fit.pos
  have hδr := hTwist.fit.scale_le_room.trans hr
  let κ (u : unitInterval) : unitInterval :=
    ⟨lowerTwistCircleFitTime δ u,⟨(fitted_time_bounds hδ hδr u).1.le,
      (fitted_time_bounds hδ hδr u).2.le⟩⟩
  have hκ : Continuous κ := by
    apply Continuous.subtype_mk
    change Continuous (fun u : unitInterval => 1/2+δ*((u : ℝ)-1/2))
    fun_prop
  have hLower : Continuous lowerFrontier := by
    change Continuous (fun u : unitInterval =>
      (⟨((u : ℝ),0),(lowerFrontier u).property⟩ : Frontier))
    exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hEdge : Continuous (lowerFrontier ∘ κ) := hLower.comp hκ
  let τ := diskTrivialization B'
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B'
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B'
  have hRead : Continuous (fun p : Frontier => (τ (Q p)).2) :=
    (τ.continuousOn.comp_continuous hQ (fun p => τ.mem_source.mpr (by rw [hτ]; trivial))).snd
  let c' : C(Frontier,Punctured) :=
    ⟨fun p => ⟨(τ (Q p)).2,coordinate_nonzero τ hτ _ _ (hNZ p)⟩,hRead.subtype_mk _⟩
  let f : C(Circle,Frontier) := ⟨circleFrontier D.χ D.comparison,
    circleFrontier_continuous D.χ D.comparison⟩
  let newLoop := c'.comp f
  let ell : C(unitInterval,Punctured) :=
    ⟨fun u => ⟨(c' (lowerFrontier (κ u))).val/(D.c (lowerFrontier (κ u))).val,
      div_ne_zero (c' _).property (D.c _).property⟩,
      ((continuous_subtype_val.comp (c'.continuous.comp hEdge)).div
        (continuous_subtype_val.comp (D.c.continuous.comp hEdge))
        (fun u => (D.c (lowerFrontier (κ u))).property)).subtype_mk _⟩
  have hAgree (p : Frontier)
      (hp : (frontierBase p).val ∉ lowerTwistRelativePatchInterior δ) :
      (c' p).val = (D.c p).val :=
    (hMatch (frontierBase p) hp (D.lift p)).symm.trans (D.coordinateRead p).symm
  have hCircleOutside (z : Circle)
      (hz : (frontierBase (circleFrontier D.χ D.comparison z)).val ∉
        lowerTwistRelativePatchInterior δ) :
      loopQuotient newLoop D.loop z = oneP := by
    apply Subtype.ext
    change (c' (circleFrontier D.χ D.comparison z)).val/(D.loop z).val = (1 : ℂ)
    rw [hAgree _ hz,(D.loopRead z).1,div_self (D.c _).property]
  have hEllOutside (u : unitInterval)
      (hu : (frontierBase (lowerFrontier (κ u))).val ∉ lowerTwistRelativePatchInterior δ) :
      ell u = oneP := by
    apply Subtype.ext
    change (c' (lowerFrontier (κ u))).val/(D.c (lowerFrontier (κ u))).val = (1 : ℂ)
    rw [hAgree _ hu,div_self (D.c _).property]
  have h₀ : ell 0 = oneP := by
    apply hEllOutside
    apply lower_outside hδ
    left
    change unfittedTime δ (lowerTwistCircleFitTime δ (0 : ℝ)) ≤ 0
    rw [unfitted_fit δ 0 hδ]
  have h₁ : ell 1 = oneP := by
    apply hEllOutside
    apply lower_outside hδ
    right
    change 1 ≤ unfittedTime δ (lowerTwistCircleFitTime δ (1 : ℝ))
    rw [unfitted_fit δ 1 hδ]
  refine ⟨newLoop,ell,fun _ => rfl,?_,h₀,h₁,?_,?_⟩
  · intro u
    refine ⟨κ u,rfl,?_,?_⟩
    · apply planeCoordinates.injective
      rw [frontierBase_coordinates,lowerTwistFitSource_coord,mul_zero]
      rfl
    · change (c' (lowerFrontier (κ u))).val/(D.c (lowerFrontier (κ u))).val = _
      rw [D.coordinateRead (lowerFrontier (κ u))]
      rfl
  · intro z hz
    let x := unfittedTime δ (circleTime z)
    change loopQuotient newLoop D.loop z = ell (Set.projIcc 0 1 zero_le_one x)
    have hRead := circleFrontier_lower D.χ D.comparison z hz
    by_cases hx0 : x ≤ 0
    · rw [Set.projIcc_of_le_left zero_le_one hx0]
      change loopQuotient newLoop D.loop z = ell 0
      rw [h₀]
      apply hCircleOutside
      rw [hRead]
      exact lower_outside hδ _ (Or.inl hx0)
    by_cases hx1 : 1 ≤ x
    · rw [Set.projIcc_of_right_le zero_le_one hx1]
      change loopQuotient newLoop D.loop z = ell 1
      rw [h₁]
      apply hCircleOutside
      rw [hRead]
      exact lower_outside hδ _ (Or.inr hx1)
    have hx : x ∈ Icc (0 : ℝ) 1 := ⟨(lt_of_not_ge hx0).le,(lt_of_not_ge hx1).le⟩
    rw [Set.projIcc_of_mem zero_le_one hx]
    have hEq : κ ⟨x,hx⟩ = circleTime z := Subtype.ext (fitted_unfit δ _ hδ)
    apply Subtype.ext
    change (c' (circleFrontier D.χ D.comparison z)).val/(D.loop z).val =
      (c' (lowerFrontier (κ ⟨x,hx⟩))).val/(D.c (lowerFrontier (κ ⟨x,hx⟩))).val
    rw [(D.loopRead z).1,hRead,hEq]
  · intro z hz
    apply hCircleOutside
    rw [circleFrontier_upper D.χ D.comparison z hz]
    exact upper_outside hδ hδr (fun q hq => ((hTwist.fit.source_side q hq).2.1).mp) _

end Poincare4D.ActualNativeWhitneyTwistCircleRatio
#print axioms Poincare4D.ActualNativeWhitneyTwistCircleRatio.nativeWhitneyTwistCircleRatioTarget_holds
