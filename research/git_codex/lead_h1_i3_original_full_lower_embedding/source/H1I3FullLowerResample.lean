import H1I3FullLowerWindows

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3SmoothMiddle.FullLowerWindows
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3NativePeriodic
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
  {s : Side} {p q : W U} {L A : Path p q}
  {T : PreparedTipPair R m b N s L A} {D : EmbeddedLowerMiddle T}
  (B : FullLowerWindows D)

def denominator : ℝ := 2 * (T.lastTime - T.firstTime)

theorem denominator_pos : 0 < denominator (T := T) :=
  mul_pos (by norm_num) (sub_pos.mpr T.first_lt_last)

theorem denominator_eq : denominator (T := T) = 2-T.ε := by
  unfold denominator PreparedTipPair.lastTime PreparedTipPair.firstTime
  ring

def cutPhase : ℝ := T.sampleTime (B.η/2)

def forwardLength : ℝ := (1-B.η)/denominator (T := T)

theorem forwardLength_pos : 0 < B.forwardLength := by
  exact div_pos (by linarith [B.η_small,T.ε_small]) denominator_pos

theorem forwardLength_lt_one : B.forwardLength < 1 := by
  apply (div_lt_iff₀ (denominator_pos (T := T))).mpr
  rw [one_mul,denominator_eq]
  linarith [B.η_pos,T.ε_small]

/-- The return runs through the same forward image in reverse and occupies
the unused part of the same period. -/
def bounce (u : ℝ) : ℝ :=
  min (u/B.forwardLength) ((1-u)/(1-B.forwardLength))

theorem bounce_continuous : Continuous B.bounce := by
  unfold bounce
  fun_prop

theorem bounce_forward {u : ℝ} (hu : u ≤ B.forwardLength) :
    B.bounce u = u/B.forwardLength := by
  apply min_eq_left
  apply (div_le_div_iff₀ B.forwardLength_pos (sub_pos.mpr B.forwardLength_lt_one)).mpr
  linarith only [show u*(1-B.forwardLength)-(1-u)*B.forwardLength = u-B.forwardLength by ring,hu]

theorem bounce_unit {u : ℝ} (hu : u ∈ Icc 0 1) : B.bounce u ∈ Icc 0 1 := by
  refine ⟨le_min (div_nonneg hu.1 B.forwardLength_pos.le)
    (div_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr B.forwardLength_lt_one).le),?_⟩
  by_cases h : u ≤ B.forwardLength
  · exact (min_le_left ..).trans ((div_le_iff₀ B.forwardLength_pos).mpr (by simpa using h))
  · exact (min_le_right ..).trans ((div_le_iff₀ (sub_pos.mpr B.forwardLength_lt_one)).mpr
      (by linarith [lt_of_not_ge h]))

theorem bounce_zero : B.bounce 0 = 0 := by
  rw [B.bounce_forward B.forwardLength_pos.le,zero_div]

theorem bounce_one : B.bounce 1 = 0 := by
  unfold bounce
  rw [sub_self,zero_div,min_eq_right (div_nonneg zero_le_one B.forwardLength_pos.le)]

def bounceTime (u : I) : I := by
  have hη := B.η_pos
  have hn : 0 ≤ 1-B.η := by linarith [B.η_small,T.ε_small]
  have h := B.bounce_unit u.property
  have hlo := mul_nonneg hn h.1
  have hhi := mul_le_mul_of_nonneg_left h.2 hn
  exact ⟨B.η/2+(1-B.η)*B.bounce u,⟨by linarith,by linarith⟩⟩

theorem bounceTime_continuous : Continuous B.bounceTime := by
  apply Continuous.subtype_mk
  change Continuous (fun u : I => B.η/2+(1-B.η)*B.bounce u)
  exact continuous_const.add (continuous_const.mul (B.bounce_continuous.comp continuous_subtype_val))

theorem bounceTime_ne_zero (u : I) : B.bounceTime u ≠ 0 := by
  intro e
  have h := congrArg Subtype.val e
  change B.η/2+(1-B.η)*B.bounce u = 0 at h
  have hn : 0 ≤ 1-B.η := by linarith [B.η_small,T.ε_small]
  linarith [mul_nonneg hn (B.bounce_unit u.property).1,B.η_pos]

theorem bounceTime_ne_one (u : I) : B.bounceTime u ≠ 1 := by
  intro e
  have h := congrArg Subtype.val e
  change B.η/2+(1-B.η)*B.bounce u = 1 at h
  have hn : 0 ≤ 1-B.η := by linarith [B.η_small,T.ε_small]
  linarith [mul_le_mul_of_nonneg_left (B.bounce_unit u.property).2 hn,B.η_pos]

def bounceLift (u : I) : PhysicalInterior U := by
  refine ⟨D.lower (B.bounceTime u),?_⟩
  change D.lower (B.bounceTime u) ∈ nativeModel.interior (W U)
  rw [← physical_interior_native]
  exact D.lower_nonendpoint_interior _ (B.bounceTime_ne_zero u) (B.bounceTime_ne_one u)

theorem bounceLift_continuous : Continuous B.bounceLift :=
  (D.lower.continuous.comp B.bounceTime_continuous).subtype_mk _

def bouncePath : Path (B.bounceLift 0) (B.bounceLift 0) where
  toContinuousMap := ⟨B.bounceLift,B.bounceLift_continuous⟩
  source' := rfl
  target' := by
    apply Subtype.ext
    change D.lower (B.bounceTime 1) = D.lower (B.bounceTime 0)
    apply congrArg D.lower
    apply Subtype.ext
    change B.η/2+(1-B.η)*B.bounce 1 = B.η/2+(1-B.η)*B.bounce 0
    rw [B.bounce_one,B.bounce_zero]

def doubledCurve (θ : ℝ) : PhysicalInterior U :=
  periodicPath B.bouncePath (θ-B.cutPhase)

theorem doubledCurve_continuous : Continuous B.doubledCurve :=
  (periodicPath_continuous _).comp (continuous_id.sub continuous_const)

theorem doubledCurve_periodic : Periodic B.doubledCurve 1 := by
  intro θ
  unfold doubledCurve
  rw [show θ+1-B.cutPhase = (θ-B.cutPhase)+1 by ring,periodicPath_periodic]

theorem doubledCurve_fiber {u v : ℝ} (he : circleParam u = circleParam v) :
    B.doubledCurve u = B.doubledCurve v := by
  have hsub : circleParam (u-B.cutPhase) = circleParam (v-B.cutPhase) := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (u-B.cutPhase) =
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (v-B.cutPhase)
    rw [map_sub,map_sub]
    exact congrArg (fun z : Circle1 => z - circleParam B.cutPhase) he
  exact periodicPath_circle_fiber _ hsub

theorem phase_difference (t : ℝ) :
    T.sampleTime t - B.cutPhase = (t-B.η/2)/denominator (T := T) := by
  unfold cutPhase PreparedTipPair.sampleTime denominator
  ring

/-- The forward read uses literal original phase, even when the new left
endpoint has negative phase. -/
theorem doubledCurve_sample {t : I} (ha : B.η/2 ≤ (t:ℝ)) (hd : (t:ℝ) ≤ 1-B.η/2) :
    (B.doubledCurve (T.sampleTime t)).val = D.lower t := by
  let u := T.sampleTime t - B.cutPhase
  have h0 : 0 ≤ u := by
    rw [show u = _ from B.phase_difference t]
    exact div_nonneg (sub_nonneg.mpr ha) (denominator_pos (T := T)).le
  have h1 : u ≤ B.forwardLength := by
    rw [show u = _ from B.phase_difference t]
    apply div_le_div_of_nonneg_right (by linarith) (denominator_pos (T := T)).le
  have hu : u < 1 := h1.trans_lt B.forwardLength_lt_one
  let v : I := ⟨u,⟨h0,hu.le⟩⟩
  change (periodicPath B.bouncePath v).val = D.lower t
  rw [periodicPath_agrees B.bouncePath v hu]
  change D.lower (B.bounceTime v) = D.lower t
  apply congrArg D.lower
  apply Subtype.ext
  change B.η/2+(1-B.η)*B.bounce u = (t:ℝ)
  rw [B.bounce_forward h1,show u = _ from B.phase_difference t]
  have hn : 1-B.η ≠ 0 := by linarith [B.η_small,T.ε_small]
  have hden := (denominator_pos (T := T)).ne'
  unfold forwardLength
  field_simp
  <;> ring

theorem enlarged_actual_graph {t : I} (ht : t ∈ Icc T.a T.d) :
    (t,(B.doubledCurve (T.sampleTime t)).val) ∈ B.targetGraph := by
  have ha : (T.a:ℝ) ≤ (t:ℝ) := ht.1
  have hd : (t:ℝ) ≤ (T.d:ℝ) := ht.2
  rw [T.a_exact] at ha
  rw [T.d_exact] at hd
  rw [B.doubledCurve_sample (by linarith [B.η_small,T.ε_pos]) (by linarith [B.η_small,T.ε_pos])]
  exact B.actual_graph ht

end Poincare4D.H1.Handle.I3SmoothMiddle.FullLowerWindows
