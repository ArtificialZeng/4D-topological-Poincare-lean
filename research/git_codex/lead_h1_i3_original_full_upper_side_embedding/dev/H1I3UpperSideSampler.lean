import H1I3UpperSideGerms

noncomputable section
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3UpperSide
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic
open FullLowerWindows (denominator denominator_pos denominator_eq)
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
  {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
  {N : NeatFrontier U X} {L A : Path p q} (T : PreparedTipPair R m b N s L A)

def startTime : ℝ := -T.ε/8
def endTime : ℝ := 1+T.ε/8
def upperDomain : Set ℝ := Icc (startTime T) (endTime T)

theorem upperDomain_unit : Icc (0:ℝ) 1 ⊆ upperDomain T := by
  intro t ht
  exact ⟨by unfold startTime; linarith [ht.1,T.ε_pos],
    by unfold endTime; linarith [ht.2,T.ε_pos]⟩

theorem upperExt_in_side_band {t : ℝ} (ht : t ∈ upperDomain T) :
    upperExt T t ∈ sideSet U s ∩ H1.band R m b := by
  by_cases h₀ : t < 0
  · have h : t ∈ leftRealWindow T := by
      have hl : -T.ε/8 ≤ t := ht.1
      exact ⟨by linarith [T.ε_pos],by linarith [T.ε_pos]⟩
    rw [upperExt_left T h]
    have hs := sideLine_mem T.leftBox T.left_norm (leftArgument_mem T h)
    exact ⟨hs.1,(T.left_strict hs.2).2⟩
  by_cases h₁ : 1 < t
  · have h : t ∈ rightRealWindow T := by
      have hr : t ≤ 1+T.ε/8 := ht.2
      exact ⟨by linarith [T.ε_pos],by linarith [T.ε_pos]⟩
    rw [upperExt_right T h]
    have hs := sideLine_mem T.rightBox T.right_norm (rightArgument_mem T h)
    exact ⟨hs.1,(T.right_strict hs.2).2⟩
  let v : I := ⟨t,⟨le_of_not_gt h₀,le_of_not_gt h₁⟩⟩
  exact (upperExt_sample T v).symm ▸ upper_in_side_band T v

theorem upperExt_continuousOn : ContinuousOn (upperExt T) (upperDomain T) := by
  intro t ht
  have hlo : -T.ε/8 ≤ t := ht.1
  have hhi : t ≤ 1+T.ε/8 := ht.2
  by_cases h₀ : t < 7*T.ε/8
  · exact (upperExt_left_germ T ⟨by linarith [T.ε_pos],h₀⟩).1.continuousAt.continuousWithinAt
  by_cases h₁ : 1-7*T.ε/8 < t
  · exact (upperExt_right_germ T ⟨h₁,by linarith [T.ε_pos]⟩).1.continuousAt.continuousWithinAt
  have h : t ∈ Ioo (0:ℝ) 1 :=
    ⟨by linarith [le_of_not_gt h₀,T.ε_pos],by linarith [le_of_not_gt h₁,T.ε_pos]⟩
  have he : upperExt T =ᶠ[𝓝 t] T.upper.extend := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with u hu
    simp [upperExt,not_lt_of_ge hu.1.le,not_lt_of_ge hu.2.le]
  exact (T.upper.continuous_extend.continuousAt.congr he.symm).continuousWithinAt

def upperExtNative (t : upperDomain T) : sideBase U s :=
  sideRead (upperExt T t.val) (upperExt_in_side_band T t.property).1

theorem upperExtNative_continuous : Continuous (upperExtNative T) := by
  apply Continuous.subtype_mk
  exact haPi_smooth.continuous.comp (continuousOn_iff_continuous_domRestrict.mp (upperExt_continuousOn T))

theorem upperExtNative_eq (t : upperDomain T) :
    sideIn U s (upperExtNative T t) = upperExt T t.val := sideIn_read _ _

def phaseCut : ℝ := T.sampleTime (startTime T)
def upperLength : ℝ := (endTime T-startTime T)/denominator (T := T)

theorem upperLength_pos : 0 < upperLength T := by
  apply div_pos _ denominator_pos
  unfold startTime endTime
  linarith [T.ε_pos]

theorem upperLength_lt_one : upperLength T < 1 := by
  apply (div_lt_iff₀ (denominator_pos (T := T))).mpr
  rw [one_mul,denominator_eq]
  unfold startTime endTime
  linarith [T.ε_small]

def upperBounce (u : ℝ) : ℝ :=
  min (u/upperLength T) ((1-u)/(1-upperLength T))

theorem upperBounce_forward {u : ℝ} (hu : u ≤ upperLength T) :
    upperBounce T u = u/upperLength T := by
  apply min_eq_left
  apply (div_le_div_iff₀ (upperLength_pos T) (sub_pos.mpr (upperLength_lt_one T))).mpr
  linarith only [show u*(1-upperLength T)-(1-u)*upperLength T = u-upperLength T by ring,hu]

theorem upperBounce_unit {u : ℝ} (hu : u ∈ Icc 0 1) : upperBounce T u ∈ Icc 0 1 := by
  refine ⟨le_min (div_nonneg hu.1 (upperLength_pos T).le)
    (div_nonneg (sub_nonneg.mpr hu.2) (sub_pos.mpr (upperLength_lt_one T)).le),?_⟩
  by_cases h : u ≤ upperLength T
  · exact (min_le_left ..).trans ((div_le_iff₀ (upperLength_pos T)).mpr (by simpa using h))
  · exact (min_le_right ..).trans ((div_le_iff₀ (sub_pos.mpr (upperLength_lt_one T))).mpr
      (by linarith [lt_of_not_ge h]))

def upperBounceTime (u : I) : upperDomain T := by
  have hw : 0 ≤ endTime T-startTime T := by
    unfold endTime startTime
    linarith [T.ε_pos]
  have h := upperBounce_unit T u.property
  refine ⟨startTime T+(endTime T-startTime T)*upperBounce T u,?_⟩
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw h.1),by
    have hhi := mul_le_mul_of_nonneg_left h.2 hw
    linarith⟩

theorem upperBounceTime_continuous : Continuous (upperBounceTime T) := by
  apply Continuous.subtype_mk
  change Continuous (fun u : I => startTime T+(endTime T-startTime T)*upperBounce T u)
  unfold upperBounce
  fun_prop

def upperBouncePath :
    Path (upperExtNative T (upperBounceTime T 0)) (upperExtNative T (upperBounceTime T 0)) where
  toContinuousMap := ⟨upperExtNative T ∘ upperBounceTime T,
    (upperExtNative_continuous T).comp (upperBounceTime_continuous T)⟩
  source' := rfl
  target' := by
    change upperExtNative T (upperBounceTime T 1) = upperExtNative T (upperBounceTime T 0)
    apply congrArg (upperExtNative T)
    apply Subtype.ext
    have h₀ : upperBounce T 0 = 0 := by
      rw [upperBounce_forward T (upperLength_pos T).le,zero_div]
    have h₁ : upperBounce T 1 = 0 := by
      unfold upperBounce
      rw [sub_self,zero_div,min_eq_right (div_nonneg zero_le_one (upperLength_pos T).le)]
    change startTime T+(endTime T-startTime T)*upperBounce T 1 =
      startTime T+(endTime T-startTime T)*upperBounce T 0
    rw [h₀,h₁]

def upperCurve (θ : ℝ) : sideBase U s :=
  periodicPath (upperBouncePath T) (θ-phaseCut T)

theorem upperCurve_continuous : Continuous (upperCurve T) :=
  (periodicPath_continuous _).comp (continuous_id.sub continuous_const)

theorem upperCurve_periodic : Periodic (upperCurve T) 1 := by
  intro θ
  unfold upperCurve
  rw [show θ+1-phaseCut T = (θ-phaseCut T)+1 by ring,periodicPath_periodic]

theorem upperCurve_fiber {u v : ℝ} (he : circleParam u = circleParam v) :
    upperCurve T u = upperCurve T v := by
  have hs : circleParam (u-phaseCut T) = circleParam (v-phaseCut T) := by
    change (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (u-phaseCut T) =
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) (v-phaseCut T)
    rw [map_sub,map_sub]
    exact congrArg (fun z : Circle1 => z - circleParam (phaseCut T)) he
  exact periodicPath_circle_fiber _ hs

theorem upperPhase_difference (t : ℝ) :
    T.sampleTime t - phaseCut T = (t-startTime T)/denominator (T := T) := by
  unfold phaseCut PreparedTipPair.sampleTime denominator
  ring

theorem upperCurve_forward {t : ℝ} (ht : t ∈ upperDomain T) :
    sideIn U s (upperCurve T (T.sampleTime t)) = upperExt T t := by
  let u := T.sampleTime t - phaseCut T
  have h₀ : 0 ≤ u := by
    rw [show u = _ from upperPhase_difference T t]
    exact div_nonneg (sub_nonneg.mpr ht.1) (denominator_pos (T := T)).le
  have h₁ : u ≤ upperLength T := by
    rw [show u = _ from upperPhase_difference T t]
    exact div_le_div_of_nonneg_right (sub_le_sub_right ht.2 _) (denominator_pos (T := T)).le
  have hu : u < 1 := h₁.trans_lt (upperLength_lt_one T)
  let v : I := ⟨u,⟨h₀,hu.le⟩⟩
  change sideIn U s (periodicPath (upperBouncePath T) v) = upperExt T t
  rw [periodicPath_agrees _ v hu]
  change sideIn U s (upperExtNative T (upperBounceTime T v)) = upperExt T t
  rw [upperExtNative_eq]
  apply congrArg (upperExt T)
  change startTime T+(endTime T-startTime T)*upperBounce T u = t
  rw [upperBounce_forward T h₁,show u = _ from upperPhase_difference T t]
  have hw : endTime T-startTime T ≠ 0 := by unfold startTime endTime; linarith [T.ε_pos]
  have hd := (denominator_pos (T := T)).ne'
  unfold upperLength
  field_simp
  <;> ring

theorem upperCurve_sample (t : I) :
    sideIn U s (upperCurve T (T.sampleTime t)) = T.upper t :=
  (upperCurve_forward T (upperDomain_unit T t.property)).trans (upperExt_sample T t)

end Poincare4D.H1.Handle.I3UpperSide
