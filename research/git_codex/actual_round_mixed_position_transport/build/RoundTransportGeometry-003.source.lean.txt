import RoundTransportTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric
open scoped Manifold ContDiff
namespace Poincare4D.ActualRoundMixedTransport
open ManifoldRelativeImmersion WholeWhitneyCollar ActualCollarImmersionBridge
open ActualImmersionSelfPairs ActualNativeDualClearingNext ActualRoundLensSource

def roundToOriginal (α : ℂ → WholeWhitneyCollar.Plane) : ℂ → ℂ :=
  fun z => planeCoordinates.symm (α z)

variable (h : (closedBall (0:ℂ) 1) ≃ₜ Lens)
variable (hh : ∀ z, (h z).val = roundLensFormula z.val)
variable (hi : ∀ z : closedBall (0:ℂ) 1,
  z.val ∈ ball (0:ℂ) 1 ↔ (h z).val ∈ interior lens)
variable (α : ℂ → WholeWhitneyCollar.Plane)
variable (hα : EqOn α roundLensFormula (closedBall (0:ℂ) 1))

include h hh hα

theorem source_mem (z : ℂ) (hz : z ∈ closedBall (0:ℂ) 1) :
    roundToOriginal α z ∈ planeCoordinates ⁻¹' lens := by
  change planeCoordinates (planeCoordinates.symm (α z)) ∈ lens
  rw [planeCoordinates.apply_symm_apply, hα hz, ← hh ⟨z,hz⟩]
  exact (h ⟨z,hz⟩).property

theorem source_injective : InjOn (roundToOriginal α) (closedBall (0:ℂ) 1) := by
  intro z hz w hw he
  apply congrArg Subtype.val (h.injective (a₁:=⟨z,hz⟩) (a₂:=⟨w,hw⟩) ?_)
  apply Subtype.ext
  rw [hh, hh, ← hα hz, ← hα hw]
  exact planeCoordinates.symm.injective he

include hi in
theorem source_interior (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    roundToOriginal α z ∈ planeCoordinates ⁻¹' interior lens := by
  have hzc := ball_subset_closedBall hz
  have hp := (hi ⟨z,hzc⟩).mp hz
  change planeCoordinates (planeCoordinates.symm (α z)) ∈ interior lens
  simpa only [planeCoordinates.apply_symm_apply, hα hzc, ← hh ⟨z,hzc⟩] using hp

omit h hh hα in
theorem corners_not_interior {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : z ∉ roundCorners := by
  intro hc
  simp only [roundCorners, mem_insert_iff, mem_singleton_iff] at hc
  rcases hc with rfl | rfl <;> simp at hz

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable (β : ℂ → X)

omit [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X] in
theorem finite_round_pairs
    (hp : (selfPairs β (planeCoordinates ⁻¹' lens)).Finite) :
    (selfPairs (roundDiskMap β α) (closedBall (0:ℂ) 1)).Finite := by
  apply Set.Finite.of_injOn (f:=fun q : ℂ × ℂ => (roundToOriginal α q.1, roundToOriginal α q.2))
    (t:=selfPairs β (planeCoordinates ⁻¹' lens)) ?_ ?_ hp
  · rintro q ⟨hq1,hq2,hne,he⟩
    exact ⟨source_mem h hh α hα _ hq1,source_mem h hh α hα _ hq2,
      fun eq => hne (source_injective h hh α hα hq1 hq2 eq),he⟩
  · intro q hq r hr he
    apply Prod.ext
    · exact source_injective h hh α hα hq.1 hr.1 (congrArg Prod.fst he)
    · exact source_injective h hh α hα hq.2.1 hr.2.1 (congrArg Prod.snd he)

theorem finite_round_exceptions
    (hp : (selfPairs β (planeCoordinates ⁻¹' lens)).Finite) :
    (roundExceptionSet (roundDiskMap β α)).Finite := by
  exact ((Set.finite_singleton (1:ℂ)).insert (-1)).union
    ((finite_round_pairs h hh α hα β hp).image Prod.fst)

omit h hh hα in
theorem round_unique_off_exceptions {z : ℂ} (hz : z ∈ closedBall (0:ℂ) 1)
    (he : z ∉ roundExceptionSet (roundDiskMap β α)) :
    ∀ w ∈ closedBall (0:ℂ) 1, roundDiskMap β α w = roundDiskMap β α z → w = z := by
  intro w hw hv
  by_contra hn
  apply he
  right
  exact ⟨(z,w),⟨hz,hw,Ne.symm hn,hv.symm⟩,rfl⟩

include hi in
omit [T2Space X] [IsManifold JFour ∞ X] in
theorem finite_round_hits (f : DifferentialGeometry.Topology.CellBoundary 3 → X)
    (hp : originalInteriorSheetPosition β f) :
    {z : ℂ | ‖z‖ < 1 ∧ roundDiskMap β α z ∈ range f}.Finite := by
  apply Set.Finite.of_injOn (f:=roundToOriginal α)
    (t:=Prod.fst '' originalInteriorSheetPairs β f) ?_ ?_ (hp.1.image Prod.fst)
  · rintro z ⟨hz,⟨x,hx⟩⟩
    exact ⟨(roundToOriginal α z,x),
      ⟨source_interior h hh hi α hα z (mem_ball_zero_iff.mpr hz),hx.symm⟩,rfl⟩
  · intro z hz w hw he
    exact source_injective h hh α hα (mem_closedBall_zero_iff.mpr hz.1.le)
      (mem_closedBall_zero_iff.mpr hw.1.le) he

include hi in
theorem round_hits_avoid_exceptions (f : DifferentialGeometry.Topology.CellBoundary 3 → X)
    (hp : originalInteriorSheetPosition β f)
    (z : ℂ) (hz : ‖z‖ < 1) (hf : roundDiskMap β α z ∈ range f) :
    z ∉ roundExceptionSet (roundDiskMap β α) := by
  intro he
  rcases he with hc | ⟨p,hp',hpx⟩
  · exact corners_not_interior (mem_ball_zero_iff.mpr hz) hc
  · obtain ⟨x,hx⟩ := hf
    have hpair : (roundToOriginal α z,x) ∈ originalInteriorSheetPairs β f :=
      ⟨source_interior h hh hi α hα z (mem_ball_zero_iff.mpr hz),hx.symm⟩
    have hh1 := hp.2.2 _ hpair _ (source_mem h hh α hα _ hp'.2.1)
    have hv : β (roundToOriginal α p.2) = β (roundToOriginal α z) := by
      change roundDiskMap β α p.2 = roundDiskMap β α z
      exact hp'.2.2.2.symm.trans (congrArg (roundDiskMap β α) hpx)
    have hw := source_injective h hh α hα hp'.2.1
      (mem_closedBall_zero_iff.mpr hz.le) (hh1 hv)
    exact hp'.2.2.1 (hpx.trans hw.symm)

end Poincare4D.ActualRoundMixedTransport
