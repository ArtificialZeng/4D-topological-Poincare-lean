import B2SOriginalUpperProfile
import B2SProfileLowerAxis

noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {X : OneCrossing C} (B : OriginalLowerModelTube X) (T : OriginalUpperModelTube X)

def qProfileBandCenter : ℝ := (B.sectionData.cp + T.cq) / 2

def qProfileBandWidth : ℝ := (T.cq - B.sectionData.cp) / 16

theorem qProfileBandWidth_pos : 0 < qProfileBandWidth B T := by
  unfold qProfileBandWidth
  linarith [originalProfile_cuts_ordered B T]

theorem qProfileBand_heights {s : ℝ}
    (hs : s ∈ Icc (qProfileBandCenter B T - 3 * qProfileBandWidth B T)
      (qProfileBandCenter B T + 3 * qProfileBandWidth B T)) :
    S.f C.p < B.sectionData.cp ∧ B.sectionData.cp < s ∧
      s < T.cq ∧ T.cq < S.f C.q - qProfileEpsilon T := by
  have h1 := hs.1
  have h2 := hs.2
  unfold qProfileBandCenter qProfileBandWidth at h1 h2
  refine ⟨B.sectionData.cut_lower, ?_, ?_, qProfile_height_clearance T⟩ <;>
    linarith [originalProfile_cuts_ordered B T]

theorem qProfileBand_has_unique_orbit_time {s : ℝ}
    (hs : s ∈ Icc (qProfileBandCenter B T - 3 * qProfileBandWidth B T)
      (qProfileBandCenter B T + 3 * qProfileBandWidth B T)) :
    ∃! t : ℝ, S.f (X.gamma t) = s := by
  have h := qProfileBand_heights B T hs
  have hanti := upper_crossing_height_strictAnti X
  have hlt : T.τ ≤ B.sectionData.τ := by
    by_contra! he
    have ht : S.f (X.gamma T.τ) < S.f (X.gamma B.sectionData.τ) := hanti he
    rw [B.sectionData.section_height, T.section_height] at ht
    exact ht.not_ge (h.2.1.trans h.2.2.1).le
  have hγ : Continuous X.gamma :=
    (C.flow.integral (X.gamma 0)).continuous.congr fun t => by simpa using (X.orbit t 0).symm
  have hcont : Continuous (S.f ∘ X.gamma) := S.smooth.continuous.comp hγ
  have hr : s ∈ Icc ((S.f ∘ X.gamma) B.sectionData.τ) ((S.f ∘ X.gamma) T.τ) := by
    change s ∈ Icc (S.f (X.gamma B.sectionData.τ)) (S.f (X.gamma T.τ))
    rw [B.sectionData.section_height, T.section_height]
    exact ⟨h.2.1.le, h.2.2.1.le⟩
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' hlt hcont.continuousOn hr
  exact ⟨t, ht, fun u hu => hanti.injective (hu.trans ht.symm)⟩

local notation "dq" => upperNativeChart C
local notation "Q" => upperExtendedModelChart C T.cq
local notation "e₀" => upperSectionDirection T

/-- The actual upper tube has positive axial radius and a positive square-root
discriminant on the same crossing, with the correction already zero. -/
theorem qProfile_tube_axis {x : W U} (hq : x ∈ upperModelDomain C T.cq T.ρ)
    (hcross : x ∈ range X.gamma) :
    qArc (dq).hk e₀ (Q x) = Real.sqrt (2 * (S.f C.q - S.f x)) ∧
    qProfileCutoff T < qArc (dq).hk e₀ (Q x) ∧
    x ∈ qProfileDomain T ∧
    qProfileSqSum C - (qArc (dq).hk e₀ (Q x)) ^ 2 = 2 * (S.f x - S.f C.p) := by
  have hArc : qArc (dq).hk e₀ (Q x) = Real.sqrt (2 * (S.f C.q - S.f x)) := by
    rw [upperTube_coord_on_crossing T hq hcross,
      qArc_recombine (dq).hk e₀ (upperSectionDirection_norm T)]
  have hxs : S.f x < T.cq := hq.1.1
  have hgap : 0 < S.f C.q - S.f x := sub_pos.mpr (hxs.trans T.cut_lt)
  have hp : S.f C.p < S.f x := by
    obtain ⟨t,rfl⟩ := hcross
    exact (originalOrbit_strict_heights X t).1
  have hcut : qProfileCutoff T < qArc (dq).hk e₀ (Q x) := by
    rw [hArc]
    exact (qProfileCutoff_lt_anchor T).trans_le (Real.sqrt_le_sqrt (by linarith))
  have hsq : (qArc (dq).hk e₀ (Q x)) ^ 2 = 2 * (S.f C.q - S.f x) := by
    rw [hArc, Real.sq_sqrt (by positivity)]
  refine ⟨hArc, hcut, ⟨Or.inr hq, ?_, ?_⟩, ?_⟩
  · linarith [qProfileRadius_pos C, qProfileCutoff_pos T]
  · rw [hsq, qProfileSqSum]
    linarith
  · rw [hsq, qProfileSqSum]
    ring

/-- Both coordinates are evaluated at one point of the original orbit. The
two memberships are the local chart hypotheses supplied by the common band. -/
theorem qHeightCoordinate_eq_lowerArc {x : W U}
    (hq : x ∈ upperModelDomain C T.cq T.ρ)
    (hp : x ∈ lowerExtendedModelDomain C B.sectionData.cp B.sectionData.ρ)
    (hcross : x ∈ range X.gamma) :
    qHeightCoordinate T x = lowerArc X B.tail.T (lowerExtendedModelChart C B.sectionData.cp x) := by
  have h := (qProfile_tube_axis T hq hcross).1
  have hx : S.f x < T.cq := hq.1.1
  change qHeightProfile T (qArc (dq).hk e₀ (Q x)) = _
  rw [h, qHeightProfile_calibrates T ((hx.trans (qProfile_height_clearance T)).le),
    lowerExtended_pArc_on_crossing B hp hcross]

/-- On the central height interval the actual q-axis radius has explicit
bounds with a positive lower radicand margin. -/
theorem qProfile_band_axis_bounds {x : W U}
    (hq : x ∈ upperModelDomain C T.cq T.ρ) (hcross : x ∈ range X.gamma)
    (hs : S.f x ∈ Icc (qProfileBandCenter B T - 3 * qProfileBandWidth B T)
      (qProfileBandCenter B T + 3 * qProfileBandWidth B T)) :
    Real.sqrt (2 * (S.f C.q - (qProfileBandCenter B T + 3 * qProfileBandWidth B T))) ≤
      qArc (dq).hk e₀ (Q x) ∧
    0 < 2 * ((qProfileBandCenter B T - 3 * qProfileBandWidth B T) - S.f C.p) ∧
    2 * ((qProfileBandCenter B T - 3 * qProfileBandWidth B T) - S.f C.p) ≤
      qProfileSqSum C - (qArc (dq).hk e₀ (Q x)) ^ 2 := by
  have h := qProfile_tube_axis T hq hcross
  have hl := qProfileBand_heights B T (left_mem_Icc.mpr (by linarith [qProfileBandWidth_pos B T]))
  have hlo : qProfileBandCenter B T - 3 * qProfileBandWidth B T ≤ S.f x := hs.1
  have hhi : S.f x ≤ qProfileBandCenter B T + 3 * qProfileBandWidth B T := hs.2
  refine ⟨?_, ?_, ?_⟩
  · rw [h.1]
    exact Real.sqrt_le_sqrt (by linarith)
  · linarith [hl.1, hl.2.1]
  · rw [h.2.2.2]
    linarith

end Poincare4D.B2S
