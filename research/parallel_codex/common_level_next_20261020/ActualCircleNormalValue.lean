import ActualIndexTwoAttachingTube
import ActualJointCurveAvoidingBelt
import ActualRestrictedNormalProducts

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCommonLevelNext
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualIndexTwoAttachingTubeClearance NormalTubeParallelTransversality
open ActualTubeParallelAmbientIsotopy

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace Y] [ChartedSpace E1 Y]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (f : Y → X) (hf : ContMDiff 𝓘(ℝ,E1) (𝓡∂ 4) ∞ f)

/-- Original circle domain in the old tube, retaining the actual E1 model. -/
def circleNormalDomain : Opens Y := ⟨f ⁻¹' O,O.isOpen.preimage hf.continuous⟩
def circleNormalLift (v : circleNormalDomain O f hf) : O := ⟨f v.val,v.property⟩
def circleNormalReading (v : circleNormalDomain O f hf) : E2 :=
  (T.symm (circleNormalLift O f hf v)).1.val

theorem circleNormalReading_smooth :
    ContMDiff 𝓘(ℝ,E1) 𝓘(ℝ,E2) ∞ (circleNormalReading O T f hf) := by
  have hl : ContMDiff 𝓘(ℝ,E1) (𝓡∂ 4) ∞ (circleNormalLift O f hf) := by
    apply (ContMDiff.subtypeVal_comp_iff O (circleNormalLift O f hf)).mp
    exact hf.comp (contMDiff_subtype_val (I:=𝓘(ℝ,E1)) (U:=circleNormalDomain O f hf))
  exact (normalBall_val_smooth r).comp (contMDiff_fst.comp (T.symm.contMDiff.comp hl))

def circleNormalReadingCore (δ : ℝ) : Set (circleNormalDomain O f hf) :=
  {v | ‖circleNormalReading O T f hf v‖ ≤ δ}

theorem circleNormalReadingCore_image (δ : ℝ) :
    (Subtype.val : circleNormalDomain O f hf → Y) '' circleNormalReadingCore O T f hf δ =
      f ⁻¹' (wholeTube O T '' normalClosedProduct (r:=r) δ) := by
  ext v
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨T.symm (circleNormalLift O f hf w),hw,?_⟩
    exact congrArg Subtype.val (T.apply_symm_apply (circleNormalLift O f hf w))
  · rintro ⟨w,hw,heq⟩
    have hv : f v ∈ O := heq ▸ (T w).property
    let v' : circleNormalDomain O f hf := ⟨v,hv⟩
    have hl : circleNormalLift O f hf v' = T w := Subtype.ext heq.symm
    refine ⟨v',?_,rfl⟩
    change ‖(T.symm (circleNormalLift O f hf v')).1.val‖ ≤ δ
    rw [hl,T.symm_apply_apply]
    exact hw

variable [T2Space X] [CompactSpace Y] [IsManifold 𝓘(ℝ,E1) ∞ Y]

omit [IsManifold 𝓘(ℝ,E1) ∞ Y] in
theorem circleNormalReadingCore_compact {δ : ℝ} (hδ : δ < r) :
    IsCompact (circleNormalReadingCore O T f hf δ) := by
  have hi : IsCompact (wholeTube O T '' normalClosedProduct (r:=r) δ) :=
    (normalClosedProduct_compact hδ).image (wholeTube_continuous O T)
  have hk : IsCompact (f ⁻¹' (wholeTube O T '' normalClosedProduct (r:=r) δ)) :=
    (hi.isClosed.preimage hf.continuous).isCompact
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [circleNormalReadingCore_image]
  exact hk

omit [T2Space X] [CompactSpace Y] [IsManifold 𝓘(ℝ,E1) ∞ Y] in
/-- The real original circle tangent fiber has dimension one, so its actual
normal reading can never have surjective derivative into E2. -/
theorem circleNormalReading_not_surjective (v : circleNormalDomain O f hf) :
    ¬ Surjective (mfderiv 𝓘(ℝ,E1) 𝓘(ℝ,E2) (circleNormalReading O T f hf) v) := by
  intro h
  have hh := LinearMap.finrank_le_finrank_of_surjective
    (f:=(mfderiv 𝓘(ℝ,E1) 𝓘(ℝ,E2) (circleNormalReading O T f hf) v).toLinearMap) h
  have hs : Module.finrank ℝ (TangentSpace 𝓘(ℝ,E1) v) = 1 := by
    change Module.finrank ℝ E1 = 1
    simp [E1]
  have ht : Module.finrank ℝ
      (TangentSpace 𝓘(ℝ,E2) (circleNormalReading O T f hf v)) = 2 := by
    change Module.finrank ℝ E2 = 2
    simp [E2]
  rw [ht,hs] at hh
  omega

include hf in
/-- Actual S1-model specialization of the existing curve Sard argument.
It removes the model mismatch without asserting a nonexistent real atlas. -/
theorem exists_small_circle_avoiding_normal_slice (hr : 0 < r)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : NormalBall r, ‖a.val‖ < ε ∧ ‖a.val‖ < r/4 ∧
      Disjoint (range (normalSlice O T a)) (range f) := by
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hδr : δ < r := half_lt_self hr
  let bad : Set E2 := (circleNormalReading O T f hf) ''
    {v | v ∈ circleNormalReadingCore O T f hf δ ∧
      ¬ Surjective (mfderiv 𝓘(ℝ,E1) 𝓘(ℝ,E2) (circleNormalReading O T f hf) v)}
  have hbad : volume bad = 0 :=
    (circleNormalReading_smooth O T f hf).sard_of_isCompact
      (circleNormalReadingCore_compact O T f hf hδr) volume
  have hae : ∀ᵐ a ∂volume, a ∉ bad := (measure_eq_zero_iff_ae_notMem).mp hbad
  have hmin : 0 < min ε (r/4) := lt_min hε (by positivity)
  obtain ⟨a,ha,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (measure_ball_pos volume (0:E2) hmin).ne' (ae_restrict_of_ae hae)
  have han : ‖a‖ < min ε (r/4) := by
    simpa only [mem_ball,dist_zero_right] using ha
  have har : ‖a‖ < r := (han.trans_le (min_le_right _ _)).trans (by linarith)
  let a' : NormalBall r := ⟨a,har⟩
  refine ⟨a',han.trans_le (min_le_left _ _),han.trans_le (min_le_right _ _),?_⟩
  apply disjoint_left.mpr
  rintro _ ⟨u,rfl⟩ ⟨v,hv⟩
  have hvo : f v ∈ O := hv ▸ (T (a',u)).property
  let v' : circleNormalDomain O f hf := ⟨v,hvo⟩
  have hl : circleNormalLift O f hf v' = T (a',u) := Subtype.ext hv
  have hread : circleNormalReading O T f hf v' = a := by
    change (T.symm (circleNormalLift O f hf v')).1.val = a
    rw [hl,T.symm_apply_apply]
  apply hgood
  refine ⟨v',⟨?_,circleNormalReading_not_surjective O T f hf v'⟩,hread⟩
  change ‖circleNormalReading O T f hf v'‖ ≤ δ
  rw [hread]
  exact (han.trans_le (min_le_right _ _)).le.trans (by dsimp [δ];linarith)

end Poincare4D.ActualCommonLevelNext
