import Poincare4D.Freedman.Casson.FiniteCancellation.ProfileStandardization
import Poincare4D.Freedman.Casson.FiniteCancellation.TorusNormalProfile

/-! An ACTUAL same-sphere normalization of the original entire corrected
retained solid torus. All longitude and closed normal-disk parameters are
preserved. The target radius is arbitrary in (0,1). -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonTorusPair
open Set Metric Filter Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open StandardKirbyReference CassonTorusProfile CassonOuterShrink
open CoreFramedTubeBridge.GeneratorRadiusChange
open Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

/-- Literal normal-parameter rescaling to the prescribed standard tube. -/
def standardNormal {r : ℝ} (hr : 0<r) (w : closedBall (0:Plane) normalRadius) :
    closedBall (0:Plane) r :=
  ⟨(r/normalRadius) • (w:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg
      (div_pos hr (by norm_num [normalRadius])).le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property)
      (div_pos hr (by norm_num [normalRadius])).le).trans_eq
        (div_mul_cancel₀ r (by norm_num [normalRadius]))⟩

private def finiteScaled {c : ℝ} (hc : 0<c) (hc1 : c≤1) (p : FiniteKinkPorts.OuterTorus 1) :
    FiniteKinkPorts.OuterTorus 1 :=
  (p.1,⟨c • (p.2:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.property) hc.le).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hc1
        (by norm_num [normalRadius] : 0≤normalRadius))))⟩)

private theorem actual_shrink_parameters (sign : Fin 1→Bool) {c : ℝ} (hc : 0<c) (hc1 : c≤1) :
    ∃A : S3≃ₜS3, ∀p : FiniteKinkPorts.OuterTorus 1,
      A (actualCorrectedPoint sign p)=actualCorrectedPoint sign (finiteScaled hc hc1 p) := by
  obtain ⟨A,hA,_⟩:=exists_actual_outer_shrink sign hc hc1
  refine ⟨A,?_⟩
  intro p
  change A (finiteOuter sign (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist sign p)))=_
  rw [hA]
  apply congrArg (finiteOuter sign)
  apply Prod.ext
  · change (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign p)).1=
      (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign (finiteScaled hc hc1 p))).1
    apply Subtype.ext
    rw [FiniteSingleCancellation.outerCoordinates_base,FiniteSingleCancellation.outerCoordinates_base,
      FiniteCorrectedOuterMark.markingTwist_base,FiniteCorrectedOuterMark.markingTwist_base]
    rfl
  · apply Subtype.ext
    change c • ((FiniteCorrectedOuterMark.markingTwist sign p).2:Plane)=
      ((FiniteCorrectedOuterMark.markingTwist sign (finiteScaled hc hc1 p)).2:Plane)
    rw [FiniteCorrectedOuterMark.markingTwist_normal,FiniteCorrectedOuterMark.markingTwist_normal]
    change c • (((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1))^
      (FiniteCorrectedOuterMark.correction sign):Circle)*(p.2:Plane))=
      ((FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1))^
        (FiniteCorrectedOuterMark.correction sign):Circle)*(c • (p.2:Plane))
    simp only [Complex.real_smul]
    ring

private theorem exists_normal_expansion {r c : ℝ} (hr : 0<r) (hr1 : r<1)
    (hc : 0<c) (hc1 : c≤1) :
    ∃B : S3≃ₜS3, ∀w : closedBall (0:Plane) normalRadius, ∀θ : Circle,
      B (sphereProductChart (⟨c • (w:Plane),by
        rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hc.le]
        exact ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property) hc.le).trans
          (show c*normalRadius≤normalRadius from by
            simpa only [one_mul] using (mul_le_mul_of_nonneg_right hc1
              (by norm_num [normalRadius] : 0≤normalRadius)))).trans_lt (by norm_num [normalRadius])⟩,θ))=
        sphereProductChart (⟨standardNormal hr w,mem_ball_zero_iff.mpr
          ((mem_closedBall_zero_iff.mp (standardNormal hr w).property).trans_lt hr1)⟩,θ) := by
  let R := c*normalRadius
  let m := max r R
  let S := (m+1)/2
  have hR : 0<R := mul_pos hc (by norm_num [normalRadius])
  have hm1 : m<1 := max_lt hr1 (by
    dsimp [R]
    exact (mul_le_mul_of_nonneg_right hc1 (by norm_num [normalRadius] : 0≤normalRadius)).trans_lt
      (by norm_num [normalRadius]))
  have hmS : m<S := by dsimp [S];linarith
  have hRS : R<S := (le_max_right _ _).trans_lt hmS
  have hrS : r<S := (le_max_left _ _).trans_lt hmS
  have hS1 : S<1 := by dsimp [S];linarith
  let F := normalHomeomorph hR hRS ⟨r,hr,hrS⟩
  have hfix : EqOn F id (closedBall (0:Plane) S)ᶜ := by
    intro z hz
    apply normalHomeomorph_outer hR hRS ⟨r,hr,hrS⟩
    exact (not_le.mp (fun h=>hz (mem_closedBall_zero_iff.mpr h))).le
  have hKt : closedBall (0:Plane) S⊆ball (0:Plane) 1 :=
    fun _ h=>mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp h).trans_lt hS1)
  obtain ⟨B,hB⟩:=exists_sphere_product_extension F _ (isCompact_closedBall _ _) hKt hfix
  refine ⟨B,?_⟩
  intro w θ
  rw [hB]
  apply congrArg sphereProductChart
  apply Prod.ext
  · apply Subtype.ext
    have hn : ‖c • (w:Plane)‖≤R := by
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property) hc.le
    change normalHomeomorph hR hRS ⟨r,hr,hrS⟩ (c • (w:Plane))=(r/normalRadius) • (w:Plane)
    rw [normalHomeomorph_inner hR hRS ⟨r,hr,hrS⟩ hn,smul_smul]
    congr 1
    dsimp [R,ratio]
    field_simp [hc.ne',show normalRadius≠0 by norm_num [normalRadius]]
  · rfl

/-- The original ACTUAL corrected retained torus, with every longitude and
entire closed normal-disk parameter, is carried by a genuine same-S3 ambient
homeomorphism to the independent canonical product tube. This is sign-only;
no product comparison, framing, disk or ambient homeomorphism is an input. -/
theorem exists_actual_torus_standardization (sign : Fin 1→Bool) {r : ℝ}
    (hr : 0<r) (hr1 : r<1) :
    ∃B : S3≃ₜS3, ∀p : FiniteKinkPorts.OuterTorus 1,
      B (actualCorrectedPoint sign p)=sphereHomeomorph
        (tube r hr hr1 (FiniteOuterCoordinates.circleCoordinate 1 p.1,standardNormal hr p.2)) := by
  obtain ⟨G,Q,hQi,hQb,hformula⟩:=exists_actual_torus_profile sign
  have hG (p : FiniteKinkPorts.OuterTorus 1) :
      G (actualCorrectedPoint sign p)=sphereProductChart
        (⟨Q p.2,mem_ball_zero_iff.mpr (hQb p.2)⟩,
          FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1)) := by
    apply sphereHomeomorph.symm.injective
    apply Subtype.ext
    exact hformula p
  obtain ⟨H,ε,hε,hH⟩:=exists_profile_standardization Q hQi hQb
  let c := min (1/2:ℝ) (ε/(2*normalRadius))
  have hc : 0<c := lt_min (by norm_num) (div_pos hε (by norm_num [normalRadius]))
  have hc1 : c≤1 := (min_le_left _ _).trans (by norm_num)
  have hcε : c*normalRadius≤ε/2 := by
    calc
      c*normalRadius≤(ε/(2*normalRadius))*normalRadius :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num [normalRadius])
      _=ε/2 := by norm_num [normalRadius];ring
  obtain ⟨A,hA⟩:=actual_shrink_parameters sign hc hc1
  obtain ⟨D,hD⟩:=exists_normal_expansion hr hr1 hc hc1
  refine ⟨((A.trans G).trans H).trans D,?_⟩
  intro p
  have hwε : ‖((finiteScaled hc hc1 p).2:Plane)‖<ε := by
    change ‖c • (p.2:Plane)‖<ε
    rw [norm_smul,Real.norm_of_nonneg hc.le]
    exact ((mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.property) hc.le).trans hcε).trans_lt (by linarith)
  change D (H (G (A (actualCorrectedPoint sign p))))=_
  rw [hA,hG,hH _ hwε]
  change D (sphereProductChart (⟨c • (p.2:Plane),_⟩,
    FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1)))=_
  rw [hD]
  exact sphereProductChart_tube hr hr1
    (FiniteOuterCoordinates.circleCoordinate 1 p.1,standardNormal hr p.2)

end Poincare4D.CassonTorusPair
