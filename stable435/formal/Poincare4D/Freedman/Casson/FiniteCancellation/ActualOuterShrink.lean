import Poincare4D.Freedman.Casson.FiniteCancellation.OuterTorusInterior
import DifferentialGeometry.Topology.Homeomorph.ExtensionByIdentity

/-! A genuine ambient S3 homeomorphism shrinking EVERY original retained
solid-torus normal parameter by the same positive scalar, without a twist. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonOuterShrink
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CoreFramedTubeBridge.GeneratorRadiusChange
open Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

variable {k : ℝ}

private def shrinkPlane (hk : 0<k) (hk1 : k≤1) : Plane ≃ₜ Plane :=
  normalHomeomorph (by norm_num [normalRadius] : 0<normalRadius)
    (by norm_num [normalRadius] : normalRadius<3*normalRadius/2)
    ⟨k*normalRadius,mul_pos hk (by norm_num [normalRadius]),by
      have h := mul_le_mul_of_nonneg_right hk1 (by norm_num [normalRadius] : 0≤normalRadius)
      norm_num [normalRadius] at h ⊢
      linarith⟩

private theorem shrinkPlane_inner (hk : 0<k) (hk1 : k≤1) (w : Plane)
    (hw : ‖w‖≤normalRadius) : shrinkPlane hk hk1 w=k • w := by
  rw [shrinkPlane,normalHomeomorph_inner _ _ _ hw]
  change (k*normalRadius/normalRadius) • w=k • w
  rw [mul_div_cancel_right₀ _ (by norm_num [normalRadius])]

private theorem shrinkPlane_outer (hk : 0<k) (hk1 : k≤1) (w : Plane)
    (hw : 3*normalRadius/2≤‖w‖) : shrinkPlane hk hk1 w=w :=
  normalHomeomorph_outer _ _ _ hw

private theorem shrinkPlane_ball (hk : 0<k) (hk1 : k≤1) :
    shrinkPlane hk hk1 '' closedBall (0:Plane) (2*normalRadius)=closedBall 0 (2*normalRadius) := by
  have hfix (w : Plane) (hw : 2*normalRadius≤‖w‖) : shrinkPlane hk hk1 w=w :=
    shrinkPlane_outer hk hk1 w ((by norm_num [normalRadius] : 3*normalRadius/2≤2*normalRadius).trans hw)
  apply Subset.antisymm
  · rintro _ ⟨w,hw,rfl⟩
    rw [mem_closedBall_zero_iff] at hw ⊢
    by_contra hn
    have he := (shrinkPlane hk hk1).injective (hfix (shrinkPlane hk hk1 w) (le_of_not_ge hn))
    exact hn (by rw [he]; exact hw)
  · intro w hw
    refine ⟨(shrinkPlane hk hk1).symm w,?_,Homeomorph.apply_symm_apply _ _⟩
    rw [mem_closedBall_zero_iff]
    by_contra hn
    have he := hfix ((shrinkPlane hk hk1).symm w) (le_of_not_ge hn)
    rw [Homeomorph.apply_symm_apply] at he
    exact hn (he ▸ mem_closedBall_zero_iff.mp hw)

private def thickShrink (hk : 0<k) (hk1 : k≤1) : ThickTorus ≃ₜ ThickTorus :=
  (Homeomorph.refl _).prodCongr (((shrinkPlane hk hk1).image _).trans
    (Homeomorph.setCongr (shrinkPlane_ball hk hk1)))

def scaledOuterParameter (hk : 0<k) (hk1 : k≤1) (p : OuterTorus) : OuterTorus :=
  (p.1,⟨k • (p.2:Plane),mem_closedBall_zero_iff.mpr (by
    rw [norm_smul,Real.norm_of_nonneg hk.le]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.property) hk.le).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hk1
        (by norm_num [normalRadius] : 0≤normalRadius))))⟩)

/-- Ambient compression of the full original retained solid torus in the
same sphere. The complete closed normal disk is transported pointwise. -/
theorem exists_actual_outer_shrink (sign : Fin 1→Bool) (hk : 0<k) (hk1 : k≤1) :
    ∃ H : S3 ≃ₜ S3,
      (∀p : OuterTorus,H (finiteOuter sign p)=finiteOuter sign (scaledOuterParameter hk hk1 p)) ∧
      (∀x∉interior (range (thickOuter sign)),H x=x) := by
  obtain ⟨H,hH,hfix⟩ := exists_homeomorph_extension_of_isClosedEmbedding
    (isClosedEmbedding_thickOuter sign) (thickShrink hk hk1) (by
      intro p hp
      refine Prod.ext rfl (Subtype.ext ?_)
      change shrinkPlane hk hk1 (p.2:Plane)=(p.2:Plane)
      apply shrinkPlane_outer hk hk1
      rw [thickOuter_frontier_norm sign p hp]
      norm_num [normalRadius])
  refine ⟨H,?_,hfix⟩
  intro p
  rw [←thickOuter_original sign p,hH]
  have he : thickShrink hk hk1 (originalInclusion p)=
      originalInclusion (scaledOuterParameter hk hk1 p) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    exact shrinkPlane_inner hk hk1 p.2 (mem_closedBall_zero_iff.mp p.2.property)
  rw [he,thickOuter_original]

end Poincare4D.CassonOuterShrink
