import PatchedNativeBandTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualPatchedNativeBandChart
open CleanArcRealization WhitneyBoundaryRealization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualCollarImmersionBridge
open ActualNativeAdaptedStationaryChart ActualNativeStationaryChartClean
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

/-- Compact inverse-function selection retains the SAME F. All subsequent
model conversion, composition and source restrictions preserve its representative. -/
theorem patchedNativeBandChartTarget_holds : patchedNativeBandChartTarget := by
  intro X _ _ Φ F O hF hO hKO hlocal hinj hmaps
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ,FourSpace) 𝓘(ℝ,FourSpace) ∞ F movingZero := by
    rintro ⟨p,⟨t,ht,rfl⟩⟩
    exact hlocal t ht
  have hne : movingZero.Nonempty := ⟨boundaryAxis 0,0,by norm_num,rfl⟩
  obtain ⟨E,hKE,hE⟩ := DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
    hloc isCompact_movingZero hne hinj
  let EP := productModelChart E
  let A := EP.trans Φ
  let V : Set FourSpace := O ∩ F ⁻¹' Φ.source
  have hV : IsOpen V := hO.inter (Φ.open_source.preimage hF.continuous)
  let D := (targetWindow A.symm V hV).symm
  have hD : (D : FourSpace → X) = Φ ∘ F := by
    funext p
    change Φ (E p) = Φ (F p)
    exact congrArg Φ (congrFun hE p)
  have hKD : movingZero ⊆ D.source := by
    intro p hp
    refine ⟨⟨hKE hp,?_⟩,hKO hp,hmaps hp⟩
    change E p ∈ Φ.source
    rw [congrFun hE p]
    exact hmaps hp
  have hDO : D.source ⊆ O := fun _ hp => hp.2.1
  have hFsource : MapsTo F D.source Φ.source := fun _ hp => hp.2.2
  obtain ⟨ε,hε,hroom⟩ := isCompact_movingZero.exists_cthickening_subset_open D.open_source hKD
  refine ⟨D,hD,hKD,hDO,hFsource,?_,ε,hε,hroom⟩
  intro p hp
  have he : D p = Φ (F p) := congrFun hD p
  have hx : D p ∈ Φ.target := by
    rw [he]
    exact Φ.map_source (hFsource hp)
  refine ⟨he,?_,Φ.right_inv hx⟩
  rw [he]
  exact Φ.left_inv (hFsource hp)

end Poincare4D.ActualPatchedNativeBandChart
