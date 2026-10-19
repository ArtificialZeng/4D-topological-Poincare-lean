import Poincare4D.CocoreHemisphereChart
import Poincare4D.CutPlaneRoof

/-! Exact reading of normalized physical long-arm coordinates in the
same complete co-core hemisphere chart. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutTubeSeamRead
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge ParentHalfOutsideCollar CutPlaneRoof
abbrev S3 := sphere (0 : ClosedCrossBall.E4) 1

private theorem unsigned_coordinates (negative b : Bool) (p : S3)
    (v : KinkyPlumbing.Ambient)
    (hp : (p : ClosedCrossBall.E4) = ClosedCrossBall.coordinates
      (if b then KinkyPlumbing.signedSwap negative v else v)) :
    ((CocoreSphereChart.signedSphere negative b).symm
      (StandardKirbyReference.sphereHomeomorph.symm p)).val = v := by
  have he : (StandardKirbyReference.sphereHomeomorph.symm p).val =
      (if b then KinkyPlumbing.signedSwap negative v else v) := by
    apply StandardKirbyReference.realCoordinates.injective
    change StandardKirbyReference.realCoordinates
      (StandardKirbyReference.realCoordinates.symm (p : ClosedCrossBall.E4)) = _
    rw [Homeomorph.apply_symm_apply]
    exact hp
  change (if b then KinkyPlumbing.signedSwap negative
    (StandardKirbyReference.sphereHomeomorph.symm p).val
    else (StandardKirbyReference.sphereHomeomorph.symm p).val) = _
  rw [he]
  cases b
  · rfl
  · exact KinkyPlumbing.signedSwap_involutive negative v

/-- Positive common normalization cancels from both actual inverse-chart
readings. No chart-coordinate equality is assumed. -/
theorem chart_eq_of_scaled_physical (negative b : Bool) (p : S3)
    {a Y L k : ℝ} (ha : 0 < a) (hL : 0 < L) (hk : 0 < k) (N : Plane)
    (hp : (p : ClosedCrossBall.E4) = ClosedCrossBall.coordinates
      (if b then KinkyPlumbing.signedSwap negative
        (k • ((L / rho a Y) • rayVector b a Y,N))
       else k • ((L / rho a Y) • rayVector b a Y,N))) :
    CocoreSphereChart.chart negative b (Y/a,(1/L) • N) = p := by
  have hr := rho_pos ha Y
  have hu := unsigned_coordinates negative b p
    (k • ((L / rho a Y) • rayVector b a Y,N)) hp
  have hm : p ∈ CocoreSphereChart.targetHemisphere negative b := by
    change 0 < CocoreSphereChart.centerSign b *
      (((CocoreSphereChart.signedSphere negative b).symm
        (StandardKirbyReference.sphereHomeomorph.symm p)).val.1).re
    rw [hu]
    change 0 < CocoreSphereChart.centerSign b * (k • ((L / rho a Y) • rayVector b a Y)).re
    cases b <;> simp [CocoreSphereChart.centerSign, rayVector] <;>
      positivity
  have hi : (CocoreSphereChart.chartHomeomorph negative b).symm ⟨p,hm⟩ =
      (Y/a,(1/L) • N) := by
    rw [CocoreSphereChart.chartHomeomorph_inverse]
    change (CocoreSphereChart.centerSign b *
      (((CocoreSphereChart.signedSphere negative b).symm
        (StandardKirbyReference.sphereHomeomorph.symm p)).val.1).im /
        (((CocoreSphereChart.signedSphere negative b).symm
          (StandardKirbyReference.sphereHomeomorph.symm p)).val.1).re,
      ‖((CocoreSphereChart.signedSphere negative b).symm
        (StandardKirbyReference.sphereHomeomorph.symm p)).val.1‖⁻¹ •
        ((CocoreSphereChart.signedSphere negative b).symm
          (StandardKirbyReference.sphereHomeomorph.symm p)).val.2) = _
    rw [hu]
    apply Prod.ext
    · change CocoreSphereChart.centerSign b * (k • ((L / rho a Y) • rayVector b a Y)).im /
        (k • ((L / rho a Y) • rayVector b a Y)).re = Y/a
      cases b <;> simp [CocoreSphereChart.centerSign, rayVector] <;>
        field_simp [hk.ne', hL.ne', (rho_pos ha Y).ne', ha.ne']
    · have hn : ‖k • ((L / rho a Y) • rayVector b a Y)‖ = k*L := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hk, abs_of_pos (div_pos hL (rho_pos ha Y)), norm_rayVector]
        field_simp [hr.ne']
      change ‖k • ((L / rho a Y) • rayVector b a Y)‖⁻¹ • (k • N) = (1/L) • N
      rw [hn, smul_smul]
      congr 1
      field_simp [hk.ne', hL.ne']
  have he := congrArg Subtype.val ((CocoreSphereChart.chartHomeomorph negative b).apply_symm_apply ⟨p,hm⟩)
  rw [hi] at he
  exact he

/-- Actual absorbed long radius, retaining the existing half-collar time. -/
def longLength (b : Bool) (p : halfOutside b) : ℝ :=
  portRadius * (1+3*(((halfCollarHomeomorph b).symm p).2 : ℝ))

theorem longLength_pos (b : Bool) (p : halfOutside b) : 0 < longLength b p := by
  apply mul_pos (by norm_num : 0 < portRadius)
  have ht := ((halfCollarHomeomorph b).symm p).2.property.1
  linarith

/-- Literal signed physical coordinates of any such actual half point. -/
theorem cutCross_half_coordinates (negative b : Bool) (p : halfOutside b)
    {a Y : ℝ} (ha : 0 < a)
    (hvector : (p.val.1 : Plane)-GlobalSelfPlumbing.center b = rayVector b a Y) :
    (CutParentCross.cutCrossHomeomorph negative (cutLower negative ⟨b,p⟩) :
      KinkyPlumbing.Ambient) =
      if b then KinkyPlumbing.signedSwap negative
        ((longLength b p / rho a Y) • rayVector b a Y,(p.val.2 : Plane))
      else ((longLength b p / rho a Y) • rayVector b a Y,(p.val.2 : Plane)) := by
  have he := CutParentCross.cutCrossHomeomorph_collar_coordinates negative b
    ((halfCollarHomeomorph b).symm p)
  rw [Homeomorph.apply_symm_apply] at he
  rw [he, halfInverse_direction b p ha hvector, portDirection_coe,
    halfCollarHomeomorph_symm_normal]
  have hs : (1+3*(((halfCollarHomeomorph b).symm p).2 : ℝ)) *
      (portRadius / rho a Y) = longLength b p / rho a Y := by
    dsimp [longLength]
    ring
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, hs]

end Poincare4D.CutTubeSeamRead
