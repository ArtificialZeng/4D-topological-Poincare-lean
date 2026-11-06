import NativeWhitneyTwistRelativeCoordinatesLiteral
import MatchingSmooth
import RelativeCompactMatrix
import RelativeReframe
import HalfPlaneRetraction
import WholeBoundarySectionConsumers
import LensSourceRetraction

noncomputable section
set_option autoImplicit false
open Set Function Filter Bundle Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistRelativeCoordinates
open ActualBoundaryTwistStrip (Plane)
open ClosedBoundaryTwistPatch (rectangle)
open WholeWhitneyCollar (lens)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitInverse lowerTwistFitDomain LowerTwistFitData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualSupport lowerTwistActualDisk)
open ActualCollarImmersionBridge (planeCoordinates compact_coordinate_preimage isCompact_lens)
open ActualWholeWhitneyBoundarySection (complexLens sameSourceDiskHomeo)
open ActualWhitneyCircle (ClosedDisk)
open ActualThreeSideFrameExtension (Rectangle retractPoint_mem)
open ActualLensSourceComplementRetraction
  (HalfPlane outside halfPoint halfPoint_fixed halfPoint_outside continuous_halfPoint isClosed_outside)
open ActualSmoothNormalTrivialization
  (actualSmoothNormalCoordinatesTarget_holds globalTrivialization_apply SmoothNormalCoordinateData)
open ActualIntegerFramingObstruction (diskTrivialization diskTrivialization_restrict)
open ActualRelativeNormalMatching
  (equalityRoom equalityRoom_open equalityRoom_contains comparisonMatrix
    comparisonMatrix_smooth comparisonMatrix_bijective comparisonMatrix_coordinate)
open ActualRelativeNormalCoordinates
  (NormalMatrix smooth_relative_normal_matrix_on_compact reframe_smooth_normal_coordinates)

private theorem relative_inverse_nonnegative {δ : ℝ} (hδ : 0 < δ) (z : complexLens) :
    0 ≤ (lowerTwistFitInverse δ z).2 := by
  have hz : planeCoordinates z.val ∈ lens := z.property
  exact div_nonneg hz.2.1 hδ.le

private theorem relative_inverse_outside_iff {δ : ℝ} (hδ : 0 < δ)
    (hLeft : LeftInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ))
    (hRight : RightInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ))
    (z : complexLens) :
    lowerTwistFitInverse δ z.val ∈ outside ↔ z.val ∉ lowerTwistRelativePatchInterior δ := by
  constructor
  · intro hOut hMem
    obtain ⟨q,hq,hqz⟩ := hMem
    have hRead : lowerTwistFitInverse δ z.val = q := by
      rw [← hqz,hLeft q]
    rw [hRead] at hOut
    rcases hOut with h | h | h
    · exact (not_le.mpr hq.1) h
    · exact (not_le.mpr hq.2.1) h
    · exact (not_le.mpr hq.2.2.2) h
  · intro hExt
    by_contra hNot
    let q := lowerTwistFitInverse δ z.val
    have hu₀ : 0 < q.1 := lt_of_not_ge (fun h => hNot (Or.inl h))
    have hu₁ : q.1 < 1 := lt_of_not_ge (fun h => hNot (Or.inr (Or.inl h)))
    have hv : q.2 < 2 := lt_of_not_ge (fun h => hNot (Or.inr (Or.inr h)))
    exact hExt ⟨q,⟨hu₀,hu₁,relative_inverse_nonnegative hδ z,hv⟩,hRight z.val⟩

private theorem relative_rectangle_in_fit_domain {q : Plane} (hq : q ∈ rectangle) :
    q ∈ lowerTwistFitDomain := by
  rcases hq with ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

private theorem actual_relative_source_retraction {δ : ℝ} (hδ : 0 < δ)
    (hLeft : LeftInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ))
    (hRight : RightInverse (lowerTwistFitInverse δ) (lowerTwistFitSource δ))
    (hSource : Continuous (lowerTwistFitSource δ))
    (hInverse : Continuous (lowerTwistFitInverse δ))
    (hRect : ∀ q ∈ rectangle, lowerTwistFitSource δ q ∈ complexLens) :
    ∃ R : complexLens → lowerTwistRelativeExterior δ,
      Continuous R ∧ ∀ (z : ℂ) (hz : z ∈ lowerTwistRelativeExterior δ),
        (R ⟨z,hz.1⟩).val = z := by
  let read : complexLens → HalfPlane :=
    fun z => ⟨lowerTwistFitInverse δ z.val,relative_inverse_nonnegative hδ z⟩
  have hRead : Continuous read := (hInverse.comp continuous_subtype_val).subtype_mk _
  let F : complexLens → ℂ := fun z => lowerTwistFitSource δ (halfPoint (read z))
  have hF : Continuous F := hSource.comp (continuous_halfPoint.comp hRead)
  have hLens (z : complexLens) : F z ∈ complexLens := by
    unfold F halfPoint
    split_ifs with hz
    · exact hRect _ (retractPoint_mem ⟨_,hz⟩)
    · change lowerTwistFitSource δ (lowerTwistFitInverse δ z.val) ∈ complexLens
      rw [hRight]
      exact z.property
  have hExt (z : complexLens) : F z ∈ lowerTwistRelativeExterior δ := by
    refine ⟨hLens z,(relative_inverse_outside_iff hδ hLeft hRight ⟨F z,hLens z⟩).mp ?_⟩
    change lowerTwistFitInverse δ (lowerTwistFitSource δ (halfPoint (read z))) ∈ outside
    rw [hLeft]
    exact halfPoint_outside _
  refine ⟨fun z => ⟨F z,hExt z⟩,hF.subtype_mk _,?_⟩
  intro z hz
  have hOutside := (relative_inverse_outside_iff hδ hLeft hRight ⟨z,hz.1⟩).mpr hz.2
  change lowerTwistFitSource δ (halfPoint (read ⟨z,hz.1⟩)) = z
  rw [halfPoint_fixed _ hOutside]
  exact hRight z

theorem nativeWhitneyTwistRelativeCoordinatesTarget_holds :
    nativeWhitneyTwistRelativeCoordinatesTarget := by
  unfold nativeWhitneyTwistRelativeCoordinatesTarget
  intro X _ _ _ _ β hβ Ψ r δ V sphereSheet forbidden m hTwist B χ _hχ β'
  let K := complexLens
  let A₀ := lowerTwistRelativeExterior δ
  have hK : IsCompact K := compact_coordinate_preimage isCompact_lens
  have hAK : A₀ ⊆ K := fun _ hz => hz.1
  have hASet : A₀ = K ∩ (lowerTwistFitInverse δ ⁻¹' outside) := by
    ext z
    constructor
    · intro hz
      exact ⟨hz.1,(relative_inverse_outside_iff hTwist.fit.pos hTwist.fit.source_left_inv
        hTwist.fit.source_right_inv ⟨z,hz.1⟩).mpr hz.2⟩
    · intro hz
      exact ⟨hz.1,(relative_inverse_outside_iff hTwist.fit.pos hTwist.fit.source_left_inv
        hTwist.fit.source_right_inv ⟨z,hz.1⟩).mp hz.2⟩
  have hAClosed : IsClosed A₀ := by
    rw [hASet]
    exact hK.isClosed.inter (isClosed_outside.preimage hTwist.fit.inverse_smooth.continuous)
  have hGerm : ∀ z ∈ A₀, β' =ᶠ[𝓝 z] β := by
    intro z hz
    apply hTwist.exterior_germ z
    rintro ⟨q,hq,hqz⟩
    have hIn := hTwist.fit.support_in_domain hq
    have hqLens : lowerTwistFitSource δ q ∈ complexLens := by rw [hqz]; exact hz.1
    have hqN := (hTwist.fit.source_side q hIn).1.mp hqLens
    apply hz.2
    refine ⟨q,?_,hqz⟩
    rcases hq with ⟨⟨h₀,h₁⟩,⟨_,h₂⟩⟩
    exact ⟨by linarith,by linarith,hqN,by linarith⟩
  have hRect : ∀ q ∈ rectangle, lowerTwistFitSource δ q ∈ K := by
    intro q hq
    exact (hTwist.fit.source_side q (relative_rectangle_in_fit_domain hq)).1.mpr hq.2.1
  obtain ⟨R,hR,hFix⟩ := actual_relative_source_retraction hTwist.fit.pos
    hTwist.fit.source_left_inv hTwist.fit.source_right_inv hTwist.fit.source_smooth.continuous
    hTwist.fit.inverse_smooth.continuous hRect
  let : ContractibleSpace ClosedDisk :=
    (convex_closedBall (0 : ℂ) (1 : ℝ)).contractibleSpace ⟨0,by simp⟩
  let : ContractibleSpace K := (sameSourceDiskHomeo χ).contractibleSpace
  have hInterior : ∀ z ∈ K, JFour.IsInteriorPoint (β' z) :=
    fun z hz => hTwist.homotopy_interior 1 z hz
  obtain ⟨C⟩ := actualSmoothNormalCoordinatesTarget_holds X β' hTwist.smooth K hK
    hTwist.rank hInterior
  let U₀ := equalityRoom B C
  let g := comparisonMatrix B C
  have hAU : A₀ ⊆ U₀ := equalityRoom_contains B C A₀ hAK hGerm
  have hg : ContMDiffOn IPlane 𝓘(ℝ,NormalMatrix) ∞ g U₀ := comparisonMatrix_smooth B C
  have hgi : ∀ z ∈ U₀, Bijective (g z) := comparisonMatrix_bijective B C
  let read : K → ℂ := fun z => (R z).val
  have hRead : Continuous read := continuous_subtype_val.comp hR
  have hReadMem (z : K) : read z ∈ U₀ := hAU (R z).property
  have hgr : Continuous (fun z : K => g (read z)) := hg.continuousOn.comp_continuous hRead hReadMem
  classical
  let f : ℂ → NormalMatrix := fun z => if hz : z ∈ K then g (read ⟨z,hz⟩) else 0
  have hf : ContinuousOn f K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hgr using 1
    funext z
    simp [f,z.property]
  have hfg : EqOn f g A₀ := by
    intro z hz
    have hzK : z ∈ K := hAK hz
    have h := hFix z hz
    change (if h : z ∈ K then g (read ⟨z,h⟩) else 0) = g z
    rw [dite_eq_left hzK]
    exact congrArg g h
  have hfi : ∀ z ∈ K, Bijective (f z) := by
    intro z hz
    have h := hgi (read ⟨z,hz⟩) (hReadMem ⟨z,hz⟩)
    simpa [f,hz] using h
  obtain ⟨M,_hMsmooth,hMatch,W,hW,hKW,hM,hInv⟩ :=
    smooth_relative_normal_matrix_on_compact K A₀ U₀ hK hAClosed (equalityRoom_open B C)
      hAK hAU f g hf hg hfg hfi
  obtain ⟨B',_hFrame,hReadNew⟩ := reframe_smooth_normal_coordinates C M W hW hKW hM hInv
  refine ⟨B',hAClosed,hGerm,?_⟩
  intro z hz v
  have hzA : z.val ∈ A₀ := ⟨z.property,hz⟩
  rw [hReadNew,hMatch hzA]
  rw [diskTrivialization_restrict,globalTrivialization_apply,
    diskTrivialization_restrict,globalTrivialization_apply]
  exact (comparisonMatrix_coordinate B C z (hAU hzA) v).symm

end Poincare4D.ActualNativeWhitneyTwistRelativeCoordinates
#print axioms Poincare4D.ActualNativeWhitneyTwistRelativeCoordinates.nativeWhitneyTwistRelativeCoordinatesTarget_holds
