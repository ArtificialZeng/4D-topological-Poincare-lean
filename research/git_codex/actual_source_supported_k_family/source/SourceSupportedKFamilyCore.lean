import SourceSupportedKFamilyTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSourceSupportedKFamily
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalFiniteCollars ActualOriginalAttachingCollar
open ActualOriginalFootCell ActualOriginalResidualPlumbingOverlap ActualOriginalFootProduct
open ActualFootProductIsotopy ActualFootSourceCircleCutoff
open ActualGlobalZeroFixedCutoffFamily ActualZeroFixedSourceTimeJet ActualKIsotopyNativeZeroJet
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

lemma supported_source_time_smooth (chi : ℂ → ℝ) (hchi : ContDiff ℝ ∞ chi) :
    ContDiff ℝ ∞ (supportedSourceTime chi) :=
  (Real.smoothTransition.contDiff.comp contDiff_fst).mul (hchi.comp contDiff_snd)

/-- Supply the ACTUAL cutoff, then combine the literal local isotopy's OPEN
source-time zero jet and the real exterior identity germ. Global start/finish
come from the SAME E/K native producer, never a domain extension of P.start. -/
theorem produce_source_supported_k_family (B : CollarBundle X) (Q : OriginalKFootBranch B)
    (W : Set ℂ) (hW : IsOpen W) (hCircleW : sphere B.center B.P.plumbing.radius ⊆ W) :
    Nonempty (SourceSupportedKFamily B Q W) := by
  obtain ⟨C⟩ := produce_foot_source_circle_cutoff B (footDomain B.selected.foot)
    Q.isotopy Q.annulus W hW hCircleW
  obtain ⟨J,⟨N⟩⟩ := actual_k_isotopy_native_zero_jet B.selected.foot B.selected.product
  have G := globalZeroFixedCutoffFamilyTarget_holds
    (kIsotopy B.selected.product.K B.center) C.chi Q.isotopy.time Q.isotopy.base Q.isotopy.radius
    Q.isotopy.time_open Q.isotopy.time_contains Q.isotopy.base_open Q.isotopy.radius_pos
    Q.isotopy.joint_smooth Q.isotopy.zero N.start C.smooth C.range_I C.support_isotopy_base
  have hk : ContDiffOn ℝ ∞ (supportedSourceTime C.chi) (univ ×ˢ Q.isotopy.base) :=
    (supported_source_time_smooth C.chi C.smooth).contDiffOn
  have hmap : MapsTo (supportedSourceTime C.chi) (univ ×ˢ Q.isotopy.base) Q.isotopy.time :=
    fun q _ => Q.isotopy.time_contains (cutoff_time_mem C.range_I q.1 q.2)
  obtain ⟨Z⟩ := foot_source_time_zero_jet Q.isotopy (supportedSourceTime C.chi) hk hmap
  have hInteriorInv := foot_source_time_zero_invertible Q.isotopy (supportedSourceTime C.chi) hk hmap
  have hInteriorHorizontal := foot_source_time_horizontal Q.isotopy (supportedSourceTime C.chi) hk hmap
  have hExterior : ∀ (s : ℝ) (p : ℂ × ℂ),p.1 ∉ tsupport C.chi →
      fderiv ℝ (fun v => sourceSupportedKFamily B C.chi (s,v)) p =
        ContinuousLinearMap.id ℝ (ℂ × ℂ) := G.exterior_fderiv
  have hInv : ∀ (s : ℝ) (z : ℂ),
      (fderiv ℝ (fun p => sourceSupportedKFamily B C.chi (s,p)) (z,0)).IsInvertible := by
    intro s z
    by_cases hz : z ∈ Q.isotopy.base
    · exact hInteriorInv s z hz
    · rw [hExterior s (z,0) (fun hh => hz (C.support_isotopy_base hh))]
      exact ⟨ContinuousLinearEquiv.refl ℝ (ℂ × ℂ),rfl⟩
  have hHorizontal : ∀ (s : ℝ) (z a : ℂ),
      fderiv ℝ (fun p => sourceSupportedKFamily B C.chi (s,p)) (z,0) (a,0) = (a,0) := by
    intro s z a
    by_cases hz : z ∈ Q.isotopy.base
    · exact hInteriorHorizontal s z hz a
    · rw [hExterior s (z,0) (fun hh => hz (C.support_isotopy_base hh))]
      rfl
  have hFinish : ∀ p : ℂ × ℂ,C.chi p.1 = 1 →
      sourceSupportedKFamily B C.chi (1,p) = B.selected.product.K p := by
    intro p hp
    exact (G.finish_on_one p hp).trans (N.finish p)
  exact ⟨{
    cutoff := C
    joint_smooth := G.joint_smooth
    zero := G.zero
    zero_invertible := hInv
    horizontal := hHorizontal
    interior_complete_jet := Z.complete_jet
    start := G.start
    outside_support := G.outside_support
    joint_identity_germ := G.joint_identity_germ
    exterior_fderiv := hExterior
    finish_on_one := hFinish
    finish_closed_collar := fun p hp => hFinish p (C.one_cthickening p.1 hp)
    finish_radial := fun u cut hcut w => hFinish _ (C.one_radial u cut hcut)
    old_annular_domain := fun s p hp =>
      Q.annulus.old_domain _ (cutoff_time_mem C.range_I s p.1) hp
  }⟩

theorem sourceSupportedKFamilyTarget_holds : sourceSupportedKFamilyTarget := by
  intro X _ _ _ _ B Q W hW hCircleW
  exact produce_source_supported_k_family B Q W hW hCircleW

end Poincare4D.ActualSourceSupportedKFamily
#print axioms Poincare4D.ActualSourceSupportedKFamily.sourceSupportedKFamilyTarget_holds
