import HTAField

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G)

def htaPositiveRegion : Set (W U) :=
  (T.tube '' modelOpen S.placement S.k) ∩ {w | 0 < htaRadialRate T w}

theorem htaPositiveRegion_open : IsOpen (htaPositiveRegion T) :=
  (htaRadialRate_smooth T).continuousOn.isOpen_inter_preimage T.isOpen_image isOpen_Ioi

theorem htaPositiveRegion_sub : htaPositiveRegion T ⊆ G :=
  fun _ hw => T.in_V (image_mono (hta_modelOpen_subset _ _) hw.1)

theorem htaPositiveRegion_core {x : Disk S.k} (hx : x ∈ attachArc S.placement S.k) :
    S.core x ∈ htaPositiveRegion T := by
  have hxs : x ∈ sphere (0 : Disk S.k) 1 := by
    cases hp : S.placement with
    | interior => simpa only [hp, attachArc] using hx
    | half e => simpa only [hp, attachArc] using hx
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  have hball := sphere_subset_closedBall hxs
  have hcore : x ∈ coreDom S.placement S.k := by
    cases hp : S.placement with
    | interior => simpa only [hp, coreDom] using hball
    | half e => simpa only [hp, coreDom] using hball
    | mixed e => exact False.elim (S.placement_ne_mixed e hp)
  rw [← T.core x hcore]
  refine ⟨⟨(x, 0), hta_plane_modelOpen ?_, rfl⟩, htaRadialRate_core_pos T hx⟩
  have hn : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hxs
  linarith

/-- The cutoff is supplied separately by the finite compact-set construction. -/
def htaNormalizedField (b : W U → ℝ) (w : W U) : TangentSpace nativeModel w :=
  (b w / htaRadialRate T w) • htaPushRadial T w

theorem htaNormalizedField_support (b : W U → ℝ) :
    tsupport (htaNormalizedField T b) ⊆ tsupport b := by
  apply closure_mono
  intro w hw
  contrapose! hw
  simp only [mem_support, not_not] at hw ⊢
  simp [htaNormalizedField, hw]

theorem htaNormalizedField_smooth (b : W U → ℝ)
    (hb : ContMDiff nativeModel 𝓘(ℝ) ∞ b)
    (hs : tsupport b ⊆ htaPositiveRegion T) :
    ContMDiff nativeModel nativeModel.tangent ∞
      (fun w => (⟨w, htaNormalizedField T b w⟩ : TangentBundle nativeModel (W U))) := by
  have hc : ContMDiffOn nativeModel 𝓘(ℝ) ∞
      (fun w => b w / htaRadialRate T w) (htaPositiveRegion T) := by
    intro w hw
    have hi : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : ℝ => t⁻¹) (htaRadialRate T w) :=
      (contDiffAt_inv ℝ (ne_of_gt hw.2)).contMDiffAt
    have hd : ContMDiffWithinAt nativeModel 𝓘(ℝ) ∞ (htaRadialRate T)
        (htaPositiveRegion T) w := ((htaRadialRate_smooth T) w hw.1).mono inter_subset_left
    have hm := hb.contMDiffAt.contMDiffWithinAt.mul (hi.comp_contMDiffWithinAt w hd)
    change ContMDiffWithinAt nativeModel 𝓘(ℝ) ∞
      (fun w => b w * (htaRadialRate T w)⁻¹) (htaPositiveRegion T) w at hm
    simpa only [div_eq_mul_inv] using hm
  have hcs : tsupport (fun w => b w / htaRadialRate T w) ⊆ tsupport b := by
    apply closure_mono
    intro w hw
    contrapose! hw
    simp only [mem_support, not_not] at hw ⊢
    simp [hw]
  exact hc.smul_section_of_tsupport (s := htaPushRadial T)
    (htaPositiveRegion_open T) (hcs.trans hs)
    ((htaPushRadial_smooth T).mono inter_subset_left)

theorem htaNormalizedField_compact (b : W U → ℝ) (hb : IsCompact (tsupport b)) :
    IsCompact (tsupport (htaNormalizedField T b)) :=
  hb.of_isClosed_subset (isClosed_tsupport _) (htaNormalizedField_support T b)

theorem htaNormalizedField_rate (b : W U → ℝ) {w : W U} (hw : w ∈ htaPositiveRegion T) :
    haD N.ρ w (htaNormalizedField T b w) = b w := by
  change (mfderiv nativeModel 𝓘(ℝ) N.ρ w)
    ((b w / htaRadialRate T w) • htaPushRadial T w) = b w
  rw [map_smul]
  change (b w / htaRadialRate T w) * htaRadialRate T w = b w
  exact div_mul_cancel₀ _ (ne_of_gt hw.2)

end Poincare4D.H1.Handle
