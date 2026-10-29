import MarkedBoundarySolidTorusTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedComparisonPhysicalRoom
open Set Metric Function Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion

/-- Exactly translation by the fixed marked normal coordinate. -/
def markedBoundaryShift (β : ℂ) : Diffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞ where
  toEquiv := Equiv.addRight (0,β)
  contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
  contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff

theorem markedBoundaryShift_eq (β : ℂ) (p : ℂ × ℂ) :
    markedBoundaryShift β p=markedBoundaryTranslation β p := by
  change p+(0,β)=(p.1,β+p.2)
  apply Prod.ext
  · simp
  · simp [add_comm]

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]

/-- Standard product/self source-model transport, on the unchanged underlying function. -/
theorem marked_product_smooth_of_self {F : (ℂ × ℂ) → X} {S : Set (ℂ × ℂ)}
    (h : ContMDiffOn ICoord JFour ∞ F S) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ F S := by
  change ContMDiffOn 𝓘(ℝ,ℂ × ℂ) JFour ∞ F S at h
  rw (occs := .pos [1]) [← chartedSpaceSelf_prod] at h
  rw (occs := .pos [1]) [modelWithCornersSelf_prod] at h
  exact h

theorem marked_product_local_diffeomorphism_of_self {F : (ℂ × ℂ) → X} {p : ℂ × ℂ}
    (h : IsLocalDiffeomorphAt ICoord JFour ∞ F p) :
    IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ F p := by
  change IsLocalDiffeomorphAt 𝓘(ℝ,ℂ × ℂ) JFour ∞ F p at h
  rw (occs := .pos [1]) [← chartedSpaceSelf_prod] at h
  rw (occs := .pos [1]) [modelWithCornersSelf_prod] at h
  exact h

/-- Compactness of the ENTIRE actual marked circle gives one full product source room. -/
theorem markedBoundary_uniform_source (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (β : ℂ) (a : ℝ) (ha : 0<a) (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) :
    ∃ δ r : ℝ, 0<δ ∧ δ<a ∧ 0<r ∧ MapsTo (markedBoundaryTranslation β)
      (markedBoundaryAnnulus δ ×ˢ ball (0:ℂ) r) c.source := by
  let K : Set (ℂ × ℂ) := range (fun u : Circle => ((u:ℂ),β))
  have hK : IsCompact K := isCompact_range (show Continuous (fun u : Circle => ((u:ℂ),β)) by fun_prop)
  have hKs : K⊆c.source := by
    rintro p ⟨u,rfl⟩
    exact hsource u
  obtain ⟨ε,hε,hTube⟩ := hK.exists_thickening_subset_open c.open_source hKs
  let δ := min (a/2) (ε/2)
  let r := ε/2
  have hδ : 0<δ := lt_min (half_pos ha) (half_pos hε)
  have hδa : δ<a := (min_le_left _ _).trans_lt (half_lt_self ha)
  have hδε : δ<ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  have hr : 0<r := half_pos hε
  have hrε : r<ε := half_lt_self hε
  refine ⟨δ,r,hδ,hδa,hr,?_⟩
  intro p hp
  obtain ⟨u,hu,hzu⟩ := mem_thickening_iff.mp hp.1
  let uc : Circle := ⟨u,hu⟩
  apply hTube
  rw [mem_thickening_iff]
  refine ⟨((uc:ℂ),β),⟨uc,rfl⟩,?_⟩
  change dist (p.1,β+p.2) (u,β)<ε
  rw [dist_eq_norm,Prod.norm_def]
  simp only [Prod.fst_sub,Prod.snd_sub]
  have he : β+p.2-β=p.2 := by abel
  rw [he]
  apply max_lt
  · simpa only [dist_eq_norm] using hzu.trans hδε
  · exact (mem_ball_zero_iff.mp hp.2).trans hrε

/-- Every point of the literal thickening satisfies the original radial collar inequality. -/
theorem markedBoundaryAnnulus_radial {δ a : ℝ} (hδa : δ<a) {z : ℂ}
    (hz : z∈markedBoundaryAnnulus δ) : |‖z‖-1|<a := by
  obtain ⟨u,hu,hzu⟩ := mem_thickening_iff.mp hz
  have huNorm : ‖u‖=1 := mem_sphere_zero_iff_norm.mp hu
  have hn := abs_norm_sub_norm_le z u
  rw [huNorm] at hn
  exact hn.trans_lt (by simpa only [dist_eq_norm] using hzu.trans hδa)

end Poincare4D.ActualMarkedComparisonPhysicalRoom
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundary_uniform_source
#print axioms Poincare4D.ActualMarkedComparisonPhysicalRoom.marked_product_local_diffeomorphism_of_self
