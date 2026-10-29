import CanonicalSubtubeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCanonicalResidualTubes
open Set Function Metric Topology unitInterval
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalTubeWindows
open ActualEmbeddedNormalNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S R : Set ℂ} {U : Set X} {F : FullDiskNormalFamily d S}
variable {outer : ℝ} {ι : Type} (P : PlanarHoles outer ι) (T : SubcoreTube F R U)

omit [T2Space X] in
/-- Prescribed base, SAME H/frame/complete jets, half OLD normal radius.
The original arbitrary source base is actually restricted rather than reselected. -/
theorem canonical_refinement (hR : R=planarResidual P) (C : PlanarStrongCollarV2 P T.base) :
    ∃ E : ExistingTubeRefinement T U,
      E.tube.base=planarCollar P C.delta ∧ E.tube.radius=T.radius/2 := by
  let O := planarCollar P C.delta
  let rho := T.radius/2
  have hp : 0<rho := half_pos T.radius_pos
  have hlt : rho<T.radius := half_lt_self T.radius_pos
  have hbase : O⊆T.base := C.base_in
  have hsource : R⊆O := by
    intro z hz
    exact C.residual_in ((Set.ext_iff.mp hR z).mp hz)
  have hold : O ×ˢ ball (0:ℂ) rho⊆actualTubeDomain T :=
    fun _ h => ⟨hbase h.1,ball_subset_ball hlt.le h.2⟩
  have hlocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ F.H
      (O ×ˢ ball (0:ℂ) rho) := fun p => T.local_diffeomorph ⟨p.val,hold p.property⟩
  have hinj : InjOn F.H (O ×ˢ ball (0:ℂ) rho) :=
    (injOn_iff_injective.mpr T.open_embedding.injective).mono hold
  have hemb : IsOpenEmbedding (fun p : O ×ˢ ball (0:ℂ) rho => F.H p.val) :=
    open_embedding_of_local_homeomorph_on F.H _ (C.base_open.prod isOpen_ball)
      hlocal.isLocalHomeomorphOn hinj
  let Tnew : SubcoreTube F R U := {
    base := O
    base_open := C.base_open
    source_contains := hsource
    base_subset := hbase.trans T.base_subset
    radius := rho
    radius_pos := hp
    radius_lt := hlt.trans T.radius_lt
    product_subset := hold.trans T.product_subset
    base_rank := fun z hz => T.base_rank z (hbase hz)
    base_interior := fun z hz => T.base_interior z (hbase hz)
    frame_smooth := fun i => (T.frame_smooth i).mono hbase
    smooth_on := T.smooth_on.mono hold
    zero := fun z hz => T.zero z (hbase hz)
    jet := fun z hz => T.jet z (hbase hz)
    full_rank := fun p hp => T.full_rank p (hold hp)
    local_diffeomorph := hlocal
    open_embedding := hemb
    image_in := fun _ hp => T.image_in (hold hp) }
  let E : ExistingTubeRefinement T U := {
    tube := Tnew
    base_old := hbase
    radius_old := hlt
    product_old := hold
    image_old := image_mono hold }
  exact ⟨E,rfl,rfl⟩

end Poincare4D.ActualCanonicalResidualTubes
#print axioms Poincare4D.ActualCanonicalResidualTubes.canonical_refinement
