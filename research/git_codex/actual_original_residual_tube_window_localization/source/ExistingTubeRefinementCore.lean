import ExistingTubeRefinementTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalTubeWindows
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersedNormalThickening ActualEmbeddedNormalNeighborhood
open ActualOriginalResidualNormalTubes
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- OLD source product/embedding/native jet are restricted, not reconstructed
from residual contractibility or a new normal family. Empty compact R works. -/
theorem existingTubeRefinementTarget_holds : existingTubeRefinementTarget := by
  intro X _ _ _ _ d S R U F T hR V hV hImage
  let Z := actualTubeDomain T ∩ F.H ⁻¹' V
  have hZ : IsOpen Z := T.smooth_on.continuousOn.isOpen_inter_preimage
    (T.base_open.prod isOpen_ball) hV
  have hZero : ∀ z∈R,(z,(0:ℂ))∈Z := by
    intro z hz
    have hb := T.source_contains hz
    refine ⟨⟨hb,mem_ball_self T.radius_pos⟩,?_⟩
    change F.H (z,0)∈V
    rw [T.zero z hb]
    exact hImage ⟨z,hz,rfl⟩
  obtain ⟨O,hO,hRO,nu,hNu,hProd⟩ := compact_source_normal_radius R hR Z hZ hZero
  let rho := min nu (T.radius/2)
  have hRho : 0<rho := lt_min hNu (half_pos T.radius_pos)
  have hLt : rho<T.radius := (min_le_right _ _).trans_lt (half_lt_self T.radius_pos)
  have hRoom : O ×ˢ ball (0:ℂ) rho⊆Z := fun _ hp =>
    hProd ⟨hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩
  have hOld : O ×ˢ ball (0:ℂ) rho⊆actualTubeDomain T := fun _ hp => (hRoom hp).1
  have hBase : O⊆T.base := fun z hz =>
    (hOld (show (z,(0:ℂ))∈O ×ˢ ball (0:ℂ) rho from ⟨hz,mem_ball_self hRho⟩)).1
  have hLocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ F.H
      (O ×ˢ ball (0:ℂ) rho) := fun p => T.local_diffeomorph ⟨p.val,hOld p.property⟩
  have hInj : InjOn F.H (O ×ˢ ball (0:ℂ) rho) :=
    (injOn_iff_injective.mpr T.open_embedding.injective).mono hOld
  have hEmb : IsOpenEmbedding (fun p : O ×ˢ ball (0:ℂ) rho => F.H p.val) :=
    open_embedding_of_local_homeomorph_on F.H _ (hO.prod isOpen_ball) hLocal.isLocalHomeomorphOn hInj
  let Tnew : SubcoreTube F R V := {
    base := O
    base_open := hO
    source_contains := hRO
    base_subset := hBase.trans T.base_subset
    radius := rho
    radius_pos := hRho
    radius_lt := hLt.trans T.radius_lt
    product_subset := hOld.trans T.product_subset
    base_rank := fun z hz => T.base_rank z (hBase hz)
    base_interior := fun z hz => T.base_interior z (hBase hz)
    frame_smooth := fun i => (T.frame_smooth i).mono hBase
    smooth_on := T.smooth_on.mono hOld
    zero := fun z hz => T.zero z (hBase hz)
    jet := fun z hz => T.jet z (hBase hz)
    full_rank := fun p hp => T.full_rank p (hOld hp)
    local_diffeomorph := hLocal
    open_embedding := hEmb
    image_in := fun _ hp => (hRoom hp).2 }
  exact ⟨{
    tube := Tnew
    base_old := hBase
    radius_old := hLt
    product_old := hOld
    image_old := image_mono hOld }⟩

omit [T2Space X] in
lemma actual_tube_image_open {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} (T : SubcoreTube F R U) : IsOpen (actualTubeImage T) := by
  have heq : range (fun p : actualTubeDomain T => F.H p.val)=actualTubeImage T := by
    apply Subset.antisymm
    · rintro z ⟨p,rfl⟩;exact ⟨p.val,p.property,rfl⟩
    · rintro z ⟨p,hp,rfl⟩;exact ⟨⟨p,hp⟩,rfl⟩
  rw [←heq]
  exact T.open_embedding.isOpen_range

omit [T2Space X] in
lemma zero_inside_actual_tube {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} (T : SubcoreTube F R U) : d '' R⊆actualTubeImage T := by
  rintro z ⟨x,hx,rfl⟩
  exact ⟨(x,0),⟨T.source_contains hx,mem_ball_self T.radius_pos⟩,T.zero x (T.source_contains hx)⟩

omit [T2Space X] in
lemma actual_tube_image_in {d : ℂ → X} {S R : Set ℂ} {U : Set X}
    {F : FullDiskNormalFamily d S} (T : SubcoreTube F R U) : actualTubeImage T⊆U := by
  rintro z ⟨p,hp,rfl⟩
  exact T.image_in hp

end Poincare4D.ActualOriginalTubeWindows
#print axioms Poincare4D.ActualOriginalTubeWindows.existingTubeRefinementTarget_holds
