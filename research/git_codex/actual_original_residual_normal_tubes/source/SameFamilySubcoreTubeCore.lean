import ResidualNormalTubeTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalResidualNormalTubes
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualEmbeddedNormalNeighborhood

/-- SAME actual full-disk H/frame/jet, arbitrary compact injected SUBCORE.
Ambient confinement uses relative continuity on the true smooth room, never
unproved global continuity of the constructed H. Empty subcore is allowed. -/
theorem sameFamilySubcoreTubeTarget_holds : sameFamilySubcoreTubeTarget := by
  intro X _ _ _ _ d S F R hR hRS hinj U hU hImage
  have hRO : R⊆F.base := hRS.trans F.source_contains
  let T := F.base ×ˢ ball (0:ℂ) F.radius
  have hT : IsOpen T := F.base_open.prod isOpen_ball
  let K := R ×ˢ ({0} : Set ℂ)
  have hK : IsCompact K := hR.prod isCompact_singleton
  have hKT : K⊆T := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    exact ⟨hRO hz,hw0 ▸ mem_ball_self F.radius_pos⟩
  let D : Set (ℂ × ℂ) := {p | IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ F.H p}
  have hD : IsOpen D := isOpen_local_diffeomorph_room F.H
  have hKD : K⊆D := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    subst w
    obtain ⟨_b,_hb,L,hL,_hLh,_hLv⟩ := F.jet z (hRO hz)
    have hHp : JFour.IsInteriorPoint (F.H (z,0)) := by
      rw [F.zero z (hRO hz)]
      exact F.base_interior z (hRO hz)
    obtain ⟨P,hpP,hEq,_hPT⟩ := native_local_inverse F.H T hT F.smooth_on (z,0)
      ⟨hRO hz,mem_ball_self F.radius_pos⟩ hHp L hL
    exact ⟨P,hpP,hEq⟩
  have hKi : InjOn F.H K := by
    rintro ⟨z,w⟩ hz ⟨y,t⟩ hy heq
    have hw : w=0 := mem_singleton_iff.mp hz.2
    have ht : t=0 := mem_singleton_iff.mp hy.2
    subst w
    subst t
    have hzy : z=y := hinj hz.1 hy.1 (by
      rw [←F.zero z (hRO hz.1),←F.zero y (hRO hy.1)]
      exact heq)
    exact Prod.ext hzy rfl
  obtain ⟨U0,hU0,hKU0,hU0i⟩ := compact_injection_room F.H K hK
    (fun p hp => F.smooth_on.continuousOn.continuousAt (hT.mem_nhds (hKT hp)))
    (fun p hp => local_diffeomorph_injection_room F.H p (hKD hp)) hKi
  let A := T∩F.H ⁻¹' U
  have hA : IsOpen A := F.smooth_on.continuousOn.isOpen_inter_preimage hT hU
  have hKA : K⊆A := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hw0 : w=0 := mem_singleton_iff.mp hw
    subst w
    refine ⟨hKT ⟨hz,mem_singleton 0⟩,?_⟩
    change F.H (z,0)∈U
    rw [F.zero z (hRO hz)]
    exact hImage ⟨z,hz,rfl⟩
  let V := ((U0∩T)∩D)∩A
  have hV : IsOpen V := ((hU0.inter hT).inter hD).inter hA
  have hKV : K⊆V := fun _ hp => ⟨⟨⟨hKU0 hp,hKT hp⟩,hKD hp⟩,hKA hp⟩
  obtain ⟨Ω,hΩ,hRΩ,ρ,hρ,hprod⟩ := compact_source_normal_radius R hR V hV
    (fun z hz => hKV (show (z,(0:ℂ))∈K from ⟨hz,mem_singleton 0⟩))
  let r := min ρ (F.radius/2)
  have hr : 0<r := lt_min hρ (half_pos F.radius_pos)
  have hrOld : r<F.radius := (min_le_right _ _).trans_lt (half_lt_self F.radius_pos)
  have hprodNew : Ω ×ˢ ball (0:ℂ) r⊆V := fun p hp =>
    hprod ⟨hp.1,ball_subset_ball (min_le_left _ _) hp.2⟩
  have hRoom : Ω ×ˢ ball (0:ℂ) r⊆T := fun _ hp => (hprodNew hp).1.1.2
  have hΩO : Ω⊆F.base := by
    intro z hz
    exact (hRoom (show (z,(0:ℂ))∈Ω ×ˢ ball (0:ℂ) r from ⟨hz,mem_ball_self hr⟩)).1
  have hLocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ F.H (Ω ×ˢ ball (0:ℂ) r) :=
    fun p => (hprodNew p.property).1.2
  have hInjH : InjOn F.H (Ω ×ˢ ball (0:ℂ) r) :=
    hU0i.mono (fun _ hp => (hprodNew hp).1.1.1)
  have hEmb : IsOpenEmbedding (fun p : Ω ×ˢ ball (0:ℂ) r => F.H p.val) :=
    open_embedding_of_local_homeomorph_on F.H _ (hΩ.prod isOpen_ball)
      hLocal.isLocalHomeomorphOn hInjH
  exact ⟨{
    base := Ω
    base_open := hΩ
    source_contains := hRΩ
    base_subset := hΩO
    radius := r
    radius_pos := hr
    radius_lt := hrOld
    product_subset := hRoom
    base_rank := fun z hz => F.base_rank z (hΩO hz)
    base_interior := fun z hz => F.base_interior z (hΩO hz)
    frame_smooth := fun i => (F.frame_smooth i).mono hΩO
    smooth_on := F.smooth_on.mono hRoom
    zero := fun z hz => F.zero z (hΩO hz)
    jet := fun z hz => F.jet z (hΩO hz)
    full_rank := fun p hp => F.full_rank p (hRoom hp)
    local_diffeomorph := hLocal
    open_embedding := hEmb
    image_in := fun p hp => (hprodNew hp).2.2 }⟩

end Poincare4D.ActualOriginalResidualNormalTubes
#print axioms Poincare4D.ActualOriginalResidualNormalTubes.sameFamilySubcoreTubeTarget_holds
