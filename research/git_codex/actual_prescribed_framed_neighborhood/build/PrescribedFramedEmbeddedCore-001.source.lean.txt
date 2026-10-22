import PrescribedImmersiveConsumers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening
open ActualEmbeddedNormalNeighborhood

/-- Genuine injection on the compact zero section upgrades the SAME
prescribed family, by restriction, to one native open embedded neighborhood. -/
theorem prescribedFramedEmbeddedTarget_holds : prescribedFramedEmbeddedTarget := by
  intro X _ _ _ _ d hd S O hS hO hSO himm hint v hv hind hinj
  obtain ⟨B,hB,hSB,hBO,hrank,hinterior,r,hr,H,hH,hzero,hjet,hfull,hlocal⟩ :=
    prescribedFramedImmersiveFinal X d hd S O hS hO hSO himm hint v hv hind
  let T : Set (ℂ × ℂ) := B ×ˢ ball (0 : ℂ) r
  have hT : IsOpen T := hB.prod isOpen_ball
  let K : Set (ℂ × ℂ) := S ×ˢ ({0} : Set ℂ)
  have hK : IsCompact K := hS.prod isCompact_singleton
  have hKT : K ⊆ T := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    subst w
    exact ⟨hSB hz,mem_ball_self hr⟩
  have hKi : InjOn H K := by
    rintro ⟨z,w⟩ hz ⟨y,t⟩ hy heq
    have hw : w = 0 := mem_singleton_iff.mp hz.2
    have ht : t = 0 := mem_singleton_iff.mp hy.2
    subst w
    subst t
    have hzy : z = y := hinj hz.1 hy.1 (by
      rw [← hzero z (hSB hz.1),← hzero y (hSB hy.1)]
      exact heq)
    exact Prod.ext hzy rfl
  obtain ⟨U,hU,hKU,hUi⟩ := compact_injection_room H K hK
    (fun p hp => hH.continuousOn.continuousAt (hT.mem_nhds (hKT hp)))
    (fun p hp => local_diffeomorph_injection_room H p (hlocal ⟨p,hKT hp⟩)) hKi
  obtain ⟨Ω,hΩ,hSΩ,ρ,hρ,hprod⟩ := compact_source_normal_radius S hS
    (U ∩ T) (hU.inter hT)
    (fun z hz => ⟨hKU (show (z,(0 : ℂ)) ∈ K from ⟨hz,mem_singleton 0⟩),
      ⟨hSB hz,mem_ball_self hr⟩⟩)
  have hroom : Ω ×ˢ ball (0 : ℂ) ρ ⊆ T := fun _ hp => (hprod hp).2
  have hΩB : Ω ⊆ B := by
    intro z hz
    exact (hroom (show (z,(0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ from
      ⟨hz,mem_ball_self hρ⟩)).1
  have hnewlocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H
      (Ω ×ˢ ball (0 : ℂ) ρ) := fun p => hlocal ⟨p.val,hroom p.property⟩
  have hiH : InjOn H (Ω ×ˢ ball (0 : ℂ) ρ) := hUi.mono (fun _ hp => (hprod hp).1)
  have hopen : IsOpenEmbedding (fun p : Ω ×ˢ ball (0 : ℂ) ρ => H p.val) :=
    open_embedding_of_local_homeomorph_on H _ (hΩ.prod isOpen_ball)
      hnewlocal.isLocalHomeomorphOn hiH
  exact ⟨Ω,hΩ,hSΩ,(fun _ hz => hBO (hΩB hz)),
    (fun z hz => hrank z (hΩB hz)),(fun z hz => hinterior z (hΩB hz)),ρ,hρ,H,
    hH.mono hroom,(fun z hz => hzero z (hΩB hz)),(fun z hz => hjet z (hΩB hz)),
    (fun p hp => hfull p (hroom hp)),hnewlocal,hopen⟩

end Poincare4D.ActualPrescribedFramedNeighborhood
