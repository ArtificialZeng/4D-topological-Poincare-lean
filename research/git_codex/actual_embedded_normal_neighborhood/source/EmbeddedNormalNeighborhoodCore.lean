import LocalDiffeomorphRoom

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualEmbeddedNormalNeighborhood
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualImmersedNormalThickening

/-- Actual d-injection on the compact core upgrades the internally produced
immersed family to an OPEN embedding on a single product neighborhood. -/
theorem actualEmbeddedNormalNeighborhoodTarget_holds : actualEmbeddedNormalNeighborhoodTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint hinj
  obtain ⟨O,hO,hSO,hrank,hinterior,v,hv,r,hr,H,hH,hzero,hjet,hfullrank⟩ :=
    actualImmersedNormalThickeningFinal X d hd S hS himm hint
  let T : Set (ℂ × ℂ) := O ×ˢ ball (0 : ℂ) r
  have hT : IsOpen T := hO.prod isOpen_ball
  let K : Set (ℂ × ℂ) := S ×ˢ ({0} : Set ℂ)
  have hK : IsCompact K := hS.prod isCompact_singleton
  have hKT : K ⊆ T := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    exact ⟨hSO hz,hw0 ▸ mem_ball_self hr⟩
  let D : Set (ℂ × ℂ) := {p | IsLocalDiffeomorphAt (IPlane.prod IPlane) JFour ∞ H p}
  have hD : IsOpen D := isOpen_local_diffeomorph_room H
  have hKD : K ⊆ D := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    subst w
    obtain ⟨_b,_hb,L,hL,_hLh,_hLv⟩ := hjet z (hSO hz)
    have hHp : JFour.IsInteriorPoint (H (z,0)) := by
      rw [hzero z (hSO hz)]
      exact hinterior z (hSO hz)
    obtain ⟨C,hpC,hEq,_hCT⟩ := native_local_inverse H T hT hH (z,0)
      ⟨hSO hz,mem_ball_self hr⟩ hHp L hL
    exact ⟨C,hpC,hEq⟩
  have hKi : InjOn H K := by
    rintro ⟨z,w⟩ hz ⟨y,t⟩ hy heq
    have hw : w = 0 := mem_singleton_iff.mp hz.2
    have ht : t = 0 := mem_singleton_iff.mp hy.2
    subst w
    subst t
    have hzy : z = y := hinj hz.1 hy.1 (by
      rw [← hzero z (hSO hz.1),← hzero y (hSO hy.1)]
      exact heq)
    exact Prod.ext hzy rfl
  obtain ⟨U,hU,hKU,hUi⟩ := compact_injection_room H K hK
    (fun p hp => hH.continuousOn.continuousAt (hT.mem_nhds (hKT hp)))
    (fun p hp => local_diffeomorph_injection_room H p (hKD hp)) hKi
  let V : Set (ℂ × ℂ) := (U ∩ T) ∩ D
  have hV : IsOpen V := (hU.inter hT).inter hD
  have hKV : K ⊆ V := fun p hp => ⟨⟨hKU hp,hKT hp⟩,hKD hp⟩
  obtain ⟨Ω,hΩ,hSΩ,ρ,hρ,hprod⟩ := compact_source_normal_radius S hS V hV
    (fun z hz => hKV (show (z,(0 : ℂ)) ∈ K from ⟨hz,mem_singleton 0⟩))
  have hroom : Ω ×ˢ ball (0 : ℂ) ρ ⊆ T := fun _ hp => (hprod hp).1.2
  have hΩO : Ω ⊆ O := by
    intro z hz
    exact (hroom (show (z,(0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ from ⟨hz,mem_ball_self hρ⟩)).1
  have hlocal : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H (Ω ×ˢ ball (0 : ℂ) ρ) :=
    fun p => (hprod p.property).2
  have hinjH : InjOn H (Ω ×ˢ ball (0 : ℂ) ρ) :=
    hUi.mono (fun _ hp => (hprod hp).1.1)
  have hopen : IsOpenEmbedding (fun p : Ω ×ˢ ball (0 : ℂ) ρ => H p.val) :=
    open_embedding_of_local_homeomorph_on H _ (hΩ.prod isOpen_ball)
      hlocal.isLocalHomeomorphOn hinjH
  exact ⟨Ω,hΩ,hSΩ,(fun z hz => hrank z (hΩO hz)),
    (fun z hz => hinterior z (hΩO hz)),v,(fun i => (hv i).mono hΩO),ρ,hρ,H,
    hH.mono hroom,(fun z hz => hzero z (hΩO hz)),(fun z hz => hjet z (hΩO hz)),
    (fun p hp => hfullrank p (hroom hp)),hlocal,hopen⟩

end Poincare4D.ActualEmbeddedNormalNeighborhood
