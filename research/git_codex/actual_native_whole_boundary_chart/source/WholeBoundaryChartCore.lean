import WholeBoundaryChartTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualNativeWholeBoundaryChart
open ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualImmersedNormalThickening ActualEmbeddedNormalNeighborhood

/-- Only the compact boundary is required to inject. Interior self intersections
remain allowed. All later target restrictions use the same genuine chart. -/
theorem compactBoundaryChartTarget_holds : compactBoundaryChartTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint Γ hΓ hne hΓS hinj
  obtain ⟨Ω,hΩ,hSΩ,_hrank,hinterior,_v,_hv,ρ,hρ,H,hH,hzero,hjet,_hfullrank⟩ :=
    actualImmersedNormalThickeningFinal X d hd S hS himm hint
  let T : Set (ℂ × ℂ) := Ω ×ˢ ball (0 : ℂ) ρ
  have hT : IsOpen T := hΩ.prod isOpen_ball
  let K : Set (ℂ × ℂ) := Γ ×ˢ ({0} : Set ℂ)
  have hK : IsCompact K := hΓ.prod isCompact_singleton
  have hKne : K.Nonempty := by
    obtain ⟨z,hz⟩ := hne
    exact ⟨(z,0),hz,mem_singleton 0⟩
  have hloc : IsLocalDiffeomorphOn (IPlane.prod IPlane) JFour ∞ H K := by
    rintro ⟨⟨z,w⟩,hz,hw⟩
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    subst w
    have hzΩ := hSΩ (hΓS hz)
    obtain ⟨_b,_hb,L,hL,_hLh,_hLv⟩ := hjet z hzΩ
    have hHp : JFour.IsInteriorPoint (H (z,0)) := by
      rw [hzero z hzΩ]
      exact hinterior z hzΩ
    obtain ⟨C,hpC,hEq,_hCT⟩ := native_local_inverse H T hT hH (z,0)
      ⟨hzΩ,mem_ball_self hρ⟩ hHp L hL
    exact ⟨C,hpC,hEq⟩
  have hKi : InjOn H K := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩ ⟨y,t⟩ ⟨hy,ht⟩ heq
    have hw0 : w = 0 := mem_singleton_iff.mp hw
    have ht0 : t = 0 := mem_singleton_iff.mp ht
    subst w
    subst t
    apply Prod.ext
    · apply hinj hz hy
      rw [← hzero z (hSΩ (hΓS hz)), ← hzero y (hSΩ (hΓS hy))]
      exact heq
    · rfl
  obtain ⟨Φ,hKΦ,hΦ⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact
      hloc hK hKne hKi
  have hΦzero (z : ℂ) (hz : z ∈ Ω) : Φ (z,0) = d z :=
    (congrFun hΦ (z,0)).trans (hzero z hz)
  refine ⟨Φ,hKΦ,(fun z hz => hΦzero z (hSΩ hz)),?_⟩
  intro V hV hΓV
  let R : Set (ℂ × ℂ) := (Φ.source ∩ Φ ⁻¹' V) ∩ (Ω ×ˢ (univ : Set ℂ))
  have hR : IsOpen R :=
    (Φ.toOpenPartialHomeomorph.isOpen_inter_preimage hV).inter (hΩ.prod isOpen_univ)
  have hΓR (z : ℂ) (hz : z ∈ Γ) : (z,(0 : ℂ)) ∈ R := by
    refine ⟨⟨hKΦ ⟨hz,mem_singleton 0⟩,?_⟩,hSΩ (hΓS hz),mem_univ 0⟩
    change Φ (z,0) ∈ V
    rw [hΦzero z (hSΩ (hΓS hz))]
    exact hΓV ⟨z,hz,rfl⟩
  obtain ⟨U,hU,hΓU,r,hr,hprod⟩ := compact_source_normal_radius Γ hΓ R hR hΓR
  refine ⟨U,hU,hΓU,r,hr,(fun p hp => (hprod hp).1.1),
    (fun p hp => (hprod hp).1.2),?_⟩
  intro z hz
  exact hΦzero z (hprod (show (z,(0 : ℂ)) ∈ U ×ˢ ball (0 : ℂ) r from
    ⟨hz,mem_ball_self hr⟩)).2.1

#print axioms compactBoundaryChartTarget_holds
end Poincare4D.ActualNativeWholeBoundaryChart
