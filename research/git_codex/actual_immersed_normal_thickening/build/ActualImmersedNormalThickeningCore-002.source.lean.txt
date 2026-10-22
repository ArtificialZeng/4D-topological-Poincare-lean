import NormalThickeningZeroJetCore
import NativeFullRankRoom

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open ManifoldRelativeImmersion ActualImmersionNormalFrame

/-- The frozen full raw target, using the internally constructed finite chart
composition and its ACTUAL full derivative. This asserts immersion throughout
the product neighborhood, not global injectivity of the thickening. -/
theorem actualImmersedNormalThickeningTarget_holds : actualImmersedNormalThickeningTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨O,hO,hSO,hrank,hinterior,v,hv,r,hr,H,hH,hzero,hjet⟩ :=
    normalThickeningZeroJetTarget_holds X d hd S hS himm hint
  have hi : ∀ z ∈ S, Injective (mfderiv (IPlane.prod IPlane) JFour H (z,0)) := by
    intro z hz
    obtain ⟨_,_,L,hL,_,_⟩ := hjet z (hSO hz)
    rw [hL]
    exact L.injective
  obtain ⟨Ω,hΩ,hSΩ,ρ,hρ,hroom,hfullrank⟩ :=
    uniform_native_full_rank_room H S O hS hO hSO r hr hH hi
  have hΩO : Ω ⊆ O := by
    intro z hz
    have hp := hroom (show (z,(0 : ℂ)) ∈ Ω ×ˢ ball (0 : ℂ) ρ from ⟨hz,mem_ball_self hρ⟩)
    exact hp.1
  exact ⟨Ω,hΩ,hSΩ,(fun z hz => hrank z (hΩO hz)),
    (fun z hz => hinterior z (hΩO hz)),v,(fun i => (hv i).mono hΩO),ρ,hρ,H,
    hH.mono hroom,(fun z hz => hzero z (hΩO hz)),
    (fun z hz => hjet z (hΩO hz)),hfullrank⟩

end Poincare4D.ActualImmersedNormalThickening
