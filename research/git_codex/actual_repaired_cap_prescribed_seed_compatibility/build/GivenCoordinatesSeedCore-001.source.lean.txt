import GivenCoordinatesZeroJet
import NativeFullRankRoom
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersedNormalThickening ActualGlobalPlumbingCompatibility

theorem givenSmoothCoordinatesFreeSeedTarget_holds : givenSmoothCoordinatesFreeSeedTarget := by
  intro X _ _ _ _ d hd S hS B
  obtain ⟨O,hO,hSO,hOB,r,hr,H,hH,hzero,hjet⟩ := given_coordinates_zero_jet d hd S hS B
  have hi : ∀ z∈S,Injective (mfderiv (IPlane.prod IPlane) JFour H (z,0)) := by
    intro z hz
    obtain ⟨_,_,L,hL,_,_⟩ := hjet z (hSO hz)
    rw [hL]
    exact L.injective
  obtain ⟨Ω,hΩ,hSΩ,ρ,hρ,hroom,hfullrank⟩ :=
    uniform_native_full_rank_room H S O hS hO hSO r hr hH hi
  have hΩO : Ω⊆O := by
    intro z hz
    exact (hroom (show (z,(0:ℂ))∈Ω ×ˢ ball (0:ℂ) ρ from ⟨hz,mem_ball_self hρ⟩)).1
  have hΩB : Ω⊆(B.room.omega : Set ℂ) := hΩO.trans hOB
  let F : FreeImmersion d S := {
    Omega := Ω
    open_Omega := hΩ
    source_sub := hSΩ
    source_rank := fun z hz=>B.room.injective_derivative z (hΩB hz)
    source_interior := fun z hz=>B.room.native_interior z (hΩB hz)
    v := B.frame
    frame_smooth := fun i=>(B.frame_smooth i).mono hΩB
    rho := ρ
    rho_pos := hρ
    H := H
    smooth := hH.mono hroom
    zero := fun z _=>hzero z
    jets := fun z hz=>hjet z (hΩO hz)
    rank := hfullrank }
  exact ⟨F,rfl,hΩB⟩
end Poincare4D.ActualRepairedCapPrescribedSeedCompatibility
#print axioms Poincare4D.ActualRepairedCapPrescribedSeedCompatibility.givenSmoothCoordinatesFreeSeedTarget_holds
