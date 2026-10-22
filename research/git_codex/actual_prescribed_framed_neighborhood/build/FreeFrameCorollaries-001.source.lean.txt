import PrescribedEmbeddedConsumers
import PointwiseNormalJetCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualPrescribedFramedNeighborhood
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersedNormalThickening

/-- The former free-frame immersive statement is now a corollary of the
general prescribed-frame construction. Frame selection occurs ONLY here. -/
theorem freeImmersiveFromPrescribed : actualImmersedNormalThickeningTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint
  obtain ⟨O,hO,hSO,hr,hi,v,hv,hbasis⟩ := pointwiseNormalJetTarget_holds X d hd S hS himm hint
  have hind (z : ℂ) (hz : z ∈ S) : LinearIndependent ℝ
      (fun i : Fin 2 => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) := by
    obtain ⟨b,hb,_L,_hLh,_hLv⟩ := hbasis z (hSO hz)
    have heq : (fun i : Fin 2 => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) =
        (fun i => b i) := funext (fun i => (hb i).symm)
    rw [heq]
    exact b.linearIndependent
  obtain ⟨Ω,hΩ,hSΩ,hΩO,hrank,hintΩ,ρ,hρ,H,hH,hzero,hjet,hfull,_hlocal⟩ :=
    prescribedFramedImmersiveFinal X d hd S O hS hO hSO himm hint v hv hind
  refine ⟨Ω,hΩ,hSΩ,hrank,hintΩ,v,(fun i => (hv i).mono hΩO),ρ,hρ,H,hH,hzero,?_,hfull⟩
  intro z hz
  obtain ⟨b,hb,_L,_hLh,_hLv⟩ := hbasis z (hΩO hz)
  obtain ⟨L,hL,hLh,hLv⟩ := hjet z hz
  refine ⟨b,hb,L,hL,hLh,?_⟩
  intro w
  rw [frameColumn_re_im]
  exact hLv w

/-- The former free-frame embedded statement is likewise a corollary; it
retains its own genuine compact-core injection input. -/
theorem freeEmbeddedFromPrescribed :
    ActualEmbeddedNormalNeighborhood.actualEmbeddedNormalNeighborhoodTarget := by
  intro X _ _ _ _ d hd S hS _ himm hint hinj
  obtain ⟨O,hO,hSO,hr,hi,v,hv,hbasis⟩ := pointwiseNormalJetTarget_holds X d hd S hS himm hint
  have hind (z : ℂ) (hz : z ∈ S) : LinearIndependent ℝ
      (fun i : Fin 2 => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) := by
    obtain ⟨b,hb,_L,_hLh,_hLv⟩ := hbasis z (hSO hz)
    have heq : (fun i : Fin 2 => (Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z)) =
        (fun i => b i) := funext (fun i => (hb i).symm)
    rw [heq]
    exact b.linearIndependent
  obtain ⟨Ω,hΩ,hSΩ,hΩO,hrank,hintΩ,ρ,hρ,H,hH,hzero,hjet,hfull,hlocal,hopen⟩ :=
    prescribedFramedEmbeddedFinal X d hd S O hS hO hSO himm hint v hv hind hinj
  refine ⟨Ω,hΩ,hSΩ,hrank,hintΩ,v,(fun i => (hv i).mono hΩO),ρ,hρ,H,hH,hzero,?_,hfull,hlocal,hopen⟩
  intro z hz
  obtain ⟨b,hb,_L,_hLh,_hLv⟩ := hbasis z (hΩO hz)
  obtain ⟨L,hL,hLh,hLv⟩ := hjet z hz
  refine ⟨b,hb,L,hL,hLh,?_⟩
  intro w
  rw [frameColumn_re_im]
  exact hLv w

end Poincare4D.ActualPrescribedFramedNeighborhood
