import ProtectedNormalFieldTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRelativeProtectedNormalField
open Set Function Metric Topology
open scoped ContDiff Manifold
open ActualRelativeFiniteNormalRegularization

theorem protectedNormalMaskTarget_holds : protectedNormalMaskTarget := by
  intro h0 hh A hA hnonzero
  have hz : IsClosed (h0 ⁻¹' ({0} : Set ℂ)) := isClosed_singleton.preimage hh.continuous
  have hd : Disjoint A (h0 ⁻¹' ({0} : Set ℂ)) := by
    apply Set.disjoint_left.mpr
    intro z hza hzz
    exact hnonzero z hza hzz
  obtain ⟨beta,h0A,h1Z,hbounds⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ,ℂ)) hA hz hd (n := (⊤ : ℕ∞))
  refine ⟨beta,beta.contMDiff.contDiff,fun z => hbounds z,h0A,?_⟩
  intro z hzero
  exact h1Z hzero

/-- A real smooth separator is constructed from the zero set and protected
trace, then the genuine relative Sard producer discharges regularity and
finiteness. Neither a successful mask nor regular finite zeros are inputs. -/
theorem protectedFiniteNormalFieldTarget_holds : protectedFiniteNormalFieldTarget := by
  intro h0 hh A hA hnonzero K hK epsilon hepsilon
  obtain ⟨beta,hbeta,hbounds,h0A,h1Z⟩ := protectedNormalMaskTarget_holds h0 hh A hA hnonzero
  have hprotected : ∀ z∈K,beta z=0 → h0 z≠0 := by
    intro z _ hbzero hz
    have hone := h1Z z hz
    exact zero_ne_one (hbzero.symm.trans hone)
  obtain ⟨v,_hv,hs,hfixed,hclose,hreg,hfinite⟩ :=
    relativeFiniteNormalRegularizationTarget_holds h0 beta hh hbeta hbounds K hK
      hprotected epsilon hepsilon
  refine ⟨fieldPerturbation h0 beta v,hs,?_,fun z => (hclose z).2,hreg,hfinite⟩
  intro z hzA
  exact hfixed z (h0A hzA)

end Poincare4D.ActualRelativeProtectedNormalField
#print axioms Poincare4D.ActualRelativeProtectedNormalField.protectedNormalMaskTarget_holds
#print axioms Poincare4D.ActualRelativeProtectedNormalField.protectedFiniteNormalFieldTarget_holds
