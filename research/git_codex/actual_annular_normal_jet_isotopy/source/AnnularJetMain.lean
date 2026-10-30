import AnnularJetSmooth

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualAnnularNormalJetIsotopy
open Set Function Metric Topology
open scoped ContDiff
open ActualUniformZeroFamilyRoom

/-- Actual whole native annular jet path and genuine all-time small-product
embeddings. The normal loop A is preserved, never contracted to identity. -/
theorem annularNormalJetTarget_holds : annularNormalJetTarget := by
  intro f O rho S V hO hr hf htrace hInv hS hSO hV hSV
  have hA : ∀ z∈O,(normalBlock f z).IsInvertible := by
    intro z hz
    exact normal_invertible hO hr hf htrace hz (hInv z hz)
  have hs := annular_joint_smooth hO hr hf
  have hz := annular_zero htrace
  have hj := fun t z (h : z∈O) => annular_native_jet hO hr hf htrace t h
  have hi : ∀ t : ℝ,∀ z∈O,
      (fderiv ℝ (fun p => annularJetFamily f (t,p)) (z,0)).IsInvertible := by
    intro t z h
    rw [hj t z h]
    exact triangularJet_invertible (hA z h) t
  obtain ⟨room⟩ := uniformZeroFamilyRoomTarget_holds (annularJetFamily f) O rho S V
    hO hr hs (fun t z h => hz t h) hi hS hSO hV hSV
  exact ⟨⟨hA,hs,(fun t z h => hz t h),annular_initial,annular_terminal,hj,hi,room⟩⟩

end Poincare4D.ActualAnnularNormalJetIsotopy
#print axioms Poincare4D.ActualAnnularNormalJetIsotopy.annularNormalJetTarget_holds
