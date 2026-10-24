import CapSignFrames

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Manifold ContDiff
namespace Poincare4D.ActualCompressionCapSign
open Set Metric Function Filter Topology
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCompressionCapPairing ActualCompressionHemisphereRank

variable {X:Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- Actual cap agreement gives an OPEN germ, used only away from the seam
and bump-support boundary. No derivative equality is assumed. -/
theorem cap_germ (S : CellBoundary 3→X) (d:ℂ→X) (ε:ℝ)
    (hpair:∀ p, p∈lowerCore ε ∪ upperCore ε → S p=d (CompressionSphere.capCoord p))
    (p:CellBoundary 3)
    (hp:(CompressionSphere.sh p< -1/2 ∨ 1/2<CompressionSphere.sh p) ∧
      ‖CompressionSphere.capCoord p‖<1-ε/2) :
    S =ᶠ[𝓝 p] d ∘ CompressionSphere.capCoord := by
  have ho:IsOpen {q:CellBoundary 3 |
      (CompressionSphere.sh q< -1/2 ∨ 1/2<CompressionSphere.sh q) ∧
      ‖CompressionSphere.capCoord q‖<1-ε/2} :=
    ((isOpen_lt original_sh_smooth.continuous continuous_const).union
      (isOpen_lt continuous_const original_sh_smooth.continuous)).inter
      (isOpen_lt original_capCoord_smooth.continuous.norm continuous_const)
  filter_upwards [ho.mem_nhds hp] with q hq
  apply hpair
  rcases hq.1 with h | h
  · exact Or.inl ⟨h.le,hq.2.le⟩
  · exact Or.inr ⟨h.le,hq.2.le⟩

theorem cap_germ_derivative (S:CellBoundary 3→X) (d:ℂ→X)
    (hd:ContMDiff IPlane JFour ∞ d) (p:CellBoundary 3)
    (he:S =ᶠ[𝓝 p] d ∘ CompressionSphere.capCoord) :
    mfderiv 𝓘(ℝ,E2) JFour S p=
      (mfderiv IPlane JFour d (CompressionSphere.capCoord p)).comp
        (mfderiv 𝓘(ℝ,E2) IPlane CompressionSphere.capCoord p) := by
  rw [he.mfderiv_eq,mfderiv_comp p (hd.mdifferentiableAt (by simp))
    (original_capCoord_smooth.mdifferentiableAt (by simp))]
  rfl

/-- Reuse the established sign algebra after proving the actual two-column
identity. The second surface's columns stay untouched. -/
theorem opposite_frame_coefficients (A A':E2→L[ℝ]E4) (u w u' w':E2)
    (h₀:A' u'=A u) (h₁:A' w'= -(A w)) (B:ActualIntersectionSign.SheetMatrix) :
    ActualIntersectionSign.localSign (frameMatrix A' u' w') B=
      -ActualIntersectionSign.localSign (frameMatrix A u w) B := by
  let P:ActualIntersectionSign.SourceMatrix:=!![1,0;0,-1]
  have hm:frameMatrix A' u' w'=frameMatrix A u w * P := by
    ext i j
    fin_cases j <;> simp [frameMatrix,P,Matrix.mul_apply,Fin.sum_univ_two,h₀,h₁]
  rw [hm]
  have h:=ActualIntersectionSign.localSign_first_reversing (frameMatrix A u w) B P 1
    (by norm_num [P,Matrix.det_fin_two]) (by simp)
  simpa using h

end Poincare4D.ActualCompressionCapSign
