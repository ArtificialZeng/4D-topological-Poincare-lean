import NativeParameterLift
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse

/-!
The parameter-preserving local inverse argument is adapted from
`DifferentialGeometry/Analysis/Calculus/Inverse/ParameterizedInverse.lean`.
Here the original time coordinate comes first, followed by the entire old
transverse label and the real ambient clock. The triangular derivative has
an explicit continuous linear inverse. The reference module is not imported.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.NativeParameterLift
open ManifoldArcRealization

abbrev Ambient := ArcParameters × ℝ

/-- Split a scalar linear form into its time direction and unchanged labels. -/
theorem ambient_linear_expansion (L : Ambient →L[ℝ] ℝ) (q : Ambient) :
    L q = q.1.1 * L (((1 : ℝ), 0), 0) + L ((0, q.1.2), q.2) := by
  have hq : q = q.1.1 • ((((1 : ℝ), 0), 0) : Ambient) + ((0, q.1.2), q.2) := by
    ext <;> simp
  calc
    L q = L (q.1.1 • ((((1 : ℝ), 0), 0) : Ambient) + ((0, q.1.2), q.2)) :=
      congrArg L hq
    _ = _ := by rw [map_add, map_smul]; rfl

/-- The genuine triangular inverse retains both transverse and clock coordinates. -/
def timeBlockEquiv (L : Ambient →L[ℝ] ℝ)
    (ha : L (((1 : ℝ), 0), 0) ≠ 0) : Ambient ≃L[ℝ] Ambient where
  toFun q := ((L q, q.1.2), q.2)
  invFun q := (((q.1.1 - L ((0, q.1.2), q.2)) / L (((1 : ℝ), 0), 0), q.1.2), q.2)
  left_inv q := by
    apply Prod.ext
    · apply Prod.ext
      · change (L q - L ((0, q.1.2), q.2)) / L (((1 : ℝ), 0), 0) = q.1.1
        rw [ambient_linear_expansion]
        field_simp [ha]
        ring
      · rfl
    · rfl
  right_inv q := by
    apply Prod.ext
    · apply Prod.ext
      · change L (((q.1.1 - L ((0, q.1.2), q.2)) / L (((1 : ℝ), 0), 0), q.1.2), q.2) = q.1.1
        rw [ambient_linear_expansion]
        dsimp only
        field_simp [ha]
        ring
      · rfl
    · rfl
  map_add' q q' := Prod.ext (Prod.ext (L.map_add q q') rfl) rfl
  map_smul' c q := Prod.ext (Prod.ext (L.map_smul c q) rfl) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Smoothness and a nonzero actual time derivative construct a normed local
inverse of the scalar retiming while retaining every other coordinate. -/
theorem exists_normed_time_inverse
    {F : Ambient → ℝ} {V : Set Ambient} {z : Ambient}
    (hF : ContDiffOn ℝ ∞ F V) (hV : IsOpen V) (hz : z ∈ V)
    (hvertical : fderiv ℝ F z (((1 : ℝ), 0), 0) ≠ 0) :
    ∃ P : PartialDiffeomorph ParameterModel ParameterModel Ambient Ambient ∞,
      z ∈ P.source ∧ P.source ⊆ V ∧ ∀ q, P q = ((F q, q.1.2), q.2) := by
  let L : Ambient →L[ℝ] ℝ := fderiv ℝ F z
  let A : Ambient ≃L[ℝ] Ambient := timeBlockEquiv L hvertical
  have hv : ContDiff ℝ ∞ (fun q : Ambient => q.1.2) := by fun_prop
  have hG : ContDiffOn ℝ ∞ (fun q : Ambient => ((F q, q.1.2), q.2)) V :=
    (hF.prodMk hv.contDiffOn).prodMk contDiffOn_snd
  have hderiv := (hF.contDiffAt (hV.mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hDG : HasFDerivAt (fun q : Ambient => ((F q, q.1.2), q.2))
      (A : Ambient →L[ℝ] Ambient) z := by
    convert (hderiv.prodMk
      ((ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp
        (ContinuousLinearMap.fst ℝ ArcParameters ℝ)).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ ArcParameters ℝ).hasFDerivAt using 1 <;> rfl
  obtain ⟨e, hze, heV, he, hei, heq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv hG hV hz hDG
  exact ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he.contMDiffOn
    contMDiffOn_invFun := hei.contMDiffOn }, hze, heV, heq⟩

end Poincare4D.NativeParameterLift
