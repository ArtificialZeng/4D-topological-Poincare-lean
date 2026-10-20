import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import DifferentialGeometry.Analysis.Calculus.Inverse.LocalInverse
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
Local C-infinity calibration for the actual height h(t)+nu, retaining the same
normal coordinate and fixing the original zero-normal axis. The scalar local
inverse and the positive source rectangle are constructed, not supplied.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.RelativeNormalHeightCalibration

abbrev NormalPlaneModel := 𝓘(ℝ, ℝ × ℝ)

/-- Retain the exact maps and domains of a genuinely smooth normed local inverse. -/
private def normalPartialDiffeomorph
    (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target) :
    PartialDiffeomorph NormalPlaneModel NormalPlaneModel (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toPartialEquiv := e.toPartialEquiv
  open_source := e.open_source
  open_target := e.open_target
  contMDiffOn_toFun := he.contMDiffOn
  contMDiffOn_invFun := hi.contMDiffOn

/-- The actual global smooth height-plus-normal shear. -/
private def heightNormalShear :
    PartialDiffeomorph NormalPlaneModel NormalPlaneModel (ℝ × ℝ) (ℝ × ℝ) ∞ where
  toFun z := (z.1 + z.2, z.2)
  invFun z := (z.1 - z.2, z.2)
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' _ _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv' _ _ := Prod.ext (sub_add_cancel _ _) rfl
  open_source := isOpen_univ
  open_target := isOpen_univ
  contMDiffOn_toFun :=
    ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd).contDiffOn.contMDiffOn
  contMDiffOn_invFun :=
    ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd).contDiffOn.contMDiffOn

/-- A real smooth calibration of the original scalar-plus-normal height.
No global injectivity, monotonicity, inverse, axis certificate, or rectangle is assumed. -/
theorem exists_relative_normal_height_calibration
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ) (hd : deriv h c ≠ 0) :
    ∃ Ψ : PartialDiffeomorph NormalPlaneModel NormalPlaneModel (ℝ × ℝ) (ℝ × ℝ) ∞,
      (c, 0) ∈ Ψ.source ∧
      (∀ z ∈ Ψ.source, (Ψ z).2 = z.2 ∧ h (Ψ z).1 + (Ψ z).2 = h z.1) ∧
      ∃ ε : ℝ, 0 < ε ∧
        (∀ t ν : ℝ, |t - c| < ε → |ν| ≤ ε → (t, ν) ∈ Ψ.source) ∧
        (∀ t : ℝ, |t - c| < ε → Ψ (t, 0) = (t, 0)) := by
  have hdh : HasDerivAt h (deriv h c) c :=
    (hh.differentiable (by simp) c).hasDerivAt
  obtain ⟨e, hce, _, he, hi, heq⟩ :=
    DifferentialGeometry.Analysis.exists_localInverse_of_hasFDerivAt_equiv
      hh.contDiffOn isOpen_univ (mem_univ c) (hdh.hasFDerivAt_equiv hd)
  let H₀ := e.prod (OpenPartialHomeomorph.refl ℝ)
  have hH₀ : ContDiffOn ℝ ∞ H₀ H₀.source :=
    (he.comp contDiffOn_fst (fun z hz => hz.1)).prodMk contDiffOn_snd
  have hH₀inv : ContDiffOn ℝ ∞ H₀.symm H₀.target :=
    (hi.comp contDiffOn_fst (fun z hz => hz.1)).prodMk contDiffOn_snd
  let H := normalPartialDiffeomorph H₀ hH₀ hH₀inv
  have hH (z : ℝ × ℝ) : H z = (h z.1, z.2) := Prod.ext (heq z.1) rfl
  let F := H.trans heightNormalShear
  have hF (z : ℝ × ℝ) : F z = (h z.1 + z.2, z.2) := by
    change ((H z).1 + (H z).2, (H z).2) = _
    rw [hH]
  have haxis (t : ℝ) : H (t, 0) = F (t, 0) := by
    rw [hH, hF]
    simp
  have hxH : (c, 0) ∈ H.source := ⟨hce, mem_univ _⟩
  have hxF : (c, 0) ∈ F.source := ⟨hxH, mem_univ _⟩
  let Ψ := H.trans F.symm
  have hxΨ : (c, 0) ∈ Ψ.source := by
    refine ⟨hxH, ?_⟩
    change H (c, 0) ∈ F.target
    rw [haxis]
    exact F.map_source hxF
  have hlaws (z : ℝ × ℝ) (hz : z ∈ Ψ.source) :
      (Ψ z).2 = z.2 ∧ h (Ψ z).1 + (Ψ z).2 = h z.1 := by
    have heq' : F (Ψ z) = H z := F.right_inv hz.2
    rw [hF, hH] at heq'
    have hν := congrArg (Prod.snd : ℝ × ℝ → ℝ) heq'
    have hhgt := congrArg (Prod.fst : ℝ × ℝ → ℝ) heq'
    exact ⟨hν, hhgt⟩
  let O : Set (ℝ × ℝ) := Ψ.source ∩ F.source
  have hO : IsOpen O := Ψ.open_source.inter F.open_source
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds ⟨hxΨ, hxF⟩)
  have hrect (t ν : ℝ) (ht : |t - c| < δ / 2) (hν : |ν| ≤ δ / 2) : (t, ν) ∈ O := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (ht.trans (by linarith)) (hν.trans_lt (by linarith))
  refine ⟨Ψ, hxΨ, hlaws, δ / 2, half_pos hδ, ?_, ?_⟩
  · intro t ν ht hν
    exact (hrect t ν ht hν).1
  · intro t ht
    have hmem := hrect t 0 ht (by simpa using (half_pos hδ).le)
    change F.symm (H (t, 0)) = (t, 0)
    rw [haxis]
    exact F.left_inv hmem.2

end Poincare4D.RelativeNormalHeightCalibration
