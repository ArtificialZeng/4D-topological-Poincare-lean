import I5XRegularSublevel
import DifferentialGeometry.Topology.Morse.RegularLevel.Sublevel

noncomputable section
set_option autoImplicit false

open Set Metric Function Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

/-- Euclidean inner-product coordinates and the finite-product coordinates
used by the existing regular sublevel theorem. -/
private def productCoordinates : Disk 2 ≃L[ℝ] MorseModel 2 :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)

private theorem product_sublevel_regular {f : Disk 2 → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hr : ∀ x, f x = a → fderiv ℝ f x ≠ 0) :
    ∀ x : MorseModel 2, f (productCoordinates.symm x) = a →
      ¬ IsCriticalPointAt 𝓘(ℝ, MorseModel 2) (f ∘ productCoordinates.symm) x := by
  intro x hx hzero
  have hnon := hr _ hx
  unfold IsCriticalPointAt at hzero
  rw [mfderiv_eq_fderiv] at hzero
  have hdiff := (hf.differentiable (by simp) (productCoordinates.symm x)).comp x
    productCoordinates.symm.differentiableAt
  have hcomp : (f ∘ productCoordinates.symm) ∘ productCoordinates = f := by
    funext y
    simp
  have hder := fderiv_comp (productCoordinates.symm x)
    (g := f ∘ productCoordinates.symm) (f := productCoordinates)
    (by simpa using hdiff) productCoordinates.differentiableAt
  rw [hcomp, productCoordinates.apply_symm_apply] at hder
  apply hnon
  rw [hder]
  ext v
  exact DFunLike.congr_fun hzero (fderiv ℝ productCoordinates (productCoordinates.symm x) v)

/-- The regular scalar sublevel is a compact smooth surface with boundary,
and the topological disk identification survives the linear coordinate change. -/
theorem regular_sublevel_compact_surface (f : Disk 2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hr : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (F : Disk 2 ≃ₜ Disk 2) (hK : {x | f x ≤ 0} = F '' closedBall 0 1) :
    let K := SublevelSpace (f ∘ productCoordinates.symm) 0
    ∃ cs : ChartedSpace (MorseHalfSpace 1) K,
      (letI := cs; IsManifold (morseModelWithCornersHalfSpace 1) ∞ K) ∧
      CompactSpace K ∧ Nonempty (ClosedCell 2 ≃ₜ K) ∧
      ∀ x : K, (cs.chartAt x x : MorseModel 2) (Fin.last 1) = 0 ↔
        f (productCoordinates.symm x.1) = 0 := by
  let g : MorseModel 2 → ℝ := f ∘ productCoordinates.symm
  have hg : ContMDiff 𝓘(ℝ, MorseModel 2) 𝓘(ℝ, ℝ) ∞ g :=
    (hf.comp productCoordinates.symm.toContinuousLinearMap.contDiff).contMDiff
  have hgr : ∀ x, g x = 0 → ¬ IsCriticalPointAt 𝓘(ℝ, MorseModel 2) g x :=
    product_sublevel_regular hf hr
  let I := 𝓘(ℝ, MorseModel 2)
  let G := F.trans productCoordinates.toHomeomorph
  have hpre : ∀ x : Disk 2, ‖x‖ ≤ 1 ↔ g (G x) ≤ 0 := by
    intro x
    have h := (mem_closedBall_zero_iff :
      x ∈ closedBall (0 : Disk 2) 1 ↔ ‖x‖ ≤ 1).symm
    rw [h]
    change x ∈ closedBall (0 : Disk 2) 1 ↔ f (productCoordinates.symm (productCoordinates (F x))) ≤ 0
    rw [productCoordinates.symm_apply_apply]
    have heq : ∀ y, f y ≤ 0 ↔ y ∈ F '' closedBall (0 : Disk 2) 1 := by
      intro y
      rw [← hK]
      rfl
    rw [heq, F.injective.mem_set_image]
  have H : ClosedCell 2 ≃ₜ SublevelSpace g 0 := G.subtype hpre
  refine ⟨manifoldSublevelChartedSpace (m := 1) I g 0 hg hgr,
    manifoldSublevelIsManifold (m := 1) I g 0 hg hgr, ?_, ⟨H⟩, ?_⟩
  · have : CompactSpace (ClosedCell 2) := isCompact_iff_compactSpace.mp (by
      change IsCompact {z : Disk 2 | ‖z‖ ≤ 1}
      have heq : {z : Disk 2 | ‖z‖ ≤ 1} = closedBall 0 1 :=
        Set.ext fun _ => mem_closedBall_zero_iff.symm
      exact heq.symm ▸ isCompact_closedBall (0 : Disk 2) 1)
    exact H.surjective.compactSpace H.continuous
  · classical
    intro x
    change (((if hx : g x.1 = 0 then manifoldSublevelBoundaryChart I g 0 x hx hg hgr
      else manifoldSublevelInteriorChart I g 0 x (lt_of_le_of_ne x.2 hx) hg) x :
      MorseModel 2) (Fin.last 1) = 0) ↔ g x.1 = 0
    by_cases hx : g x.1 = 0
    · rw [dite_eq_left hx]
      exact iff_of_true (manifoldSublevelBoundaryChart_extend_last_zero I g 0 hg hgr x hx) hx
    · rw [dite_eq_right hx]
      exact iff_of_false (manifoldSublevelInteriorChart_extend_last_pos I g 0 hg x
        (lt_of_le_of_ne x.2 hx)).ne' hx

end Poincare4D.H1.Handle.I5X
