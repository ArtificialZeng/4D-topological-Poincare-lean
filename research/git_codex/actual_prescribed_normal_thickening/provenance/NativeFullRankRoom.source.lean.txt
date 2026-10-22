import ConstructedNormalFamily
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Full four-dimensional native rank is open. This uses actual tangent
coordinate changes, not continuity of unbundled native model vectors. -/
theorem eventually_native_full_rank (H : ℂ × ℂ → X) (p : ℂ × ℂ)
    (hH : ContMDiffAt (IPlane.prod IPlane) JFour 1 H p)
    (hi : Injective (mfderiv (IPlane.prod IPlane) JFour H p)) :
    ∀ᶠ q in 𝓝 p, Injective (mfderiv (IPlane.prod IPlane) JFour H q) := by
  let I := IPlane.prod IPlane
  let A := inTangentCoordinates I JFour id H
    (fun q : ℂ × ℂ => mfderiv I JFour H q) p
  have hA : ContinuousAt A p := by
    have hbase : ContMDiffAt (I.prod I) JFour 1
        (fun q : (ℂ × ℂ) × (ℂ × ℂ) => H q.2) (p,p) :=
      hH.comp (p,p) contMDiffAt_snd
    exact (hbase.mfderiv (fun _ : ℂ × ℂ => H) id contMDiffAt_id
      (by norm_num : (0 : ℕ∞ω)+1 ≤ 1)).continuousAt
  have hA0 : A p = mfderiv I JFour H p := by
    dsimp only [A]
    erw [inTangentCoordinates_eq_mfderiv_comp_abuse (f := id) (g := H) (x₀ := p) (x := p)
      (mem_chart_source (ModelProd ℂ ℂ) p) (mem_chart_source (EuclideanHalfSpace 4) (H p))]
    simp only [mfderiv_extChartAt_self,mfderivWithin_range_extChartAt_symm]
    ext v <;> rfl
  have hnear : ∀ᶠ q in 𝓝 p, Injective (A q) := by
    apply hA.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    rw [hA0]
    exact hi
  have hsource : ∀ᶠ q : ℂ × ℂ in 𝓝 p, q ∈ (chartAt (ModelProd ℂ ℂ) p).source :=
    (chartAt (ModelProd ℂ ℂ) p).open_source.mem_nhds (mem_chart_source (ModelProd ℂ ℂ) p)
  have htarget : ∀ᶠ q in 𝓝 p,
      H q ∈ (chartAt (EuclideanHalfSpace 4) (H p)).source :=
    hH.continuousAt.eventually ((chartAt (EuclideanHalfSpace 4) (H p)).open_source.mem_nhds
      (mem_chart_source (EuclideanHalfSpace 4) (H p)))
  filter_upwards [hnear,hsource,htarget] with q hq hqs hqt
  have hident : A q =
      (mfderiv JFour 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) (extChartAt JFour (H p)) (H q)).comp
        ((mfderiv I JFour H q).comp
          (mfderivWithin 𝓘(ℝ,ℂ × ℂ) I (extChartAt I p).symm (range I)
            (extChartAt I p q))) := by
    dsimp only [A]
    erw [inTangentCoordinates_eq_mfderiv_comp (f := id) (g := H) (x₀ := p) (x := q) hqs hqt]
    ext v <;> rfl
  rw [hident] at hq
  have hsur := (isInvertible_mfderivWithin_extChartAt_symm
    ((extChartAt I p).map_source (by simpa only [extChartAt_source] using hqs))).surjective
  have hcomp : Injective (fun v : ℂ × ℂ =>
      (mfderiv JFour 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) (extChartAt JFour (H p)) (H q))
        ((mfderiv I JFour H q) v)) :=
    hq.of_comp_right (g := mfderivWithin 𝓘(ℝ,ℂ × ℂ) I (extChartAt I p).symm
      (range I) (extChartAt I p q)) hsur
  exact Injective.of_comp hcomp

theorem native_full_rank_open_on_room (H : ℂ × ℂ → X) (T : Set (ℂ × ℂ))
    (hT : IsOpen T) (hH : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H T) :
    IsOpen {p | p ∈ T ∧ Injective (mfderiv (IPlane.prod IPlane) JFour H p)} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨hp,hpr⟩
  have hnear := eventually_native_full_rank H p
    ((hH.contMDiffAt (hT.mem_nhds hp)).of_le (by simp)) hpr
  filter_upwards [hT.mem_nhds hp,hnear] with q hq hqr
  exact ⟨hq,hqr⟩

/-- Compactness gives one smaller source room and one positive normal radius
for the ACTUAL four-dimensional derivative. No global injectivity is claimed. -/
theorem uniform_native_full_rank_room (H : ℂ × ℂ → X) (S O : Set ℂ)
    (hS : IsCompact S) (hO : IsOpen O) (hSO : S ⊆ O) (r : ℝ) (hr : 0 < r)
    (hH : ContMDiffOn (IPlane.prod IPlane) JFour ∞ H (O ×ˢ ball (0 : ℂ) r))
    (hi : ∀ z ∈ S, Injective (mfderiv (IPlane.prod IPlane) JFour H (z,0))) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ S ⊆ Ω ∧ ∃ ρ : ℝ, 0 < ρ ∧
      Ω ×ˢ ball (0 : ℂ) ρ ⊆ O ×ˢ ball (0 : ℂ) r ∧
      ∀ p ∈ Ω ×ˢ ball (0 : ℂ) ρ, Injective (mfderiv (IPlane.prod IPlane) JFour H p) := by
  let R : Set (ℂ × ℂ) := {p | p ∈ O ×ˢ ball (0 : ℂ) r ∧
    Injective (mfderiv (IPlane.prod IPlane) JFour H p)}
  have hR : IsOpen R := native_full_rank_open_on_room H _ (hO.prod isOpen_ball) hH
  obtain ⟨Ω,hΩ,hSΩ,ρ,hρ,hprod⟩ := compact_source_normal_radius S hS R hR
    (fun z hz => ⟨⟨hSO hz,mem_ball_self hr⟩,hi z hz⟩)
  exact ⟨Ω,hΩ,hSΩ,ρ,hρ,(fun _ hp => (hprod hp).1),(fun _ hp => (hprod hp).2)⟩

end Poincare4D.ActualImmersedNormalThickening
