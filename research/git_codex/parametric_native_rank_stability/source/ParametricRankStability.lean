import ParametricRankTarget
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! Compact native C1 immersion stability, localized with the actual tangent-coordinate derivative.
Adapted from the single-derivative half of pinned DG Manifold/Coincidences.lean:138–219;
no coincidence condition, target interior assumption or boundaryless target is needed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff Classical
namespace Poincare4D.ParametricNativeRank
open ManifoldRelativeImmersion
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual rank is open in both parameter and source, in the same native tangent fibres. -/
theorem eventually_rank_near
    (β : F→ℂ→X) (x : ℂ)
    (hf : ContMDiffAt (𝓘(ℝ,F).prod IPlane) JFour 1 (uncurry β) ((0 : F),x))
    (hi : Injective (mfderiv IPlane JFour (β 0) x)) :
    ∀ᶠ p : F  ×  ℂ in 𝓝 ((0 : F),x), Injective (mfderiv IPlane JFour (β p.1) p.2) := by
  let A := inTangentCoordinates IPlane JFour Prod.snd (uncurry β)
    (fun p : F  ×  ℂ => mfderiv IPlane JFour (β p.1) p.2) ((0 : F),x)
  have hA : ContinuousAt A ((0 : F),x) := by
    have hbase : ContMDiffAt (((𝓘(ℝ,F)).prod IPlane).prod IPlane) JFour 1
        (fun q : (F  ×  ℂ) × ℂ => β q.1.1 q.2) (((0 : F),x),x) :=
      hf.comp (((0 : F),x),x) (contMDiffAt_fst.fst.prodMk contMDiffAt_snd)
    exact (hbase.mfderiv (fun p : F  ×  ℂ => β p.1) Prod.snd
      contMDiffAt_snd (by norm_num : (0 : ℕ∞ω)+1≤1)).continuousAt
  have hA0 : A ((0 : F),x)=mfderiv IPlane JFour (β 0) x := by
    dsimp only [A]
    erw [inTangentCoordinates_eq_mfderiv_comp_abuse (f:=Prod.snd)
      (g:=uncurry β) (x₀:=((0 : F),x)) (x:=((0 : F),x))
      (mem_chart_source ℂ x) (mem_chart_source (EuclideanHalfSpace 4) (β 0 x))]
    simp only [mfderiv_extChartAt_self,mfderivWithin_range_extChartAt_symm]
    ext v
    rfl
  have hnear : ∀ᶠ p : F  ×  ℂ in 𝓝 ((0 : F),x), Injective (A p) := by
    apply hA.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    rw [hA0]
    exact hi
  have hsource : ∀ᶠ p : F  ×  ℂ in 𝓝 ((0 : F),x), p.2∈(chartAt ℂ x).source :=
    continuous_snd.continuousAt.eventually
      ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
  have htarget : ∀ᶠ p : F  ×  ℂ in 𝓝 ((0 : F),x), β p.1 p.2∈(chartAt (EuclideanHalfSpace 4) (β 0 x)).source :=
    hf.continuousAt.eventually
      ((chartAt (EuclideanHalfSpace 4) (β 0 x)).open_source.mem_nhds
        (mem_chart_source (EuclideanHalfSpace 4) (β 0 x)))
  filter_upwards [hnear,hsource,htarget] with p hp hps hpt
  have hident : A p =
      (mfderiv JFour 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) (extChartAt JFour (β 0 x)) (β p.1 p.2)).comp
        ((mfderiv IPlane JFour (β p.1) p.2).comp
          (mfderivWithin 𝓘(ℝ,ℂ) IPlane (extChartAt IPlane x).symm (range IPlane)
            (extChartAt IPlane x p.2))) := by
    dsimp only [A]
    erw [inTangentCoordinates_eq_mfderiv_comp (f:=Prod.snd)
      (g:=uncurry β) (x₀:=((0 : F),x)) (x:=p) hps hpt]
    ext v
    rfl
  rw [hident] at hp
  have hsur := (isInvertible_mfderivWithin_extChartAt_symm
    ((extChartAt IPlane x).map_source (by simpa only [extChartAt_source] using hps))).surjective
  have hcomp : Injective (fun v : ℂ =>
      (mfderiv JFour 𝓘(ℝ,EuclideanSpace ℝ (Fin 4)) (extChartAt JFour (β 0 x)) (β p.1 p.2))
        ((mfderiv IPlane JFour (β p.1) p.2) v)) :=
    hp.of_comp_right (g:=mfderivWithin 𝓘(ℝ,ℂ) IPlane (extChartAt IPlane x).symm
      (range IPlane) (extChartAt IPlane x p.2)) hsur
  exact Injective.of_comp hcomp

/-- One genuine parameter neighbourhood works on the entire compact source S. -/
theorem parametric_rank_stability (β : F→ℂ→X) (S : Set ℂ) (hS : IsCompact S)
    (hf : ∀ x∈S,ContMDiffAt (𝓘(ℝ,F).prod IPlane) JFour 1 (uncurry β) ((0 : F),x))
    (hi : ∀ x∈S,Injective (mfderiv IPlane JFour (β 0) x)) :
    ∀ᶠ v in 𝓝 (0:F), ∀ x∈S,Injective (mfderiv IPlane JFour (β v) x) := by
  apply hS.eventually_forall_of_forall_eventually
  intro x hx
  exact eventually_rank_near β x (hf x hx) (hi x hx)

theorem parametricRankStabilityTarget_holds : parametricRankStabilityTarget (F:=F) (X:=X) :=
  parametric_rank_stability

end Poincare4D.ParametricNativeRank
#print axioms Poincare4D.ParametricNativeRank.parametricRankStabilityTarget_holds
