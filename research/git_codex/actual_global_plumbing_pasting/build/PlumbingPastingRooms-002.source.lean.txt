import PlumbingPastingAxis
import GlobalPlumbingConsumers
import Mathlib.Analysis.Convex.Basic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualGlobalPlumbingPasting
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

open ActualGlobalPlumbingCompatibility
/-- Continuity gives a genuine joint source-normal polydisk on which EVERY
convex interpolation stays in a prescribed original chart polydisk. -/
theorem continuous_polydisk_mixing_room (f g : Ambient → Ambient) (R : ℝ) (hR : 0<R)
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (hf0 : f 0=0) (hg0 : g 0=0) :
    ∃ δ : ℝ, 0<δ ∧ ∀ p∈openPolydisk δ, ∀ t∈Icc (0:ℝ) 1,
      f p+t • (g p-f p)∈openPolydisk R := by
  have h0 : (0:Ambient)∈openPolydisk R := ⟨mem_ball_self hR,mem_ball_self hR⟩
  have ho : IsOpen (openPolydisk R) := isOpen_ball.prod isOpen_ball
  have hnear : f ⁻¹' (openPolydisk R) ∩ g ⁻¹' (openPolydisk R)∈𝓝 (0:Ambient) :=
    inter_mem (hf (by simpa only [hf0] using ho.mem_nhds h0))
      (hg (by simpa only [hg0] using ho.mem_nhds h0))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨δ,hδ,?_⟩
  intro p hp t ht
  have hball : p∈ball (0:Ambient) δ := by
    change max (dist p.1 0) (dist p.2 0)<δ
    exact max_lt hp.1 hp.2
  have hh := hsub hball
  exact ((convex_ball (0:ℂ) R).prod (convex_ball (0:ℂ) R)).add_smul_sub_mem hh.1 hh.2 ht

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ}

/-- Actual free-H coordinates and the COMPUTED branch Lambda, in the SAME
original chart. No desired image-control certificate is supplied. -/
theorem actual_branch_mixing_room (F : FreeImmersion d S) (x : ℂ)
    (hx : x∈F.Omega) (c : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (T : TriangularChange) (hs : d x∈c.source) (haxis : c (d x)=(0,0))
    (R : ℝ) (hR : 0<R) :
    ∃ δ : ℝ, 0<δ ∧ ∀ (alpha : ℂ → ℝ),
      (∀ u, alpha u∈Icc (0:ℝ) 1) →
      MapsTo (branchCoordinateMix F x c T alpha) (openPolydisk δ) (openPolydisk R) := by
  let f : Ambient → Ambient := fun p=>c (F.H (x+p.1,p.2))
  have hf : ContinuousAt f 0 :=
    (actual_coordinate_smooth_at_axis F x 0 c
      (by simpa only [add_zero] using hx) (by simpa only [add_zero] using hs)).continuousAt
  have hf0 : f 0=0 := by
    change c (F.H (x+0,0))=(0,0)
    rw [add_zero,F.zero x hx,haxis]
  obtain ⟨δ,hδ,hmix⟩ := continuous_polydisk_mixing_room f T.Lambda R hR hf
    T.Lambda.continuous.continuousAt hf0 T.Lambda.map_zero
  exact ⟨δ,hδ,fun alpha ha p hp=>hmix p hp (alpha p.1) (ha p.1)⟩

end Poincare4D.ActualGlobalPlumbingPasting
