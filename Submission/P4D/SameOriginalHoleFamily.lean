import Submission.P4D.Port436
import Submission.P4D.BufferedShellRepresentatives
import Submission.P4D.OriginalTopcellHoleFamily

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Normalize exactly the charts produced by actual shell extension. -/
noncomputable section
set_option autoImplicit false
open Set Metric Topology Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection EdwardsKirbyDerivedHandlePair
open DS057OriginalPerforatedCarrier (TopFaces)
namespace LashofActualPerforatedCompactExtension
variable {M : Type} [TopologicalSpace M]
  {χ : OpenPartialHomeomorph Euclidean4 M} {D K : Set M} {B C : Set Euclidean4}

/-- The very same holes, expressed in unit coordinates. All fields are
constructed from the existing c_s; none permits selecting substitute holes. -/
structure OriginalHoleFamily (g : BufferedShellData χ D K B C) where
  charts : TopFaces g.S g.L → OpenPartialHomeomorph Euclidean4 M
  formula : ∀ s x, charts s x = χ (g.charts s ((1/4 : ℝ) • x))
  source2 : ∀ s, closedBall 0 2 ⊆ (charts s).source
  same1 : ∀ s, charts s '' closedBall 0 1 = χ '' (g.charts s '' closedBall 0 (1/4 : ℝ))
  same2 : ∀ s, charts s '' closedBall 0 2 = χ '' (g.charts s '' closedBall 0 (1/2 : ℝ))
  doubleInside : ∀ s, charts s '' closedBall 0 2 ⊆
    χ '' interior (derivedNeighborhoodCell g.R s.val).space
  compact2 : ∀ s, IsCompact (charts s '' closedBall 0 2)
  separated2 : Pairwise fun s t => Disjoint
    (charts s '' closedBall 0 2) (charts t '' closedBall 0 2)
  locallyFinite2 : LocallyFinite fun s => charts s '' closedBall 0 2
  finiteFaces : (TopFaces g.S g.L).Finite

def OriginalHoleFamily.closedHoles {g : BufferedShellData χ D K B C}
    (d : OriginalHoleFamily g) : Set M := ⋃ s, d.charts s '' closedBall 0 1

/-- Directly consumes DS056 for the already-produced chart family. -/
theorem exists_same_original_hole_family [T2Space M]
    (g : BufferedShellData χ D K B C) : Nonempty (OriginalHoleFamily g) := by
  let : Finite g.R.faces := g.finiteR.to_subtype
  have hTR : TopFaces g.S g.L ⊆ g.R.faces := fun _ hs => g.subSR hs.1
  obtain ⟨d,hd,hs,h1,h2,_hsub,hcompact,hsep,hlf,_hunion⟩ :=
    DS056OriginalTopcellHoleFamily.exists_original_topcell_hole_family
      g.R (TopFaces g.S g.L) hTR (fun _ hs => hs.2.2) χ
      (fun s => (g.selected s.val s.property.1).1.trans inter_subset_left)
      g.charts (fun s => (g.chartData s).1) (fun s => (g.chartData s).2.1)
      (fun _ => (1/4 : ℝ)) (fun _ => by norm_num) (fun _ => by norm_num)
  have htwo : ∀ s, d s '' closedBall 0 2 =
      χ '' (g.charts s '' closedBall 0 (1/2 : ℝ)) := by
    intro s
    simpa only [show (2:ℝ)*(1/4)=1/2 by norm_num] using h2 s
  refine ⟨⟨d,hd,hs,h1,htwo,?_,hcompact,hsep,hlf,g.finiteR.subset hTR⟩⟩
  intro s
  rw [htwo s]
  exact image_mono (g.chartData s).2.2.2

#print axioms exists_same_original_hole_family
end LashofActualPerforatedCompactExtension
