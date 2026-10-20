import ControlledTubeAmbient
import FiniteTubeRadii

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.SimultaneousFiniteAmbientTransversality
open ActualTubeParallelAmbientIsotopy ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
  NormalTubeParallelTransversality ActualMorseSphereNormalFraming FiniteNormalTubeSeparation

variable {ι X : Type} [Finite ι] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [T2Space X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable (r : ι→ℝ) (hr : ∀i,0<r i) (O : ι→Opens X)
  (T : ∀i,NormalSphereProduct (r i) ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O i) (C : Set X)

/-- Actual produced support radii in the ORIGINAL whole tubes. This data is
constructed from old zero-section separation, never a final caller premise. -/
structure SeparatedTubeSupports where
  radius : ι→ℝ
  positive : ∀i,0<radius i
  le_old : ∀i,radius i≤r i
  disjoint : Pairwise (fun i j=>Disjoint
    (controlledTubeCore (O i) (T i) (radius i)) (controlledTubeCore (O j) (T j) (radius j)))
  avoids : ∀i,Disjoint (controlledTubeCore (O i) (T i) (radius i)) C

/-- Original pairwise disjoint compact zeros give actual narrowed pairwise
disjoint cores, using the ACCEPTED finite tube-radius theorem. -/
theorem exists_separatedTubeSupports
    (hpair : Pairwise (fun i j=>Disjoint (range (tubeZeroSphere (hr i) (O i) (T i)))
      (range (tubeZeroSphere (hr j) (O j) (T j)))))
    (hC : IsClosed C) (hzero : ∀i u,tubeZeroSphere (hr i) (O i) (T i) u∉C) :
    Nonempty (SeparatedTubeSupports r O T C) := by
  have hrawpair : Pairwise (fun i j=>Disjoint
      (range (fun u : CellBoundary 3=>NormalTubeParallelTransversality.wholeTube (O i) (T i)
        (⟨0,by simpa using hr i⟩,u)))
      (range (fun u : CellBoundary 3=>NormalTubeParallelTransversality.wholeTube (O j) (T j)
        (⟨0,by simpa using hr j⟩,u)))) := by
    exact hpair
  obtain ⟨ρ,hbounds,havoid,hneq⟩ := exists_finite_separated_tube_radii
    (fun _ : ι=>E2) (fun _ : ι=>CellBoundary 3) r hr
    (fun i=>NormalTubeParallelTransversality.wholeTube (O i) (T i))
    (fun i=>wholeTube_continuous (O i) (T i)) hrawpair C hC hzero
  refine ⟨⟨ρ,fun i=>(hbounds i).1,fun i=>(hbounds i).2,?_,?_⟩⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨w,hw,rfl⟩ ⟨z,hz,heq⟩
    exact hneq i j hij w.1 (by change ‖w.1.val‖≤3*ρ i/4 at hw; linarith [(hbounds i).1])
      z.1 (by change ‖z.1.val‖≤3*ρ j/4 at hz; linarith [(hbounds j).1]) w.2 z.2 heq.symm
  · intro i
    apply disjoint_left.mpr
    rintro x ⟨w,hw,rfl⟩ hx
    exact havoid i w.1 (by change ‖w.1.val‖≤3*ρ i/4 at hw; linarith [(hbounds i).1]) w.2 hx

end Poincare4D.SimultaneousFiniteAmbientTransversality
