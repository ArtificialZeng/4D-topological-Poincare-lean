import DGPBasic
import Mathlib.Topology.Homotopy.Basic

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.DGP
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

def diskRestrict (f : ℂ → W U) (hf : ContinuousOn f (closedBall 0 1)) :
    C(DiskDomain ℂ,W U) :=
  ⟨fun x => f x.val,continuousOn_iff_continuous_domRestrict.mp hf⟩

structure DiskMotion (Q : Set (ℂ × W U)) (S : Set ℂ) (f g : ℂ → W U) where
  move : C(unitInterval × DiskDomain ℂ,W U)
  start : ∀ z : DiskDomain ℂ, move (0,z) = f z.val
  finish : ∀ z : DiskDomain ℂ, move (1,z) = g z.val
  fixed : ∀ t (z : DiskDomain ℂ), z.val ∈ S → move (t,z) = f z.val
  graph : ∀ t (z : DiskDomain ℂ), z.val ∈ ball 0 1 → (z.val,move (t,z)) ∈ Q

namespace DiskMotion

variable {Q : Set (ℂ × W U)} {S : Set ℂ} {f g a : ℂ → W U}

theorem fixed_end (F : DiskMotion Q S f g) : EqOn g f (closedBall 0 1 ∩ S) := by
  intro z hz
  exact (F.finish ⟨z,hz.1⟩).symm.trans (F.fixed 1 ⟨z,hz.1⟩ hz.2)

def refl (hf : ContinuousOn f (closedBall 0 1))
    (hQ : ∀ z ∈ ball (0 : ℂ) 1, (z,f z) ∈ Q) : DiskMotion Q S f f where
  move := (diskRestrict f hf).comp ⟨Prod.snd,continuous_snd⟩
  start := fun _ => rfl
  finish := fun _ => rfl
  fixed := fun _ _ _ => rfl
  graph := fun _ _ hz => hQ _ hz

def homotopy (F : DiskMotion Q S f g)
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1)) :
    (diskRestrict f hf).Homotopy (diskRestrict g hg) where
  toFun := F.move
  continuous_toFun := F.move.continuous
  map_zero_left := F.start
  map_one_left := F.finish

def trans (F : DiskMotion Q S f g) (G : DiskMotion Q S g a)
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (ha : ContinuousOn a (closedBall 0 1)) : DiskMotion Q S f a := by
  let H := (F.homotopy hf hg).trans (G.homotopy hg ha)
  refine ⟨⟨H,H.continuous⟩,H.map_zero_left,H.map_one_left,?_,?_⟩
  · intro t z hz
    change H (t,z) = f z.val
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact F.fixed _ z hz
    · exact (G.fixed _ z hz).trans (F.fixed_end ⟨z.property,hz⟩)
  · intro t z hz
    change (z.val,H (t,z)) ∈ Q
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact F.graph _ z hz
    · exact G.graph _ z hz

end DiskMotion
end Poincare4D.H1.Handle.DGP
