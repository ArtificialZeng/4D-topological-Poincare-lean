import ARCJoinedTips
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric Filter
open scoped Manifold ContDiff ContinuousMap unitInterval
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {A : ArcRequest X}

/-- Nonmixed placement uses the full closed unit disk. -/
theorem seed_coreDom_eq (A : ArcRequest X) : coreDom A.placement 1 = closedBall 0 1 := by
  cases h : A.placement with
  | interior => rfl
  | half t => rfl
  | mixed t => exact (A.not_mixed t h).elim

theorem right_mem_seed_coreDom (A : ArcRequest X) : right ∈ coreDom A.placement 1 := by
  rw [seed_coreDom_eq,mem_closedBall_zero_iff]
  change ‖(EuclideanSpace.single 0 1 : Disk 1)‖ ≤ 1
  rw [show (EuclideanSpace.single 0 1 : Disk 1) = PiLp.single 2 0 1 from rfl,
    PiLp.norm_single,Real.norm_eq_abs,abs_one]

/-- The actual source lies in X by closedness and its frontier membership. -/
theorem request_source_mem_neat (N : NeatFrontier U X) (A : ArcRequest X) :
    A.source ∈ X := by
  have h := frontier_subset_closure A.source_frontier
  rwa [(neat_isClosed N).closure_eq] at h

private theorem seed_core_continuous {N : NeatFrontier U X} (B : Seed N A) : Continuous B.core :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr B.smooth.continuous

/-- Apply the prescribed composite to the whole seed, including its exact
source and transverse derivative. -/
def Seed.afterMoves {N : NeatFrontier U X} (B : Seed N A) (ms : List (ChartMove A)) : Seed N A := by
  let f := composite ms ∘ B.core
  have hsource : B.core left ∉ exterior A := by
    intro h
    exact h.2 (B.start.symm ▸ request_source_mem_neat N A)
  have hfix := composite_fixes_near ms (B.core left) hsource
  have hleft : f left = B.core left := hfix.self_of_nhds
  have hsupp (t : Disk 1) (ht : t ∈ coreDom A.placement 1) : (B.core t).val ∈ A.support :=
    B.support ⟨t,ht,rfl⟩
  have hext (t : Disk 1) (ht : t ∈ coreDom A.placement 1) (hn : t ≠ left) :
      f t ∈ exterior A := composite_preserves_exterior ms ⟨hsupp t ht,B.outside t ht hn⟩
  refine {
    core := f
    smooth := composite_smooth ms B.core B.smooth
    injOn := composite_injOn ms B.core B.injOn
    immersion := fun t ht => composite_immersion ms B.core t (B.immersion t ht)
    start := (congrArg Subtype.val hleft).trans B.start
    attach_image := ?_
    outside := fun t ht hn => (hext t ht hn).2
    support := ?_
    transverse := ?_
    tip_exterior := composite_preserves_exterior ms B.tip_exterior }
  · have himage :
        ambient f '' attachArc A.placement 1 =
          (fun x : St A => (composite ms x).val) '' (B.core '' attachArc A.placement 1) := by
      rw [Set.image_image]
      rfl
    have hEnds :
        B.core '' attachArc A.placement 1 = {B.core left,B.core right} := by
      apply (Subtype.val_injective.image_injective)
      rw [Set.image_image]
      change ambient B.core '' attachArc A.placement 1 =
        Subtype.val '' {B.core left,B.core right}
      rw [B.attach_image,Set.image_insert_eq,Set.image_singleton,B.start]
    rw [himage,hEnds,Set.image_insert_eq,Set.image_singleton]
    change {(f left).val,(f right).val} = {A.source,(f right).val}
    rw [hleft,B.start]
  · rintro _ ⟨t,ht,rfl⟩
    by_cases h : t = left
    · subst t
      change (f left).val ∈ A.support
      rw [hleft,B.start]
      exact A.in_support ⟨0,A.path.source⟩
    · exact (hext t ht h).1
  · have heq : (N.ρ ∘ ambient f) =ᶠ[𝓝 left] N.ρ ∘ ambient B.core := by
      filter_upwards [(seed_core_continuous B).continuousAt.preimage_mem_nhds hfix] with t ht
      exact congrArg (fun x : St A => N.ρ x.val) ht
    change 0 < fderiv ℝ (N.ρ ∘ ambient f) left left
    rw [heq.fderiv_eq]
    exact B.transverse

@[simp] theorem Seed.afterMoves_core {N : NeatFrontier U X} (B : Seed N A)
    (ms : List (ChartMove A)) : (B.afterMoves ms).core = composite ms ∘ B.core := rfl

@[simp] theorem Seed.afterMoves_tip {N : NeatFrontier U X} (B : Seed N A)
    (ms : List (ChartMove A)) : (B.afterMoves ms).tip = composite ms B.tip := rfl
end Poincare4D.H1.Handle.H1I2.ARCTransport
