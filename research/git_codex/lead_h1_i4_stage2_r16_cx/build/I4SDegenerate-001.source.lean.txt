import I4CH2ToFrontierH1
import I4CTunnelStage1
import I5XCircleActual6
import I3CInteriorCutRequest

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H1.Handle.I4S
open Poincare4D.H1 Poincare4D.H1.Handle I4C
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

theorem h2GenBound_zero_iff (n : ℕ) (Y : Set (W U)) :
    H2GenBound n 0 Y ↔ Subsingleton (integralRelativeHomology 2 (minusBoundary n Y)) := by
  constructor
  · rintro ⟨s, hs, hspan⟩
    have he : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst s
    simp only [Finset.coe_empty, Submodule.span_empty] at hspan
    exact ⟨fun x y => by
      have hz (v : integralRelativeHomology 2 (minusBoundary n Y)) : v = 0 := by
        have hv : v ∈ (⊤ : Submodule ℤ _) := Submodule.mem_top
        rw [← hspan] at hv
        simpa only [Submodule.mem_bot] using hv
      exact (hz x).trans (hz y).symm⟩
  · intro h
    refine ⟨∅, by simp, ?_⟩
    simp only [Finset.coe_empty, Submodule.span_empty]
    apply top_unique
    intro v _
    simpa only [Submodule.mem_bot] using h.allEq v 0

theorem stage2_zero_rank {B Y : Set (W U)} (NY : NeatFrontier U Y) {n : ℕ}
    (hInv : InvUpTo 3 n Y) (hRank : H2GenBound n 0 Y) (L : ℕ) :
    iterProg (stepW i4AllowedR22) L B Y NY (fun Z _ => InvUpTo 4 n Z) := by
  exact iterProg_i4R22_pad L Y NY _ ⟨fun _ => hInv.1 (by decide),
    fun _ => hInv.2.1 (by decide), fun _ => hInv.2.2.1 (by decide),
    fun _ => (inv4_iff_minusBoundary n Y).mpr ((h2GenBound_zero_iff n Y).mp hRank),
    fun h => by omega⟩

theorem band_eq_empty_of_upper_le (R : OriginalRealization U) {m b : ℕ} (hb : b ≤ m) :
    band R m b = ∅ := by
  have hmono : StrictMono R.inputs.level := strictMono_nat_of_lt_succ
    fun k => (R.inputs.lower k).trans (R.inputs.upper k)
  exact Set.eq_empty_iff_forall_notMem.mpr fun _ hx =>
    (not_lt_of_ge (hmono.monotone hb)) (hx.1.trans hx.2)

theorem no_physical_side_point_in_collar_open {O : Set (W U)}
    (hO : O ⊆ interiorStratum U) (s : Side) : Disjoint O (sideSet U s) :=
  (sideSet_disjoint_interiorStratum s).symm.mono_left hO

theorem anchored_constant_disk_collar_input (R : OriginalRealization U) :
    let S := H1F.anchoredOriginalRealization R
    let X := originalTail S 4
    ∃ b : ℕ, ∃ p : frontier X,
      let O := band S 0 b ∩ interiorStratum U
      IsClosed X ∧ IsOpen O ∧ O ⊆ interiorStratum U ∧
      ∃ g : C(closedBall (0 : Disk 2) 1, X),
        (∀ z, (g z).val = p.val) ∧ (∀ z, (g z).val ∈ O) ∧
        ∀ z : closedBall (0 : Disk 2) 1, z.val ∈ sphere (0 : Disk 2) 1 →
          (g z).val ∈ frontier X := by
  let S := H1F.anchoredOriginalRealization R
  let X := originalTail S 4
  let N := originalNeat S 4
  obtain ⟨b, _, p, _, hp, _, _⟩ := I5X.anchored_i5_two_constant_circle_germs R
  have hc : IsClosed X := isClosed_le continuous_const S.data.smooth.continuous
  exact ⟨b,p,hc,(isOpen_band S 0 b).inter I5X.isOpen_interiorStratum,inter_subset_right,
    ContinuousMap.const _ ⟨p.val,hc.frontier_subset p.property⟩,fun _ => rfl,fun _ => hp,
      fun _ _ => p.property⟩

end Poincare4D.H1.Handle.I4S
