import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney02_Stage3CleanDual4D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldNormalFramingAndGeneric4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 03 — transverse corner charts at every Whitney corner

`P1APreparedStage3Output_piece.cornerChart` asks, for every Whitney index `k` of the Stage 3 output
`S`, for a

`SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K (range (S.F' first).core)
  (range (S.F' second).core) ((S.F' first).core (firstPoint (cornerSide k)))`.

This module builds this chart **unconditionally for every `S : Stage3CleanDualOutput P δ_3`, every
control radius and either corner**.

- The paired points lie in the open disc. For a self-intersection this is `F'_dp_open`. For two
  different discs, a boundary point of one disc lies on its framed boundary, and the other disc's
  framing misses that boundary (`F'_disj_bdy_ne`).
- The corner lies off the closed set `K ∪ ⋃ boundary`, because it is a framing point of the open
  handle interior (`F'_int_disj_bdy`, `F'_disj_bdy_ne`).
- Transversality comes from the nonzero sign recorded in `Stage3WhitneyDoublePointPair.signed`.
- The chart comes from `DiffTop.exists_smoothTransverseChart_of_manifold_transverse` for the closed
  obstacle `K ∪ ⋃ boundary`. It is then weakened to `K`, and its sheets are enlarged from the
  open-disc images to the full core ranges (`SmoothTransverseChart.monoSheets`).

Not provided here:
- the quarter-plane normal form of the Whitney disc in this chart (`ModelWhitneyQuarter`);
- the clean-chart clearance (obstacle ∩ chart ball = the two planes) that
  `swarmLiftCliffordModel` needs for `hObsBody` / `hObsPunc`.

Both depend on how the Whitney discs are built (`SwarmW02WhitneyDiscObligation`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Mono

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Weaken the obstacle and enlarge both sheets of a transverse chart. -/
def SmoothTransverseChart.monoSheets {r : M → HalfLine} {δ : ControlRadius} {K K' : Set M}
    {A A' B B' : Set M} {p : M} (T : SmoothTransverseChart r δ K' A B p) (hK : K ⊆ K')
    (hA : A ⊆ A') (hB : B ⊆ B') : SmoothTransverseChart r δ K A' B' p where
  chart :=
    { e := T.chart.e
      e_mem_atlas := T.chart.e_mem_atlas
      center := T.chart.center
      radius := T.chart.radius
      radius_pos := T.chart.radius_pos
      scale := T.chart.scale
      scale_pos := T.chart.scale_pos
      closedBall_subset_target := T.chart.closedBall_subset_target
      disjoint_K := T.chart.disjoint_K.mono_right hK }
  center_eq := T.center_eq
  scale_four := T.scale_four
  imgBall_small := T.imgBall_small
  planeA_subset := T.planeA_subset.trans hA
  planeB_subset := T.planeB_subset.trans hB

theorem SmoothTransverseChart.monoSheets_scaledEmbed {r : M → HalfLine} {δ : ControlRadius}
    {K K' : Set M} {A A' B B' : Set M} {p : M} (T : SmoothTransverseChart r δ K' A B p)
    (hK : K ⊆ K') (hA : A ⊆ A') (hB : B ⊆ B') :
    (T.monoSheets hK hA hB).chart.scaledEmbed = T.chart.scaledEmbed := rfl

end Mono

section DiscCore

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma swarmW03_contMDiff_discCoreMap4D {K : Set M} {b : FramedDiskBoundary M K}
    (f : CInfFramedDisc b) : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D f) := by
  have h1 : ContDiff ℝ ∞ (fun u : Euc 2 => (u, (0 : Euc 2))) := contDiff_id.prodMk contDiff_const
  have h2 : ContDiff ℝ ∞ euc2ProdToEuc4 := by
    have hpi : ContDiff ℝ ∞ (fun p : Euc 2 × Euc 2 =>
        fun i : Fin 4 => ![p.1 0, p.1 1, p.2 0, p.2 1] i) := by
      refine contDiff_pi.mpr fun i => ?_
      fin_cases i
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp hpi
  exact f.contMDiff_extMap.comp (h2.comp h1).contMDiff

lemma swarmW03_discCoreMap4D_image_openD2_subset {K : Set M} {b : FramedDiskBoundary M K}
    (f : CInfFramedDisc b) : discCoreMap4D f '' OpenD2 ⊆ Set.range f.core := by
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨⟨u, Metric.ball_subset_closedBall hu⟩,
    (discCoreMap4D_eq_core f ⟨u, Metric.ball_subset_closedBall hu⟩).symm⟩

/-- A boundary point of the disc parameter lies on the framed boundary. -/
lemma swarmW03_core_mem_boundary_of_not_open {K : Set M} {b : FramedDiskBoundary M K}
    (f : CInfFramedDisc b) (x : ClosedD2) (hx : (x : Euc 2) ∉ OpenD2) :
    f.core x ∈ Set.range b.map := by
  have hnorm : ‖(x : Euc 2)‖ = 1 := by
    have h1 : ‖(x : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 x
    have h2 : ¬ ‖(x : Euc 2)‖ < 1 := fun h => hx (mem_ball_zero_iff.mpr h)
    linarith [not_lt.mp h2]
  let z : BoundaryS1 := ⟨(x : Euc 2), mem_sphere_zero_iff_norm.mpr hnorm⟩
  have hxz : boundaryS1ToD2 z = x := Subtype.ext rfl
  rw [← hxz, f.core_agrees_boundary z]
  exact ⟨_, rfl⟩

end DiscCore

section Corner

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Both paired points of a Whitney double-point pair lie in the open disc. -/
theorem swarmW03_pair_points_open (S : Stage3CleanDualOutput P δ_3) (k : S.κ) (s : Bool) :
    ((S.whitneyPair k).firstPoint s : Euc 2) ∈ OpenD2 ∧
      ((S.whitneyPair k).secondPoint s : Euc 2) ∈ OpenD2 := by
  set w := S.whitneyPair k
  have heq := w.same_image s
  by_cases hd : w.firstDisc = w.secondDisc
  · have hne : w.firstPoint s ≠ w.secondPoint s := fun h => w.distinct s (by rw [hd, h])
    have heq' : (S.F' w.firstDisc).core (w.firstPoint s) =
        (S.F' w.firstDisc).core (w.secondPoint s) := by
      rw [heq]; exact congrArg (fun i => (S.F' i).core (w.secondPoint s)) hd.symm
    exact S.F'_dp_open w.firstDisc _ _ hne heq'
  · constructor
    · by_contra hx
      have hb := swarmW03_core_mem_boundary_of_not_open (S.F' w.firstDisc) _ hx
      have hfr : (S.F' w.firstDisc).core (w.firstPoint s) ∈
          Set.range (S.F' w.secondDisc).framing := by
        rw [heq]; exact (S.F' w.secondDisc).range_core_subset ⟨_, rfl⟩
      exact Set.disjoint_left.mp (S.F'_disj_bdy_ne w.secondDisc w.firstDisc (Ne.symm hd)) hfr hb
    · by_contra hy
      have hb := swarmW03_core_mem_boundary_of_not_open (S.F' w.secondDisc) _ hy
      have hfr : (S.F' w.secondDisc).core (w.secondPoint s) ∈
          Set.range (S.F' w.firstDisc).framing := by
        rw [← heq]; exact (S.F' w.firstDisc).range_core_subset ⟨_, rfl⟩
      exact Set.disjoint_left.mp (S.F'_disj_bdy_ne w.firstDisc w.secondDisc hd) hfr hb

/-- An interior core point of a disc of `S` lies off `K ∪ ⋃ boundary`. -/
theorem swarmW03_core_not_mem_obstacle (S : Stage3CleanDualOutput P δ_3) (i : ι) (x : ClosedD2)
    (hx : (x : Euc 2) ∈ OpenD2) :
    (S.F' i).core x ∉ K ∪ ⋃ j, Set.range (P.boundary j).map := by
  rintro (hK | hB)
  · exact Set.disjoint_left.mp (S.F' i).disjoint_K ((S.F' i).range_core_subset ⟨x, rfl⟩) hK
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
    by_cases hij : i = j
    · subst hij
      have hint : (S.F' i).core x ∈ (S.F' i).framing '' handleInterior :=
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hx, mem_ball_self one_pos⟩, rfl⟩
      exact Set.disjoint_left.mp (S.F'_int_disj_bdy i) hint hj
    · exact Set.disjoint_left.mp (S.F'_disj_bdy_ne i j hij)
        ((S.F' i).range_core_subset ⟨x, rfl⟩) hj

/-- The paired sheets cross transversely at each corner. -/
theorem swarmW03_pair_transverse (S : Stage3CleanDualOutput P δ_3) (k : S.κ) (s : Bool) :
    IsManifoldTransverseAt 4 (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc))
      (discCoreMap4D (S.F' (S.whitneyPair k).secondDisc))
      ((S.whitneyPair k).firstPoint s).1 ((S.whitneyPair k).secondPoint s).1 := by
  have hsgn := (S.whitneyPair k).signed s
  have hne : manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc))
      (discCoreMap4D (S.F' (S.whitneyPair k).secondDisc))
      ((S.whitneyPair k).firstPoint s).1 ((S.whitneyPair k).secondPoint s).1 ≠ 0 := by
    rw [hsgn]; cases s <;> decide
  intro _
  let e := chartAt Euc4 (discCoreMap4D (S.F' (S.whitneyPair k).firstDisc)
    ((S.whitneyPair k).firstPoint s).1)
  have hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (e ∘ discCoreMap4D (S.F' (S.whitneyPair k).firstDisc))
      (e ∘ discCoreMap4D (S.F' (S.whitneyPair k).secondDisc))
      ((S.whitneyPair k).firstPoint s).1 ((S.whitneyPair k).secondPoint s).1).toLinearMap ≠ 0 := by
    intro h0
    apply hne
    unfold manifoldTransverseSign4D transverseSign
    simp [e, h0]
  exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) _ _ _ _).mp hdet

/-- **A transverse corner chart at either corner of every Whitney pair of `S`**, for every control
radius. It is unconditional. -/
theorem swarmW03_exists_cornerChart (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (k : S.κ) (s : Bool) :
    Nonempty (SmoothTransverseChart r δ K
      (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
      (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
      ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s))) := by
  set w := S.whitneyPair k
  have hopen := swarmW03_pair_points_open S k s
  have hEq : discCoreMap4D (S.F' w.firstDisc) (w.firstPoint s).1 =
      discCoreMap4D (S.F' w.secondDisc) (w.secondPoint s).1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact w.same_image s
  have hpK : discCoreMap4D (S.F' w.firstDisc) (w.firstPoint s).1 ∉
      K ∪ ⋃ j, Set.range (P.boundary j).map := by
    rw [discCoreMap4D_eq_core]
    exact swarmW03_core_not_mem_obstacle S _ _ hopen.1
  obtain ⟨T⟩ := exists_smoothTransverseChart_of_manifold_transverse P.continuous_r δ
    P.isClosed_K_union_bdy Metric.isOpen_ball Metric.isOpen_ball
    (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
    (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
    hopen.1 hopen.2 hEq hpK (swarmW03_pair_transverse S k s)
  have hp : discCoreMap4D (S.F' w.firstDisc) (w.firstPoint s).1 =
      (S.F' w.firstDisc).core (w.firstPoint s) := discCoreMap4D_eq_core _ _
  rw [hp] at T
  exact ⟨T.monoSheets Set.subset_union_left
    (swarmW03_discCoreMap4D_image_openD2_subset _)
    (swarmW03_discCoreMap4D_image_openD2_subset _)⟩

/-- Chosen corner charts, in the literal shape of `P1APreparedStage3Output_piece.cornerChart`. -/
def swarmW03CornerChart (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    SmoothTransverseChart r δ K
      (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
      (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
      ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint (cornerSide k))) :=
  (swarmW03_exists_cornerChart S δ k (cornerSide k)).some

/-- The corner chart is centred at the corner. -/
theorem swarmW03CornerChart_center (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    (swarmW03CornerChart S δ cornerSide k).chart.scaledEmbed 0 =
      (S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint (cornerSide k)) :=
  (swarmW03CornerChart S δ cornerSide k).center_eq

/-- The corner chart's ball is control-small and misses `K`, and its scale leaves room
(`4 * scale < radius`) for every chart operation of `Smooth4DSurgeryMoves`, the Clifford torus
included. -/
theorem swarmW03CornerChart_room (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    4 * (swarmW03CornerChart S δ cornerSide k).chart.scale <
        (swarmW03CornerChart S δ cornerSide k).chart.radius ∧
      HasControlDiameter r δ (swarmW03CornerChart S δ cornerSide k).chart.imgBall ∧
      Disjoint (swarmW03CornerChart S δ cornerSide k).chart.imgBall K :=
  ⟨(swarmW03CornerChart S δ cornerSide k).scale_four,
    (swarmW03CornerChart S δ cornerSide k).imgBall_small,
    (swarmW03CornerChart S δ cornerSide k).chart.disjoint_K⟩

end Corner

#print axioms SmoothTransverseChart.monoSheets
#print axioms swarmW03_contMDiff_discCoreMap4D
#print axioms swarmW03_core_mem_boundary_of_not_open
#print axioms swarmW03_pair_points_open
#print axioms swarmW03_core_not_mem_obstacle
#print axioms swarmW03_pair_transverse
#print axioms swarmW03_exists_cornerChart
#print axioms swarmW03CornerChart
#print axioms swarmW03CornerChart_center
#print axioms swarmW03CornerChart_room

end Poincare4DModern.Core
