import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RouteB4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_FixedCollarReindex4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The frozen V2 output rooms are not required to be ambient open.
Requiring an ambient-open preparation room containing the entire fixed
collar while excluding the outward old collar is strictly stronger and
inconsistent at each actual root seam. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

theorem swarm_old_seam_mem_closure_outer (p : attachingRegion) :
    oaiSeamPoint p ∈ closure outerCollarOuterHalf := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let d := min (ε/2) (1/4)
  have hd : 0 < d := lt_min (half_pos hε) (by norm_num)
  have hdq : d ≤ 1/4 := min_le_right _ _
  have hdε : d < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let u : Euc2 := (1/2+d) • p.1.1.1
  have hu : ‖u‖ = 1/2+d := by
    dsimp [u]; rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/2+d),
      mem_sphere_zero_iff_norm.mp p.2,mul_one]
  let q : outerCollarAnnulus :=
    ⟨(⟨u,mem_closedBall_zero_iff.mpr (by rw [hu]; linarith)⟩,p.1.2),
      by change 1/4 ≤ ‖u‖; rw [hu]; linarith⟩
  refine ⟨q,?_,?_⟩
  · change 1/2 < ‖u‖
    rw [hu]; linarith
  · change dist (oaiSeamPoint p).1 q.1 < ε
    rw [Prod.dist_eq]
    have hbase : dist (oaiSeamPoint p).1.1 q.1.1 = d := by
      change dist ((1/2:ℝ) • p.1.1.1) ((1/2+d) • p.1.1.1) = d
      rw [dist_eq_norm,← sub_smul]
      have he : (1/2:ℝ)-(1/2+d) = -d := by ring
      rw [he,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hd,
        mem_sphere_zero_iff_norm.mp p.2,mul_one]
    rw [hbase]
    change max d (dist p.1.2 p.1.2) < ε
    rw [dist_self,max_eq_left hd.le]
    exact hdε

theorem swarm_old_seam_mem_closure_outward_image
    {M : Type} [MetricSpace M] {K L : Set M} {b : FramedDiskBoundary M K} {bfull : FramedDiskBoundary M L}
    (C : OuterWhitneyCollar4D b bfull) (p : attachingRegion) :
    b.map p ∈ closure (C.collarMap '' outerCollarOuterHalf) := by
  have he : C.collarMap (oaiSeamPoint p) = b.map p := C.seam_eq p
  rw [← he]
  exact mem_closure_image C.isEmbedding.continuous.continuousAt (swarm_old_seam_mem_closure_outer p)

section Goal
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}

/-- No ambient-open set contained in the allowed V2 region contains
even one point of the old seam. The statement does not assert that
the frozen V2 assembly target (with arbitrary, non-open A) is false. -/
theorem swarm_old_seam_not_in_open_allowed
    (N₀ : OG.κ → Set M)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (k : OG.κ) (p : attachingRegion) {A : Set M}
    (hAo : IsOpen A) (hAsub : A ⊆ N₀ k ∪ OG.obstacleWExtᶜ) :
    (OG.b_W k).map p ∉ A := by
  intro hmem
  have hc := swarm_old_seam_mem_closure_outward_image (OG.outerCollar k) p
  have hne := mem_closure_iff_nhds.mp hc A (hAo.mem_nhds hmem)
  obtain ⟨x,hx,hO⟩ := hne
  have hallowed := hAsub hx
  rcases hallowed with hn | hv
  · exact disjoint_left.mp (hN₀_outer k k) hn hO
  · apply hv
    right
    exact mem_iUnion.mpr ⟨k,image_mono (show outerCollarOuterHalf ⊆ outerCollarClosedHalf from fun p hp =>
      (show (1/2:ℝ) < ‖(p.1.1:Euc2)‖ from hp).le) hO⟩

/-- The current local preparation makes the earlier conditional
reduction impossible whenever the index is present. This is an
interface obstruction, independently of every Level-3/4 theorem. -/
theorem swarm_open_preparation_room_impossible
    (N₀ : OG.κ → Set M)
    (hN₀_outer : ∀ k l, Disjoint (N₀ k) ((OG.outerCollar l).collarMap '' outerCollarOuterHalf))
    (k : OG.κ) {A : Set M}
    (hAsub : A ⊆ N₀ k ∪ OG.obstacleWExtᶜ)
    (T : SwarmRouteBLocalPreparation P.orient (OG.b_W k)
      ((OG.outerCollar k).collarMap '' outerCollarInnerOpen) A OG.obstacleWExt) :
    False := by
  let p : attachingRegion :=
    ⟨(⟨torusBaseE0,mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
      ⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
  have hp : (OG.b_W k).map p ∈ range T.collar.collarMap :=
    ⟨_,T.collar.outer_eq p⟩
  exact swarm_old_seam_not_in_open_allowed N₀ hN₀_outer k p T.openA hAsub (T.collar_sub hp)

end Goal
#print axioms swarm_old_seam_mem_closure_outer
#print axioms swarm_old_seam_mem_closure_outward_image
#print axioms swarm_old_seam_not_in_open_allowed
#print axioms swarm_open_preparation_room_impossible
end Poincare4DModern.Core
