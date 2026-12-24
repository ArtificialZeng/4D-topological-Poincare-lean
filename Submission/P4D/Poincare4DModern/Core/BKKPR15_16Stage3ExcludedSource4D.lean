import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ExactCollarCapture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Closed obstacle made from the complements of actual open source
patches. Local finiteness implies closedness of the union even for an
infinite input family. A perturbed Whitney core avoiding this obstacle
can meet an original sheet only inside one of the selected source
patches. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section ExcludedSource
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  (S : Stage2BalancedDETData P δ)

/-- The exclusion refers to source points, not arbitrary ambient
carriers: every original core image outside the prescribed open patches
is excluded. -/
def stage3ExcludedSourceUnion (U_F : ι → Set ClosedD2) (U_G : ι → Set SphereS2) : Set M :=
  ⋃ i, (S.F₁ i).core '' (U_F i)ᶜ ∪ (S.G₁ i).core '' (U_G i)ᶜ

theorem stage3ExcludedSourceUnion_closed
    {U_F : ι → Set ClosedD2} {U_G : ι → Set SphereS2}
    (hF : ∀ i, IsOpen (U_F i)) (hG : ∀ i, IsOpen (U_G i)) :
    IsClosed (stage3ExcludedSourceUnion S U_F U_G) := by
  let A := fun i => (S.F₁ i).core '' (U_F i)ᶜ ∪ (S.G₁ i).core '' (U_G i)ᶜ
  have hA : LocallyFinite A := S.FG_lf.subset fun i =>
    Set.union_subset_union
      ((Set.image_subset_range _ _).trans (S.F₁ i).range_core_subset)
      ((Set.image_subset_range _ _).trans (S.G₁ i).range_core_subset)
  exact hA.isClosed_iUnion fun i =>
    (((hF i).isClosed_compl.isCompact.image (S.F₁ i).core.continuous).union
      ((hG i).isClosed_compl.isCompact.image (S.G₁ i).core.continuous)).isClosed

theorem stage3ExcludedSourceUnion_disc_capture
    {U_F : ι → Set ClosedD2} {U_G : ι → Set SphereS2}
    {i : ι} {x : ClosedD2}
    (h : (S.F₁ i).core x ∉ stage3ExcludedSourceUnion S U_F U_G) :
    x ∈ U_F i := by
  by_contra hx
  exact h (Set.mem_iUnion.mpr ⟨i,Or.inl ⟨x,hx,rfl⟩⟩)

theorem stage3ExcludedSourceUnion_sphere_capture
    {U_F : ι → Set ClosedD2} {U_G : ι → Set SphereS2}
    {i : ι} {u : SphereS2}
    (h : (S.G₁ i).core u ∉ stage3ExcludedSourceUnion S U_F U_G) :
    u ∈ U_G i := by
  by_contra hu
  exact h (Set.mem_iUnion.mpr ⟨i,Or.inr ⟨u,hu,rfl⟩⟩)

/-- Add the fixed original obstacle to the source-exclusion obstacle;
any map whose original core hits occur in the designated source patches
remains disjoint from this larger closed set. -/
theorem stage3_exists_closed_source_exclusion
    {U_F : ι → Set ClosedD2} {U_G : ι → Set SphereS2}
    (hF : ∀ i, IsOpen (U_F i)) (hG : ∀ i, IsOpen (U_G i))
    {A : Set M}
    (hK : Disjoint A (K ∪ ⋃ i, Set.range (P.boundary i).map))
    (hFA : ∀ i (x : ClosedD2), (S.F₁ i).core x ∈ A → x ∈ U_F i)
    (hGA : ∀ i (u : SphereS2), (S.G₁ i).core u ∈ A → u ∈ U_G i) :
    ∃ Q : Set M, IsClosed Q ∧ (K ∪ ⋃ i, Set.range (P.boundary i).map) ⊆ Q ∧
      Disjoint A Q ∧
      (∀ i (x : ClosedD2), (S.F₁ i).core x ∉ Q → x ∈ U_F i) ∧
      (∀ i (u : SphereS2), (S.G₁ i).core u ∉ Q → u ∈ U_G i) := by
  let Q₀ := K ∪ ⋃ i, Set.range (P.boundary i).map
  let Q₁ := stage3ExcludedSourceUnion S U_F U_G
  refine ⟨Q₀ ∪ Q₁, P.isClosed_K_union_bdy.union (stage3ExcludedSourceUnion_closed S hF hG),
    Set.subset_union_left,Set.disjoint_left.mpr ?_,?_,?_⟩
  · intro y hy hyQ
    rcases hyQ with hy0|hy1
    · exact Set.disjoint_left.mp hK hy hy0
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hy1
      rcases hi with ⟨x,hx,rfl⟩|⟨u,hu,rfl⟩
      · exact hx (hFA i x hy)
      · exact hu (hGA i u hy)
  · intro i x hx
    exact stage3ExcludedSourceUnion_disc_capture S (fun h => hx (Or.inr h))
  · intro i u hu
    exact stage3ExcludedSourceUnion_sphere_capture S (fun h => hu (Or.inr h))

end ExcludedSource

/-- An original sphere local chart centered at u has a genuine open
source neighborhood covered by any prescribed positive parameter ball.
The hemisphere is fixed at u throughout this neighborhood, so this
remains true at the equator. -/
theorem stage3_exists_open_sphere_source_patch (u : SphereS2) {R : ℝ} (hR : 0 < R) :
    ∃ U : Set SphereS2, IsOpen U ∧ u ∈ U ∧
      ∀ y ∈ U, ∃ q ∈ Metric.ball (sphereLocalCoord4D u) R,
        sphereLocalParam4D u q = y.1 := by
  let coord (i : Fin 3) : SphereS2 → ℝ := fun x => x.1 i
  have hcoord (i : Fin 3) : Continuous (coord i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
  by_cases hz : 0 ≤ u.1 2
  · let A : Set SphereS2 := {y | -(1:ℝ) < y.1 2}
    have hA : IsOpen A := isOpen_lt continuous_const (hcoord 2)
    have huA : u ∈ A := by change -(1:ℝ) < u.1 2; linarith
    have hcont : ContinuousOn sphereUPlus A := by
      intro y hy
      have hd : 1+y.1 2 ≠ 0 := by change -(1:ℝ) < y.1 2 at hy; linarith
      apply ContinuousAt.continuousWithinAt
      unfold sphereUPlus
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
        (continuousAt_pi.mpr fun j => ?_)
      fin_cases j
      · exact (hcoord 0).continuousAt.div (continuousAt_const.add (hcoord 2).continuousAt) hd
      · exact (hcoord 1).continuousAt.div (continuousAt_const.add (hcoord 2).continuousAt) hd
    let U := A ∩ sphereUPlus ⁻¹' Metric.ball (sphereLocalCoord4D u) R
    have hU : IsOpen U := hcont.isOpen_inter_preimage hA Metric.isOpen_ball
    have hu : sphereLocalCoord4D u = sphereUPlus u := by
      unfold sphereLocalCoord4D; rw [ite_eq_left hz]; rfl
    refine ⟨U,hU,⟨huA,?_⟩,?_⟩
    · change sphereUPlus u ∈ Metric.ball (sphereLocalCoord4D u) R
      rw [hu]; exact Metric.mem_ball_self hR
    · intro y hy
      refine ⟨sphereUPlus y,hy.2,?_⟩
      unfold sphereLocalParam4D
      rw [ite_eq_left hz]
      exact sphereS2HemispherePlus_uPlus hy.1
  · let A : Set SphereS2 := {y | y.1 2 < 1}
    have hA : IsOpen A := isOpen_lt (hcoord 2) continuous_const
    have huA : u ∈ A := by change u.1 2 < 1; linarith [not_le.mp hz]
    have hcont : ContinuousOn sphereUMinus A := by
      intro y hy
      have hd : 1-y.1 2 ≠ 0 := by change y.1 2 < 1 at hy; linarith
      apply ContinuousAt.continuousWithinAt
      unfold sphereUMinus
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.continuousAt.comp
        (continuousAt_pi.mpr fun j => ?_)
      fin_cases j
      · exact (hcoord 0).continuousAt.div (continuousAt_const.sub (hcoord 2).continuousAt) hd
      · exact ((hcoord 1).continuousAt.div (continuousAt_const.sub (hcoord 2).continuousAt) hd).neg
    let U := A ∩ sphereUMinus ⁻¹' Metric.ball (sphereLocalCoord4D u) R
    have hU : IsOpen U := hcont.isOpen_inter_preimage hA Metric.isOpen_ball
    have hu : sphereLocalCoord4D u = sphereUMinus u := by
      unfold sphereLocalCoord4D; rw [ite_eq_right hz]; rfl
    refine ⟨U,hU,⟨huA,?_⟩,?_⟩
    · change sphereUMinus u ∈ Metric.ball (sphereLocalCoord4D u) R
      rw [hu]; exact Metric.mem_ball_self hR
    · intro y hy
      refine ⟨sphereUMinus y,hy.2,?_⟩
      unfold sphereLocalParam4D
      rw [ite_eq_right hz]
      exact sphereS2HemisphereMinusOriented_uMinus hy.1

#print axioms stage3_exists_closed_source_exclusion
#print axioms stage3_exists_open_sphere_source_patch
end Poincare4DModern.Core
