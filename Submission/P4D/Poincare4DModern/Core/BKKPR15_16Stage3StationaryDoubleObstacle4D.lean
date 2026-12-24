import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CleanActualLocalGuideSources4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual whole old FF double-point locus is a closed obstacle for
the next local stationary branch push. All selected guide boundaries
and every strict Whitney point avoid it, by source uniqueness and
the actual no-triple condition. The lower guide also avoids the entire
sphere family away from the two upper endpoints. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  (S : Stage2BalancedDETData P δ)

/-- All old FF double points, with no finiteness assumption on the whole
family. Local finiteness makes their exact union closed. -/
def stage3DiscDoubleImage : Set M :=
  ⋃ i, (S.F₁ i).core '' S.discIntraPoints i

theorem stage3DiscDoubleImage_closed : IsClosed (stage3DiscDoubleImage S) := by
  apply (S.FG_lf.subset (fun i => ?_)).isClosed_iUnion
  · intro i
    exact ((S.finite_discIntraPoints i).image _).isClosed
  · exact (Set.image_subset_range _ _).trans ((S.F₁ i).range_core_subset.trans Set.subset_union_left)

theorem stage3DiscDoubleImage_mem_iff (x : M) :
    x ∈ stage3DiscDoubleImage S ↔
      ∃ i j : ι, ∃ u v : ClosedD2, (i,u) ≠ (j,v) ∧
        (S.F₁ i).core u = x ∧ (S.F₁ j).core v = x := by
  constructor
  · rintro h
    obtain ⟨i,u,⟨j,v,hne,he⟩,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨i,j,u,v,hne,rfl,he.symm⟩
  · rintro ⟨i,j,u,v,hne,hu,hv⟩
    exact Set.mem_iUnion.mpr ⟨i,u,⟨j,v,hne,hu.trans hv.symm⟩,hu⟩

/-- The entire sphere union is closed, even in a noncompact manifold. -/
theorem stage3SphereCoreUnion_closed :
    IsClosed (⋃ i, Set.range (S.G₁ i).core) :=
  (S.FG_lf.subset (fun i => (S.G₁ i).range_core_subset.trans Set.subset_union_right)).isClosed_iUnion
    (fun i => (isCompact_range (S.G₁ i).core.continuous).isClosed)

variable {S} (D : Stage3MixedWhitneyArcs S)

/-- The actual guide arcs miss old FF double points on both their
lower and upper portions. At upper arcs a coincident pair of F
sources would contradict the established no-triple condition. -/
theorem Stage3MixedWhitneyArcs.image_avoids_discDoubleImage (k : D.κ) :
    Disjoint (D.image k) (stage3DiscDoubleImage S) := by
  rw [Set.disjoint_left]
  intro y hy hd
  obtain ⟨i,j,u,v,hne,hu,hv⟩ := (stage3DiscDoubleImage_mem_iff S y).mp hd
  rcases hy with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · exact hne ((D.discArc_core_hit hu.symm).symm.trans (D.discArc_core_hit hv.symm))
  · exact S.no_triple (Sum.inl (i,u)) (Sum.inl (j,v)) (Sum.inr ((D.pair k).sphere,D.β k t))
      (fun h => hne (Sum.inl.inj h)) (by simp) (by simp) (hu.trans hv.symm) hu

/-- The strict Whitney no-sheet-double condition extends to the entire
closed lens for the FF double image. -/
theorem Stage3MixedWhitneyArcs.whole_core_avoids_discDoubleImage
    (k : D.κ) (α : Euc 2 → M)
    (hBoundary : α '' (parabLens2D \ parabLensInt2D) ⊆ D.image k)
    (hNoDp : ∀ p ∈ parabLensInt2D, ∀ a b : SheetDom ι, a ≠ b →
      sheetCore S.F₁ S.G₁ a = sheetCore S.F₁ S.G₁ b → α p ≠ sheetCore S.F₁ S.G₁ a) :
    Disjoint (α '' parabLens2D) (stage3DiscDoubleImage S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p,hp,rfl⟩ h
  by_cases hi : p ∈ parabLensInt2D
  · obtain ⟨i,j,u,v,hne,hu,hv⟩ := (stage3DiscDoubleImage_mem_iff S (α p)).mp h
    exact hNoDp p hi (Sum.inl (i,u)) (Sum.inl (j,v))
      (fun he => hne (Sum.inl.inj he)) (hu.trans hv.symm) hu.symm
  · exact Set.disjoint_left.mp (D.image_avoids_discDoubleImage k)
      (hBoundary ⟨p,⟨hp,hi⟩,rfl⟩) h

theorem Stage3MixedWhitneyArcs.lower_axis_off_spheres
    {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M} {b : Bool}
    (k : D.κ)
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hF : ∀ s : ℝ, |s| ≤ 1 → Φ (parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)])) =
      D.clearDiscCore k b (WithLp.toLp 2 ![s,(0:ℝ)]))
    (p : Euc 2) (hp : p ∈ parabLens2D)
    (hbelow : p 1 < 1-p 0^2) (hnot : p ∉ parabLensInt2D) :
    W.wCore p ∉ ⋃ i, Set.range (S.G₁ i).core := by
  have hlt : |p 0| < 1 := by
    have hlo : p 0^2-1 ≤ p 1 := hp.2.1
    rw [← sq_abs] at hbelow hlo
    by_contra hn
    have hge : 1 ≤ |p 0| := le_of_not_gt hn
    nlinarith [abs_nonneg (p 0),sq_nonneg (|p 0|-1)]
  have hpLow : p 1 = p 0^2-1 := by
    by_contra hn
    exact hnot ⟨hlt,lt_of_le_of_ne hp.2.1 (Ne.symm hn),hbelow⟩
  have heq : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
      parabSheetF (WithLp.toLp 2 ![p 0,(0:ℝ)]) := by
    ext j; fin_cases j <;> simp [parabSheetF,hpLow]
  let t : unitInterval := Stage3MixedWhitneyArcs.stripClock (p 0) (abs_le.mp hp.1)
  have hCore : W.wCore p = D.discArc k t := by
    unfold FramedWhitneyDiscOnCollar4D.wCore
    rw [heq,W.eq_parabSheetF (p 0) 0 (by linarith [W.hrtop_pos, hp.1])
        (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),hF _ hp.1]
    change D.orientedDiscStripMap k b (WithLp.toLp 2 ![p 0,(0:ℝ),0,0]) = D.discArc k t
    rw [D.orientedDiscStripMap_on_arc,D.discStripMap_on_arc k _ (abs_le.mp hp.1)]
  intro h
  obtain ⟨j,u,hu⟩ := Set.mem_iUnion.mp h
  obtain ⟨e,he,_⟩ := D.discArc_sphereCore_hit (hCore.symm.trans hu.symm)
  have hval := congrArg Subtype.val he
  change (p 0+1)/2 = ((Stage3MixedWhitneyArcs.endParam e : unitInterval) : ℝ) at hval
  cases e <;> simp [Stage3MixedWhitneyArcs.endParam] at hval <;> linarith [abs_lt.mp hlt]

end
#print axioms stage3DiscDoubleImage_closed
#print axioms Stage3MixedWhitneyArcs.image_avoids_discDoubleImage
#print axioms Stage3MixedWhitneyArcs.lower_axis_off_spheres
end Poincare4DModern.Core
