import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SequentialWhitneyFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
The compact transverse Whitney family selected in natural-number order
has finitely many foreign hits on each whole model lens. The foreign
core union is a closed obstacle and, by protection of all original
sheet-hit points, an original intersection chosen for Fig. 15.9 is
outside this obstacle. This is the finite forbidden-set input required
by the actual lower-side push-off move.
-/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ δW : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  {D : Stage3MixedWhitneyArcs S}

namespace Stage3SelectedMixedWhitneyFamily
variable (T : Stage3SelectedMixedWhitneyFamily D δW)

/-- All foreign original Whitney core images, excluding the selected
one. The union is closed by local finiteness, not by finiteness of
the full family. -/
def foreignCoreUnion (k : D.κ) : Set M :=
  ⋃ l : {l : D.κ // l ≠ k}, T.coreCarrier l.1

theorem foreignCoreUnion_closed (k : D.κ) : IsClosed (T.foreignCoreUnion k) :=
  (T.coreCarrier_locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion
    (fun l : {l : D.κ // l ≠ k} => (T.coreCarrier_compact l.1).isClosed)

theorem wCore_mem_coreCarrier (k : D.κ) (p : Euc 2) (hp : p ∈ parabLens2D) :
    (T.framed k).wCore p ∈ T.coreCarrier k :=
  ⟨WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0],⟨rfl,rfl,hp⟩,rfl⟩

/-- Exact representation of points on the ambient foreign core union
by model lens parameters and foreign labels. -/
theorem mem_foreignCoreUnion_iff (k : D.κ) (x : M) :
    x ∈ T.foreignCoreUnion k ↔
      ∃ (l : D.κ) (q : Euc 2), l ≠ k ∧ q ∈ parabLens2D ∧ (T.framed l).wCore q = x := by
  constructor
  · intro hx
    obtain ⟨l,⟨z,hz,he⟩⟩ := Set.mem_iUnion.mp hx
    let q : Euc 2 := WithLp.toLp 2 ![z 1,z 2]
    have hq : q ∈ parabLens2D := hz.2.2
    refine ⟨l.1,q,l.2,hq,?_⟩
    have heq : (T.framed l.1).wCore q = (T.framed l.1).Ψ_W z := by
      unfold FramedWhitneyDiscOnCollar4D.wCore
      congr 1
      ext j; fin_cases j <;> simp [q,hz.1,hz.2.1]
    exact heq.trans he
  · rintro ⟨l,q,hne,hq,he⟩
    exact Set.mem_iUnion.mpr ⟨⟨l,hne⟩,he ▸ T.wCore_mem_coreCarrier l q hq⟩

/-- The set of forbidden model points on each lens which map to
another selected Whitney core. -/
def foreignHitSet (k : D.κ) : Set (Euc 2) :=
  {p | p ∈ parabLens2D ∧ (T.framed k).wCore p ∈ T.foreignCoreUnion k}

/-- Finiteness of the complete foreign hit set on one selected lens.
Only finitely many foreign compact core carriers meet it, and each
intersection set is finite by actual manifold transversality. -/
theorem foreignHitSet_finite
    (hWW : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q)
    (k : D.κ) : (T.foreignHitSet k).Finite := by
  classical
  let J : Set D.κ := {l | l ≠ k ∧ (T.coreCarrier l ∩ T.coreCarrier k).Nonempty}
  have hJ : J.Finite :=
    (T.coreCarrier_locallyFinite.finite_nonempty_inter_compact (T.coreCarrier_compact k)).subset
      (fun l hl => hl.2)
  let H (l : D.κ) : Set (Euc 2 × Euc 2) :=
    {pq | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧
      (T.framed k).wCore pq.1 = (T.framed l).wCore pq.2}
  have hH (l : D.κ) (hl : l ∈ J) : (H l).Finite := by
    obtain ⟨U,hU,hLU,hsm⟩ := (T.framed k).exists_open_smooth_core
    obtain ⟨V,hV,hLV,hsm'⟩ := (T.framed l).exists_open_smooth_core
    exact finite_manifold_transverse_intersections (by norm_num : 2+2=4)
      isCompact_parabLens2D hU hLU hsm isCompact_parabLens2D hV hLV hsm'
      (hWW k l hl.1.symm)
  refine (hJ.biUnion (fun l hl => (hH l hl).image Prod.fst)).subset ?_
  intro p hp
  have hpl : p ∈ parabLens2D := hp.1
  obtain ⟨l,q,hne,hql,he⟩ := (T.mem_foreignCoreUnion_iff k _).mp hp.2
  have hl : l ∈ J := ⟨hne,⟨(T.framed l).wCore q,
    T.wCore_mem_coreCarrier l q hql,by rw [he]; exact T.wCore_mem_coreCarrier k p hpl⟩⟩
  exact Set.mem_iUnion₂.mpr ⟨l,hl,⟨(p,q),⟨hpl,hql,he.symm⟩,rfl⟩⟩

/-- The actual chosen original sheet-hit point is not forbidden by
the foreign Whitney core set, since that set has no original sheet
hits shared with the selected Whitney. -/
theorem originalHit_not_foreignHit
    (hclear : ∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (T.framed k).wCore p = (T.framed l).wCore q →
      ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a)
    (k : D.κ) (p : Euc 2) (hp : p ∈ parabLens2D)
    (a : SheetDom ι) (he : (T.framed k).wCore p = sheetCore S.F₁ S.G₁ a) :
    p ∉ T.foreignHitSet k := by
  intro h
  obtain ⟨l,q,hne,hq,hEq⟩ := (T.mem_foreignCoreUnion_iff k _).mp h.2
  exact hclear k l hne.symm p hp q hq hEq.symm a he

end Stage3SelectedMixedWhitneyFamily

/-- Actual finer Stage1/2 input produces a globally compatible,
whole-generic Whitney family with finite foreign hits on each lens.
This is the global preparatory geometry needed for Casson local
push-offs. No actual cancellation operation is asserted. -/
theorem exists_p1a_initial_sequential_whitney_family
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (η : ControlRadius)
    (hgeom : ∀ t, δ_geom t ≤ p1aPreparedGeometricRadius η t) :
    ∃ S : Stage2BalancedDETData P (p1aPreparedBalancedRadius η),
      ∃ D : Stage3MixedWhitneyArcs S,
      ∃ T : Stage3SelectedMixedWhitneyFamily D (p1aPreparedMixedWhitneyRadius η),
      T.actualWholeGenericity ∧
      (∀ k, {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
        (T.framed k).wCore pa.1 = sheetCore S.F₁ S.G₁ pa.2}.Finite) ∧
      (∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        IsManifoldTransverseAt 4 (T.framed k).wCore (T.framed l).wCore p q) ∧
      (∀ k l, k ≠ l → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        (T.framed k).wCore p = (T.framed l).wCore q →
        ∀ a : SheetDom ι, (T.framed k).wCore p ≠ sheetCore S.F₁ S.G₁ a) ∧
      (∀ k l j, k ≠ l → k ≠ j → l ≠ j →
        ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, ∀ u ∈ parabLens2D,
        (T.framed k).wCore p = (T.framed l).wCore q →
        (T.framed k).wCore p ≠ (T.framed j).wCore u) ∧
      (∀ k, (T.foreignHitSet k).Finite) := by
  obtain ⟨S⟩ := stage3_fine_initial_balanced_data P (p1aPreparedMixedWhitneyRadius η) hgeom
  obtain ⟨D⟩ := exists_stage3_mixed_whitney_arcs S
  obtain ⟨T,hWhole,hFinite,hWW,hClear,hTriple⟩ := exists_stage3_sequential_mixed_whitney_family D
      (p1aPreparedMixedWhitneyRadius η)
      (fun t => (hgeom t).trans (p1aPreparedGeometricRadius_le_mixedLoop η t))
      (fun _ => le_rfl)
  exact ⟨S,D,T,hWhole,hFinite,hWW,hClear,hTriple,T.foreignHitSet_finite hWW⟩

#print axioms Stage3SelectedMixedWhitneyFamily.foreignHitSet_finite
#print axioms Stage3SelectedMixedWhitneyFamily.originalHit_not_foreignHit
#print axioms exists_p1a_initial_sequential_whitney_family

end Poincare4DModern.Core
