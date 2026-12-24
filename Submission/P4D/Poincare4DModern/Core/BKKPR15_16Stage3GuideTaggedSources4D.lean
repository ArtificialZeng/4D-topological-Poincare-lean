import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ClearGuidingStrips4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Tagged-source uniqueness on the whole chosen guide rectangles,
including the short axial extensions beyond the paired endpoints. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section TaggedGuides
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

/-- The full guide rectangle, not just its axial central arc, contains
no two distinct original disc source points with the same core image. -/
theorem orientedDiscStripMap_unique_source (k : D.κ) (b : Bool) (q : Euc 2)
    (h0 : |q 0| ≤ 1+D.stripRadius k) (h1 : |q 1| ≤ D.stripRadius k)
    (i : ι) (x : ClosedD2)
    (he : D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) = (S.F₁ i).core x) :
    i = (D.pair k).disc ∧ D.discStripBase k (flipEuc2 b q) = x.1 := by
  let v := flipEuc2 b q
  have hd : D.stripRadius k ≤ D.discMargin k := (min_le_right _ _).trans (min_le_left _ _)
  have hv0 : |v 0| ≤ 1 + D.stripRadius k := by
    change |flipEuc2 b q 0| ≤ _
    rw [flipEuc2_apply0]
    exact h0
  have hv1 : |v 1| ≤ D.stripRadius k := by
    change |flipEuc2 b q 1| ≤ _
    rw [flipEuc2_abs1]
    exact h1
  have hA0 : |(stage3ArcAffine (D.discY k) false v) 0| ≤ 1/4 + D.discMargin k := by
    change |v 0 / 4| ≤ _
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [D.stripRadius_pos k]
  have hA1 : |(stage3ArcAffine (D.discY k) false v) 1 - D.discY k| ≤ D.discMargin k := by
    change |D.discY k + v 1 - D.discY k| ≤ _
    rw [add_sub_cancel_left]
    exact hv1.trans hd
  let y : ClosedD2 := ⟨D.discStripBase k v,Metric.ball_subset_closedBall
    (D.discRect k _ hA0 hA1).1⟩
  have hy : D.orientedDiscStripMap k b (euc2ProdToEuc4 (q,0)) =
      (S.F₁ (D.pair k).disc).core y := by
    unfold orientedDiscStripMap discStripMap stage3StripBaseLift
    simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (S.F₁ (D.pair k).disc).extMap_eq (y,⟨0,mem_closedBall_self zero_le_one⟩)
  have htag : ((D.pair k).disc,y) = (i,x) := by
    by_contra hne
    exact (D.discRect k _ hA0 hA1).2 (Or.inl ⟨y,⟨i,x,hne,hy.symm.trans he⟩,rfl⟩)
  exact ⟨(congrArg Prod.fst htag).symm,congrArg (fun z : ι × ClosedD2 => z.2.1) htag⟩

/-- The analogous uniqueness for the original sphere source. -/
theorem sphereStripMap_unique_source (k : D.κ) (q : Euc 2)
    (h1 : |q 1| ≤ 1+D.stripRadius k) (h0 : |q 0| ≤ D.stripRadius k)
    (i : ι) (u : SphereS2)
    (he : D.sphereStripMap k (euc2ProdToEuc4 (q,0)) = (S.G₁ i).core u) :
    ((D.pair k).sphere,D.sphereStripParam k q) = (i,u) := by
  have hd : D.stripRadius k ≤ D.sphereMargin k := (min_le_right _ _).trans (min_le_right _ _)
  have hrect : D.sphereStripParam k q ∉ S.sphereCrossBad (D.pair k).sphere := by
    apply D.sphereRect k (stage3ArcAffine (D.sphereY k) true q)
    · change |q 1 / 4| ≤ _
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
      linarith [D.stripRadius_pos k]
    · change |D.sphereY k + q 0 - D.sphereY k| ≤ _
      rw [add_sub_cancel_left]
      exact h0.trans hd
  by_contra hn
  apply hrect
  apply Or.inl
  refine ⟨i,u,hn,?_⟩
  have hq : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
    ext j; fin_cases j <;> rfl
  rw [← D.sphereStripCore_param]
  change D.sphereStripMap k (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0]) = _
  rw [hq]
  exact he

end Stage3MixedWhitneyArcs
end TaggedGuides

#print axioms Stage3MixedWhitneyArcs.orientedDiscStripMap_unique_source
#print axioms Stage3MixedWhitneyArcs.sphereStripMap_unique_source
end Poincare4DModern.Core
