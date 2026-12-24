import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ActualHitPatches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ClearGuidingStrips4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3GuideTaggedSources4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! External branch carriers of an actual Whitney disc can be kept
separate from both full guiding strips, including the moving source
rectangle, by a single choice of broad strip width. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section GuideExterior
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}
  (D : Stage3MixedWhitneyArcs S)

namespace Stage3MixedWhitneyArcs

theorem guiding_circle_eq_whitney_boundary_axis
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hF : ∀ s : ℝ, |s| ≤ 1 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)])) =
        D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,(0:ℝ),0,0]))
    (hG : ∀ s : ℝ, |s| ≤ 1 →
      Φ (parabSheetG (WithLp.toLp 2 ![(0:ℝ),s])) =
        D.sphereStripMap k (WithLp.toLp 2 ![(0:ℝ),s,0,0])) :
    D.image k = W.wCore '' (parabLens2D \ parabLensInt2D) := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rcases hx with ⟨u,rfl⟩|⟨u,rfl⟩
    · let s : ℝ := 2 * (u:ℝ)-1
      have hs : s ∈ Set.Icc (-1:ℝ) 1 := by constructor <;> dsimp [s] <;> linarith [u.2.1,u.2.2]
      have hsabs : |s| ≤ 1 := abs_le.mpr hs
      have hu : stripClock s hs = u := by
        apply Subtype.ext
        change (s+1)/2 = (u:ℝ)
        dsimp [s]; ring
      have hsq : s^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      let p : Euc 2 := WithLp.toLp 2 ![s,s^2-1]
      have hp : p ∈ parabLens2D := ⟨hsabs,le_rfl,by change s^2-1 ≤ 1-s^2; linarith⟩
      have hp' : p ∉ parabLensInt2D := fun h => (lt_irrefl _ h.2.1)
      refine ⟨p,⟨hp,hp'⟩,?_⟩
      change W.Ψ_W (parabSheetF (WithLp.toLp 2 ![s,(0:ℝ)])) = _
      rw [W.eq_parabSheetF s 0 (by linarith [W.hrtop_pos,hsabs])
        (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),
        hF s hsabs,
        D.orientedDiscStripMap_on_arc,D.discStripMap_on_arc k s hs,hu]
    · let s : ℝ := 2 * (u:ℝ)-1
      have hs : s ∈ Set.Icc (-1:ℝ) 1 := by constructor <;> dsimp [s] <;> linarith [u.2.1,u.2.2]
      have hsabs : |s| ≤ 1 := abs_le.mpr hs
      have hu : stripClock s hs = u := by
        apply Subtype.ext
        change (s+1)/2 = (u:ℝ)
        dsimp [s]; ring
      have hsq : s^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
      let p : Euc 2 := WithLp.toLp 2 ![s,1-s^2]
      have hp : p ∈ parabLens2D := ⟨hsabs,by change s^2-1 ≤ 1-s^2; linarith,le_rfl⟩
      have hp' : p ∉ parabLensInt2D := fun h => (lt_irrefl _ h.2.2)
      refine ⟨p,⟨hp,hp'⟩,?_⟩
      change W.Ψ_W (parabSheetG (WithLp.toLp 2 ![(0:ℝ),s])) = _
      rw [W.eq_parabSheetG 0 s (by linarith [W.hrtop_pos,hsabs])
        (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),
        hG s hsabs,
        D.sphereStripMap_on_arc k s hs,hu]
  · rintro _ ⟨p,⟨hp,hnot⟩,rfl⟩
    have hs : p 0 ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp hp.1
    have hside : p 1 = p 0^2-1 ∨ p 1 = 1-p 0^2 := by
      by_contra h
      push Not at h
      have h1 : p 0^2-1 < p 1 := lt_of_le_of_ne hp.2.1 h.1.symm
      have h2 : p 1 < 1-p 0^2 := lt_of_le_of_ne hp.2.2 h.2
      have h3 : |p 0| < 1 := by rw [← sq_abs] at h1 h2; nlinarith [abs_nonneg (p 0)]
      exact hnot ⟨h3,h1,h2⟩
    unfold FramedWhitneyDiscOnCollar4D.wCore
    rcases hside with hlo|hhi
    · have hz : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
          parabSheetF (WithLp.toLp 2 ![p 0,(0:ℝ)]) := by ext j; fin_cases j <;> simp [parabSheetF,hlo]
      rw [hz,W.eq_parabSheetF (p 0) 0 (by linarith [W.hrtop_pos,hp.1])
        (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),hF (p 0) hp.1,
        D.orientedDiscStripMap_on_arc]
      exact Or.inl ⟨Stage3MixedWhitneyArcs.stripClock (p 0) hs,(D.discStripMap_on_arc k (p 0) hs).symm⟩
    · have hz : (WithLp.toLp 2 ![(0:ℝ),p 0,p 1,0] : Euc4) =
          parabSheetG (WithLp.toLp 2 ![(0:ℝ),p 0]) := by ext j; fin_cases j <;> simp [parabSheetG,hhi]
      rw [hz,W.eq_parabSheetG 0 (p 0) (by linarith [W.hrtop_pos,hp.1])
        (by rw [abs_zero]; exact div_pos W.hrtop_pos (by norm_num)),hG (p 0) hp.1]
      exact Or.inr ⟨Stage3MixedWhitneyArcs.stripClock (p 0) hs,(D.sphereStripMap_on_arc k (p 0) hs).symm⟩

theorem exists_guiding_strips_clear_external_of_boundary
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hboundary : D.image k = W.wCore '' (parabLens2D \ parabLensInt2D))

    {n : ℕ} {surf : Fin n → Euc 2 → M} {dom : Fin n → Set (Euc 2)}
    (hsm : ∀ j, Continuous (surf j)) (hcpt : ∀ j, IsCompact (dom j))
    (hexact : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ dom j, W.wCore p = surf j y → p ∈ parabLensInt2D)
    {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ∃ a : ℝ, 0 < a ∧ a ≤ a₀ ∧ a ≤ D.stripRadius k ∧
      (∀ q : Euc 2, |q 0| ≤ 1+a/8 → |q 1| ≤ a/8 →
        ∀ j, ∀ y ∈ dom j, D.clearDiscCore k b q ≠ surf j y) ∧
      (∀ q : Euc 2, |q 1| ≤ 1+a/8 → |q 0| ≤ a/8 →
        ∀ j, ∀ y ∈ dom j, D.sphereStripCore k q ≠ surf j y) := by
  let Z : Set M := ⋃ j, surf j '' dom j
  have hZ : IsClosed Z := isClosed_iUnion_of_finite fun j => ((hcpt j).image (hsm j)).isClosed
  have hdis : Disjoint (D.image k) Z := by
    rw [hboundary]
    rw [Set.disjoint_left]
    rintro z ⟨p,⟨hp,hpi⟩,rfl⟩ hZp
    obtain ⟨j,y,hy,he⟩ := Set.mem_iUnion.mp hZp
    exact hpi (hexact j p hp y hy he.symm)
  obtain ⟨a,ha,ha0,haR,hFA,hGA⟩ := D.exists_guiding_strips_avoiding_closed k b hZ hdis ha₀
  refine ⟨a,ha,ha0,haR,?_,?_⟩
  · intro q hq0 hq1 j y hy he
    exact hFA q hq0 hq1 (Set.mem_iUnion.mpr ⟨j,⟨y,hy,he.symm⟩⟩)
  · intro q hq1 hq0 j y hy he
    exact hGA q hq1 hq0 (Set.mem_iUnion.mpr ⟨j,⟨y,hy,he.symm⟩⟩)

theorem clearDiscCore_actual_source (k : D.κ) (b : Bool) (q : Euc 2)
    (h0 : |q 0| ≤ 1 + D.stripRadius k) (h1 : |q 1| ≤ D.stripRadius k) :
    ∃ x : ClosedD2, D.clearDiscCore k b q = (S.F₁ (D.pair k).disc).core x := by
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
  let x : ClosedD2 := ⟨D.discStripBase k v,Metric.ball_subset_closedBall
    (D.discRect k _ hA0 hA1).1⟩
  refine ⟨x,?_⟩
  have hz : (WithLp.toLp 2 ![q 0,q 1,(0:ℝ),0] : Euc4) = euc2ProdToEuc4 (q,0) := by
    ext j; fin_cases j <;> rfl
  unfold clearDiscCore orientedDiscStripMap discStripMap stage3StripBaseLift
  rw [hz]
  simp only [Function.comp_apply,euc4ToEuc2Prod_euc2ProdToEuc4]
  exact (S.F₁ (D.pair k).disc).extMap_eq (x,⟨0,mem_closedBall_self zero_le_one⟩)

end Stage3MixedWhitneyArcs
end GuideExterior
#print axioms Stage3MixedWhitneyArcs.guiding_circle_eq_whitney_boundary_axis
#print axioms Stage3MixedWhitneyArcs.exists_guiding_strips_clear_external_of_boundary
#print axioms Stage3MixedWhitneyArcs.clearDiscCore_actual_source
end Poincare4DModern.Core
