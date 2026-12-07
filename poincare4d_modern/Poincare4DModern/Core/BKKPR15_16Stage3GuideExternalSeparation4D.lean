import Poincare4DModern.Core.BKKPR15_16Stage3ActualHitPatches4D
import Poincare4DModern.Core.BKKPR15_16Stage3ClearGuidingStrips4D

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

/-- The exact selected guiding circle equals the actual Whitney boundary
image, not merely a subset of its compact framing carrier. -/
theorem guiding_circle_eq_whitney_boundary
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0])) :
    D.image k = W.wCore '' (parabLens2D \ parabLensInt2D) := by
  refine Set.Subset.antisymm ?_ (whitney_boundary_in_guiding_circle D k W hρ hF hG)
  intro x hx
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
      hF s 0 (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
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
      hG 0 s (by linarith [hsabs]) (by rw [abs_zero]; exact div_pos hρ (by norm_num)),
      D.sphereStripMap_on_arc k s hs,hu]

/-- A finite compact external chart family meeting the Whitney only in
its strict interior is completely disjoint from both selected guide
strips after narrowing. The external charts themselves are preserved. -/
theorem exists_guiding_strips_clear_external
    (k : D.κ) {b : Bool} {δW : ControlRadius} {ρ : ℝ} {Φ : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δW (K ∪ ⋃ i, Set.range (P.boundary i).map) ρ Φ)
    (hρ : 0 < ρ)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = D.orientedDiscStripMap k b (WithLp.toLp 2 ![s,t,(0:ℝ),0]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = D.sphereStripMap k (WithLp.toLp 2 ![t,s,(0:ℝ),0]))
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
    rw [D.guiding_circle_eq_whitney_boundary k W hρ hF hG]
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

end Stage3MixedWhitneyArcs
end GuideExterior
#print axioms Stage3MixedWhitneyArcs.guiding_circle_eq_whitney_boundary
#print axioms Stage3MixedWhitneyArcs.exists_guiding_strips_clear_external
end Poincare4DModern.Core
