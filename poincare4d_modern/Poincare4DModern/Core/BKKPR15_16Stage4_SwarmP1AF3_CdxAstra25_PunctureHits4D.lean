import Poincare4DModern.Core.BKKPR15_16Stage4Prop16_1Builder4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalAttack_01A_SignJump4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07B_PipeTubingEngine4D
import Batteries.Tactic.OpenPrivate

/-! Retention of ordered sphere double points under small excision of the
protected poles. Each retained sheet has an explicit disk preimage. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

open private swarmW07_sphereS2HemisphereMinus_inj from
  Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07B_PipeTubingEngine4D

/-- Shrinking the polar excision places a prescribed nonpolar point inside
any prescribed positive disk radius at most one. -/
theorem cdxAstra25_puncture_eventually_lifts_point
    {p x : SphereS2} (hx : x ≠ p) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    ∃ d > (0 : ℝ), ∀ R, ∀ hR : 0 < R, R ≤ d →
      ∃ u : ClosedD2, ‖u.1‖ < a ∧ puncturedSphereCap p hR u = x := by
  let z : SphereS2 := ⟨sphereReflectTo p x.1, sphereReflectTo_mem_sphere p x.2⟩
  have hz : z.1 ≠ northPoleS2.1 := by
    intro he
    have hh := congrArg (sphereReflectTo p) he
    change sphereReflectTo p (sphereReflectTo p x.1) = sphereReflectTo p northPoleS2.1 at hh
    rw [sphereReflectTo_involutive, sphereReflectTo_northPole] at hh
    exact hx (Subtype.ext hh)
  let v : Euc 2 := WithLp.toLp 2 ![z.1 0 / (1 - z.1 2), -(z.1 1 / (1 - z.1 2))]
  let w : Euc 2 := WithLp.toLp 2 ![v 0, -v 1]
  have hw : sphereS2HemisphereMinus w = z.1 :=
    atk_hemiMinusOr_stereo_inv z.2 (sub_pos.mpr (atk_c_lt_one_of_ne_north hz))
  have hpos : 0 < ‖w‖ + 1 := by positivity
  refine ⟨a / (‖w‖ + 1), div_pos ha hpos, ?_⟩
  intro R hR hRd
  have hb := (le_div_iff₀ hpos).mp hRd
  have hn : ‖R • w‖ < a := by
    rw [norm_smul, Real.norm_of_nonneg hR.le]
    linarith only [hb, hR]
  let u : ClosedD2 := ⟨R • w, mem_closedBall_zero_iff.mpr (hn.le.trans ha1)⟩
  refine ⟨u, hn, Subtype.ext ?_⟩
  change sphereReflectTo p (sphereS2HemisphereMinus (R⁻¹ • R • w)) = x.1
  rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul, hw]
  exact sphereReflectTo_involutive p x.1

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η δ : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r η K ι}

private theorem collision_away_from_protected_pole
    (S : Stage3CleanDualOutput P δ) {i j : ι} {x y : SphereS2}
    (hne : (i,x) ≠ (j,y)) (he : (S.G' i).core x = (S.G' j).core y) :
    x ≠ (S.geom_dual_diag i).choose_spec.choose := by
  intro hx
  have hF : (S.F' i).core (S.geom_dual_diag i).choose = (S.G' i).core x := by
    rw [hx]
    exact (S.geom_dual_diag i).choose_spec.choose_spec
  exact S.no_triple (Sum.inr (i,x)) (Sum.inr (j,y)) (Sum.inl (i,(S.geom_dual_diag i).choose))
    (fun h => hne (Sum.inr_injective h)) (by intro h; cases h) (by intro h; cases h) he hF.symm

/-- Every actual ordered self or cross collision of the Stage 3 spheres
survives in distinct strict-inner labels of their punctured disks. The
excision radius may be chosen independently on each sphere. -/
theorem cdxAstra25_stage3_puncture_retains_ordered_hit
    (S : Stage3CleanDualOutput P δ) {i j : ι} {x y : SphereS2}
    (hne : (i,x) ≠ (j,y)) (he : (S.G' i).core x = (S.G' j).core y)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let p := fun k : ι => (S.geom_dual_diag k).choose_spec.choose
    ∃ d > (0 : ℝ), ∀ R : ι → ℝ, ∀ hR : ∀ k, 0 < R k, R i ≤ d → R j ≤ d →
      ∃ u v : ClosedD2, ‖u.1‖ < a ∧ ‖v.1‖ < a ∧ (i,u) ≠ (j,v) ∧
        puncturedSphereCap (p i) (hR i) u = x ∧ puncturedSphereCap (p j) (hR j) v = y ∧
        (S.G' i).core (puncturedSphereCap (p i) (hR i) u) =
          (S.G' j).core (puncturedSphereCap (p j) (hR j) v) := by
  intro p
  obtain ⟨d₁, hd₁, h₁⟩ := cdxAstra25_puncture_eventually_lifts_point
    (collision_away_from_protected_pole S hne he) ha ha1
  obtain ⟨d₂, hd₂, h₂⟩ := cdxAstra25_puncture_eventually_lifts_point
    (collision_away_from_protected_pole S hne.symm he.symm) ha ha1
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro R hR hi hj
  obtain ⟨u, hu, hux⟩ := h₁ _ (hR i) (hi.trans (min_le_left ..))
  obtain ⟨v, hv, hvy⟩ := h₂ _ (hR j) (hj.trans (min_le_right ..))
  change puncturedSphereCap (p i) (hR i) u = x at hux
  change puncturedSphereCap (p j) (hR j) v = y at hvy
  refine ⟨u, v, hu, hv, ?_, hux, hvy, ?_⟩
  · intro h
    have hh := congrArg
      (fun q : ι × ClosedD2 => (q.1, puncturedSphereCap (p q.1) (hR q.1) q.2)) h
    change (i,puncturedSphereCap (p i) (hR i) u) = (j,puncturedSphereCap (p j) (hR j) v) at hh
    rw [hux, hvy] at hh
    exact hne hh
  · rw [hux, hvy]; exact he


/-- The complementary disks can be collectively injective on a fixed positive
inner radius for arbitrarily small cuts exactly when the raw sphere cores
were collectively injective. -/
theorem cdxAstra25_stage3_clean_small_punctures_iff
    (S : Stage3CleanDualOutput P δ) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    let p := fun k : ι => (S.geom_dual_diag k).choose_spec.choose
    (∀ d > (0 : ℝ), ∃ (R : ι → ℝ) (hR : ∀ k, 0 < R k), (∀ k, R k ≤ d) ∧
      Set.InjOn (fun q : ι × ClosedD2 => (S.G' q.1).core (puncturedSphereCap (p q.1) (hR q.1) q.2))
        {q | ‖q.2.1‖ < a}) ↔ Function.Injective (fun q : ι × SphereS2 => (S.G' q.1).core q.2) := by
  intro p
  constructor
  · rintro hsmall ⟨i,x⟩ ⟨j,y⟩ he
    by_contra hne
    obtain ⟨d,hd,hhit⟩ := cdxAstra25_stage3_puncture_retains_ordered_hit S hne he ha ha1
    obtain ⟨R,hR,hRd,hclean⟩ := hsmall d hd
    obtain ⟨u,v,hu,hv,huv,_,_,heq⟩ := hhit R hR (hRd i) (hRd j)
    exact huv (hclean (x₁ := (i,u)) (x₂ := (j,v)) hu hv heq)
  · intro hraw d hd
    refine ⟨fun _ => d, fun _ => hd, fun _ => le_rfl, ?_⟩
    rintro ⟨i,u⟩ _ ⟨j,v⟩ _ he
    have hh : (i, puncturedSphereCap (p i) hd u) = (j, puncturedSphereCap (p j) hd v) := hraw he
    have hij := congrArg Prod.fst hh
    change i = j at hij
    subst j
    refine congrArg (fun t : ClosedD2 => (i,t)) ?_
    have hf := congrArg (fun q : ι × SphereS2 => sphereReflectTo (p i) q.2.1) hh
    change sphereReflectTo _ (sphereReflectTo _ (sphereS2HemisphereMinus (d⁻¹ • u.1))) =
      sphereReflectTo _ (sphereReflectTo _ (sphereS2HemisphereMinus (d⁻¹ • v.1))) at hf
    rw [sphereReflectTo_involutive, sphereReflectTo_involutive] at hf
    exact Subtype.ext (smul_right_injective (Euc 2) (inv_ne_zero hd.ne')
      (swarmW07_sphereS2HemisphereMinus_inj hf))

#print axioms cdxAstra25_stage3_clean_small_punctures_iff
#print axioms cdxAstra25_puncture_eventually_lifts_point
#print axioms cdxAstra25_stage3_puncture_retains_ordered_hit

end Poincare4DModern.Core
