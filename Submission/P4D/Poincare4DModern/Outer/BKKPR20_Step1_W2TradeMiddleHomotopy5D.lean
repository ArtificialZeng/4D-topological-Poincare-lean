import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeLeveledStatement5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelCInfAndCancelUnconditional5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Controlled circle contractions on the actual leveled source's
middle level. The disk fills supplied by the genuine proper control
map and gradient projection produce homotopies in uniformly bounded
radial open sets, as required by the collar isotopy construction. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Parameterized standard unit circle in the source disk. -/
def w2TradeCircleParam (θ : ℝ) : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ,Real.sin θ],by
    rw [Metric.mem_sphere,dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 ![Real.cos θ,Real.sin θ] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [Real.norm_eq_abs,sq_abs,Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos θ,Real.sin θ] : Euc 2)]⟩

theorem w2TradeCircleParam_periodic (θ : ℝ) :
    w2TradeCircleParam (θ+2*Real.pi) = w2TradeCircleParam θ := by
  apply Subtype.ext
  simp [w2TradeCircleParam,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem w2TradeCircleParam_continuous : Continuous w2TradeCircleParam := by
  refine Continuous.subtype_mk ?_ _
  change Continuous (fun θ : ℝ => (WithLp.toLp 2 ![Real.cos θ,Real.sin θ] : Euc 2))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

/-- Two actual discs centered at the same point yield a continuous
periodic homotopy with exactly their boundary parametrizations and
image in the union of the two discs. -/
theorem w2_trade_homotopy_of_discs
    {M : Type} [TopologicalSpace M]
    (D₀ D₁ : C(ClosedD2,M))
    (hcenter : D₀ ⟨0,Metric.mem_closedBall_self zero_le_one⟩ =
      D₁ ⟨0,Metric.mem_closedBall_self zero_le_one⟩) :
    ∃ H : ℝ × ℝ → M, Continuous H ∧
      (∀ t θ, H (t,θ+2*Real.pi) = H (t,θ)) ∧
      (∀ t ≤ 0, ∀ θ, H (t,θ) = D₀ (boundaryS1ToD2 (w2TradeCircleParam θ))) ∧
      (∀ t, 1 ≤ t → ∀ θ, H (t,θ) = D₁ (boundaryS1ToD2 (w2TradeCircleParam θ))) ∧
      ∀ t θ, H (t,θ) ∈ Set.range D₀ ∪ Set.range D₁ := by
  let clamp (s : ℝ) := min 1 (max 0 s)
  have hc : Continuous clamp := continuous_const.min (continuous_const.max continuous_id)
  have hc0 (s : ℝ) : 0 ≤ clamp s := le_min zero_le_one (le_max_left _ _)
  have hc1 (s : ℝ) : clamp s ≤ 1 := min_le_left _ _
  let a (q : ℝ × ℝ) : ClosedD2 :=
    ⟨clamp (1-2*q.1) • (w2TradeCircleParam q.2).1,by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc0 _)]
      have h := (w2TradeCircleParam q.2).2
      rw [Metric.mem_sphere,dist_zero_right] at h
      rw [h,mul_one]; exact hc1 _⟩
  let b (q : ℝ × ℝ) : ClosedD2 :=
    ⟨clamp (2*q.1-1) • (w2TradeCircleParam q.2).1,by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc0 _)]
      have h := (w2TradeCircleParam q.2).2
      rw [Metric.mem_sphere,dist_zero_right] at h
      rw [h,mul_one]; exact hc1 _⟩
  have ha : Continuous a := ((hc.comp (continuous_const.sub (continuous_const.mul continuous_fst))).smul
    (continuous_subtype_val.comp (w2TradeCircleParam_continuous.comp continuous_snd))).subtype_mk _
  have hb : Continuous b := ((hc.comp ((continuous_const.mul continuous_fst).sub continuous_const)).smul
    (continuous_subtype_val.comp (w2TradeCircleParam_continuous.comp continuous_snd))).subtype_mk _
  let H := fun q : ℝ × ℝ => if q.1 ≤ 1/2 then D₀ (a q) else D₁ (b q)
  refine ⟨H,?_,?_,?_,?_,?_⟩
  · refine continuous_if_le continuous_fst continuous_const (D₀.continuous.comp ha).continuousOn
      (D₁.continuous.comp hb).continuousOn (fun q hq => ?_)
    have hza : a q = ⟨0,Metric.mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext
      change clamp (1-2*q.1) • _ = 0
      rw [hq]; norm_num [clamp]
    have hzb : b q = ⟨0,Metric.mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext
      change clamp (2*q.1-1) • _ = 0
      rw [hq]; norm_num [clamp]
    rw [hza,hzb]; exact hcenter
  · intro t θ
    have haeq : a (t,θ+2*Real.pi) = a (t,θ) := by
      apply Subtype.ext; change _ • (w2TradeCircleParam (θ+2*Real.pi)).1 = _
      rw [w2TradeCircleParam_periodic]
    have hbeq : b (t,θ+2*Real.pi) = b (t,θ) := by
      apply Subtype.ext; change _ • (w2TradeCircleParam (θ+2*Real.pi)).1 = _
      rw [w2TradeCircleParam_periodic]
    change (if t ≤ 1/2 then D₀ (a _) else D₁ (b _)) = _
    simp only [H,haeq,hbeq]
  · intro t ht θ
    have haeq : a (t,θ) = boundaryS1ToD2 (w2TradeCircleParam θ) := by
      apply Subtype.ext
      change clamp (1-2*t) • _ = _
      rw [show clamp (1-2*t) = 1 by dsimp [clamp];rw [min_eq_left]; linarith [le_max_right 0 (1-2*t)]]
      simp [boundaryS1ToD2]
    change (if t ≤ (1/2:ℝ) then D₀ (a (t,θ)) else D₁ (b (t,θ))) = _
    rw [if_pos (show t ≤ (1/2:ℝ) by linarith),haeq]
  · intro t ht θ
    have hbeq : b (t,θ) = boundaryS1ToD2 (w2TradeCircleParam θ) := by
      apply Subtype.ext
      change clamp (2*t-1) • _ = _
      rw [show clamp (2*t-1) = 1 by dsimp [clamp];rw [min_eq_left]; linarith [le_max_right 0 (2*t-1)]]
      simp [boundaryS1ToD2]
    change (if t ≤ (1/2:ℝ) then D₀ (a (t,θ)) else D₁ (b (t,θ))) = _
    rw [if_neg (show ¬t ≤ (1/2:ℝ) by linarith),hbeq]
  · intro t θ
    by_cases ht : t ≤ 1/2
    · exact Or.inl ⟨a (t,θ),by change _ = (if t ≤ (1/2:ℝ) then D₀ _ else D₁ _); rw [if_pos ht]⟩
    · exact Or.inr ⟨b (t,θ),by change _ = (if t ≤ (1/2:ℝ) then D₀ _ else D₁ _); rw [if_neg ht]⟩

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Actual middle-level disk filling has an explicit radial bound around
any anchor of its boundary, even though the disk may cross radial walls. -/
theorem w2_trade_middleLevel_disc_radius
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (hδ : ∀ t : HalfLine, δ t ≤ 1/8)
    (γ : C(BoundaryS1,S.intermediateLevel 2)) (a d : ℝ)
    (hγ : ∀ z, |S.r_sm (γ z).1.1-a| ≤ d) :
    ∃ G : C(ClosedD2,S.intermediateLevel 2),
      (∀ z : BoundaryS1,G (boundaryS1ToD2 z) = γ z) ∧
      ∀ x, |S.r_sm (G x).1.1-a| < d+43/8 := by
  obtain ⟨G,hG,hctrl⟩ := exists_middleLevel_controlled_nullhomotopy_5d S γ
  refine ⟨G,hG,fun x => ?_⟩
  obtain ⟨z,w,hnear,_⟩ := hctrl x
  have h₁ := S.r_sm_close (G x).1.1
  have h₂ := S.r_sm_close (γ z).1.1
  have h₃ := hγ z
  have h₄ := hδ (S.Wctrl.r w.1)
  rw [Subtype.dist_eq,Real.dist_eq] at hnear
  rw [abs_lt] at h₁ h₂ hnear ⊢
  rw [abs_le] at h₃
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2,hnear.1,hnear.2,h₃.1,h₃.2]

#print axioms w2_trade_homotopy_of_discs
#print axioms w2_trade_middleLevel_disc_radius
end Poincare4DModern.Outer
