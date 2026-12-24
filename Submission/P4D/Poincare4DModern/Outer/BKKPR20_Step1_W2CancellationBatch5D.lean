import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_Step1BBarrierAssembly5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # W2 Step 1B cancellation certificates

A certificate records geometric input to the compiled local Milnor cancellation
and finite-layer spread machinery. It contains no assumed output Morse
structure, post-cancellation spread assertion, or cobordism package.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Geometric input for one locally finite cancellation batch with finitely
many barrier layers and uniformly bounded radius diameter. -/
structure W2CancellationBatch5D (S : BoundedSpreadMorseStructure5D hU D eU δ) where
  ι : Type
  W₀ : ι → Set (CappedInterior U)
  K_cut₀ : ι → Set (CappedInterior U)
  hW₀_open : ∀ i, IsOpen (W₀ i)
  hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i)
  hW₀_pw : Pairwise (Disjoint on W₀)
  hW₀_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' W₀ i)
  X_cut₀ : ι → SmoothVectorField 5 (CappedInterior U)
  hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = S.X_self.toFun x
  hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0
  Φ₀ : ι → ℝ → CappedInterior U → CappedInterior U
  hΦ₀0 : ∀ i x, Φ₀ i 0 x = x
  hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x
  hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i))
  hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ
  k : ι → Fin 5
  p : ι → CappedInterior U
  q : ι → CappedInterior U
  a : ι → ℝ
  b : ι → ℝ
  r_p : ι → ℝ
  r_q : ι → ℝ
  s_p : ι → ℝ
  s_q : ι → ℝ
  T₀ : ι → ℝ
  hrp : ∀ i, 0 < r_p i
  hrq : ∀ i, 0 < r_q i
  hsp : ∀ i, 0 < s_p i
  hsp_lt : ∀ i, s_p i < r_p i / 4
  hsq : ∀ i, 0 < s_q i
  hsq_lt : ∀ i, s_q i < r_q i / 5
  hT₀ : ∀ i, 0 < T₀ i
  hFa_p : ∀ i, a i < S.F_self (p i).1 - (r_p i) ^ 2
  hFpq_lt : ∀ i, S.F_self (p i).1 + (r_p i) ^ 2 < S.F_self (q i).1 - (r_q i) ^ 2
  hFq_b : ∀ i, S.F_self (q i).1 + (r_q i) ^ 2 < b i
  hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x
  φ_p : ι → OpenPartialHomeomorph (CappedInterior U) Euc5
  φ_q : ι → OpenPartialHomeomorph (CappedInterior U) Euc5
  hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U)
  hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U)
  hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target
  hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target
  hp_zero : ∀ i, (φ_p i).symm 0 = p i
  hq_zero : ∀ i, (φ_q i).symm 0 = q i
  hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i
  hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i
  hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i))
  hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), S.F_self ((φ_p i).symm y).1 = S.F_self (p i).1 + morseQuad (k i).1 5 y
  hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), S.F_self ((φ_q i).symm y).1 = S.F_self (q i).1 + morseQuad ((k i).1 + 1) 5 y
  hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) S.X_self.toFun y = morseGrad2 (k i).1 y
  hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) S.X_self.toFun y = morseGrad2 ((k i).1 + 1) y
  hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i
  hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i))
  hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))))
  htrans : ∀ i, ∀ (P_ret : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P_ret 0 = 0 → τ 0 = T₀ i → HasFDerivAt P_ret L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P_ret w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0
  hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_p i).symm y)).1
  hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_q i).symm y)).1
  hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_q i).symm y)).1 < a i
  hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_p i).symm y)).1 < a i
  N : ℕ
  layer : ι → Fin N
  W : ι → Set (CappedInterior U)
  hW : ∀ i, IsOpen (W i)
  hW_disj : Pairwise (Disjoint on W)
  hW_lf : LocallyFinite W
  hW₀W : ∀ i, W₀ i ⊆ W i
  B : FlowBoxBarrierData5D W₀ W (S.F_self ∘ Subtype.val) S.X_self layer
  hχ_other : ∀ i j, i ≠ j → ∀ x ∈ W₀ j, B.χ i x = 0
  d : ℝ
  hd : 0 ≤ d
  hrW₀ : ∀ i x, x ∈ W₀ i → ∀ y, y ∈ W₀ i →
      |S.r_sm y.1 - S.r_sm x.1| ≤ d


/-- Realized batch with the surviving critical points, spread estimate,
compact edit supports and unchanged restrictions on the surviving collars. -/
structure W2CancellationResult5D {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) (C : BoundedSpreadBoundaryCollar5D S) where
  S' : BoundedSpreadMorseStructure5D hU D eU δ
  C' : BoundedSpreadBoundaryCollar5D S'
  K_supp : batch.ι → Set (CappedInterior U)
  Wctrl_eq : S'.Wctrl = S.Wctrl
  r_sm_eq : S'.r_sm = S.r_sm
  spread_eq : S'.R_spread = (batch.N + 1 : ℝ) * S.R_spread + batch.N * batch.d
  supports : ∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ batch.W₀ i ∧
    K_supp i ⊆ {x | batch.a i < S.F_self x.1 ∧ S.F_self x.1 < batch.b i}
  F_out : ∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) →
    S'.F_self x.1 = S.F_self x.1
  X_out : ∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) →
    S'.X_self.toFun x = S.X_self.toFun x
  crit_survives : ∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ batch.W₀ i
  crit_preserved : ∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
    S'.critIdx w = S.critIdx w ∧ S'.F_self w.1 = S.F_self w.1
  V₀_subset : C'.V₀ ⊆ C.V₀
  V₁_subset : C'.V₁ ⊆ C.V₁
  collar_agrees : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ →
    S'.X_self.toFun w = S.X_self.toFun w

/-- Realize the geometric batch by proven cancellation and barrier assembly. -/
theorem W2CancellationBatch5D.realize {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) (C : BoundedSpreadBoundaryCollar5D S) :
    Nonempty (W2CancellationResult5D batch C) := by
  obtain ⟨S', C', K_supp, hWctrl, hr_sm, hspread, hK, hF, hX,
    hsurv, hpres, hV₀, hV₁, hagree⟩ :=
    exists_boundedSpread_simultaneous_cancellation_of_flowBox_5d S C
    batch.W₀ batch.K_cut₀ batch.hW₀_open batch.hKcut₀_cpt batch.hW₀_pw batch.hW₀_lf_cyl batch.X_cut₀
    batch.hXcut₀_eq batch.hXcut₀_van batch.Φ₀ batch.hΦ₀0 batch.hΦ₀_add batch.hΦ₀_sm batch.hΦ₀_curve
    batch.k batch.p batch.q batch.a batch.b batch.r_p batch.r_q batch.s_p batch.s_q batch.T₀
    batch.hrp batch.hrq batch.hsp batch.hsp_lt batch.hsq batch.hsq_lt batch.hT₀ batch.hFa_p
    batch.hFpq_lt batch.hFq_b batch.hX_pos_loc batch.φ_p batch.φ_q batch.hφp_ma batch.hφq_ma
    batch.hcb_p batch.hcb_q batch.hp_zero batch.hq_zero batch.hφp_W₀ batch.hφq_W₀ batch.hφpq_disj
    batch.hφp_F batch.hφq_F batch.hφp_X batch.hφq_X batch.hγ₀_W₀ batch.hγ₀_end batch.hγ₀_pos
    batch.htrans batch.hSu_p_transit batch.hSu_q_transit batch.hSs_q_transit batch.hSs_p_transit
    batch.layer batch.W batch.hW batch.hW_disj batch.hW_lf batch.hW₀W batch.B batch.hχ_other
    batch.hd batch.hrW₀
  exact ⟨⟨S', C', K_supp, hWctrl, hr_sm, hspread, hK, hF, hX,
    hsurv, hpres, hV₀, hV₁, hagree⟩⟩

/-- No index-zero or index-five critical points. -/
def W2No05 (S : BoundedSpreadMorseStructure5D hU D eU δ) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    (S.critIdx w).1 ≠ 0 ∧ (S.critIdx w).1 ≠ 5

/-- The input batch covers every undesired extremal index. -/
def W2CancellationBatch5D.Covers05 {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) : Prop :=
  ∀ w : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) w →
    ((S.critIdx w).1 = 0 ∨ (S.critIdx w).1 = 5) → ∃ i, w ∈ batch.W₀ i

/-- Every critical point of the result survives outside the regions, with unchanged
index. Thus a batch covering all extrema has no residual index 0 or 5. -/
theorem W2CancellationResult5D.no05 {S : BoundedSpreadMorseStructure5D hU D eU δ}
    {batch : W2CancellationBatch5D S} {C : BoundedSpreadBoundaryCollar5D S}
    (R : W2CancellationResult5D batch C) (hCover : batch.Covers05) : W2No05 R.S' := by
  intro w hw
  have hs := (R.crit_survives w).mp hw
  have hi : (R.S'.critIdx w).1 = (S.critIdx w).1 :=
    congrArg (fun i : Fin 6 => i.1) (R.crit_preserved w hw).1
  constructor
  · intro he
    obtain ⟨i, hwi⟩ := hCover w hs.1 (Or.inl (hi.symm.trans he))
    exact hs.2 i hwi
  · intro he
    obtain ⟨i, hwi⟩ := hCover w hs.1 (Or.inr (hi.symm.trans he))
    exact hs.2 i hwi

theorem W2CancellationBatch5D.realize_no05
    {S : BoundedSpreadMorseStructure5D hU D eU δ}
    (batch : W2CancellationBatch5D S) (C : BoundedSpreadBoundaryCollar5D S)
    (hCover : batch.Covers05) :
    ∃ R : W2CancellationResult5D batch C, W2No05 R.S' := by
  obtain ⟨R⟩ := batch.realize C
  exact ⟨R, R.no05 hCover⟩

#print axioms W2CancellationBatch5D.realize
#print axioms W2CancellationResult5D.no05
#print axioms W2CancellationBatch5D.realize_no05

end Poincare4DModern.Outer
