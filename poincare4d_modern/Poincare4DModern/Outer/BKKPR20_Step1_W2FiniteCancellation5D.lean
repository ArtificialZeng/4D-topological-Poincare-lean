import Poincare4DModern.Outer.BKKPR20_Step1_Pure23ClosurePart1
import Poincare4DModern.Outer.BKKPR20_Step1_PerRegionBarrier5D

/-! Finite compact cancellation families do not require auxiliary flow-box
barriers: each region has its own finite layer and the direct endpoint
spread estimate applies. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

/-- Direct finite-family cancellation on the genuine cylinder. Uniform spread
is derived without a new spread hypothesis or a flow-box barrier certificate;
all surviving critical germs and vertical collars are preserved. -/
theorem w2_exists_finite_boundedSpread_cancellation_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C_col : BoundedSpreadBoundaryCollar5D S)
    {ι : Type} [Fintype ι]
    (W₀ K_cut₀ : ι → Set (CappedInterior U))
    (hW₀_open : ∀ i, IsOpen (W₀ i)) (hKcut₀_cpt : ∀ i, IsCompact (K_cut₀ i))
    (hW₀_pw : Pairwise (Disjoint on W₀))
    (hW₀_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' W₀ i))
    (X_cut₀ : ι → SmoothVectorField 5 (CappedInterior U))
    (hXcut₀_eq : ∀ i, ∀ x ∈ W₀ i, (X_cut₀ i).toFun x = S.X_self.toFun x)
    (hXcut₀_van : ∀ i, ∀ x ∉ K_cut₀ i, (X_cut₀ i).toFun x = 0)
    (Φ₀ : ι → ℝ → CappedInterior U → CappedInterior U)
    (hΦ₀0 : ∀ i x, Φ₀ i 0 x = x)
    (hΦ₀_add : ∀ i s t x, Φ₀ i s (Φ₀ i t x) = Φ₀ i (s + t) x)
    (hΦ₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, Euc5))) (𝓘(ℝ, Euc5)) ∞ (Function.uncurry (Φ₀ i)))
    (hΦ₀_curve : ∀ i x, (X_cut₀ i).IsIntegralCurve (fun t => Φ₀ i t x) Set.univ)
    (k : ι → Fin 5) (p q : ι → CappedInterior U) (a b r_p r_q s_p s_q T₀ : ι → ℝ)
    (hrp : ∀ i, 0 < r_p i) (hrq : ∀ i, 0 < r_q i)
    (hsp : ∀ i, 0 < s_p i) (hsp_lt : ∀ i, s_p i < r_p i / 4)
    (hsq : ∀ i, 0 < s_q i) (hsq_lt : ∀ i, s_q i < r_q i / 5)
    (hT₀ : ∀ i, 0 < T₀ i)
    (hFa_p : ∀ i, a i < S.F_self (p i).1 - (r_p i) ^ 2)
    (hFpq_lt : ∀ i, S.F_self (p i).1 + (r_p i) ^ 2 < S.F_self (q i).1 - (r_q i) ^ 2)
    (hFq_b : ∀ i, S.F_self (q i).1 + (r_q i) ^ 2 < b i)
    (hX_pos_loc : ∀ i, ∀ x ∈ W₀ i, x ≠ p i → x ≠ q i → 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) x)
    (φ_p φ_q : ι → OpenPartialHomeomorph (CappedInterior U) Euc5)
    (hφp_ma : ∀ i, φ_p i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hφq_ma : ∀ i, φ_q i ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ (CappedInterior U))
    (hcb_p : ∀ i, Metric.closedBall (0 : Euc5) (r_p i) ⊆ (φ_p i).target)
    (hcb_q : ∀ i, Metric.closedBall (0 : Euc5) (r_q i) ⊆ (φ_q i).target)
    (hp_zero : ∀ i, (φ_p i).symm 0 = p i) (hq_zero : ∀ i, (φ_q i).symm 0 = q i)
    (hφp_W₀ : ∀ i, (φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i) ⊆ W₀ i)
    (hφq_W₀ : ∀ i, (φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i) ⊆ W₀ i)
    (hφpq_disj : ∀ i, Disjoint ((φ_p i).symm '' Metric.closedBall (0 : Euc5) (r_p i))
      ((φ_q i).symm '' Metric.closedBall (0 : Euc5) (r_q i)))
    (hφp_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), S.F_self ((φ_p i).symm y).1 = S.F_self (p i).1 + morseQuad (k i).1 5 y)
    (hφq_F : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), S.F_self ((φ_q i).symm y).1 = S.F_self (q i).1 + morseQuad ((k i).1 + 1) 5 y)
    (hφp_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_p i), chartVec (φ_p i) S.X_self.toFun y = morseGrad2 (k i).1 y)
    (hφq_X : ∀ i, ∀ y ∈ Metric.closedBall (0 : Euc5) (r_q i), chartVec (φ_q i) S.X_self.toFun y = morseGrad2 ((k i).1 + 1) y)
    (hγ₀_W₀ : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i))) ∈ W₀ i)
    (hγ₀_end : ∀ i, Φ₀ i (T₀ i) ((φ_p i).symm (insertCoord (k i) (0, s_p i))) = (φ_q i).symm (insertCoord (k i) (0, s_q i)))
    (hγ₀_pos : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) (T₀ i), 0 < S.X_self.lieDeriv (S.F_self ∘ Subtype.val) (Φ₀ i t ((φ_p i).symm (insertCoord (k i) (0, s_p i)))))
    (htrans : ∀ i, ∀ (P_ret : Euc4 → Euc4) (τ : Euc4 → ℝ) (L_P : Euc4 ≃L[ℝ] Euc4) (r_P : ℝ),
      0 < r_P → P_ret 0 = 0 → τ 0 = T₀ i → HasFDerivAt P_ret L_P.toContinuousLinearMap 0 →
      (∀ w ∈ Metric.ball (0 : Euc4) r_P,
        Φ₀ i (τ w) ((φ_p i).symm (insertCoord (k i) (w, s_p i))) = (φ_q i).symm (insertCoord (k i) (P_ret w, s_q i))) →
      ∀ w : Euc4, projU4 (k i) w = 0 → projV4 (k i) (L_P w) = 0 → w = 0)
    (hSu_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_p i).symm y)).1)
    (hSu_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projU4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (0 : ℝ) T, Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ b i < S.F_self (Φ₀ i T ((φ_q i).symm y)).1)
    (hSs_q_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_q i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → ¬ (dropCoord (k i) y = 0 ∧ 0 < y (k i)) →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_q i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_q i).symm y)).1 < a i)
    (hSs_p_transit : ∀ i, ∀ y ∈ Metric.sphere (0 : Euc5) (3 * r_p i / 4),
      projV4 (k i) (dropCoord (k i) y) = 0 → y (k i) = 0 →
      ∃ T > 0, (∀ t ∈ Set.Icc (-T) (0 : ℝ), Φ₀ i t ((φ_p i).symm y) ∈ W₀ i) ∧ S.F_self (Φ₀ i (-T) ((φ_p i).symm y)).1 < a i)
    {d : ℝ} (hd : 0 ≤ d)
    (hrW₀ : ∀ i x, x ∈ W₀ i → ∀ y, y ∈ W₀ i →
      |S.r_sm y.1 - S.r_sm x.1| ≤ d) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S')
      (K_supp : ι → Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧
      S'.R_spread = (Fintype.card ι + 1 : ℝ) * S.R_spread + Fintype.card ι * d ∧
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x | a i < S.F_self x.1 ∧ S.F_self x.1 < b i}) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        S'.critIdx w = S.critIdx w ∧ S'.F_self w.1 = S.F_self w.1) ∧
      C'.V₀ ⊆ C_col.V₀ ∧ C'.V₁ ⊆ C_col.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
          ∀ x ∈ V, S'.X_self.toFun x = S.X_self.toFun x ∧ S'.F_self x.1 = S.F_self x.1) := by
  classical
  let R_new : ℝ := (Fintype.card ι + 1 : ℝ) * S.R_spread + Fintype.card ι * d
  have hR_new : 0 < R_new := add_pos_of_pos_of_nonneg
    (mul_pos (by positivity) S.R_spread_pos) (mul_nonneg (Nat.cast_nonneg _) hd)
  have hspread_new : ∀ (g_new : CappedInterior U → ℝ) (X_new : SmoothVectorField 5 (CappedInterior U))
      (K_supp : ι → Set (CappedInterior U)),
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x | a i < S.F_self x.1 ∧ S.F_self x.1 < b i}) →
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g_new →
      (∀ x, (∀ i, x ∉ K_supp i) → g_new x = S.F_self x.1) →
      (∀ x, (∀ i, x ∉ K_supp i) → X_new.toFun x = S.X_self.toFun x) →
      (∀ x, 0 ≤ X_new.lieDeriv g_new x) →
      ∀ (t₁ t₂ : ℝ), t₁ ≤ t₂ → ∀ (γ : ℝ → CappedInterior U),
        IsPosCollinearCurve X_new γ t₁ t₂ → |S.r_sm (γ t₂).1 - S.r_sm (γ t₁).1| ≤ R_new := by
    intro g Y K hK _ _ hY _ t₁ t₂ ht γ hγ
    let e := Fintype.equivFin ι
    exact uniform_global_spread_of_disjoint_F_separated_edits
      (r := fun x => S.r_sm x.1) e S.R_spread_pos.le hd (fun i => (hK i).1.isClosed)
      (fun i x hx y hy => hrW₀ i x ((hK i).2.1 hx) y ((hK i).2.1 hy))
      hY S.X_self_spread (fun _ _ _ _ _ _ _ he _ _ => e.injective he) ht hγ
  obtain ⟨S', _, K_supp, hWctrl, hr, hspread, hK, hF, hX, hcrit, hidx⟩ :=
    exists_boundedSpread_simultaneous_cancellation_5d S C_col
      W₀ K_cut₀ hW₀_open hKcut₀_cpt hW₀_pw hW₀_lf_cyl
      X_cut₀ hXcut₀_eq hXcut₀_van Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      k p q a b r_p r_q s_p s_q T₀ hrp hrq hsp hsp_lt hsq hsq_lt hT₀
      hFa_p hFpq_lt hFq_b hX_pos_loc φ_p φ_q hφp_ma hφq_ma hcb_p hcb_q
      hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X
      hγ₀_W₀ hγ₀_end hγ₀_pos htrans hSu_p_transit hSu_q_transit hSs_q_transit hSs_p_transit
      hR_new hspread_new
  have hKlf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i) :=
    hW₀_lf_cyl.subset fun i => Set.image_mono (hK i).2.1
  have hFout : ∀ z : CappedCylinder U,
      (∀ i, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i) →
      S'.F_self z = S.F_self z := by
    intro z hz
    by_cases h : z ∈ CappedInterior U
    · exact hF ⟨z,h⟩ (fun i hi => hz i ⟨⟨z,h⟩,hi,rfl⟩)
    · rw [cappedInterior_eq_compl_ends] at h
      have hm : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        change ¬ ¬ (z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U)) at h
        exact not_not.mp h
      rcases hm with ⟨x,rfl⟩ | ⟨u,rfl⟩
      · rw [S'.F_self_bot,S.F_self_bot]
      · rw [S'.F_self_top,S.F_self_top]
  let C' := boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C_col S'
    K_supp (fun i => (hK i).1) hKlf hr hFout
  refine ⟨S',C',K_supp,hWctrl,hr,hspread,hK,hF,hX,hcrit,hidx,inter_subset_left,inter_subset_left,?_,?_⟩
  · intro w hw
    have hwZ : w.1 ∉ ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i := by
      rcases hw with ⟨_,hn⟩ | ⟨_,hn⟩ <;> exact hn
    exact hX w (fun i hi => hwZ (Set.mem_iUnion.mpr ⟨i,w,hi,rfl⟩))
  · intro w hw
    let Z := ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i
    have hZ : IsClosed Z := hKlf.isClosed_iUnion fun i => ((hK i).1.image continuous_subtype_val).isClosed
    have hwZ : w.1 ∉ Z := by
      intro h
      obtain ⟨i,z,hz,he⟩ := Set.mem_iUnion.mp h
      have hzw : z = w := Subtype.ext he
      exact ((hcrit w).mp hw).2 i (hzw ▸ (hK i).2.1 hz)
    let V := (Subtype.val : CappedInterior U → CappedCylinder U) ⁻¹' Zᶜ
    refine ⟨V,hZ.isOpen_compl.preimage continuous_subtype_val,hwZ,?_⟩
    intro x hx
    have hnot : ∀ i, x ∉ K_supp i := fun i hi => hx (Set.mem_iUnion.mpr ⟨i,x,hi,rfl⟩)
    exact ⟨hX x hnot,hF x hnot⟩


#print axioms w2_exists_finite_boundedSpread_cancellation_5d
end Poincare4DModern.Outer
