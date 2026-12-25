import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_LayerBarrierBuilder5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_Pure23ClosurePart1
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_BoundedSpreadCollarVertical5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 1B: barrier-controlled interior edits

A barrier height is auxiliary: construct it only to bound trajectories of the
edited field, and retain the edited Morse height in the actual Morse structure.
There is no universal post-edit spread assumption.

There are two nested neighborhood families: the cancellation neighborhoods
and larger boxes carrying horizontal cutoff data. The latter is an additional
geometric input; CancelLocal alone does not assert a product geometry for
the entire cancellation neighborhood (which contains critical points).
-/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

section Transport
variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc5 M]
  [IsManifold (𝓘(ℝ, Euc5)) ∞ M]

/-- Transfer the horizontal cutoff data across the actual compact edits.
Only preservation of the inner height band is needed; no trajectory hypothesis. -/
def flowBoxBarrierData5D_of_edit
    {ι : Type*} {N : ℕ} {A K W : ι → Set M} {F G : M → ℝ}
    {X Y : SmoothVectorField 5 M} {layer : ι → Fin N}
    (B : FlowBoxBarrierData5D A W F X layer)
    (hK : ∀ i, IsClosed (K i)) (hKA : ∀ i, K i ⊆ A i) (hAW : ∀ i, A i ⊆ W i)
    (hdisj : Pairwise (Disjoint on W))
    (hχ_other : ∀ i j, i ≠ j → ∀ x ∈ A j, B.χ i x = 0)
    (hG : ∀ x, (∀ i, x ∉ K i) → G x = F x)
    (hY : ∀ x, (∀ i, x ∉ K i) → Y.toFun x = X.toFun x)
    (hheight : ∀ i x, x ∈ K i → |G x - B.v (layer i)| < B.Δ i) :
    FlowBoxBarrierData5D K W G Y layer where
  v := B.v
  Δ := B.Δ
  hΔ := B.hΔ
  χ := B.χ
  hχ := B.hχ
  hχ_range := B.hχ_range
  hχ_one := fun i x hx => B.hχ_one i x (hKA i hx)
  hheight := hheight
  hχ_inv := by
    intro i x hx
    by_cases hk : x ∈ K i
    · unfold SmoothVectorField.lieDeriv mfderivReal
      rw [(B.hχ_one i x (hKA i hk)).mfderiv_eq, mfderiv_const]
      simp
    · have hn : ∀ j, x ∉ K j := fun j hj => by
        by_cases hij : i = j
        · subst j; exact hk hj
        · exact Set.disjoint_left.mp (hdisj hij) hx (hAW j (hKA j hj))
      unfold SmoothVectorField.lieDeriv
      rw [hY x hn]
      exact B.hχ_inv i x hx
  hsupport := by
    intro i
    have hsub : support (fun x => B.χ i x * layerSqueezeCutoff (B.Δ i) (G x - B.v (layer i))) ⊆
        tsupport (fun x => B.χ i x * layerSqueezeCutoff (B.Δ i) (F x - B.v (layer i))) ∪ K i := by
      intro x hx
      by_cases hk : ∃ j, x ∈ K j
      · obtain ⟨j, hj⟩ := hk
        by_cases hij : i = j
        · subst j; exact Or.inr hj
        · apply False.elim
          apply hx
          change B.χ i x * layerSqueezeCutoff (B.Δ i) (G x - B.v (layer i)) = 0
          rw [hχ_other i j hij x (hKA j hj), zero_mul]
      · apply Or.inl
        apply subset_closure
        change B.χ i x * layerSqueezeCutoff (B.Δ i) (F x - B.v (layer i)) ≠ 0
        rw [← hG x (not_exists.mp hk)]
        exact hx
    exact (closure_minimal hsub (isClosed_closure.union (hK i))).trans
      (union_subset (B.hsupport i) ((hKA i).trans (hAW i)))

omit [T2Space M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M] in
/-- A compact cancellation support cannot escape the original encompassing
height band: extrema escaping the band would be local critical points in
the cancellation neighborhood. -/
private theorem height_band_of_criticalFree_edit
    {ι : Type*} {A K : ι → Set M} {F G : M → ℝ} {v Δ : ι → ℝ}
    (hA : ∀ i, IsOpen (A i)) (hdisj : Pairwise (Disjoint on A))
    (hK : ∀ i, IsCompact (K i)) (hKA : ∀ i, K i ⊆ A i)
    (hG : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ G)
    (hout : ∀ x, (∀ i, x ∉ K i) → G x = F x)
    (hnc : ∀ i x, x ∈ A i → ¬ IsCriticalPt 5 G x)
    (hband : ∀ i x, x ∈ A i → |F x - v i| < Δ i) :
    ∀ i x, x ∈ K i → |G x - v i| < Δ i := by
  intro i x hx
  have houtA : ∀ y ∈ A i, y ∉ K i → G y = F y := fun y hy hny =>
    hout y fun j hj => by
      by_cases hij : i = j
      · subst j; exact hny hj
      · exact Set.disjoint_left.mp (hdisj hij) hy (hKA j hj)
  have hcritMin (p : M) (h : IsLocalMin G p) : IsCriticalPt 5 G p := by
    rw [isCriticalPt_iff_localRep (hG.mdifferentiable (by simp) p)]
    have hloc : IsLocalMin (localRep 5 G p) (extChartAt (𝓘(ℝ, Euc5)) p p) := by
      let e := chartAt Euc5 p
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp h
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hVo
      have hpO : e p ∈ e.target ∩ e.symm ⁻¹' V :=
        ⟨e.map_source (mem_chart_source _ _), by rwa [mem_preimage, e.left_inv (mem_chart_source _ _)]⟩
      change ∀ᶠ y in 𝓝 (e p), localRep 5 G p (e p) ≤ localRep 5 G p y
      filter_upwards [hO.mem_nhds hpO] with y hy
      change G (e.symm (e p)) ≤ G (e.symm y)
      rw [e.left_inv (mem_chart_source _ _)]
      exact hV hy.2
    exact hloc.fderiv_eq_zero
  have hcritMax (p : M) (h : IsLocalMax G p) : IsCriticalPt 5 G p := by
    rw [isCriticalPt_iff_localRep (hG.mdifferentiable (by simp) p)]
    have hloc : IsLocalMax (localRep 5 G p) (extChartAt (𝓘(ℝ, Euc5)) p p) := by
      let e := chartAt Euc5 p
      obtain ⟨V, hV, hVo, hpV⟩ := mem_nhds_iff.mp h
      have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hVo
      have hpO : e p ∈ e.target ∩ e.symm ⁻¹' V :=
        ⟨e.map_source (mem_chart_source _ _), by rwa [mem_preimage, e.left_inv (mem_chart_source _ _)]⟩
      change ∀ᶠ y in 𝓝 (e p), localRep 5 G p y ≤ localRep 5 G p (e p)
      filter_upwards [hO.mem_nhds hpO] with y hy
      change G (e.symm y) ≤ G (e.symm (e p))
      rw [e.left_inv (mem_chart_source _ _)]
      exact hV hy.2
    exact hloc.fderiv_eq_zero
  rw [abs_lt]
  obtain ⟨p, hp, hmin⟩ := (hK i).exists_isMinOn ⟨x,hx⟩ hG.continuous.continuousOn
  obtain ⟨q, hq, hmax⟩ := (hK i).exists_isMaxOn ⟨x,hx⟩ hG.continuous.continuousOn
  constructor
  · by_contra! hh
    have hm : G p ≤ G x := hmin hx
    have hloc : IsLocalMin G p := by
      filter_upwards [(hA i).mem_nhds (hKA i hp)] with y hy
      by_cases hyK : y ∈ K i
      · exact hmin hyK
      · rw [houtA y hy hyK]; linarith [(abs_lt.mp (hband i y hy)).1]
    exact hnc i p (hKA i hp) (hcritMin p hloc)
  · by_contra! hh
    have hm : G x ≤ G q := hmax hx
    have hloc : IsLocalMax G q := by
      filter_upwards [(hA i).mem_nhds (hKA i hq)] with y hy
      by_cases hyK : y ∈ K i
      · exact hmax hyK
      · rw [houtA y hy hyK]; linarith [(abs_lt.mp (hband i y hy)).2]
    exact hnc i q (hKA i hq) (hcritMax q hloc)

end Transport

section Assembly
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]

omit [SecondCountableTopology P] in
/-- Turn a locally constructed Morse edit (including a trading edit introducing
new critical points) into a bounded-spread Morse structure. The local data are
for the *edited* height and field; no critical-free assumption is used. The
original Morse height is retained and the new spread bound is automatic. -/
theorem exists_boundedSpread_flowBox_interiorEdit_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S)
    {ι : Type*} {N : ℕ} {K W : ι → Set (CappedInterior U)} {layer : ι → Fin N}
    (hK_cpt : ∀ i, IsCompact (K i))
    (hK_lf : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K i))
    (hW : ∀ i, IsOpen (W i)) (hdisj : Pairwise (Disjoint on W)) (hlf : LocallyFinite W)
    (hKW : ∀ i, K i ⊆ W i) {d : ℝ} (hd : 0 ≤ d)
    (hrK : ∀ i x, x ∈ K i → ∀ y, y ∈ K i → |S.r_sm y.1 - S.r_sm x.1| ≤ d)
    (g : CappedInterior U → ℝ) (Y : SmoothVectorField 5 (CappedInterior U))
    (B : FlowBoxBarrierData5D K W g Y layer)
    (idx : CappedInterior U → Fin 6)
    (hg : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ g)
    (hg_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → g w = S.F_self w.1)
    (hY_out : ∀ w : CappedInterior U, (∀ i, w ∉ K i) → Y.toFun w = S.X_self.toFun w)
    (hg_bounds : ∀ w : CappedInterior U, -(1 / 2 : ℝ) < g w ∧ g w < 11 / 2)
    (hg_morse : IsMorse 5 g)
    (hcrit_fin : ∀ R : ℝ, {w : CappedInterior U | IsCriticalPt 5 g w ∧ S.r_sm w.1 ≤ R}.Finite)
    (hidx : ∀ p : CappedInterior U, IsCriticalPt 5 g p →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) Euc5),
        p ∈ φ'.source → φ' p = 0 →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g (φ'.symm y) = g p + morseQuad k' 5 y) → k' = (idx p).1)
    (hself : ∀ w : CappedInterior U, IsCriticalPt 5 g w →
      g w ∈ Ioo (((idx w).1 : ℝ) - 1 / 4) (((idx w).1 : ℝ) + 1 / 4))
    (hY_nn : ∀ x, 0 ≤ Y.lieDeriv g x)
    (hY_pos : ∀ x, 0 < Y.lieDeriv g x ↔ ¬ IsCriticalPt 5 g x) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S'),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧
      S'.R_spread = (N + 1 : ℝ) * S.R_spread + N * d ∧
      S'.F_self ∘ Subtype.val = g ∧ S'.X_self = Y ∧ S'.critIdx = idx ∧
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w) := by
  let R := (N + 1 : ℝ) * S.R_spread + N * d
  have hR : 0 < R := add_pos_of_pos_of_nonneg
    (mul_pos (by positivity) S.R_spread_pos) (mul_nonneg (Nat.cast_nonneg _) hd)
  have hspread := exists_uniform_spread_of_flowBox_edits_5d
    (r := fun x : CappedInterior U => S.r_sm x.1) S.R_spread_pos.le hd hg hY_nn
    hW hdisj hlf hKW B (fun i => (hK_cpt i).isClosed) hrK hY_out S.X_self_spread
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S C K hK_cpt hK_lf
    g Y idx R hR hg hg_out hg_bounds hg_morse hcrit_fin hidx hself hY_nn hY_pos hspread
  let C' : BoundedSpreadBoundaryCollar5D built.1.1 := built.2.1 ▸ built.1.2.2
  have hV₀ : C'.V₀ = C.V₀ ∩ (⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K i)ᶜ := rfl
  have hV₁ : C'.V₁ = C.V₁ ∩ (⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K i)ᶜ := rfl
  refine ⟨built.1.1, C', built.2.2.1, built.2.2.2.1, built.2.2.2.2.2.2.2,
    built.2.2.2.2.1, built.2.2.2.2.2.1, built.2.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · rw [hV₀]; exact inter_subset_left
  · rw [hV₁]; exact inter_subset_left
  · intro w hw
    rw [built.2.2.2.2.2.1]
    apply hY_out
    intro i hi
    have hz : w.1 ∈ ⋃ j, (Subtype.val : CappedInterior U → CappedCylinder U) '' K j :=
      mem_iUnion.mpr ⟨i, ⟨w, hi, rfl⟩⟩
    rw [hV₀, hV₁] at hw
    rcases hw with h | h <;> exact h.2 hz

omit [SecondCountableTopology P] in
/-- Actual simultaneous Milnor cancellation with the local horizontal-cutoff
input replacing the universal new-spread hypothesis. -/
theorem exists_boundedSpread_simultaneous_cancellation_of_flowBox_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (C_col : BoundedSpreadBoundaryCollar5D S)
    {ι : Type}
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
    {N : ℕ} (layer : ι → Fin N)
    (W : ι → Set (CappedInterior U))
    (hW : ∀ i, IsOpen (W i)) (hW_disj : Pairwise (Disjoint on W))
    (hW_lf : LocallyFinite W) (hW₀W : ∀ i, W₀ i ⊆ W i)
    (B : FlowBoxBarrierData5D W₀ W (S.F_self ∘ Subtype.val) S.X_self layer)
    (hχ_other : ∀ i j, i ≠ j → ∀ x ∈ W₀ j, B.χ i x = 0)
    {d : ℝ} (hd : 0 ≤ d)
    (hrW₀ : ∀ i x, x ∈ W₀ i → ∀ y, y ∈ W₀ i →
      |S.r_sm y.1 - S.r_sm x.1| ≤ d) :
    ∃ (S' : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D S')
      (K_supp : ι → Set (CappedInterior U)),
      S'.Wctrl = S.Wctrl ∧ S'.r_sm = S.r_sm ∧ S'.R_spread = (N + 1 : ℝ) * S.R_spread + N * d ∧
      (∀ i, IsCompact (K_supp i) ∧ K_supp i ⊆ W₀ i ∧ K_supp i ⊆ {x | a i < S.F_self x.1 ∧ S.F_self x.1 < b i}) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.F_self x.1 = S.F_self x.1) ∧
      (∀ x : CappedInterior U, (∀ i, x ∉ K_supp i) → S'.X_self.toFun x = S.X_self.toFun x) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w ↔
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i) ∧
      (∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
        S'.critIdx w = S.critIdx w ∧ S'.F_self w.1 = S.F_self w.1) ∧
      C'.V₀ ⊆ C_col.V₀ ∧ C'.V₁ ⊆ C_col.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w) := by
  classical
  have hW₀_lf_int : LocallyFinite W₀ := fun w => by
    obtain ⟨t, ht, hfin⟩ := hW₀_lf_cyl w.1
    refine ⟨Subtype.val ⁻¹' t, continuous_subtype_val.continuousAt ht, hfin.subset ?_⟩
    rintro i ⟨z, hzW, hzt⟩; exact ⟨z.1, ⟨z, hzW, rfl⟩, hzt⟩
  obtain ⟨g_new, X_new, K_supp, hK_spec, hg_sm, hg_out, hX_out,
    _, hW₀_nc, hX_nn, hX_pos, hMorse⟩ :=
    exists_simultaneous_milnor_cancellation_5d S.F_self_smooth_int S.X_self_nn S.X_self_pos
      W₀ K_cut₀ hW₀_open hKcut₀_cpt hW₀_pw hW₀_lf_int
      X_cut₀ hXcut₀_eq hXcut₀_van Φ₀ hΦ₀0 hΦ₀_add hΦ₀_sm hΦ₀_curve
      k p q a b r_p r_q s_p s_q T₀ hrp hrq hsp hsp_lt hsq hsq_lt hT₀
      hFa_p hFpq_lt hFq_b hX_pos_loc φ_p φ_q hφp_ma hφq_ma hcb_p hcb_q
      hp_zero hq_zero hφp_W₀ hφq_W₀ hφpq_disj hφp_F hφq_F hφp_X hφq_X
      hγ₀_W₀ hγ₀_end hγ₀_pos htrans hSu_p_transit hSu_q_transit hSs_q_transit hSs_p_transit
  have hK_lf_int : LocallyFinite K_supp := hW₀_lf_int.subset fun i => (hK_spec i).2.1
  have hK_lf_cyl : LocallyFinite (fun i => (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i) :=
    hW₀_lf_cyl.subset fun i => Set.image_mono (hK_spec i).2.1
  have hK_closed_int : IsClosed (⋃ i, K_supp i) := hK_lf_int.isClosed_iUnion fun i => (hK_spec i).1.isClosed
  have hg_ev_out : ∀ w : CappedInterior U, (∀ i, w ∉ K_supp i) → g_new =ᶠ[𝓝 w] (S.F_self ∘ Subtype.val) := by
    intro w hw
    have hw' : w ∈ (⋃ i, K_supp i)ᶜ := by simpa using hw
    filter_upwards [hK_closed_int.isOpen_compl.mem_nhds hw'] with z hz
    exact hg_out z (by simpa using hz)
  have hcrit_iff : ∀ w : CappedInterior U,
      IsCriticalPt 5 g_new w ↔ IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ ∀ i, w ∉ W₀ i := by
    intro w
    by_cases hwW : ∃ i, w ∈ W₀ i
    · rcases hwW with ⟨i, hwi⟩
      exact ⟨fun hc => (hW₀_nc i w hwi hc).elim, fun h => (h.2 i hwi).elim⟩
    · have hout : ∀ i, w ∉ K_supp i := fun i hi => hwW ⟨i, (hK_spec i).2.1 hi⟩
      rw [isCriticalPt_congr_of_eventuallyEq (hg_ev_out w hout)]
      exact ⟨fun hc => ⟨hc, fun i hi => hwW ⟨i, hi⟩⟩, fun h => h.1⟩
  have hcrit_fin : ∀ R : ℝ, {w : CappedInterior U | IsCriticalPt 5 g_new w ∧ S.r_sm w.1 ≤ R}.Finite :=
    fun R => (S.crit_in_sublevel_finite R).subset fun w ⟨hc, hr⟩ => ⟨((hcrit_iff w).mp hc).1, hr⟩
  have hcritIdx_uniq : ∀ x : CappedInterior U, IsCriticalPt 5 g_new x →
      ∀ (k' : ℕ) (_ : k' ≤ 5) (φ' : OpenPartialHomeomorph (CappedInterior U) (Euc 5)),
        x ∈ φ'.source → φ' x = 0 →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ' φ'.source →
        ContMDiffOn (𝓘(ℝ, Euc 5)) (𝓘(ℝ, Euc 5)) 1 φ'.symm φ'.target →
        (∀ y ∈ φ'.target, g_new (φ'.symm y) = g_new x + morseQuad k' 5 y) →
        k' = (S.critIdx x).1 := by
    intro x hcx k' hk' φ' hx_src hφx hφ_sm hφs_sm hquad
    have hcx' := (hcrit_iff x).mp hcx
    have hout : ∀ i, x ∉ K_supp i := fun i hi => hcx'.2 i ((hK_spec i).2.1 hi)
    have hev := hg_ev_out x hout
    obtain ⟨U_e, hUe_sub, hUe_open, hx_Ue⟩ := _root_.mem_nhds_iff.mp hev
    let V : Set (CappedInterior U) := φ'.source ∩ U_e
    have hV_open : IsOpen V := φ'.open_source.inter hUe_open
    let φ'' : OpenPartialHomeomorph (CappedInterior U) (Euc 5) := φ'.restrOpen V hV_open
    have hsrc : φ''.source = V := Set.inter_eq_right.mpr Set.inter_subset_left
    refine S.critIdx_unique x hcx'.1 k' hk' φ'' (by rw [hsrc]; exact ⟨hx_src, hx_Ue⟩) hφx
      (hφ_sm.mono (by rw [hsrc]; exact Set.inter_subset_left))
      (hφs_sm.mono (by exact fun _ hy => hy.1)) (fun y hy => ?_)
    have hyV : φ''.symm y ∈ φ''.source := φ''.map_target hy
    rw [hsrc] at hyV
    have h1 : g_new (φ'.symm y) = S.F_self (φ'.symm y).1 := hUe_sub hyV.2
    have h2 : g_new x = S.F_self x.1 := hUe_sub hx_Ue
    have h3 := hquad y hy.1
    change S.F_self (φ'.symm y).1 = S.F_self x.1 + morseQuad k' 5 y
    linarith
  have hself : ∀ w : CappedInterior U, IsCriticalPt 5 g_new w →
      g_new w ∈ Set.Ioo (((S.critIdx w).1 : ℝ) - 1 / 4) (((S.critIdx w).1 : ℝ) + 1 / 4) := by
    intro w hcw
    have hcw' := (hcrit_iff w).mp hcw
    rw [hg_out w fun i hi => hcw'.2 i ((hK_spec i).2.1 hi)]
    exact S.self_indexed w hcw'.1
  have hbounds : ∀ x : CappedInterior U, -(1 / 2 : ℝ) < g_new x ∧ g_new x < 11 / 2 := by
    intro x
    by_cases hxK : ∃ i, x ∈ K_supp i
    · rcases hxK with ⟨i, hxi⟩
      have hK_ne : (K_supp i).Nonempty := ⟨x, hxi⟩
      have hW_out : ∀ y ∈ W₀ i, y ∉ K_supp i → g_new y = S.F_self y.1 := fun y hyW hyK =>
        hg_out y fun j hj => by
          have hji : j = i := by
            by_contra hne
            exact Set.disjoint_left.mp (hW₀_pw hne) ((hK_spec j).2.1 hj) hyW
          exact hyK (hji ▸ hj)
      constructor
      · obtain ⟨x₀, hx₀K, hx₀_min⟩ :=
          (hK_spec i).1.exists_isMinOn hK_ne hg_sm.continuous.continuousOn
        have hx₀_lt : -(1 / 2 : ℝ) < g_new x₀ := by
          by_contra hle; push Not at hle
          have hminW : ∀ y ∈ W₀ i, g_new x₀ ≤ g_new y := fun y hyW => by
            by_cases hyK : y ∈ K_supp i
            · exact hx₀_min hyK
            · rw [hW_out y hyW hyK]; linarith [(S.F_self_int_bounds y).1]
          let e := chartAt (Euc 5) x₀
          have hx₀_src : x₀ ∈ e.source := mem_chart_source (Euc 5) x₀
          have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
          have hO_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' W₀ i :=
            ⟨e.map_source hx₀_src,
              by rw [Set.mem_preimage, e.left_inv hx₀_src]; exact (hK_spec i).2.1 hx₀K⟩
          have hloc : IsLocalMin (localRep 5 g_new x₀) (extChartAt (𝓘(ℝ, Euc 5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g_new x₀ (e x₀) ≤ localRep 5 g_new x₀ y
            filter_upwards [hO_open.mem_nhds hO_mem] with y hy
            have heval₀ : localRep 5 g_new x₀ (e x₀) = g_new x₀ := by
              change g_new (e.symm (e x₀)) = g_new x₀; rw [e.left_inv hx₀_src]
            rw [heval₀]
            exact hminW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g_new x₀ :=
            (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW₀_nc i x₀ ((hK_spec i).2.1 hx₀K) hcrit
        exact lt_of_lt_of_le hx₀_lt (hx₀_min hxi)
      · obtain ⟨x₀, hx₀K, hx₀_max⟩ :=
          (hK_spec i).1.exists_isMaxOn hK_ne hg_sm.continuous.continuousOn
        have hx₀_lt : g_new x₀ < 11 / 2 := by
          by_contra hge; push Not at hge
          have hmaxW : ∀ y ∈ W₀ i, g_new y ≤ g_new x₀ := fun y hyW => by
            by_cases hyK : y ∈ K_supp i
            · exact hx₀_max hyK
            · rw [hW_out y hyW hyK]; linarith [(S.F_self_int_bounds y).2]
          let e := chartAt (Euc 5) x₀
          have hx₀_src : x₀ ∈ e.source := mem_chart_source (Euc 5) x₀
          have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' W₀ i) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW₀_open i)
          have hO_mem : e x₀ ∈ e.target ∩ e.symm ⁻¹' W₀ i :=
            ⟨e.map_source hx₀_src,
              by rw [Set.mem_preimage, e.left_inv hx₀_src]; exact (hK_spec i).2.1 hx₀K⟩
          have hloc : IsLocalMax (localRep 5 g_new x₀) (extChartAt (𝓘(ℝ, Euc 5)) x₀ x₀) := by
            change ∀ᶠ y in 𝓝 (e x₀), localRep 5 g_new x₀ y ≤ localRep 5 g_new x₀ (e x₀)
            filter_upwards [hO_open.mem_nhds hO_mem] with y hy
            have heval₀ : localRep 5 g_new x₀ (e x₀) = g_new x₀ := by
              change g_new (e.symm (e x₀)) = g_new x₀; rw [e.left_inv hx₀_src]
            rw [heval₀]
            exact hmaxW (e.symm y) hy.2
          have hcrit : IsCriticalPt 5 g_new x₀ :=
            (isCriticalPt_iff_localRep (hg_sm.mdifferentiable (by simp) x₀)).mpr hloc.fderiv_eq_zero
          exact hW₀_nc i x₀ ((hK_spec i).2.1 hx₀K) hcrit
        exact lt_of_le_of_lt (hx₀_max hxi) hx₀_lt
    · push Not at hxK
      rw [hg_out x hxK]
      exact S.F_self_int_bounds x
  have hnewheight : ∀ i x, x ∈ K_supp i → |g_new x - B.v (layer i)| < B.Δ i :=
    height_band_of_criticalFree_edit hW₀_open hW₀_pw
      (fun i => (hK_spec i).1) (fun i => (hK_spec i).2.1)
      hg_sm hg_out hW₀_nc B.hheight
  let Bnew := flowBoxBarrierData5D_of_edit B (fun i => (hK_spec i).1.isClosed)
    (fun i => (hK_spec i).2.1) hW₀W hW_disj hχ_other hg_out hX_out hnewheight
  let R_new := (N + 1 : ℝ) * S.R_spread + N * d
  have hR_new_pos : 0 < R_new := by
    dsimp [R_new]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by positivity) S.R_spread_pos) (mul_nonneg (Nat.cast_nonneg _) hd)
  have hX_spread := exists_uniform_spread_of_flowBox_edits_5d
    (r := fun x : CappedInterior U => S.r_sm x.1)
    S.R_spread_pos.le hd hg_sm hX_nn hW hW_disj hW_lf
    (fun i => (hK_spec i).2.1.trans (hW₀W i)) Bnew
    (fun i => (hK_spec i).1.isClosed)
    (fun i x hx y hy => hrW₀ i x ((hK_spec i).2.1 hx) y ((hK_spec i).2.1 hy))
    hX_out S.X_self_spread
  let built := mkBoundedSpreadMorseOfInteriorEdit_5d S C_col K_supp (fun i => (hK_spec i).1) hK_lf_cyl
    g_new X_new S.critIdx R_new hR_new_pos hg_sm hg_out hbounds (hMorse S.F_self_isMorse) hcrit_fin
    hcritIdx_uniq hself hX_nn hX_pos hX_spread
  let C' : BoundedSpreadBoundaryCollar5D built.1.1 := built.2.1 ▸ built.1.2.2
  have hV₀ : C'.V₀ = C_col.V₀ ∩ (⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i)ᶜ := rfl
  have hV₁ : C'.V₁ = C_col.V₁ ∩ (⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp i)ᶜ := rfl
  refine ⟨built.1.1, C', K_supp,
    built.2.2.1, built.2.2.2.1, built.2.2.2.2.2.2.2, hK_spec, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change (built.1.1.F_self ∘ Subtype.val) x = S.F_self x.1
    rw [built.2.2.2.2.1]; exact hg_out x hx
  · intro x hx
    rw [built.2.2.2.2.2.1]; exact hX_out x hx
  · intro w; rw [built.2.2.2.2.1]; exact hcrit_iff w
  · intro w hcw
    rw [built.2.2.2.2.1] at hcw
    have hcw' := (hcrit_iff w).mp hcw
    refine ⟨by rw [built.2.2.2.2.2.2.1], ?_⟩
    change (built.1.1.F_self ∘ Subtype.val) w = S.F_self w.1
    rw [built.2.2.2.2.1, hg_out w fun i hi => hcw'.2 i ((hK_spec i).2.1 hi)]
    rfl
  · rw [hV₀]; exact inter_subset_left
  · rw [hV₁]; exact inter_subset_left
  · intro w hw
    rw [built.2.2.2.2.2.1]
    apply hX_out
    intro i hi
    have hz : w.1 ∈ ⋃ j, (Subtype.val : CappedInterior U → CappedCylinder U) '' K_supp j :=
      mem_iUnion.mpr ⟨i, ⟨w, hi, rfl⟩⟩
    rw [hV₀, hV₁] at hw
    rcases hw with h | h <;> exact h.2 hz

/-- Unit verticality is inherited from the old collar by a collar-preserving
interior edit. Once the remaining critical points are pure 2/3 and same-level,
this supplies the N8 package with no further spread hypothesis. -/
theorem exists_boundedSpreadCobordismPackage_of_collar_preserving_edit_5d
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4} {δ : ControlRadius}
    {S S' : BoundedSpreadMorseStructure5D hU D eU δ}
    (C : BoundedSpreadBoundaryCollar5D S) (C' : BoundedSpreadBoundaryCollar5D S')
    (hV₀ : C'.V₀ ⊆ C.V₀) (hV₁ : C'.V₁ ⊆ C.V₁)
    (hagree : ∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → S'.X_self.toFun w = S.X_self.toFun w)
    (hvert : ∀ w : CappedInterior U, w.1 ∈ C.V₀ ∪ C.V₁ →
      tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S.X_self.toFun w) =
        EuclideanSpace.single (4 : Fin 5) (1 : ℝ))
    (hPure23 : ∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
      (S'.critIdx w).1 = 2 ∨ (S'.critIdx w).1 = 3)
    (hSameLevel : ∀ w : CappedInterior U, IsCriticalPt 5 (S'.F_self ∘ Subtype.val) w →
      S'.F_self w.1 = ((S'.critIdx w).1 : ℝ)) :
    Nonempty (BoundedSpreadCobordismPackage5D (S'.toPure23 hPure23 hSameLevel)) := by
  let S23 := S'.toPure23 hPure23 hSameLevel
  let C23 : BoundedSpreadAssembly.BoundedSpreadVerticalCollar5D S23 := {
    toBoundedSpreadPure23Collar5D := C'.toPure23 hPure23 hSameLevel
    X_vertical := fun w hw => by
      change w.1 ∈ C'.V₀ ∪ C'.V₁ at hw
      change tangentSpaceCastModel (𝓘(ℝ, Euc5)) w (S'.X_self.toFun w) = _
      rw [hagree w hw]
      exact hvert w (union_subset_union hV₀ hV₁ hw) }
  exact BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d S23 C23

end Assembly

#print axioms flowBoxBarrierData5D_of_edit
#print axioms exists_boundedSpread_flowBox_interiorEdit_5d
#print axioms exists_boundedSpread_simultaneous_cancellation_of_flowBox_5d
#print axioms exists_boundedSpreadCobordismPackage_of_collar_preserving_edit_5d
end Poincare4DModern.Outer
