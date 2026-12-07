import Poincare4DModern.Outer.BKKPR20_Step2_NeckMiddleV2_4D
import Poincare4DModern.Outer.BKKPR20_Step2_NeckLocality5D
import Poincare4DModern.Outer.BKKPR20_Step2_FinalRegularization5D

/-!
# W2-A5 — Modular 5D Upper-Half Lift of the Single Framed Neck Slide

Proves `exists_single_annular_handle_slide_upperHalf_A5_5d : Step2SingleAnnularHandleSlideUpperHalf5D_A5`
over S2's compiled 4D middle-level engine (`BKKPR20_Step2_NeckMiddleV2_4D`) and locality lemmas
(`BKKPR20_Step2_NeckLocality5D`, `BKKPR20_Step2_FinalRegularization5D`), factoring the peeled-slice
belt-chart isotopy and `slideUpperHalf_5d` step (`exists_slide_H3_to_H4_A5`) with an abstract `H_3`
so Lean never unfolds nested shrink/reparam cobordisms during elaboration.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace

local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)
private local instance instZeroClosedD2_A5_SingleSlideUpper : Zero ClosedD2 := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩

section SingleSlideUpperHelpersA5

/-- `m₁ ∈ U_top H k` forces `(H.hi.collarHiHomeo.symm (m₁, 0)).1` to lie in
`H.hi.H3 k ∪ H.hi.botEmb '' range (H.hiTube k)`. -/
lemma collarZero_mem_of_mem_U_top_A5 {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (k : κ) {m₁ : M₁} (hm₁ : m₁ ∈ U_top H k) :
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k ∨
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.botEmb '' Set.range (H.hiTube k) := by
  rcases hm₁ with ⟨p, _, rfl⟩
  by_cases hp1 : ‖p.1.1‖ ≤ 1
  · left
    rw [topSliceUpperHalf_le_one H k p hp1, hiBelt3DiskCap_collar]
    exact ((H.hi.h3Chart k).symm _).2
  · push Not at hp1
    right
    rw [topSliceUpperHalf_ge_one H k p hp1.le, H.hiFlow_collar]
    exact ⟨_, ⟨_, rfl⟩, rfl⟩

/-- Inside the closed unit 3-ball, `beltChartUpperHalfPeeled` lands in `H.hi.H3 b`. -/
lemma beltChartUpperHalfPeeled_mem_H3_of_le_one_A5
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {b : κ} (hb : b ∉ S_active)
    (x : Metric.ball (0 : Euc 3) 2) (hx : ‖x.1‖ ≤ 1) (u : unitSphere 2) :
    (beltChartUpperHalfPeeled H S_active hb (x, u)).1 ∈ H.hi.H3 b := by
  let p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
    (⟨x.1, mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp x.2))⟩, u)
  have hval : (beltChartUpperHalfPeeled H S_active hb (x, u)).1 =
      (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b p, 0)).1 := rfl
  rw [hval, topSliceUpperHalf_le_one H b p hx, hiBelt3DiskCap_collar]
  exact ((H.hi.h3Chart b).symm _).2

/-- Equal belt markings preserve non-membership of the collar-zero slice in `H3 k`. -/
lemma seam_transfer_of_hiBelt3_eq_A5
    {W_hi M_mid M₁ κ : Type*}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (A B : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (k : κ) (m₁ : M₁) (hBelt : B.hiBelt3 k = A.hiBelt3 k)
    (hA : (A.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ A.hi.H3 k) :
    (B.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ B.hi.H3 k := by
  intro hmem
  let w := (B.hi.collarHiHomeo.symm (m₁, 0)).1
  let q := B.hi.h3Chart k ⟨w, hmem⟩
  have hEq : w = ((B.hi.h3Chart k).symm q).1 :=
    (congrArg Subtype.val ((B.hi.h3Chart k).symm_apply_apply ⟨w, hmem⟩)).symm
  obtain ⟨hB, _, hm⟩ := B.hi_inter_collar_H3 k m₁ 0 q hEq
  rw [hBelt] at hm
  apply hA
  rw [hm, A.hiBelt3_collar]
  exact ((A.hi.h3Chart k).symm ⟨q.1, hB.1⟩).2

private lemma euc3_prefix_norm_sq_A5 (x : Euc4) :
    ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]

private lemma beltAnnDom_mem_beltEucDom_A5 {x : Euc4} (hx : x ∈ beltAnnDom) :
    x ∈ beltEucDom :=
  ⟨by have h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < (2 : ℝ) ^ 2 := hx.2.1; norm_num at h2; exact h2, hx.2.2⟩

set_option maxHeartbeats 800000 in
/-- Abstract-`H_3` peeled-slice isotopy lift and `slideUpperHalf_5d` step (`H_3 → H_4`),
exporting exact tube updates, high-collar preservation, outside-collar preservation,
and inactive `H3` / `h3Chart` / active `hiBelt3` preservation. -/
lemma exists_slide_H3_to_H4_A5
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H_3 : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (a b : κ) (hab : a ≠ b)
    {U_blk : Set M_mid}
    (att_a att_b2 att_a'_raw _att_a' : AnnularCInfFramedSphere M_mid ∅)
    (hb2_inj : Function.Injective att_b2.framing) (hb2_reg : att_b2.IsRegular)
    (hb2_U : Set.range att_b2.framing ⊆ U_blk)
    (Ψ_12 : ManifoldSmoothIsotopy4D M_mid) (K_12 : Set M_mid)
    (hK12_cpt : IsCompact K_12) (hK12_U : K_12 ⊆ U_blk)
    (hΨ12_fix : ∀ t p, p ∉ K_12 → Ψ_12.toGlobal.homeo t p = p)
    (hK12_disj_C3 : Disjoint K_12 (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k))
    (cT_b2' : ℝ) (hcT'_pos : 0 < cT_b2') (hcT'4 : 4 * cT_b2' ≤ 1)
    (Φ_3 : SmoothAmbientIsotopy4D beltEucDom)
    (h3_out : ∀ t (x : Euc4), ((7 / 4 : ℝ) ^ 2 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∨ Real.pi / 4 < |x 3|) →
      Φ_3.toAmbient.homeo t x = x)
    (ρ_a lam_a : ℝ) (hρa_pos : 0 < ρ_a) (h2ρa_le1 : 2 * ρ_a ≤ 1)
    (hlama_pos : 0 < lam_a) (hlama_le1 : lam_a ≤ 1)
    (hH3_tube_b : ∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube b (θ, w) = att_b2.framing (θ, ⟨cT_b2' • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT'4])⟩))
    (hDisj_C3_b : ∀ k : κ, k ∉ ({a} : Set κ) → k ≠ b → Disjoint (Set.range att_b2.framing) (H_3.hi.C k))
    (hH3_C_sub_tube : ∀ k : κ, H_3.hi.C k ⊆ Set.range (H_3.hiTube k))
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ k, Continuous (T_new k))
    (hT_inj : ∀ k, Function.Injective (T_new k))
    (hT_disj : Pairwise (Disjoint on fun k => Set.range (T_new k)))
    (hT_lf : LocallyFinite (fun k => Set.range (T_new k)))
    (hT_inact : ∀ k, k ∉ ({a} : Set κ) → T_new k = H_3.hiTube k)
    (hT_eq_raw : ∀ (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      T_new a q = att_a'_raw.framing (q.1, ⟨(lam_a / 2) • q.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [mem_closedBall_zero_iff.mp q.2.2, hlama_le1])⟩))
    (hH3_eq_p0 : ∀ (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube a q = att_a.framing (q.1, ⟨ρ_a • ((lam_a / 2) • q.2.1), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hρa_pos, abs_of_pos (by positivity)]
        have h1 : lam_a / 2 * ‖q.2.1‖ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp q.2.2, hlama_le1]
        nlinarith [norm_nonneg q.2.1, h2ρa_le1])⟩))
    (hbridge : ∀ (θ : SphereS2) (v : ClosedD2),
      let p₀ := att_a.framing (θ, ⟨ρ_a • v.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]
        nlinarith [mem_closedBall_zero_iff.mp v.2, h2ρa_le1])⟩)
      let p₂ := Ψ_12.toGlobal.homeo 1 p₀
      p₂ ∉ att_b2.framing '' (Set.univ ×ˢ {w : ClosedD2 | ‖w.1‖ ≤ cT_b2'}) ∧
      ((att_a'_raw.framing (θ, v) = p₂ ∧
          ∀ (x : Euc4), x ∈ beltAnnDom → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 → |x 3| ≤ Real.pi / 4 →
            let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
            p₂ ≠ att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) ∨
       (∃ x ∈ beltAnnDom, Φ_3.toAmbient.homeo 1 x ∈ beltAnnDom ∧
          let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
          let y := Φ_3.toAmbient.homeo 1 x
          let Y' : Euc 3 := WithLp.toLp 2 ![y 0, y 1, y 2]
          p₂ = att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)]) ∧
          att_a'_raw.framing (θ, v) =
            att_b2.extMap (‖Y'‖⁻¹ • Y', (2 * cT_b2' * ‖Y'‖) • WithLp.toLp 2 ![Real.cos (y 3), Real.sin (y 3)]))))
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀_hi : s₀ < 1) :
    ∃ H_4 : RegularUpper3Half5D W_hi M_mid M₁ κ,
      H_4.hi.botEmb = H_3.hi.botEmb ∧
      H_4.hi_r₀ = H_3.hi_r₀ ∧
      H_4.hiBelt3 a = H_3.hiBelt3 a ∧
      (∀ k, H_4.hiTube k = T_new k) ∧
      (∀ k, k ≠ a → H_4.hi.H3 k = H_3.hi.H3 k ∧
        ∀ q : ModelH3, ((H_4.hi.h3Chart k).symm q).1 = ((H_3.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : M₁) (s : unitInterval), s₀ ≤ s.1 →
        (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = (H_3.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : M₁),
        m₁ ∉ U_top H_3 a →
        (H_3.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_3.hi.H3 b →
        (∀ m ∈ U_blk, H_3.hi.botEmb m ≠ (H_3.hi.collarHiHomeo.symm (m₁, 0)).1) →
        ∀ s : unitInterval, (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = (H_3.hi.collarHiHomeo.symm (m₁, s)).1) := by
  let Ψ_12_sl : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    liftIsotopyToPeeledSlice H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3
  let φ_belt : beltEucDom → UpperHalfPeeledSlice H_3 {a} :=
    (extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b) ∘
      beltEucToBallSphere
  have hφ_belt_emb : Topology.IsOpenEmbedding φ_belt :=
    (isOpenEmbedding_extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hb2_reg
      hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b).comp isOpenEmbedding_beltEucToBallSphere
  let Ψ_3 : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) :=
    extendIsotopyOfOpenEmbEuc4 isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient
  let Ψ_tot : GlobalIsotopy (UpperHalfPeeledSlice H_3 {a}) := Ψ_12_sl.trans Ψ_3
  have hφ_belt_ann : ∀ (x : Euc4) (hx : x ∈ beltAnnDom),
      let Y : Euc 3 := WithLp.toLp 2 ![x 0, x 1, x 2]
      (φ_belt ⟨x, beltAnnDom_mem_beltEucDom_A5 hx⟩).1 =
        H_3.hi.botEmb (att_b2.extMap (‖Y‖⁻¹ • Y, (2 * cT_b2' * ‖Y‖) • WithLp.toLp 2 ![Real.cos (x 3), Real.sin (x 3)])) :=
    fun x hx => by
      dsimp only [φ_belt, Function.comp_apply]
      have hhalf : (1 / 2 : ℝ) < ‖(beltEucToBallSphere ⟨x, beltAnnDom_mem_beltEucDom_A5 hx⟩).1.1‖ := by
        have hsq := euc3_prefix_norm_sq_A5 x
        have hgt : (1 / 4 : ℝ) < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := hx.1
        change (1 / 2 : ℝ) < ‖(WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3)‖
        nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0, x 1, x 2] : Euc 3), hsq, hgt]
      rw [extendedBeltChartUpperHalfPeeled_gt_half H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hhalf]
      congr 1; exact (att_b2.extMap_eq _ _).symm
  have hΦ_tubes : ∀ (j : κ) (hj : j ∈ ({a} : Set κ)) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H_3.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H_3 {a},
        (Ψ_tot.symm.homeo 1 ⟨H_3.hi.botEmb (T_new j q), hmem⟩).1 = H_3.hi.botEmb (H_3.hiTube j q) := by
    intro j hj q
    have hj' : j = a := by simpa only [Set.mem_singleton_iff] using hj
    subst j
    let v_raw : ClosedD2 := ⟨(lam_a / 2) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      nlinarith [mem_closedBall_zero_iff.mp q.2.2, hlama_le1])⟩
    have hbr := hbridge q.1 v_raw
    set p₀ := att_a.framing (q.1, ⟨ρ_a • v_raw.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρa_pos]
      nlinarith [mem_closedBall_zero_iff.mp v_raw.2, h2ρa_le1])⟩)
    set p₂ := Ψ_12.toGlobal.homeo 1 p₀
    have hmem_src : H_3.hi.botEmb (H_3.hiTube a q) ∈ UpperHalfPeeledSlice H_3 {a} :=
      botEmb_hiTube_mem_peeledSlice H_3 {a} rfl q
    have hstep1 : (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb p₂ := by
      have hnotC : H_3.hiTube a q ∉ ⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k := fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hC⟩
        exact Set.disjoint_left.mp (H_3.disjoint_hiTube (fun h => hk h.symm)) ⟨q, rfl⟩ (hH3_C_sub_tube k hC)
      rw [liftIsotopyToPeeledSlice_apply_bot H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3
        1 (H_3.hiTube a q) hnotC hmem_src]
      rw [hH3_eq_p0 q]
    have hfwd : (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).1 = H_3.hi.botEmb (T_new a q) := by
      change (Ψ_3.homeo 1 (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩)).1 = _
      rw [hT_eq_raw q]
      rcases hbr.2 with ⟨hraw_eq, hnot_belt⟩ | ⟨x, hx_ann, hy_ann, hp2_eq, hraw_eq⟩
      · have hnot_supp : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ ∉
            φ_belt '' (Subtype.val ⁻¹' {x : Euc4 | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (7 / 4 : ℝ) ^ 2 ∧ |x 3| ≤ Real.pi / 4}) := by
          rintro ⟨z, hzK, hzEq⟩
          have hval : (φ_belt z).1 = H_3.hi.botEmb p₂ := (congrArg Subtype.val hzEq).trans hstep1
          by_cases hgt : (1 / 4 : ℝ) < z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2
          · have hz_ann : z.1 ∈ beltAnnDom := ⟨hgt, by have h4 : z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 < 4 := z.2.1; norm_num; exact h4, z.2.2⟩
            have hsub_z : (⟨z.1, beltAnnDom_mem_beltEucDom_A5 hz_ann⟩ : beltEucDom) = z := Subtype.ext rfl
            rw [← hsub_z, hφ_belt_ann z.1 hz_ann] at hval
            exact hnot_belt z.1 hz_ann hzK.1 hzK.2 (injective_botEmb_upperHalf H_3 hval.symm)
          · push Not at hgt
            have hsq := euc3_prefix_norm_sq_A5 z.1
            have hle_half : ‖(beltEucToBallSphere z).1.1‖ ≤ 1 / 2 := by
              change ‖(WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3)‖ ≤ 1 / 2
              nlinarith [norm_nonneg (WithLp.toLp 2 ![z.1 0, z.1 1, z.1 2] : Euc 3), hsq, hgt]
            have hlt1 : ‖(beltEucToBallSphere z).1.1‖ < 1 := by linarith
            have hlt_eq := extendedBeltChartUpperHalfPeeled_lt_one H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4
              hH3_tube_b hDisj_C3_b (beltEucToBallSphere z) hlt1
            have hin_H3b : (φ_belt z).1 ∈ H_3.hi.H3 b := by
              change (extendedBeltChartUpperHalfPeeled H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4
                hH3_tube_b hDisj_C3_b (beltEucToBallSphere z)).1 ∈ H_3.hi.H3 b
              rw [hlt_eq]
              let x2 : Metric.ball (0 : Euc 3) 2 := ⟨(2 : ℝ) • (beltEucToBallSphere z).1.1, by
                rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
              have h2Y : ‖x2.1‖ ≤ 1 := by
                change ‖(2 : ℝ) • (beltEucToBallSphere z).1.1‖ ≤ 1
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
              exact beltChartUpperHalfPeeled_mem_H3_of_le_one_A5 H_3 {a} hab.symm x2 h2Y (beltEucToBallSphere z).2
            rw [hval] at hin_H3b
            let qH3 : ModelH3 := H_3.hi.h3Chart b ⟨H_3.hi.botEmb p₂, hin_H3b⟩
            obtain ⟨_, hm⟩ := H_3.hi_inter_bot_H3 b p₂ qH3 (by
              have hch := (H_3.hi.h3Chart b).symm_apply_apply ⟨H_3.hi.botEmb p₂, hin_H3b⟩
              exact (congrArg Subtype.val hch).symm)
            rw [H_3.hiAtt_eq_hiTube, hH3_tube_b] at hm
            apply hbr.1
            change p₂ ∈ _
            rw [hm]
            refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
            change ‖cT_b2' • (modelH3ToDiskCap (H_3.hi_r₀_pos b) qH3).2.1‖ ≤ cT_b2'
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
            nlinarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H_3.hi_r₀_pos b) qH3).2.2]
        have hΨ3_fix : Ψ_3.homeo 1 (Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩) =
            Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ := by
          unfold Ψ_3
          by_cases hmem_belt : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ ∈ Set.range φ_belt
          · rcases hmem_belt with ⟨z, hzEq⟩
            rw [← hzEq, extendIsotopyOfOpenEmbEuc4_apply_chart]
            congr 1; apply Subtype.ext
            have hout_z : (7 / 4 : ℝ) ^ 2 < z.1 0 ^ 2 + z.1 1 ^ 2 + z.1 2 ^ 2 ∨ Real.pi / 4 < |z.1 3| := by
              by_contra hall; push Not at hall; exact hnot_supp ⟨z, hall, hzEq⟩
            exact h3_out 1 z.1 hout_z
          · exact extendIsotopyOfOpenEmbEuc4_apply_outside isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient 1
              fun ⟨z, _, hzEq⟩ => hmem_belt ⟨z, hzEq⟩
        rw [hΨ3_fix, hstep1, hraw_eq]
      · let zx : beltEucDom := ⟨x, beltAnnDom_mem_beltEucDom_A5 hx_ann⟩
        have hstep1_eq : Ψ_12_sl.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ = φ_belt zx :=
          Subtype.ext (by
            rw [hstep1]
            change H_3.hi.botEmb ((Ψ_12.toGlobal.homeo 1) p₀) = (φ_belt zx).1
            rw [hp2_eq, hφ_belt_ann x hx_ann])
        rw [hstep1_eq]
        dsimp only [Ψ_3]
        rw [extendIsotopyOfOpenEmbEuc4_apply_chart]
        change (φ_belt ⟨Φ_3.toAmbient.homeo 1 x, beltAnnDom_mem_beltEucDom_A5 hy_ann⟩).1 = _
        rw [hφ_belt_ann _ hy_ann, hraw_eq]
    refine ⟨hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2, ?_⟩
    have hsub : (⟨H_3.hi.botEmb (T_new a q), hfwd ▸ (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩).2⟩ :
        UpperHalfPeeledSlice H_3 {a}) = Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩ :=
      Subtype.ext hfwd.symm
    rw [hsub]
    change (Ψ_tot.symm.homeo 1 (Ψ_tot.homeo 1 ⟨H_3.hi.botEmb (H_3.hiTube a q), hmem_src⟩)).1 = _
    have hsym_eq : Ψ_tot.symm.homeo 1 = (Ψ_tot.homeo 1).symm := rfl
    rw [hsym_eq, (Ψ_tot.homeo 1).symm_apply_apply]
  let H_4 : RegularUpper3Half5D W_hi M_mid M₁ κ :=
    slideUpperHalf_5d H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact Ψ_tot.symm hΦ_tubes
  have hBelt_a : H_4.hiBelt3 a = H_3.hiBelt3 a := by
    funext q; unfold H_4 slideUpperHalf_5d; dsimp only; rw [dite_eq_left (Set.mem_singleton a)]
  refine ⟨H_4, rfl, rfl, hBelt_a, fun k => congrFun (slideUpperHalf_5d_hiTube _ _ _ _ _ _ _ _ _ _ _ _) k,
    fun k hka => slideUpperHalf_5d_H3_not_mem_local H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
      Ψ_tot.symm hΦ_tubes hka,
    fun m₁ s hs => slideUpperHalf_5d_collarHi_high H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
      Ψ_tot.symm hΦ_tubes m₁ s hs,
    fun m₁ hm_notUa hm_notH3b hm_U s => ?_⟩
  have hm_out3 : m₁ ∈ (⋃ j ∈ ({a} : Set κ), U_top H_3 j)ᶜ := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩
    rw [Set.mem_singleton_iff.mp hk] at hU
    exact hm_notUa hU
  set x₀ : UpperHalfPeeledSlice H_3 {a} :=
    ⟨(H_3.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H_3 {a} hm_out3⟩
  have hΨ12_fix_x0 : ∀ t : unitInterval, Ψ_12_sl.homeo t x₀ = x₀ := fun t =>
    liftIsotopyToPeeledSlice_apply_outside H_3 {a} Ψ_12.toGlobal K_12 hK12_cpt hΨ12_fix hK12_disj_C3 t x₀
      fun ⟨m, hmK, hmEq⟩ => hm_U m (hK12_U hmK) hmEq
  have hΨ3_fix_x0 : ∀ t : unitInterval, Ψ_3.homeo t x₀ = x₀ := fun t =>
    extendIsotopyOfOpenEmbEuc4_apply_outside isOpen_beltEucDom Subset.rfl φ_belt hφ_belt_emb Φ_3.toAmbient t
      fun ⟨z, _, hzEq⟩ => by
        have hval : (φ_belt z).1 = (H_3.hi.collarHiHomeo.symm (m₁, 0)).1 := congrArg Subtype.val hzEq
        by_cases hgt : (1 / 2 : ℝ) < ‖(beltEucToBallSphere z).1.1‖
        · dsimp only [φ_belt, Function.comp_apply] at hval
          rw [extendedBeltChartUpperHalfPeeled_gt_half H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hgt] at hval
          exact hm_U _ (hb2_U ⟨_, rfl⟩) hval
        · have hlt1 : ‖(beltEucToBallSphere z).1.1‖ < 1 := by linarith [le_of_not_gt hgt]
          dsimp only [φ_belt, Function.comp_apply] at hval
          rw [extendedBeltChartUpperHalfPeeled_lt_one H_3 {a} hab.symm att_b2 hb2_inj hcT'_pos hcT'4 hH3_tube_b hDisj_C3_b _ hlt1] at hval
          let x2 : Metric.ball (0 : Euc 3) 2 := ⟨(2 : ℝ) • (beltEucToBallSphere z).1.1, by
            rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          have h2Y : ‖x2.1‖ ≤ 1 := by
            change ‖(2 : ℝ) • (beltEucToBallSphere z).1.1‖ ≤ 1
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [le_of_not_gt hgt]
          exact hm_notH3b (hval ▸ beltChartUpperHalfPeeled_mem_H3_of_le_one_A5 H_3 {a} hab.symm x2 h2Y (beltEucToBallSphere z).2)
  have hΨtot_symm_fix : ∀ t : unitInterval, Ψ_tot.symm.homeo t x₀ = x₀ := fun t => by
    have hfwd_fix : Ψ_tot.homeo t x₀ = x₀ := by
      change Ψ_3.homeo t (Ψ_12_sl.homeo t x₀) = x₀
      rw [hΨ12_fix_x0 t, hΨ3_fix_x0 t]
    have hsym_eq : Ψ_tot.symm.homeo t = (Ψ_tot.homeo t).symm := rfl
    rw [hsym_eq]
    exact (Ψ_tot.homeo t).injective (by rw [(Ψ_tot.homeo t).apply_symm_apply, hfwd_fix])
  exact slideUpperHalf_5d_collarHi_outside_local H_3 {a} hs₀0 hs₀_hi T_new hT_cont hT_inj hT_disj hT_lf hT_inact
    Ψ_tot.symm hΦ_tubes hm_out3 hΨtot_symm_fix s

end SingleSlideUpperHelpersA5

set_option maxHeartbeats 800000 in
/-- **Single Framed Neck Slide in the Upper Half (`exists_single_annular_handle_slide_upperHalf_A5_5d`)**:
Proves the exact statement of `Step2SingleAnnularHandleSlideUpperHalf5D_A5` directly over S2's
compiled 4D middle-level engine (`exists_single_slide_mid_map_v2_4d`) and modular 5D lift
(`exists_slide_H3_to_H4_A5`). -/
theorem exists_single_annular_handle_slide_upperHalf_A5_5d
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    [DecidableEq κ]
    (orient : SmoothOrientation4D M_mid)
    (a b : κ) (hab : a ≠ b) (pos : Bool)
    (K_other : Finset κ) (ha_other : a ∉ K_other) (hb_other : b ∉ K_other)
    {U_blk : Set M_mid} (hU_open : IsOpen U_blk) (hU_path : IsPathConnected U_blk)
    (hU_contains : ∀ k ∈ insert a (insert b K_other), Set.range (H.hiTube k) ⊆ U_blk)
    (hU_disj : ∀ k : κ, k ∉ insert a (insert b K_other) → Disjoint U_blk (Set.range (H.hiTube k)))
    (att : ∀ k ∈ insert a (insert b K_other), AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ)
    (hcT_pos : ∀ k ∈ insert a (insert b K_other), 0 < cT k)
    (hcT_le : ∀ k ∈ insert a (insert b K_other), 2 * cT k ≤ 1)
    (hatt_inj : ∀ k (hk : k ∈ insert a (insert b K_other)), Function.Injective (att k hk).framing)
    (hatt_reg : ∀ k (hk : k ∈ insert a (insert b K_other)), (att k hk).IsRegular)
    (hatt_tube : ∀ k (hk : k ∈ insert a (insert b K_other)) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube k (θ, w) = (att k hk).framing (θ, ⟨cT k • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT_pos k hk)]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT_pos k hk, hcT_le k hk, norm_nonneg w.1])⟩))
    {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M_mid ∅)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 |
      (T i).core p.1 = (att a (Finset.mem_insert_self _ _)).core p.2}.Finite)
    (hT_tr_a : ∀ (i : Fin m) (x y : SphereS2),
      (T i).core x = (att a (Finset.mem_insert_self _ _)).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att a (Finset.mem_insert_self _ _)) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 | (T i).core p.1 =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core p.2}.Finite)
    (hT_tr_b : ∀ (i : Fin m) (x y : SphereS2), (T i).core x =
      (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core y →
      manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) y)
        (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0)
    {s₀ : ℝ} (hs₀_lo : (1 / 2 : ℝ) ≤ s₀) (hs₀_hi : s₀ < 1) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att_a' : AnnularCInfFramedSphere M_mid ∅)
      (cT' : κ → ℝ)
      (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2 * cT' k ≤ 1),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiBelt3 k = H.hiBelt3 k) ∧
      (∀ k : κ, k ∉ insert a (insert b K_other) →
        H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
      (∀ (m₁ : M₁) (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ (m₁ : M₁),
        (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
        (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
        (∀ k ∈ insert a (insert b K_other), (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ insert a (insert b K_other), Set.range (H'.hiTube k) ⊆ U_blk) ∧
      (∀ (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ, w) = att_a'.framing (θ, ⟨cT' a • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' a (Finset.mem_insert_self _ _)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' a (Finset.mem_insert_self _ _)).1,
            (hcT' a (Finset.mem_insert_self _ _)).2, norm_nonneg w.1])⟩)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : SphereS2) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem hk)).framing (θ, ⟨cT' k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcT' k (Finset.mem_insert_of_mem hk)).1]
          nlinarith [mem_closedBall_zero_iff.mp w.2, (hcT' k (Finset.mem_insert_of_mem hk)).1,
            (hcT' k (Finset.mem_insert_of_mem hk)).2, norm_nonneg w.1])⟩)) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_a' y)
              (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter orient (T i)
                  (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i)) := by
  classical
  let S_blk : Finset κ := insert a (insert b K_other)
  have ha_S : a ∈ S_blk := Finset.mem_insert_self _ _
  have hb_S : b ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let att_a := att a ha_S
  let att_b := att b hb_S
  -- Step 1: Polar-concentrate `att_b` via `φ_b`, shift to `att_b2` (`range = range (H.hiTube b)`), and reparam `H → H_1`.
  let F_b : Set SphereS2 := ⋃ i : Fin m, Prod.snd '' {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b.core p.2}
  have hFb_fin : F_b.Finite := Set.finite_iUnion fun i => (hT_fin_b i).image Prod.snd
  obtain ⟨θ₀, hθ₀⟩ := exists_sphereS2_not_mem_finite hFb_fin
  obtain ⟨φ_b, _, hφb_south⟩ := exists_orientPreservingS2_push_finite_south hFb_fin hθ₀
  let att_b1 := att_b.reparamS2Step2 φ_b
  have hb1_inj : Function.Injective att_b1.framing :=
    AnnularCInfFramedSphere.reparamS2_framing_injStep2 (hatt_inj b hb_S) φ_b
  have hb1_reg : att_b1.IsRegular :=
    AnnularCInfFramedSphere.reparamS2_isRegularStep2 (hatt_reg b hb_S) φ_b
  let att_b2 := att_b1.shiftFrameStep2 0 (2 * cT b) (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_inj : Function.Injective att_b2.framing :=
    AnnularCInfFramedSphere.shiftFrame_framing_injStep2 hb1_inj 0 (2 * cT b)
      (by linarith [hcT_pos b hb_S]) (by simpa using hcT_le b hb_S)
  have hb2_reg : att_b2.IsRegular :=
    AnnularCInfFramedSphere.shiftFrame_zero_isRegularStep2 hb1_reg (2 * cT b)
      (by linarith [hcT_pos b hb_S]) (by simp; exact hcT_le b hb_S)
  have hb2_core : att_b2.core = att_b1.core := att_b1.shiftFrame_zero_coreStep2 _ _ _
  have hb2_map (θ : SphereS2) : annularLocalCoreMap4D att_b2 θ = annularLocalCoreMap4D att_b1 θ :=
    att_b1.shiftFrame_zero_localCoreMapStep2 _ _ _ θ
  have hb2_range : Set.range att_b2.framing = Set.range (H.hiTube b) := by
    ext p; constructor
    · rintro ⟨⟨θ, v⟩, rfl⟩
      let w : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 : ℝ) • v.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp v.2]⟩
      refine ⟨(φ_b.toHomeo θ, w), (hatt_tube b hb_S (φ_b.toHomeo θ) w).trans ?_⟩
      change att_b.framing (φ_b.toHomeo θ, ⟨cT b • ((2 : ℝ) • v.1), _⟩) =
        att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • v.1, _⟩)
      apply congrArg (fun q : SphereS2 × ClosedD2 => att_b.framing q)
      exact Prod.ext rfl (Subtype.ext (by
        change cT b • ((2 : ℝ) • v.1) = (0 : Euc 2) + (2 * cT b) • v.1
        rw [zero_add, smul_smul]; congr 1; ring))
    · rintro ⟨⟨θ, w⟩, rfl⟩
      let v : ClosedD2 := ⟨(1 / 2 : ℝ) • w.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        nlinarith [mem_closedBall_zero_iff.mp w.2]⟩
      refine ⟨(φ_b.toHomeo.symm θ, v), ?_⟩
      refine Eq.trans ?_ (hatt_tube b hb_S θ w).symm
      change att_b.framing (φ_b.toHomeo (φ_b.toHomeo.symm θ), ⟨0 + (2 * cT b) • ((1 / 2 : ℝ) • w.1), _⟩) =
        att_b.framing (θ, ⟨cT b • w.1, _⟩)
      apply congrArg (fun q : SphereS2 × ClosedD2 => att_b.framing q)
      refine Prod.ext (φ_b.toHomeo.apply_symm_apply θ) (Subtype.ext ?_)
      change (0 : Euc 2) + (2 * cT b) • ((1 / 2 : ℝ) • w.1) = cT b • w.1
      rw [zero_add, smul_smul]; congr 1; ring
  have hT_b2_props : ∀ i : Fin m,
      ∃ hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite,
        (∀ x y : SphereS2, (T i).core x = att_b2.core y →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x) (annularLocalCoreMap4D att_b2 y)
            (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
        (∀ x y : SphereS2, (T i).core x = att_b2.core y → y.1 2 < -(7 / 8 : ℝ)) ∧
        annularSphereAlgInter orient (T i) att_b2 hfin2 = annularSphereAlgInter orient (T i) att_b (hT_fin_b i) := fun i => by
    obtain ⟨hfin1, halg1⟩ := annularSphereAlgInter_reparamS2_rightStep2 orient (T i) att_b φ_b (hT_fin_b i)
    have hfin2 : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_b2.core p.2}.Finite := by rwa [hb2_core]
    refine ⟨hfin2, fun x y hxy => ?_, fun x y hxy => ?_, ?_⟩
    · rw [hb2_map y]
      have hxy1 : (T i).core x = att_b.core (φ_b.toHomeo y) := by rwa [hb2_core] at hxy
      have hEq : annularLocalCoreMap4D (T i) x (sphereLocalCoord4D x) = att_b.core (φ_b.toHomeo y) :=
        (annularLocalCoreMap4D_apply_coord (T i) x).trans hxy1
      have h1 := manifoldTransverseSign4D_annular_reparamS2_rightStep2 orient att_b φ_b
        (annularLocalCoreMap4D (T i) x) (sphereLocalCoord4D x) y hEq
      change manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
        (annularLocalCoreMap4D att_b1 y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) = _ at h1
      rw [h1]
      exact hT_tr_b i x (φ_b.toHomeo y) hxy1
    · rw [hb2_core] at hxy
      exact hφb_south y (mem_iUnion.mpr ⟨i, (x, φ_b.toHomeo y), hxy, rfl⟩)
    · have hc := step2AnnularAlgInter_congr_core orient (T i) att_b1 (T i) att_b2
        rfl hb2_core (fun _ => rfl) hb2_map hfin1 hfin2
      exact hc.trans halg1
  let φ_fn : κ → (unitSphere 3 ≃ₜ unitSphere 3) := fun k => if k = b then φ_b.toHomeo else Homeomorph.refl _
  let H_1 : RegularUpper3Half5D W_hi M_mid M₁ κ := reparamUpperHalf_5d H φ_fn
  -- Step 2: Run compiled 4D geometric engine `exists_single_slide_mid_map_v2_4d`.
  let coreOf : κ → Set M_mid := fun k => if hk : k ∈ S_blk then Set.range (att k hk).core else ∅
  let Z_oth : Set M_mid := ⋃ k ∈ K_other, coreOf k
  have hZoth_cl : IsClosed Z_oth := isClosed_biUnion_finset fun k _ => by
    dsimp only [coreOf]; split_ifs with hk
    · exact (isCompact_range (att k hk).core.continuous).isClosed
    · exact isClosed_empty
  have hZoth_tr : IsSmooth2DTrace Z_oth := by
    apply isSmooth2DTrace_biUnion_finset K_other; intro k _
    dsimp only [coreOf]; split_ifs with hk
    · exact (att k hk).isSmooth2DTrace_core
    · exact isSmooth2DTrace_empty
  have hcore_sub_tube : ∀ k (hk : k ∈ S_blk), Set.range (att k hk).core ⊆ Set.range (H.hiTube k) := fun k hk => by
    rintro _ ⟨θ, rfl⟩
    let z : Metric.closedBall (0 : Euc 2) 2 := ⟨0, mem_closedBall_self (by norm_num)⟩
    refine ⟨(θ, z), (hatt_tube k hk θ z).trans ?_⟩
    change (att k hk).framing (θ, _) = (att k hk).framing (θ, (0 : ClosedD2))
    exact congrArg (fun p : SphereS2 × ClosedD2 => (att k hk).framing p)
      (Prod.ext rfl (Subtype.ext (by change cT k • (0 : Euc 2) = 0; exact smul_zero _)))
  have hdisj_ab : Disjoint (Set.range att_a.core) (Set.range att_b2.framing) := by
    rw [hb2_range]; exact (H.disjoint_hiTube hab).mono_left (hcore_sub_tube a ha_S)
  have hZoth_disj_a : Disjoint (Set.range att_a.core) Z_oth := by
    rw [Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hka : a ≠ k := fun h => ha_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hka) (hcore_sub_tube a ha_S hp) (hcore_sub_tube k _ hpk)
  have hZoth_disj_b : Disjoint (Set.range att_b2.framing) Z_oth := by
    rw [hb2_range, Set.disjoint_left]; rintro p hp hZ
    rcases mem_iUnion₂.mp hZ with ⟨k, hk, hpk⟩
    have hkb : b ≠ k := fun h => hb_other (h ▸ hk)
    dsimp only [coreOf] at hpk; rw [dite_eq_left (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))] at hpk
    exact Set.disjoint_left.mp (H.disjoint_hiTube hkb) hp (hcore_sub_tube k _ hpk)
  have hb_U : Set.range att_b2.framing ⊆ U_blk := by rw [hb2_range]; exact hU_contains b hb_S
  obtain ⟨Ψ_12, K_12, cT_b2', Φ_3, ρ_a, att_a'_raw, hρa_pos, h2ρa_le1,
    hK12_cpt, hK12_U, hK12_Zoth, hcT'_pos, hcT'4, hK12_disj_btube, hΨ12_fix, h3_out,
    hatt_a'_inj_raw, hatt_a'_reg_raw, hatt_a'_U, hatt_a'_Zoth, hatt_a'_btube,
    hbridge, halg_raw⟩ :=
    exists_single_slide_mid_map_v2_4d orient att_a att_b2 (hatt_inj a ha_S) (hatt_reg a ha_S) hb2_inj hb2_reg
      hdisj_ab hU_open hU_path ((hcore_sub_tube a ha_S).trans (hU_contains a ha_S))
      hb_U hZoth_cl hZoth_tr hZoth_disj_a hZoth_disj_b T
      hT_fin_a hT_tr_a (fun i => (hT_b2_props i).choose) (fun i => (hT_b2_props i).choose_spec.1)
      (fun i => (hT_b2_props i).choose_spec.2.1) pos
  -- Step 3: Shrink `insert b K_other` on `H_1` to `H_2`, then `{a}` on `H_2` to `H_3`.
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let K_avoid : Set M_mid := K_12 ∪ Set.range att_a'_raw.framing
  have hKavoid_cpt : IsCompact K_avoid := hK12_cpt.union (isCompact_range att_a'_raw.framing.continuous)
  have hρk_ex : ∀ k : κ, ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 2 ∧
      (∀ hk : k ∈ K_other, Disjoint K_avoid
        ((att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing ''
          (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * r * cT k}))) := fun k => by
    by_cases hk : k ∈ K_other
    · have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      have hdisj_core : Disjoint K_avoid (Set.range (att k hkS).core) :=
        Set.disjoint_union_left.mpr
          ⟨hK12_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩),
           hatt_a'_Zoth.mono_right (fun p hp => mem_iUnion₂.mpr ⟨k, hk, by dsimp only [coreOf]; rw [dite_eq_left hkS]; exact hp⟩)⟩
      let O : Set (SphereS2 × ClosedD2) := (att k hkS).framing ⁻¹' K_avoidᶜ
      have hO_op : IsOpen O := hKavoid_cpt.isClosed.isOpen_compl.preimage (att k hkS).framing.continuous
      let C₀ := Set.range (fun θ : SphereS2 => (θ, (0 : ClosedD2)))
      have hC₀c : IsCompact C₀ := isCompact_range (continuous_id.prodMk continuous_const)
      have hC₀O : C₀ ⊆ O := by
        rintro _ ⟨θ, rfl⟩
        exact fun h => Set.disjoint_left.mp hdisj_core h ⟨θ, rfl⟩
      obtain ⟨ε, hε, hεO⟩ := hC₀c.exists_thickening_subset_open hO_op hC₀O
      let r := min (1 / 2 : ℝ) (ε / (4 * cT k))
      have hr : 0 < r := lt_min (by norm_num) (div_pos hε (by linarith [hcT_pos k hkS]))
      have hrle : r ≤ 1 / 2 := min_le_left _ _
      refine ⟨r, hr, hrle, fun _ => ?_⟩
      apply Set.disjoint_left.mpr
      rintro x hx ⟨⟨θ, v⟩, ⟨_, hv⟩, rfl⟩
      have hFit : (θ, v) ∈ O := by
        apply hεO
        apply Metric.mem_thickening_iff.mpr
        refine ⟨(θ, 0), ⟨θ, rfl⟩, ?_⟩
        rw [Prod.dist_eq, dist_self, Subtype.dist_eq]
        change max 0 (dist v.1 (0 : Euc 2)) < ε
        rw [dist_zero_right, max_eq_right (norm_nonneg _)]
        have h : r ≤ ε / (4 * cT k) := min_le_right _ _
        have hmul := (le_div_iff₀ (show 0 < 4 * cT k by linarith [hcT_pos k hkS])).mp h
        have hvle : ‖v.1‖ ≤ 2 * r * cT k := hv
        nlinarith [hmul, hvle, hε]
      exact hFit hx
    · exact ⟨1 / 2, by norm_num, le_rfl, fun h => False.elim (hk h)⟩
  let S_shr2 : Set κ := insert b (K_other : Set κ)
  let ρ_2 : κ → ℝ := fun k => if k = b then 2 * cT_b2' else Classical.choose (hρk_ex k)
  have hρ2_pos : ∀ k, 0 < ρ_2 k := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).1
  have hρ2_le : ∀ k, ρ_2 k ≤ 1 / 2 := fun k => by
    dsimp only [ρ_2]; split_ifs; linarith; exact (Classical.choose_spec (hρk_ex k)).2.1
  let H_2 : RegularUpper3Half5D W_hi M_mid M₁ κ := shrinkUpperHalf_5d H_1 S_shr2 ρ_2 hρ2_pos hρ2_le
  let ρ_a_shr : ℝ := min (1 / 2) (ρ_a / (2 * cT a))
  have hρashr_pos : 0 < ρ_a_shr := lt_min (by norm_num) (div_pos hρa_pos (by linarith [hcT_pos a ha_S]))
  have hρashr_le : ρ_a_shr ≤ 1 / 2 := min_le_left _ _
  let H_3 : RegularUpper3Half5D W_hi M_mid M₁ κ :=
    shrinkUpperHalf_5d H_2 {a} (fun _ => ρ_a_shr) (fun _ => hρashr_pos) (fun _ => hρashr_le)
  let lam_a : ℝ := (2 * ρ_a_shr * cT a) / ρ_a
  have hlama_pos : 0 < lam_a := div_pos (by nlinarith [hρashr_pos, hcT_pos a ha_S]) hρa_pos
  have hlama_le1 : lam_a ≤ 1 := by
    dsimp only [lam_a]; rw [div_le_one hρa_pos]
    have h1 : ρ_a_shr ≤ ρ_a / (2 * cT a) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * cT a by linarith [hcT_pos a ha_S])
    rw [div_mul_cancel₀ _ (by linarith [hcT_pos a ha_S])] at h2; linarith
  let att_a' : AnnularCInfFramedSphere M_mid ∅ := att_a'_raw.shiftFrameStep2 0 lam_a hlama_pos (by simp; exact hlama_le1)
  have hatt_a'_inj : Function.Injective att_a'.framing :=
    AnnularCInfFramedSphere.shiftFrame_framing_injStep2 hatt_a'_inj_raw 0 lam_a hlama_pos (by simpa using hlama_le1)
  have hatt_a'_reg : att_a'.IsRegular :=
    AnnularCInfFramedSphere.shiftFrame_zero_isRegularStep2 hatt_a'_reg_raw lam_a hlama_pos (by simp; exact hlama_le1)
  have hatt_a'_core : att_a'.core = att_a'_raw.core := att_a'_raw.shiftFrame_zero_coreStep2 lam_a hlama_pos (by simp; exact hlama_le1)
  have ha_not2 : a ∉ S_shr2 := fun h => by rcases h with rfl | hK; exact hab rfl; exact ha_other hK
  -- Exact tube formulas on `H_3`:
  have hH3_tube_a : ∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube a (θ, w) = att_a.framing (θ, ⟨(ρ_a_shr * cT a) • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hρashr_pos (hcT_pos a ha_S))]
        have hscale : ρ_a_shr * cT a ≤ 1 / 2 := by
          calc ρ_a_shr * cT a ≤ (1 / 2 : ℝ) * cT a := mul_le_mul_of_nonneg_right hρashr_le (hcT_pos a ha_S).le
            _ ≤ 1 / 2 := by linarith [hcT_le a ha_S]
        calc (ρ_a_shr * cT a) * ‖w.1‖ ≤ (1 / 2 : ℝ) * ‖w.1‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
          _ ≤ 1 := by linarith [mem_closedBall_zero_iff.mp w.2])⟩) := fun θ w => by
    rw [shrinkUpperHalf_5d_hiTube_mem H_2 {a} _ _ _ (Set.mem_singleton a),
        shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ ha_not2]
    change H.hiTube a (φ_fn a θ, _) = _
    have hφa : φ_fn a = Homeomorph.refl _ := by simp only [φ_fn, hab, ↓reduceIte]
    rw [hφa]; dsimp only [Homeomorph.refl_apply]
    refine (hatt_tube a ha_S θ _).trans ?_
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_a.framing p)
    refine Prod.ext rfl (Subtype.ext ?_)
    change cT a • (ρ_a_shr • w.1) = (ρ_a_shr * cT a) • w.1
    rw [smul_smul, mul_comm (cT a) ρ_a_shr]
  have hH3_tube_b : ∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube b (θ, w) = att_b2.framing (θ, ⟨cT_b2' • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
        nlinarith [mem_closedBall_zero_iff.mp w.2, hcT'4])⟩) := fun θ w => by
    rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hab.symm,
        shrinkUpperHalf_5d_hiTube_mem H_1 S_shr2 _ _ _ (Set.mem_insert b _)]
    change H.hiTube b (φ_fn b θ, _) = _
    have hφb : φ_fn b = φ_b.toHomeo := by simp only [φ_fn, ↓reduceIte]; rfl
    have hρb : ρ_2 b = 2 * cT_b2' := by simp only [ρ_2, ↓reduceIte]
    rw [hφb]
    refine (hatt_tube b hb_S (φ_b.toHomeo θ) _).trans ?_
    change att_b.framing (φ_b.toHomeo θ, ⟨cT b • (ρ_2 b • w.1), _⟩) =
      att_b.framing (φ_b.toHomeo θ, ⟨0 + (2 * cT b) • (cT_b2' • w.1), _⟩)
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_b.framing p)
    refine Prod.ext rfl (Subtype.ext ?_)
    change cT b • (ρ_2 b • w.1) = (0 : Euc 2) + (2 * cT b) • (cT_b2' • w.1)
    rw [hρb, zero_add, smul_smul, smul_smul]; congr 1; ring
  have hH3_tube_other : ∀ k (hk : k ∈ K_other) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube k (θ, w) = (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing
        (θ, ⟨(ρ_2 k * cT k) • w.1, mem_closedBall_zero_iff.mpr (by
          have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos (hρ2_pos k) (hcT_pos k hkS))]
          have hscale : ρ_2 k * cT k ≤ 1 / 2 := by
            calc ρ_2 k * cT k ≤ (1 / 2 : ℝ) * cT k := mul_le_mul_of_nonneg_right (hρ2_le k) (hcT_pos k hkS).le
              _ ≤ 1 / 2 := by linarith [hcT_le k hkS]
          calc (ρ_2 k * cT k) * ‖w.1‖ ≤ (1 / 2 : ℝ) * ‖w.1‖ := mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
            _ ≤ 1 := by linarith [mem_closedBall_zero_iff.mp w.2])⟩) :=
    fun k hk θ w => by
      have hka : k ≠ a := fun h => ha_other (h ▸ hk)
      have hkb : k ≠ b := fun h => hb_other (h ▸ hk)
      have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
      rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hka,
          shrinkUpperHalf_5d_hiTube_mem H_1 S_shr2 _ _ _ (Set.mem_insert_of_mem b hk)]
      change H.hiTube k (φ_fn k θ, _) = _
      have hφk : φ_fn k = Homeomorph.refl _ := by simp only [φ_fn, hkb, ↓reduceIte]
      rw [hφk]; dsimp only [Homeomorph.refl_apply]
      refine (hatt_tube k hkS θ _).trans ?_
      apply congrArg (fun p : SphereS2 × ClosedD2 => (att k hkS).framing p)
      refine Prod.ext rfl (Subtype.ext ?_)
      change cT k • (ρ_2 k • w.1) = (ρ_2 k * cT k) • w.1
      rw [smul_smul, mul_comm (cT k) (ρ_2 k)]
  have hH3_tube_inact : ∀ k : κ, k ∉ S_blk → H_3.hiTube k = H.hiTube k := fun k hk => by
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => by
      rcases h with rfl | hK; exact hkb rfl; exact hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hK))
    funext q
    rw [shrinkUpperHalf_5d_hiTube_not_mem H_2 {a} _ _ _ hka,
        shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 _ _ _ hk_not2]
    change H.hiTube k (φ_fn k q.1, q.2) = H.hiTube k q
    have hφk : φ_fn k = Homeomorph.refl _ := by simp only [φ_fn, hkb, ↓reduceIte]
    rw [hφk]; rfl
  have hH3_C_sub_tube : ∀ k : κ, H_3.hi.C k ⊆ Set.range (H_3.hiTube k) := fun k p hp => by
    let q := (H_3.hi.attach3 k).symm ⟨p, hp⟩
    have hqEq : (H_3.hi.attach3 k q).1 = p := congrArg Subtype.val ((H_3.hi.attach3 k).apply_symm_apply ⟨p, hp⟩)
    rw [H_3.hiAtt_eq_hiTube k q] at hqEq
    exact ⟨_, hqEq⟩
  -- Step 4: Define `T_new` and verify its properties.
  let T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun k q =>
    if k = a then att_a'.framing (q.1, ⟨(1 / 2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2])⟩)
    else H_3.hiTube k q
  have hT_cont : ∀ k, Continuous (T_new k) := fun k => by
    by_cases hka : k = a
    · subst hka
      have heq : T_new k = fun q => att_a'.framing (q.1, ⟨(1 / 2 : ℝ) • q.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; nlinarith [mem_closedBall_zero_iff.mp q.2.2])⟩) := by
        funext q; simp only [T_new, ↓reduceIte]
      rw [heq]
      exact att_a'.framing.continuous.comp (continuous_fst.prodMk
        (((continuous_const : Continuous (fun _ : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => (1 / 2 : ℝ))).smul
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
    · have heq : T_new k = H_3.hiTube k := by funext q; simp only [T_new, hka, ↓reduceIte]
      rw [heq]; exact H_3.continuous_hiTube k
  have hT_inj : ∀ k, Function.Injective (T_new k) := fun k p₁ p₂ hEq => by
    by_cases hka : k = a
    · subst hka
      simp only [T_new, ↓reduceIte] at hEq
      have h1 := hatt_a'_inj hEq
      have hθ : p₁.1 = p₂.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.1) h1
      have hv : (1 / 2 : ℝ) • p₁.2.1 = (1 / 2 : ℝ) • p₂.2.1 := congrArg (fun z : SphereS2 × ClosedD2 => z.2.1) h1
      exact Prod.ext hθ (Subtype.ext (smul_right_injective (Euc 2) (by norm_num) hv))
    · simp only [T_new, hka, ↓reduceIte] at hEq
      exact H_3.injective_hiTube k hEq
  have hT_inact : ∀ k, k ∉ ({a} : Set κ) → T_new k = H_3.hiTube k := fun k hk => by
    have hka : k ≠ a := hk
    funext q; simp only [T_new, hka, ↓reduceIte]
  have hT_range_a_sub : Set.range (T_new a) ⊆ Set.range att_a'_raw.framing := by
    rintro _ ⟨q, rfl⟩; simp only [T_new, ↓reduceIte]
    exact att_a'_raw.shiftFrame_range_subsetStep2 0 lam_a hlama_pos (by simp; exact hlama_le1) ⟨_, rfl⟩
  have hH3_tube_disj_avoid : ∀ k : κ, k ≠ a → Disjoint K_avoid (Set.range (H_3.hiTube k)) := fun k hka => by
    by_cases hkb : k = b
    · subst k
      have hsub : Set.range (H_3.hiTube b) ⊆ att_b2.framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * cT_b2'}) := by
        rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_b]
        refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
        change ‖cT_b2' • w.1‖ ≤ 2 * cT_b2'
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hcT'_pos]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) hcT'_pos.le).trans (by linarith)
      exact (Set.disjoint_union_left.mpr ⟨hK12_disj_btube, hatt_a'_btube⟩).mono_right hsub
    · by_cases hkO : k ∈ K_other
      · have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkO)
        have hsub : Set.range (H_3.hiTube k) ⊆
            (att k hkS).framing '' (Set.univ ×ˢ {v : ClosedD2 | ‖v.1‖ ≤ 2 * ρ_2 k * cT k}) := by
          rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_other k hkO]
          refine ⟨_, ⟨trivial, ?_⟩, rfl⟩
          change ‖(ρ_2 k * cT k) • w.1‖ ≤ 2 * ρ_2 k * cT k
          have hpos : 0 < ρ_2 k * cT k := mul_pos (hρ2_pos k) (hcT_pos k hkS)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
          calc (ρ_2 k * cT k) * ‖w.1‖ ≤ (ρ_2 k * cT k) * 2 :=
              mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) hpos.le
            _ = 2 * ρ_2 k * cT k := by ring
        have hρ_eq : ρ_2 k = Classical.choose (hρk_ex k) := by simp only [ρ_2, hkb, ↓reduceIte]
        rw [hρ_eq] at hsub
        exact ((Classical.choose_spec (hρk_ex k)).2.2 hkO).mono_right hsub
      · have hk_notS : k ∉ S_blk := fun h => by
          rcases Finset.mem_insert.mp h with rfl | h1
          · exact hka rfl
          · rcases Finset.mem_insert.mp h1 with rfl | h2; exact hkb rfl; exact hkO h2
        rw [hH3_tube_inact k hk_notS]
        exact (hU_disj k hk_notS).mono_left (Set.union_subset hK12_U hatt_a'_U)
  have hT_disj : Pairwise (Disjoint on fun k => Set.range (T_new k)) := fun k₁ k₂ hne => by
    change Disjoint (Set.range (T_new k₁)) (Set.range (T_new k₂))
    by_cases h1 : k₁ = a
    · subst k₁
      have h2 : k₂ ≠ a := hne.symm
      rw [hT_inact k₂ h2]
      exact (hH3_tube_disj_avoid k₂ h2).mono_left (hT_range_a_sub.trans Set.subset_union_right)
    · by_cases h2 : k₂ = a
      · subst h2
        rw [hT_inact k₁ h1]
        exact (hH3_tube_disj_avoid k₁ h1).symm.mono_right (hT_range_a_sub.trans Set.subset_union_right)
      · rw [hT_inact k₁ h1, hT_inact k₂ h2]; exact H_3.disjoint_hiTube hne
  have hT_lf : LocallyFinite (fun k => Set.range (T_new k)) := fun x => by
    obtain ⟨U, hU_nhds, hU_fin⟩ := H_3.locallyFinite_hiTube x
    refine ⟨U, hU_nhds, (hU_fin.insert a).subset fun k hk => ?_⟩
    by_cases hka : k = a
    · exact Set.mem_insert_iff.mpr (Or.inl hka)
    · refine Set.mem_insert_iff.mpr (Or.inr ?_)
      have hTk : T_new k = H_3.hiTube k := hT_inact k hka
      change (Set.range (T_new k) ∩ U).Nonempty at hk
      change (Set.range (H_3.hiTube k) ∩ U).Nonempty
      rwa [← hTk]
  have hK12_disj_C3 : Disjoint K_12 (⋃ k ∈ ({a} : Set κ)ᶜ, H_3.hi.C k) := by
    rw [Set.disjoint_iUnion_right]; intro k; rw [Set.disjoint_iUnion_right]; intro hk
    exact (hH3_tube_disj_avoid k hk).mono Set.subset_union_left (hH3_C_sub_tube k)
  have hDisj_C3_b : ∀ k : κ, k ∉ ({a} : Set κ) → k ≠ b → Disjoint (Set.range att_b2.framing) (H_3.hi.C k) :=
    fun k hka hkb => by
      rw [hb2_range]
      have hsub : Set.range (H_3.hiTube k) ⊆ Set.range (H.hiTube k) := by
        by_cases hkO : k ∈ K_other
        · have hkS : k ∈ S_blk := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hkO)
          rintro _ ⟨⟨θ, w⟩, rfl⟩; rw [hH3_tube_other k hkO]
          refine ⟨(θ, ⟨ρ_2 k • w.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ2_pos k)]
            calc ρ_2 k * ‖w.1‖ ≤ (1 / 2 : ℝ) * ‖w.1‖ := mul_le_mul_of_nonneg_right (hρ2_le k) (norm_nonneg _)
              _ ≤ 2 := by linarith [mem_closedBall_zero_iff.mp w.2])⟩), ?_⟩
          refine (hatt_tube k hkS θ _).trans ?_
          apply congrArg (fun p : SphereS2 × ClosedD2 => (att k hkS).framing p)
          refine Prod.ext rfl (Subtype.ext ?_)
          change cT k • (ρ_2 k • w.1) = (ρ_2 k * cT k) • w.1
          rw [smul_smul, mul_comm (cT k) (ρ_2 k)]
        · have hk_notS : k ∉ S_blk := fun h => by
            rcases Finset.mem_insert.mp h with rfl | h1
            · exact hka rfl
            · rcases Finset.mem_insert.mp h1 with rfl | h2; exact hkb rfl; exact hkO h2
          rw [hH3_tube_inact k hk_notS]
      exact (H.disjoint_hiTube hkb.symm).mono_right ((hH3_C_sub_tube k).trans hsub)
  -- Step 5: Invoke abstract-`H_3` peeled-slice lift `exists_slide_H3_to_H4_A5`, then un-reparam `b` back!
  have hs₀0 : 0 < s₀ := by linarith
  have hT_eq_raw : ∀ (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      T_new a q = att_a'_raw.framing (q.1, ⟨(lam_a / 2) • q.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith [mem_closedBall_zero_iff.mp q.2.2, hlama_le1])⟩) := fun q => by
    simp only [T_new, ↓reduceIte]
    change att_a'_raw.framing (q.1, ⟨0 + lam_a • ((1 / 2 : ℝ) • q.2.1), _⟩) = _
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_a'_raw.framing p)
    refine Prod.ext rfl (Subtype.ext ?_)
    change (0 : Euc 2) + lam_a • ((1 / 2 : ℝ) • q.2.1) = (lam_a / 2) • q.2.1
    rw [zero_add, smul_smul]; congr 1; ring
  have hH3_eq_p0 : ∀ (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      H_3.hiTube a q = att_a.framing (q.1, ⟨ρ_a • ((lam_a / 2) • q.2.1), mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hρa_pos, abs_of_pos (by positivity)]
        have h1 : lam_a / 2 * ‖q.2.1‖ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp q.2.2, hlama_le1]
        nlinarith [norm_nonneg q.2.1, h2ρa_le1])⟩) := fun q => by
    rw [hH3_tube_a]
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_a.framing p)
    refine Prod.ext rfl (Subtype.ext ?_)
    change (ρ_a_shr * cT a) • q.2.1 = ρ_a • ((lam_a / 2) • q.2.1)
    rw [smul_smul]; congr 1; dsimp only [lam_a]; field_simp [hρa_pos.ne']
  obtain ⟨H_4, hH4_bot, hH4_r0, hH4_belt_a, hH4_tube, hH4_H3_ne, hH4_col_hi, hH4_col_out⟩ :=
    exists_slide_H3_to_H4_A5 H_3 a b hab att_a att_b2 att_a'_raw att_a' hb2_inj hb2_reg hb_U
      Ψ_12 K_12 hK12_cpt hK12_U hΨ12_fix hK12_disj_C3 cT_b2' hcT'_pos hcT'4 Φ_3 h3_out
      ρ_a lam_a hρa_pos h2ρa_le1 hlama_pos hlama_le1 hH3_tube_b hDisj_C3_b hH3_C_sub_tube
      T_new hT_cont hT_inj hT_disj hT_lf hT_inact hT_eq_raw hH3_eq_p0 hbridge hs₀0 hs₀_hi
  let φ_inv : κ → (unitSphere 3 ≃ₜ unitSphere 3) := fun k => if k = b then φ_b.toHomeo.symm else Homeomorph.refl _
  let H' : RegularUpper3Half5D W_hi M_mid M₁ κ := reparamUpperHalf_5d H_4 φ_inv
  -- Step 6: Assemble `cT'` and all export clauses!
  let cT' : κ → ℝ := fun k =>
    if k = a then 1 / 2
    else if k = b then 2 * cT b * cT_b2'
    else ρ_2 k * cT k
  have hcT' : ∀ k ∈ S_blk, 0 < cT' k ∧ 2 * cT' k ≤ 1 := fun k hk => by
    dsimp only [cT']; split_ifs with h1 h2
    · norm_num
    · subst k
      refine ⟨mul_pos (mul_pos (by norm_num) (hcT_pos b hb_S)) hcT'_pos, ?_⟩
      have hle : 2 * cT b * cT_b2' ≤ 1 * (1 / 4 : ℝ) :=
        mul_le_mul (hcT_le b hb_S) (by linarith [hcT'4]) hcT'_pos.le (by norm_num)
      linarith
    · refine ⟨mul_pos (hρ2_pos k) (hcT_pos k hk), ?_⟩
      have hle : ρ_2 k * cT k ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) :=
        mul_le_mul (hρ2_le k) (by linarith [hcT_le k hk]) (hcT_pos k hk).le (by norm_num)
      linarith
  have hH_col_out_step : ∀ (m₁ : M₁),
      (∀ k ∈ S_blk, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) →
      (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) →
      (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S_blk, (H'.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H'.hi.H3 k) := fun m₁ hm_H3 hm_U => by
    have hm_notU1 : ∀ k ∈ S_blk, m₁ ∉ U_top H_1 k := fun k hk hmem => by
      rcases collarZero_mem_of_mem_U_top_A5 H_1 k hmem with hH3 | ⟨m, ⟨q, rfl⟩, hmEq⟩
      · exact hm_H3 k hk hH3
      · exact hm_U (H_1.hiTube k q) (by
          change H.hiTube k (φ_fn k q.1, q.2) ∈ U_blk; exact hU_contains k hk ⟨_, rfl⟩) hmEq
    have hcol2 : ∀ s : unitInterval, (H_2.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      shrinkUpperHalf_5d_collarHi_outside_local H_1 S_shr2 ρ_2 hρ2_pos hρ2_le m₁ s (Or.inl fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩
        exact hm_notU1 k (by rcases hk with rfl | hO; exact hb_S; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO)) hU)
    have hnot_H3_2 : ∀ k ∈ S_blk, (H_2.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_2.hi.H3 k := fun k hk =>
      seam_transfer_of_hiBelt3_eq_A5 H_1 H_2 k m₁ rfl (hm_H3 k hk)
    have hH2_tube_a_sub : Set.range (H_2.hiTube a) ⊆ Set.range (H.hiTube a) := by
      rintro _ ⟨p, rfl⟩
      rw [shrinkUpperHalf_5d_hiTube_not_mem H_1 S_shr2 ρ_2 hρ2_pos hρ2_le ha_not2]
      exact ⟨(φ_fn a p.1, p.2), rfl⟩
    have hH3_tube_a_sub : Set.range (H_3.hiTube a) ⊆ Set.range (H.hiTube a) := by
      rintro _ ⟨p, rfl⟩
      rw [shrinkUpperHalf_5d_hiTube_mem H_2 {a} _ _ _ (Set.mem_singleton a)]
      exact hH2_tube_a_sub ⟨_, rfl⟩
    have hm_notU2_a : m₁ ∉ U_top H_2 a := fun hmem => by
      rcases collarZero_mem_of_mem_U_top_A5 H_2 a hmem with hH3 | ⟨m, hm, hmEq⟩
      · exact hnot_H3_2 a ha_S hH3
      · rw [hcol2 0] at hmEq; exact hm_U m (hU_contains a ha_S (hH2_tube_a_sub hm)) hmEq
    have hcol3 : ∀ s : unitInterval, (H_3.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      (shrinkUpperHalf_5d_collarHi_outside_local H_2 {a} _ _ _ m₁ s (Or.inl fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩; rw [Set.mem_singleton_iff.mp hk] at hU; exact hm_notU2_a hU)).trans (hcol2 s)
    have hnot_H3_3 : ∀ k ∈ S_blk, (H_3.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H_3.hi.H3 k := fun k hk =>
      seam_transfer_of_hiBelt3_eq_A5 H_2 H_3 k m₁ rfl (hnot_H3_2 k hk)
    have hm_notU3_a : m₁ ∉ U_top H_3 a := fun hmem => by
      rcases collarZero_mem_of_mem_U_top_A5 H_3 a hmem with hH3 | ⟨m, hm, hmEq⟩
      · exact hnot_H3_3 a ha_S hH3
      · rw [hcol3 0] at hmEq; exact hm_U m (hU_contains a ha_S (hH3_tube_a_sub hm)) hmEq
    have hcol4 : ∀ s : unitInterval, (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := fun s =>
      (hH4_col_out m₁ hm_notU3_a (hnot_H3_3 b hb_S) (fun m hm hEq => hm_U m hm (hEq.trans (hcol3 0))) s).trans (hcol3 s)
    refine ⟨hcol4, fun k hk hmem => ?_⟩
    change (H_4.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H_4.hi.H3 k at hmem
    by_cases hka : k = a
    · subst k
      exact seam_transfer_of_hiBelt3_eq_A5 H_3 H_4 a m₁ hH4_belt_a (hnot_H3_3 a ha_S) hmem
    · rw [(hH4_H3_ne k hka).1, hcol4 0, ← hcol3 0] at hmem
      exact hnot_H3_3 k hk hmem
  have hinact : ∀ k : κ, k ∉ S_blk →
      H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
    intro k hk
    have hka : k ≠ a := fun h => hk (h ▸ ha_S)
    have hkb : k ≠ b := fun h => hk (h ▸ hb_S)
    have hk_not2 : k ∉ S_shr2 := fun h => by
      rcases h with rfl | hO; exact hkb rfl; exact hk (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hO))
    have hφ1 : φ_fn k = Homeomorph.refl _ := by simp only [φ_fn, hkb, ↓reduceIte]
    have hφ4 : φ_inv k = Homeomorph.refl _ := by simp only [φ_inv, hkb, ↓reduceIte]
    have h1 := reparamUpperHalf_5d_H3_eq_local H φ_fn k hφ1
    have h2 := shrinkUpperHalf_5d_H3_not_mem_local H_1 S_shr2 ρ_2 hρ2_pos hρ2_le hk_not2
    have h3 := shrinkUpperHalf_5d_H3_not_mem_local H_2 {a} (fun _ => ρ_a_shr) (fun _ => hρashr_pos) (fun _ => hρashr_le) hka
    have h4 := hH4_H3_ne k hka
    have h5 := reparamUpperHalf_5d_H3_eq_local H_4 φ_inv k hφ4
    refine ⟨?_, by rw [h5.1, h4.1, h3.1, h2.1, h1.1], fun q => by rw [h5.2, h4.2, h3.2, h2.2, h1.2]⟩
    funext q; change H_4.hiTube k (φ_inv k q.1, q.2) = H.hiTube k q
    rw [hφ4]; change H_4.hiTube k q = H.hiTube k q
    rw [hH4_tube k, hT_inact k hka, hH3_tube_inact k hk]
  have hBelt_inact : ∀ k : κ, k ∉ S_blk → H'.hiBelt3 k = H.hiBelt3 k := by
    intro k hk; funext q
    let m₁ := H.hiBelt3 k q
    have hmem : (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k := by
      change (H.hi.collarHiHomeo.symm (H.hiBelt3 k q, 0)).1 ∈ H.hi.H3 k
      rw [H.hiBelt3_collar]; exact ((H.hi.h3Chart k).symm _).2
    have hout : ∀ j ∈ S_blk, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 j := fun j hj hm =>
      Set.disjoint_left.mp (H.hi.disjoint_H3 (fun h : k = j => hk (h.symm ▸ hj))) hmem hm
    have hbot_out : ∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1 := fun m hm hEq => by
      rw [show (H.hi.collarHiHomeo.symm (m₁, 0)).1 = ((H.hi.h3Chart k).symm ⟨q.1, q.2.1⟩).1 from
        H.hiBelt3_collar k q] at hEq
      obtain ⟨_, hAeq⟩ := H.hi_inter_bot_H3 k m _ hEq
      rw [hAeq, H.hiAtt_eq_hiTube] at hm
      exact Set.disjoint_left.mp (hU_disj k hk) hm ⟨_, rfl⟩
    have hcol := (hH_col_out_step m₁ hout hbot_out).1 0
    have hEq : (H'.hi.collarHiHomeo.symm (H'.hiBelt3 k q, 0)).1 =
        (H'.hi.collarHiHomeo.symm (m₁, 0)).1 := by
      rw [H'.hiBelt3_collar, (hinact k hk).2.2, hcol]; exact (H.hiBelt3_collar k q).symm
    exact congrArg Prod.fst (H'.hi.collarHiHomeo.symm.injective (Subtype.ext hEq))
  refine ⟨H', att_a', cT', hcT', hH4_bot, hH4_r0, hBelt_inact, hinact, ?_, hH_col_out_step,
    hatt_a'_inj, hatt_a'_reg, ?_, ?_, ?_, ?_⟩
  · intro m₁ s hs
    have hs12 : (1 / 2 : ℝ) ≤ s.1 := le_trans hs₀_lo hs
    change (H_4.hi.collarHiHomeo.symm (m₁, s)).1 = _
    rw [hH4_col_hi m₁ s hs,
      shrinkUpperHalf_5d_collarHi_outside_local H_2 {a} _ _ _ m₁ s (Or.inr hs12),
      shrinkUpperHalf_5d_collarHi_outside_local H_1 S_shr2 ρ_2 hρ2_pos hρ2_le m₁ s (Or.inr hs12)]
    rfl
  · intro k hk; rintro _ ⟨⟨θ, w⟩, rfl⟩
    change H_4.hiTube k (φ_inv k θ, w) ∈ U_blk
    rw [hH4_tube k]
    by_cases hka : k = a
    · subst k
      exact hatt_a'_U (hT_range_a_sub ⟨(φ_inv a θ, w), rfl⟩)
    · rw [hT_inact k hka]
      by_cases hkb : k = b
      · subst k; rw [hH3_tube_b]; exact hU_contains b hb_S (by rw [← hb2_range]; exact ⟨_, rfl⟩)
      · have hkO : k ∈ K_other := by
          rcases Finset.mem_insert.mp hk with rfl | h1
          · exact False.elim (hka rfl)
          · rcases Finset.mem_insert.mp h1 with rfl | h2; exact False.elim (hkb rfl); exact h2
        rw [hH3_tube_other k hkO]
        refine hU_contains k hk ⟨(φ_inv k θ, ⟨ρ_2 k • w.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ2_pos k)]
          calc ρ_2 k * ‖w.1‖ ≤ (1 / 2 : ℝ) * ‖w.1‖ := mul_le_mul_of_nonneg_right (hρ2_le k) (norm_nonneg _)
            _ ≤ 2 := by linarith [mem_closedBall_zero_iff.mp w.2])⟩), ?_⟩
        refine (hatt_tube k hk (φ_inv k θ) _).trans ?_
        apply congrArg (fun p : SphereS2 × ClosedD2 => (att k hk).framing p)
        refine Prod.ext rfl (Subtype.ext ?_)
        change cT k • (ρ_2 k • w.1) = (ρ_2 k * cT k) • w.1
        rw [smul_smul, mul_comm (cT k) (ρ_2 k)]
  · intro θ w
    change H_4.hiTube a (φ_inv a θ, w) = _
    have hφa : φ_inv a = Homeomorph.refl _ := by simp only [φ_inv, hab, ↓reduceIte]
    rw [hφa, hH4_tube a]; simp only [Homeomorph.refl_apply, T_new, cT', ↓reduceIte]; rfl
  · intro k hk θ w
    have hka : k ≠ a := by rcases Finset.mem_insert.mp hk with rfl | hO; exact hab.symm; exact fun h => ha_other (h ▸ hO)
    change H_4.hiTube k (φ_inv k θ, w) = _
    rw [hH4_tube k, hT_inact k hka]
    by_cases hkb : k = b
    · subst k
      have hφb : φ_inv b = φ_b.toHomeo.symm := by simp only [φ_inv, ↓reduceIte]; rfl
      rw [hφb, hH3_tube_b]
      change att_b.framing (φ_b.toHomeo (φ_b.toHomeo.symm θ), ⟨0 + (2 * cT b) • (cT_b2' • w.1), _⟩) = _
      apply congrArg (fun p : SphereS2 × ClosedD2 => att_b.framing p)
      refine Prod.ext (φ_b.toHomeo.apply_symm_apply θ) (Subtype.ext ?_)
      change (0 : Euc 2) + (2 * cT b) • (cT_b2' • w.1) = cT' b • w.1
      simp only [cT', hka, ↓reduceIte, zero_add, smul_smul]
    · have hkO : k ∈ K_other := (Finset.mem_insert.mp hk).resolve_left hkb
      have hφk : φ_inv k = Homeomorph.refl _ := by simp only [φ_inv, hkb, ↓reduceIte]
      rw [hφk]
      change H_3.hiTube k (θ, w) = _
      refine (hH3_tube_other k hkO θ w).trans ?_
      apply congrArg (fun p : SphereS2 × ClosedD2 => (att k (Finset.mem_insert_of_mem hk)).framing p)
      refine Prod.ext rfl (Subtype.ext ?_)
      change (ρ_2 k * cT k) • w.1 = cT' k • w.1
      simp only [cT', hka, hkb, ↓reduceIte]
  · intro i
    obtain ⟨hfin_raw, htr_raw, halg_raw_i⟩ := halg_raw i
    have hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite := by rwa [hatt_a'_core]
    refine ⟨hfin', fun x y hxy => ?_, ?_⟩
    · rw [att_a'_raw.shiftFrame_zero_localCoreMapStep2 _ _ _ y]
      exact htr_raw x y (by rwa [hatt_a'_core] at hxy)
    · have hsame : annularSphereAlgInter orient (T i) att_a' hfin' = annularSphereAlgInter orient (T i) att_a'_raw hfin_raw :=
        step2AnnularAlgInter_congr_core orient (T i) att_a'_raw (T i) att_a'
          rfl hatt_a'_core (fun _ => rfl)
          (fun y => att_a'_raw.shiftFrame_zero_localCoreMapStep2 _ _ _ y) hfin_raw hfin'
      rw [hsame, halg_raw_i, (hT_b2_props i).choose_spec.2.2]

#print axioms exists_single_annular_handle_slide_upperHalf_A5_5d

end Poincare4DModern.Outer
