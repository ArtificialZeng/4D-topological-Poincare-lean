import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_NeckLocality5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_FinalRegularization5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Final reparametrization and exact local output assembly for one neck slide.
All upper halves are abstract variables; the proof does not unfold the nested
isotopy, reparametrization and shrinking constructions. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold InnerProductSpace
local notation "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

private abbrev disk2OfScale (c : ℝ) (hc : 0 < c) (hc' : 2*c ≤ 1)
    (w : Metric.closedBall (0 : Euc 2) 2) : ClosedD2 :=
    ⟨c • w.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) hc.le).trans
        (by linarith))⟩

private abbrev disk1OfScale (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (w : ClosedD2) : ClosedD2 :=
    ⟨c • w.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.2) hc.le).trans
        (by linarith))⟩

set_option maxHeartbeats 2400000 in
theorem exists_step2_neckSlideFinalAssembly5D
    {W_hi M_mid M₁ κ : Type}
    [TopologicalSpace W_hi] [T2Space W_hi]
    [MetricSpace M_mid] [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (H H3 H4 : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (a b : κ) (hab : a ≠ b) (K_other : Finset κ)
    (ha_other : a ∉ K_other) (hb_other : b ∉ K_other)
    {U_blk : Set M_mid}
    (hU_contains : ∀ k ∈ insert a (insert b K_other), Set.range (H.hiTube k) ⊆ U_blk)
    (hU_disj : ∀ k, k ∉ insert a (insert b K_other) → Disjoint U_blk (Set.range (H.hiTube k)))
    (att : ∀ k ∈ insert a (insert b K_other), AnnularCInfFramedSphere M_mid ∅)
    (cT : κ → ℝ)
    (hcT_pos : ∀ k ∈ insert a (insert b K_other), 0 < cT k)
    (hcT_le : ∀ k ∈ insert a (insert b K_other), 2*cT k ≤ 1)
    (hatt_tube : ∀ k (hk : k ∈ insert a (insert b K_other)) (θ : unitSphere 3)
        (w : Metric.closedBall (0 : Euc 2) 2),
      H.hiTube k (θ,w) = (att k hk).framing (θ,disk2OfScale (cT k) (hcT_pos k hk) (hcT_le k hk) w))
    (φ_b : unitSphere 3 ≃ₜ unitSphere 3)
    (att_b2 att_a' : AnnularCInfFramedSphere M_mid ∅)
    (cB : ℝ) (hcB : 0 < cB) (hcB4 : 4*cB ≤ 1)
    (ρ : κ → ℝ) (hρ_pos : ∀ k, 0 < ρ k) (hρ_le : ∀ k, ρ k ≤ 1/2)
    (hb2_frame : ∀ (θ : unitSphere 3) (v : ClosedD2),
      att_b2.framing (θ,v) =
        (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).framing
          (φ_b θ, disk1OfScale (2*cT b) (mul_pos (by norm_num) (hcT_pos b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
            (hcT_le b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) v))
    (hTube3b : ∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H3.hiTube b (θ,w) = att_b2.framing (θ, disk2OfScale cB hcB (by linarith) w))
    (hTube3other : ∀ k (hk : k ∈ K_other) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
      H3.hiTube k (θ,w) = (att k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk))).framing
        (θ, disk2OfScale (ρ k*cT k) (mul_pos (hρ_pos k) (hcT_pos k (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)))) (by
          have hkS : k ∈ insert a (insert b K_other) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
          have hh := mul_le_mul (hρ_le k) (show cT k ≤ 1/2 by linarith [hcT_le k hkS])
            (hcT_pos k hkS).le (by norm_num : (0:ℝ) ≤ 1/2)
          linarith) w))
    (hTube3inact : ∀ k, k ∉ insert a (insert b K_other) → H3.hiTube k = H.hiTube k)
    (Tnew : κ → unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 → M_mid)
    (hTnew_a : ∀ θ w, Tnew a (θ,w) = att_a'.framing (θ,disk2OfScale (1/2) (by norm_num) (by norm_num) w))
    (hTnew_not_a : ∀ k, k ≠ a → Tnew k = H3.hiTube k)
    (hTnew_U : Set.range (Tnew a) ⊆ U_blk)
    (h4bot : H4.hi.botEmb = H.hi.botEmb) (h4r0 : H4.hi_r₀ = H.hi_r₀)
    (h4Tube : H4.hiTube = Tnew)
    (h4chart : ∀ k, k ∉ insert a (insert b K_other) → H4.hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, ((H4.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    {s₀ : ℝ}
    (h4hi : ∀ m₁ (s : unitInterval), s₀ ≤ s.1 →
      (H4.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1)
    (h4outside : ∀ m₁ : M₁,
      (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁,0)).1 ∉ H.hi.H3 k) →
      (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁,0)).1) →
      (∀ s : unitInterval, (H4.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) ∧
      (∀ k ∈ insert a (insert b K_other), (H4.hi.collarHiHomeo.symm (m₁,0)).1 ∉ H4.hi.H3 k))
    (cT' : κ → ℝ)
    (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2*cT' k ≤ 1)
    (hcTa : cT' a = 1/2) (hcTb : cT' b = 2*cT b*cB)
    (hcTo : ∀ k ∈ K_other, cT' k = ρ k*cT k)
    (hatt_a'_inj : Function.Injective att_a'.framing)
    (hatt_a'_reg : att_a'.IsRegular)
    (orient : SmoothOrientation4D M_mid) {m : ℕ} (T : Fin m → AnnularCInfFramedSphere M_mid ∅)
    (pos : Bool)
    (hT_fin_a : ∀ i : Fin m, {p : SphereS2 × SphereS2 |
      (T i).core p.1 = (att a (Finset.mem_insert_self _ _)).core p.2}.Finite)
    (hT_fin_b : ∀ i : Fin m, {p : SphereS2 × SphereS2 |
      (T i).core p.1 = (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).core p.2}.Finite)
    (halg : ∀ i : Fin m,
      ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
        (∀ x y : SphereS2, (T i).core x = att_a'.core y →
          manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
            (annularLocalCoreMap4D att_a' y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
        annularSphereAlgInter orient (T i) att_a' hfin' =
          annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
            (if pos then (1 : ℤ) else -1) *
              annularSphereAlgInter orient (T i) (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i)) :
    ∃ (H' : RegularUpper3Half5D W_hi M_mid M₁ κ)
      (att_a' : AnnularCInfFramedSphere M_mid ∅)
      (cT' : κ → ℝ)
      (hcT' : ∀ k ∈ insert a (insert b K_other), 0 < cT' k ∧ 2*cT' k ≤ 1),
      H'.hi.botEmb = H.hi.botEmb ∧
      H'.hi_r₀ = H.hi_r₀ ∧
      (∀ k, k ∉ insert a (insert b K_other) → H'.hiBelt3 k = H.hiBelt3 k) ∧
      (∀ k, k ∉ insert a (insert b K_other) →
        H'.hiTube k = H.hiTube k ∧ H'.hi.H3 k = H.hi.H3 k ∧
        ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
      (∀ m₁ (s : unitInterval), s₀ ≤ s.1 →
        (H'.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) ∧
      (∀ m₁ : M₁,
        (∀ k ∈ insert a (insert b K_other), (H.hi.collarHiHomeo.symm (m₁,0)).1 ∉ H.hi.H3 k) →
        (∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁,0)).1) →
        (∀ s : unitInterval, (H'.hi.collarHiHomeo.symm (m₁,s)).1 = (H.hi.collarHiHomeo.symm (m₁,s)).1) ∧
        (∀ k ∈ insert a (insert b K_other), (H'.hi.collarHiHomeo.symm (m₁,0)).1 ∉ H'.hi.H3 k)) ∧
      Function.Injective att_a'.framing ∧ att_a'.IsRegular ∧
      (∀ k ∈ insert a (insert b K_other), Set.range (H'.hiTube k) ⊆ U_blk) ∧
      (∀ (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube a (θ,w) = att_a'.framing
          (θ,disk2OfScale (cT' a) (hcT' a (Finset.mem_insert_self _ _)).1 (hcT' a (Finset.mem_insert_self _ _)).2 w)) ∧
      (∀ k (hk : k ∈ insert b K_other) (θ : unitSphere 3) (w : Metric.closedBall (0 : Euc 2) 2),
        H'.hiTube k (θ,w) = (att k (Finset.mem_insert_of_mem hk)).framing
          (θ,disk2OfScale (cT' k) (hcT' k (Finset.mem_insert_of_mem hk)).1 (hcT' k (Finset.mem_insert_of_mem hk)).2 w)) ∧
      (∀ i : Fin m,
        ∃ hfin' : {p : SphereS2 × SphereS2 | (T i).core p.1 = att_a'.core p.2}.Finite,
          (∀ x y : SphereS2, (T i).core x = att_a'.core y →
            manifoldTransverseSign4D orient (annularLocalCoreMap4D (T i) x)
              (annularLocalCoreMap4D att_a' y) (sphereLocalCoord4D x) (sphereLocalCoord4D y) ≠ 0) ∧
          annularSphereAlgInter orient (T i) att_a' hfin' =
            annularSphereAlgInter orient (T i) (att a (Finset.mem_insert_self _ _)) (hT_fin_a i) +
              (if pos then (1 : ℤ) else -1) *
                annularSphereAlgInter orient (T i) (att b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (hT_fin_b i)) := by
  classical
  let S := insert a (insert b K_other)
  have haS : a ∈ S := Finset.mem_insert_self _ _
  have hbS : b ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  let φinv : κ → unitSphere 3 ≃ₜ unitSphere 3 := fun k => if k=b then φ_b.symm else Homeomorph.refl _
  let R := reparamUpperHalf_5d H4 φinv
  have hR_tube (k : κ) (θ : unitSphere 3) (w : Metric.closedBall (0:Euc 2) 2) :
      R.hiTube k (θ,w) = Tnew k (φinv k θ,w) := by
    change H4.hiTube k (φinv k θ,w) = _
    exact congrFun (congrFun h4Tube k) (φinv k θ,w)
  have hR_a : ∀ (θ : unitSphere 3) (w : Metric.closedBall (0:Euc 2) 2), R.hiTube a (θ,w) = att_a'.framing
      (θ,disk2OfScale (cT' a) (hcT' a haS).1 (hcT' a haS).2 w) := by
    intro θ w
    have ha : φinv a = Homeomorph.refl _ := if_neg hab
    refine (hR_tube a θ w).trans ?_
    rw [ha]
    change Tnew a (θ,w) = _
    refine (hTnew_a θ w).trans ?_
    apply congrArg (fun p : SphereS2 × ClosedD2 => att_a'.framing p)
    exact Prod.ext rfl (Subtype.ext (by change (1/2 : ℝ) • w.1 = cT' a • w.1; rw [hcTa]))
  have hR_other : ∀ k (hk : k ∈ insert b K_other) (θ : unitSphere 3) (w : Metric.closedBall (0:Euc 2) 2),
      R.hiTube k (θ,w) = (att k (Finset.mem_insert_of_mem hk)).framing
        (θ,disk2OfScale (cT' k) (hcT' k (Finset.mem_insert_of_mem hk)).1 (hcT' k (Finset.mem_insert_of_mem hk)).2 w) := by
    intro k hk θ w
    have hka : k ≠ a := by
      rcases Finset.mem_insert.mp hk with rfl | hO
      · exact hab.symm
      · exact fun he => ha_other (he ▸ hO)
    refine (hR_tube k θ w).trans ?_
    rw [hTnew_not_a k hka]
    by_cases hkb : k=b
    · subst k
      have he : φinv b = φ_b.symm := if_pos rfl
      rw [he]
      refine (hTube3b (φ_b.symm θ) w).trans ?_
      refine (hb2_frame (φ_b.symm θ) _).trans ?_
      apply congrArg (fun q : SphereS2 × ClosedD2 => (att b hbS).framing q)
      refine Prod.ext (φ_b.apply_symm_apply θ) (Subtype.ext ?_)
      change (2*cT b) • (cB • w.1) = cT' b • w.1
      rw [smul_smul,hcTb]
    · have hkO := (Finset.mem_insert.mp hk).resolve_left hkb
      have he : φinv k = Homeomorph.refl _ := if_neg hkb
      rw [he]
      change H3.hiTube k (θ,w) = _
      refine (hTube3other k hkO θ w).trans ?_
      apply congrArg (fun q : SphereS2 × ClosedD2 => (att k (Finset.mem_insert_of_mem hk)).framing q)
      exact Prod.ext rfl (Subtype.ext (by
        change (ρ k*cT k) • w.1 = cT' k • w.1
        rw [hcTo k hkO]))
  have hInact : ∀ k, k ∉ S → R.hiTube k = H.hiTube k ∧ R.hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, ((R.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := by
    intro k hk
    have hka : k ≠ a := fun he => hk (he ▸ haS)
    have hkb : k ≠ b := fun he => hk (he ▸ hbS)
    have he : φinv k = Homeomorph.refl _ := if_neg hkb
    have hc := reparamUpperHalf_5d_H3_eq_local H4 φinv k he
    have hh := h4chart k hk
    refine ⟨?_,hc.1.trans hh.1, fun q => (hc.2 q).trans (hh.2 q)⟩
    funext q
    rcases q with ⟨θ,w⟩
    refine (hR_tube k θ w).trans ?_
    rw [he,hTnew_not_a k hka,hTube3inact k hk]
    rfl
  have hBelt : ∀ k, k ∉ S → R.hiBelt3 k = H.hiBelt3 k := by
    intro k hk
    funext q
    let m₁ := H.hiBelt3 k q
    have hm : (H.hi.collarHiHomeo.symm (m₁,0)).1 ∈ H.hi.H3 k := by
      change (H.hi.collarHiHomeo.symm (H.hiBelt3 k q,0)).1 ∈ H.hi.H3 k
      rw [H.hiBelt3_collar]
      exact ((H.hi.h3Chart k).symm _).2
    have hout : ∀ j ∈ S, (H.hi.collarHiHomeo.symm (m₁,0)).1 ∉ H.hi.H3 j := by
      intro j hj hmem
      exact Set.disjoint_left.mp (H.hi.disjoint_H3 (fun he : k=j => hk (he.symm ▸ hj))) hm hmem
    have hbotout : ∀ m ∈ U_blk, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁,0)).1 := by
      intro m hm' he
      have heq := he.trans (H.hiBelt3_collar k q)
      obtain ⟨ha, hAeq⟩ := H.hi_inter_bot_H3 k m _ heq
      rw [H.hiAtt_eq_hiTube] at hAeq
      exact Set.disjoint_left.mp (hU_disj k hk) hm' ⟨_,hAeq.symm⟩
    have hcol : (R.hi.collarHiHomeo.symm (m₁,0)).1 =
        (H.hi.collarHiHomeo.symm (m₁,0)).1 := (h4outside m₁ hout hbotout).1 0
    have he : (R.hi.collarHiHomeo.symm (R.hiBelt3 k q,0)).1 =
        (R.hi.collarHiHomeo.symm (m₁,0)).1 := by
      rw [R.hiBelt3_collar,(hInact k hk).2.2,hcol]
      exact (H.hiBelt3_collar k q).symm
    exact congrArg Prod.fst (R.hi.collarHiHomeo.symm.injective (Subtype.ext he))
  have hRange : ∀ k ∈ S, Set.range (R.hiTube k) ⊆ U_blk := by
    intro k hk
    rintro _ ⟨⟨θ,w⟩,rfl⟩
    by_cases hka : k=a
    · subst k
      exact hTnew_U ⟨(φinv a θ,w),(hR_tube a θ w).symm⟩
    · have hk' := (Finset.mem_insert.mp hk).resolve_left hka
      have hle : cT' k ≤ cT k := by
        by_cases hkb : k=b
        · subst k
          rw [hcTb]
          have hh := mul_le_mul_of_nonneg_right (show 2*cB ≤ 1 by linarith [hcB4]) (hcT_pos b hbS).le
          linarith only [hh]
        · have hkO := (Finset.mem_insert.mp hk').resolve_left hkb
          rw [hcTo k hkO]
          exact mul_le_of_le_one_left (hcT_pos k hk).le ((hρ_le k).trans (by norm_num))
      let w' : Metric.closedBall (0:Euc 2) 2 := ⟨(cT' k/cT k) • w.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (hcT' k hk).1 (hcT_pos k hk))]
        have hh : cT' k/cT k ≤ 1 := (div_le_one (hcT_pos k hk)).mpr hle
        exact (mul_le_of_le_one_left (norm_nonneg _) hh).trans (mem_closedBall_zero_iff.mp w.2))⟩
      apply hU_contains k hk
      refine ⟨(θ,w'),?_⟩
      refine (hatt_tube k hk θ w').trans ?_
      refine Eq.trans ?_ (hR_other k hk' θ w).symm
      apply congrArg (fun p : SphereS2 × ClosedD2 => (att k hk).framing p)
      exact Prod.ext rfl (Subtype.ext (by
        change cT k • ((cT' k/cT k) • w.1) = cT' k • w.1
        rw [smul_smul]
        congr 1
        field_simp [(hcT_pos k hk).ne']))
  exact ⟨R,att_a',cT',hcT',h4bot,h4r0,hBelt,hInact,h4hi,h4outside,
    hatt_a'_inj,hatt_a'_reg,hRange,hR_a,hR_other,halg⟩

#print axioms exists_step2_neckSlideFinalAssembly5D
end Poincare4DModern.Outer
