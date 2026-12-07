import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_26_EquatorSlideCollarPrep4D

/-! Exact correspondence of central double points after a radial seam slide. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M}

theorem cdxS1_cap_orderedDP_finite {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite) :
    (orderedDPSet4D (discCoreMap4D C.disc)).Finite := by
  refine (hfin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1,p.2.1))).subset ?_
  rintro ⟨u,v⟩ ⟨hu,hv,huv,hEq⟩
  refine ⟨(⟨u,hu⟩,⟨v,hv⟩),⟨fun h => huv (congrArg Subtype.val h),?_⟩,rfl⟩
  rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]
  exact hEq

theorem cdxS1_core_orderedDP_of_subtype {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (hfin : (orderedDPSet4D (discCoreMap4D C.disc)).Finite) :
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite := by
  refine (hfin.preimage (f := fun p : ClosedD2 × ClosedD2 => (p.1.1,p.2.1))
    (fun p _ q _ he => Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he)))).subset ?_
  rintro ⟨u,v⟩ ⟨hne,he⟩
  exact ⟨u.2,v.2,fun h => hne (Subtype.ext h),by rwa [discCoreMap4D_eq_core,discCoreMap4D_eq_core]⟩

/-- A gluing which is exact on the small central disk and has no double
points elsewhere preserves the full signed intersection packet. -/
theorem cdxS1_scaled_central_intersections
    (orient : SmoothOrientation4D M) {b₁ b₂ : FramedDiskBoundary M K}
    (C : SmoothCap4D b₁) (E : SmoothCap4D b₂) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hlocal : ∀ u : Euc2, ‖u‖ < s / 2 →
      discCoreMap4D E.disc =ᶠ[𝓝 u] fun w : Euc2 => discCoreMap4D C.disc (s⁻¹ • w))
    (hCdp : ∀ p ∈ orderedDPSet4D (discCoreMap4D C.disc), ‖p.1‖ < 1 / 2 ∧ ‖p.2‖ < 1 / 2)
    (hEdp : ∀ p ∈ orderedDPSet4D (discCoreMap4D E.disc), ‖p.1‖ < s / 2 ∧ ‖p.2‖ < s / 2)
    (hCsign : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0)
    (hCfin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hCnt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C.disc.core x = C.disc.core y →
      C.disc.core x ≠ C.disc.core z) :
    (∀ x y : ClosedD2, x ≠ y → E.disc.core x = E.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D E.disc) (discCoreMap4D E.disc) x.1 y.1 ≠ 0) ∧
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ E.disc.core p.1 = E.disc.core p.2}.Finite ∧
    (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → E.disc.core x = E.disc.core y →
      E.disc.core x ≠ E.disc.core z) ∧
    discSelfInterSignSum orient E.disc = discSelfInterSignSum orient C.disc := by
  classical
  let A := orderedDPSet4D (discCoreMap4D E.disc)
  let B := orderedDPSet4D (discCoreMap4D C.disc)
  have hpoint (u : Euc2) (hu : ‖u‖ < s / 2) :=
    (hlocal u hu).self_of_nhds
  have hsc {u : Euc2} (hu : ‖u‖ < s / 2) : ‖s⁻¹ • u‖ < 1 / 2 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_lt_iff₀ hs]
    linarith
  have hsm {u : Euc2} (hu : ‖u‖ < 1 / 2) : ‖s • u‖ < s / 2 := by
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    nlinarith
  have hF (p : A) : (s⁻¹ • p.1.1,s⁻¹ • p.1.2) ∈ B := by
    obtain ⟨hu,hv⟩ := hEdp p.1 p.2
    refine ⟨mem_closedBall_zero_iff.mpr ((hsc hu).le.trans (by norm_num)),
      mem_closedBall_zero_iff.mpr ((hsc hv).le.trans (by norm_num)),
      fun h => p.2.2.2.1 (smul_right_injective Euc2 (inv_ne_zero hs.ne') h),?_⟩
    exact (hpoint _ hu).symm.trans (p.2.2.2.2.trans (hpoint _ hv))
  have hG (p : B) : (s • p.1.1,s • p.1.2) ∈ A := by
    obtain ⟨hu,hv⟩ := hCdp p.1 p.2
    refine ⟨mem_closedBall_zero_iff.mpr ((hsm hu).le.trans (by linarith)),
      mem_closedBall_zero_iff.mpr ((hsm hv).le.trans (by linarith)),
      fun h => p.2.2.2.1 (smul_right_injective Euc2 hs.ne' h),?_⟩
    rw [hpoint _ (hsm hu),hpoint _ (hsm hv)]
    simpa only [smul_smul,inv_mul_cancel₀ hs.ne',one_smul] using p.2.2.2.2
  let e : A ≃ B := {
    toFun := fun p => ⟨_,hF p⟩
    invFun := fun p => ⟨_,hG p⟩
    left_inv := fun p => Subtype.ext (Prod.ext (by simp [smul_smul,mul_inv_cancel₀ hs.ne'])
      (by simp [smul_smul,mul_inv_cancel₀ hs.ne']))
    right_inv := fun p => Subtype.ext (Prod.ext (by simp [smul_smul,inv_mul_cancel₀ hs.ne'])
      (by simp [smul_smul,inv_mul_cancel₀ hs.ne'])) }
  have hBfin : B.Finite := cdxS1_cap_orderedDP_finite C hCfin
  have hAfin : A.Finite := by
    let : Finite B := hBfin.to_subtype
    let : Finite A := Finite.of_injective e e.injective
    exact Set.toFinite A
  have hdiff (u : Euc2) : DifferentiableAt ℝ
      (chartAt Euc4 (discCoreMap4D C.disc u) ∘ discCoreMap4D C.disc) u := by
    have hcd : ContMDiffAt (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (discCoreMap4D C.disc) u :=
      C.disc.contMDiff_extMap.contMDiffAt.comp u
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
        (mem_chart_source Euc4 _))).comp u hcd)).differentiableAt (by simp)
  have hsg (p : A) :
      manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) (e p).1.1 (e p).1.2 =
      manifoldTransverseSign4D orient (discCoreMap4D E.disc) (discCoreMap4D E.disc) p.1.1 p.1.2 := by
    obtain ⟨hu,hv⟩ := hEdp p.1 p.2
    have hEq := (hF p).2.2.2
    have hdet (u : Euc2) := det_fderiv_smul_pos (inv_ne_zero hs.ne') u
    have hds (u : Euc2) : DifferentiableAt ℝ (fun w : Euc2 => s⁻¹ • w) u :=
      ((hasFDerivAt_id u).const_smul s⁻¹).differentiableAt
    rw [manifoldTransverseSign4D_congr_nhds orient (hlocal _ hu) (hlocal _ hv)]
    change _ = manifoldTransverseSign4D orient (discCoreMap4D C.disc ∘ fun w : Euc2 => s⁻¹ • w)
      (discCoreMap4D C.disc ∘ fun w : Euc2 => s⁻¹ • w) p.1.1 p.1.2
    rw [manifoldTransverseSign4D_comp_diffeo_left orient (hdiff _) (hds _) (hdet _).ne',
      ite_eq_left (hdet _),one_mul,
      manifoldTransverseSign4D_comp_diffeo_right orient
        (by rw [hEq]; exact hdiff _) (hds _) (hdet _).ne',ite_eq_left (hdet _),one_mul]
    rfl
  have hCoreDP (u v : ClosedD2) (hne : u ≠ v) (he : E.disc.core u = E.disc.core v) :
      (u.1,v.1) ∈ A := ⟨u.2,v.2,fun h => hne (Subtype.ext h),
        by rwa [discCoreMap4D_eq_core,discCoreMap4D_eq_core]⟩
  refine ⟨?_,cdxS1_core_orderedDP_of_subtype E hAfin,?_,
    discSelfInterSignSum_eq_of_equiv orient hAfin hBfin e hsg⟩
  · intro x y hn he
    let p : A := ⟨(x.1,y.1),hCoreDP x y hn he⟩
    rw [← hsg p]
    let q := e p
    exact hCsign ⟨q.1.1,q.2.1⟩ ⟨q.1.2,q.2.2.1⟩
      (fun h => q.2.2.2.1 (congrArg Subtype.val h))
      (by rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core]; exact q.2.2.2.2)
  · intro x y z hxy hxz hyz hEq hEq'
    let p : A := ⟨(x.1,y.1),hCoreDP x y hxy hEq⟩
    let q : A := ⟨(x.1,z.1),hCoreDP x z hxz hEq'⟩
    let x' : ClosedD2 := ⟨s⁻¹ • x.1,(hF p).1⟩
    let y' : ClosedD2 := ⟨s⁻¹ • y.1,(hF p).2.1⟩
    let z' : ClosedD2 := ⟨s⁻¹ • z.1,(hF q).2.1⟩
    have hne (u v : ClosedD2) (hn : u ≠ v) : s⁻¹ • u.1 ≠ s⁻¹ • v.1 :=
      fun h => hn (Subtype.ext (smul_right_injective Euc2 (inv_ne_zero hs.ne') h))
    exact hCnt x' y' z' (fun h => hne x y hxy (congrArg Subtype.val h))
      (fun h => hne x z hxz (congrArg Subtype.val h)) (fun h => hne y z hyz (congrArg Subtype.val h))
      (by rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core]; exact (hF p).2.2.2)
      (by rw [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core]; exact (hF q).2.2.2)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_scaled_central_intersections
