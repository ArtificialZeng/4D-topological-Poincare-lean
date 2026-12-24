import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70B_NativeMultiKink4D
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_AsymTools4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18CapArcCorePushDown4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Active-package reproduction of the existing balanced-kink local
insertion proof. Only the pure Euclidean kink model is imported from the
native lane; no unavailable tower layer is used. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff BigOperators
open Poincare4DModern.DiffTop

private def cdxUltra25_toComplex (x y : ℝ) : ℂ := ⟨x,y⟩

/-- Exact isometric `ℝ`-linear equivalence `ℂ ≃L[ℝ] Euc2` (`z ↦ (z.re, z.im)`). -/
private def complexToEuc2CLE_A8 : ℂ ≃L[ℝ] Euc2 where
  toFun z := mkEuc2 z.re z.im
  invFun u := cdxUltra25_toComplex (u 0) (u 1)
  left_inv z := by
    apply Complex.ext <;> simp [cdxUltra25_toComplex, mkEuc2]
  right_inv u := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [cdxUltra25_toComplex, mkEuc2]
  map_add' z w := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
  map_smul' r z := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mkEuc2]
  continuous_toFun := by
    have h : Continuous (fun z : ℂ => ![z.re, z.im]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact Complex.continuous_re
      · exact Complex.continuous_im
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h
  continuous_invFun := by
    have heq : (fun u : Euc2 => cdxUltra25_toComplex (u 0) (u 1)) =
        fun u : Euc2 => (u 0 : ℂ) + (u 1 : ℂ) * Complex.I :=
      funext fun u => by apply Complex.ext <;> simp [cdxUltra25_toComplex]
    rw [heq]
    exact (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).add
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).mul
        continuous_const)

@[simp] private lemma complexToEuc2CLE_A8_norm (z : ℂ) : ‖complexToEuc2CLE_A8 z‖ = ‖z‖ := by
  have hsq : ‖complexToEuc2CLE_A8 z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Fin.sum_univ_two, complexToEuc2CLE_A8, mkEuc2, sq]
  nlinarith [norm_nonneg (complexToEuc2CLE_A8 z), norm_nonneg z]

@[simp] private lemma complexToEuc2CLE_A8_symm_norm (u : Euc2) : ‖complexToEuc2CLE_A8.symm u‖ = ‖u‖ := by
  have h := complexToEuc2CLE_A8_norm (complexToEuc2CLE_A8.symm u)
  simpa using h.symm

private lemma complexToEuc2CLE_A8_one : complexToEuc2CLE_A8 1 = euc2BasisFun 0 := by
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [complexToEuc2CLE_A8, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]

private lemma complexToEuc2CLE_A8_I : complexToEuc2CLE_A8 Complex.I = euc2BasisFun 1 := by
  apply PiLp.ext; intro i; fin_cases i <;>
    simp [complexToEuc2CLE_A8, mkEuc2, euc2BasisFun, EuclideanSpace.basisFun_apply]

private lemma complexToEuc2CLE_A8_symm_basis0 : complexToEuc2CLE_A8.symm (euc2BasisFun 0) = 1 := by
  rw [← complexToEuc2CLE_A8_one, complexToEuc2CLE_A8.symm_apply_apply]

private lemma complexToEuc2CLE_A8_symm_basis1 : complexToEuc2CLE_A8.symm (euc2BasisFun 1) = Complex.I := by
  rw [← complexToEuc2CLE_A8_I, complexToEuc2CLE_A8.symm_apply_apply]

/-- Exact isometric `ℝ`-linear equivalence `ℂ × ℂ ≃L[ℝ] Euc4`. -/
private def complexTwoToEuc4CLE_A8 : (ℂ × ℂ) ≃L[ℝ] Euc4 :=
  (complexToEuc2CLE_A8.prodCongr complexToEuc2CLE_A8).trans euc2ProdToEuc4CLE_A8

@[simp] private lemma complexTwoToEuc4CLE_A8_apply (p : (ℂ × ℂ)) :
    complexTwoToEuc4CLE_A8 p = euc2ProdToEuc4 (complexToEuc2CLE_A8 p.1, complexToEuc2CLE_A8 p.2) := rfl

@[simp] private lemma complexTwoToEuc4CLE_A8_symm_apply (x : Euc4) :
    complexTwoToEuc4CLE_A8.symm x =
      (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).1, complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).2) := rfl

@[simp] private lemma complexTwoToEuc4CLE_A8_symm_prod (u w : Euc2) :
    complexTwoToEuc4CLE_A8.symm (euc2ProdToEuc4 (u, w)) =
      (complexToEuc2CLE_A8.symm u, complexToEuc2CLE_A8.symm w) := by
  simp [complexTwoToEuc4CLE_A8_symm_apply]

/-! ## Section 2 — `multiKinkCore` Euclidean Double-Point Signs and Moved Model -/

/-- Exact 4×4 transverse determinant of `multiKinkCore σ` in `Euc4` coordinates at the `i`-th double
point equals `if σ i then 1 else -1`. -/
private lemma det_transverseDiffMap_multiKinkCore_euc {k : ℕ} (σ : Fin k → Bool) (i : Fin k) :
    let c_euc : Euc2 → Euc4 := fun u =>
      complexTwoToEuc4CLE_A8 (CdxUltra25NativeKink.multiKinkCore σ (complexToEuc2CLE_A8.symm u))
    let u₁ : Euc2 := complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP k i true)
    let u₂ : Euc2 := complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP k i false)
    LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc u₁ u₂).toLinearMap =
      if σ i then (1 : ℝ) else -1 := by
  intro c_euc u₁ u₂
  have hfd_c : ∀ u : Euc2, fderiv ℝ c_euc u =
      complexTwoToEuc4CLE_A8.toContinuousLinearMap.comp
        ((fderiv ℝ (CdxUltra25NativeKink.multiKinkCore σ) (complexToEuc2CLE_A8.symm u)).comp
          complexToEuc2CLE_A8.symm.toContinuousLinearMap) := by
    intro u
    have hc_diff : DifferentiableAt ℝ (CdxUltra25NativeKink.multiKinkCore σ) (complexToEuc2CLE_A8.symm u) :=
      ((CdxUltra25NativeKink.contDiff_multiKinkCore σ).differentiable (by simp)) _
    have h1 := complexTwoToEuc4CLE_A8.hasFDerivAt.comp u
      (hc_diff.hasFDerivAt.comp u complexToEuc2CLE_A8.symm.hasFDerivAt)
    exact h1.fderiv
  obtain ⟨hd1, hd2, hd3, hd4⟩ := CdxUltra25NativeKink.fderiv_multiKinkCore_DP σ i
  let s : ℝ := if σ i then 1 else -1
  let L := transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc u₁ u₂
  let b4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hprojL : ∀ u v : Euc2, projLeft (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (u, v)) = u := fun u v => by
    apply PiLp.ext; intro j; fin_cases j <;> rfl
  have hprojR : ∀ u v : Euc2, projRight (show 2 + 2 = 4 by norm_num) (euc2ProdToEuc4 (u, v)) = v := fun u v => by
    apply PiLp.ext; intro j; fin_cases j <;> rfl
  have hb0 : b4 0 = euc2ProdToEuc4 (euc2BasisFun 0, 0) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hb1 : b4 1 = euc2ProdToEuc4 (euc2BasisFun 1, 0) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hb2 : b4 2 = euc2ProdToEuc4 (0, euc2BasisFun 0) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hb3 : b4 3 = euc2ProdToEuc4 (0, euc2BasisFun 1) := by
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [b4, euc2BasisFun, euc2ProdToEuc4, mkEuc4, EuclideanSpace.basisFun_apply]
  have hcol0 : L (b4 0) = mkEuc4 1 0 0 (s / 2) := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 0)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 0)) = _
    rw [hb0, hprojL, hprojR, map_zero, add_zero, hfd_c u₁]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis0, u₁, ContinuousLinearEquiv.symm_apply_apply, hd1]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, cdxUltra25_toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2, s]
  have hcol1 : L (b4 1) = mkEuc4 0 1 (-1 / 2) 0 := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 1)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 1)) = _
    rw [hb1, hprojL, hprojR, map_zero, add_zero, hfd_c u₁]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis1, u₁, ContinuousLinearEquiv.symm_apply_apply, hd2]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, cdxUltra25_toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2]
  have hcol2 : L (b4 2) = mkEuc4 1 0 0 (-s / 2) := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 2)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 2)) = _
    rw [hb2, hprojL, hprojR, map_zero, zero_add, hfd_c u₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis0, u₂, ContinuousLinearEquiv.symm_apply_apply, hd3]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, cdxUltra25_toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2, s]
  have hcol3 : L (b4 3) = mkEuc4 0 1 (1 / 2) 0 := by
    change fderiv ℝ c_euc u₁ (projLeft (show 2 + 2 = 4 by norm_num) (b4 3)) +
      fderiv ℝ c_euc u₂ (projRight (show 2 + 2 = 4 by norm_num) (b4 3)) = _
    rw [hb3, hprojL, hprojR, map_zero, zero_add, hfd_c u₂]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      complexToEuc2CLE_A8_symm_basis1, u₂, ContinuousLinearEquiv.symm_apply_apply, hd4]
    apply PiLp.ext; intro j; fin_cases j <;>
      simp [complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8, cdxUltra25_toComplex,
        euc2ProdToEuc4, mkEuc4, mkEuc2]
  change LinearMap.det L.toLinearMap = s
  rw [← LinearMap.det_toMatrix b4, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hM : ∀ i j : Fin 4, LinearMap.toMatrix b4 b4 L.toLinearMap i j = (L (b4 j)) i := fun i j => by
    simp [LinearMap.toMatrix_apply, b4, EuclideanSpace.basisFun_repr]
  have hF : (Fin.succ (0 : Fin 3) = (1 : Fin 4)) ∧ (Fin.succ (1 : Fin 3) = (2 : Fin 4)) ∧
      (Fin.succ (2 : Fin 3) = (3 : Fin 4)) ∧
      (Fin.castSucc (0 : Fin 3) = (0 : Fin 4)) ∧ (Fin.castSucc (1 : Fin 3) = (1 : Fin 4)) ∧
      (Fin.castSucc (2 : Fin 3) = (2 : Fin 4)) := by decide
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, Fin.lt_def,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_irrefl, Nat.zero_lt_one, Nat.one_lt_two,
    show (0 : ℕ) < 2 by decide, show ¬(1 < 0) by decide, show ¬(2 < 0) by decide,
    show ¬(2 < 1) by decide, ↓reduceIte,
    hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2]
  simp only [hM, hcol0, hcol1, hcol2, hcol3, mkEuc4, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  ring


/-- `orient.chartSign e` is constant on any preconnected subset `S ⊆ e.source`. -/
private lemma extSphere_chartSign_const_of_isPreconnected
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {S : Set M} (hS_conn : IsPreconnected S) (hS_sub : S ⊆ e.source)
    {p q : M} (hp : p ∈ S) (hq : q ∈ S) :
    orient.chartSign e p = orient.chartSign e q := by
  let U1 : Set M := {x ∈ e.source | orient.chartSign e x = orient.chartSign e p}
  let U2 : Set M := {x ∈ e.source | orient.chartSign e x ≠ orient.chartSign e p}
  have hU1_open : IsOpen U1 := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [e.open_source.mem_nhds hx.1, orient.chartSign_locallyConstant e he x hx.1] with y hy1 hy2
    exact ⟨hy1, hy2.trans hx.2⟩
  have hU2_open : IsOpen U2 := by
    rw [isOpen_iff_mem_nhds]; intro x hx
    filter_upwards [e.open_source.mem_nhds hx.1, orient.chartSign_locallyConstant e he x hx.1] with y hy1 hy2
    exact ⟨hy1, fun h => hx.2 (hy2.symm.trans h)⟩
  have hsub : S ⊆ U1 ∪ U2 := fun x hx => by
    by_cases h : orient.chartSign e x = orient.chartSign e p
    · exact Or.inl ⟨hS_sub hx, h⟩
    · exact Or.inr ⟨hS_sub hx, h⟩
  have hnot_u2 : ¬ (S ∩ U2).Nonempty := by
    intro hne
    have h1 : (S ∩ U1).Nonempty := ⟨p, hp, hS_sub hp, rfl⟩
    obtain ⟨x, _, hx1, hx2⟩ := hS_conn U1 U2 hU1_open hU2_open hsub h1 hne
    exact hx2.2 hx1.2
  by_contra hne
  exact hnot_u2 ⟨q, hq, hS_sub hq, Ne.symm hne⟩


private lemma sum_toFinset_eq_fintype_sum {α : Type*} {S : Set α} (hfin : S.Finite) (f : α → ℤ) :
    letI : Fintype S := hfin.fintype
    ∑ x ∈ hfin.toFinset, f x = ∑ x : S, f x.1 := by
  let _ : Fintype S := hfin.fintype
  refine Finset.sum_bij (fun x hx => (⟨x, (hfin.mem_toFinset).mp hx⟩ : S))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun y _ => ⟨y.1, (hfin.mem_toFinset).mpr y.2, rfl⟩)
    (fun _ _ => rfl)


section Balanced2Kink

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma smoothCap_core_dp_open {K : Set M} {b : FramedDiskBoundary M K} (D : SmoothCap4D b)
    {x y : ClosedD2} (hne : x ≠ y) (heq : D.disc.core x = D.disc.core y) :
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
  suffices h : ∀ a c : ClosedD2, a ≠ c → D.disc.core a = D.disc.core c → (a : Euc 2) ∈ OpenD2 from
    ⟨h x y hne heq, h y x hne.symm heq.symm⟩
  intro a c hne' heq'
  rw [mem_ball_zero_iff]
  by_contra hge
  have ha : ‖(a : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
  exact hne' (Subtype.ext (D.zeroSheetPush_boundary_unique ha c.2
    ((D.zeroSheetPush_eq_core a).trans (heq'.trans (D.zeroSheetPush_eq_core c).symm))).symm)

private lemma smoothCap_core_eq_discCoreMap4D {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b) (x : ClosedD2) : D.core x = discCoreMap4D D x.1 :=
  (D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm


private def altBdy2KinkSign : Fin 2 → Bool := ![true, false]

private lemma altBdy2KinkSign_sum : CdxUltra25NativeKink.boolSignSum altBdy2KinkSign = 0 := by
  simp [CdxUltra25NativeKink.boolSignSum, altBdy2KinkSign, Fin.sum_univ_two]

private def altBdy2KinkBase : Euc4 → Euc4 := fun x =>
  complexTwoToEuc4CLE_A8 (CdxUltra25NativeKink.multiKinkFramed altBdy2KinkSign (complexTwoToEuc4CLE_A8.symm x))

private lemma contDiff_altBdy2KinkBase : ContDiff ℝ ∞ altBdy2KinkBase :=
  complexTwoToEuc4CLE_A8.contDiff.comp
    ((CdxUltra25NativeKink.contDiff_multiKinkFramed altBdy2KinkSign).comp complexTwoToEuc4CLE_A8.symm.contDiff)

private lemma altBdy2KinkBase_outer {x : Euc4} (hx : (7 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod x).1‖) :
    altBdy2KinkBase x = x := by
  dsimp only [altBdy2KinkBase]
  have h1 : complexTwoToEuc4CLE_A8.symm x =
      (complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).1, complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).2) := by
    conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod x]
    exact complexTwoToEuc4CLE_A8_symm_prod _ _
  rw [h1]
  have hge : (7 / 8 : ℝ) ≤ ‖complexToEuc2CLE_A8.symm (euc4ToEuc2Prod x).1‖ := by
    simpa [complexToEuc2CLE_A8_symm_norm] using hx
  rw [show altBdy2KinkSign = ![true,false] from rfl,
    CdxUltra25NativeKink.balancedMultiKinkFramed_outer hge, complexTwoToEuc4CLE_A8_apply,
    complexToEuc2CLE_A8.apply_symm_apply, complexToEuc2CLE_A8.apply_symm_apply,
    euc2ProdToEuc4_euc4ToEuc2Prod]

private lemma exists_altBdy2Kink_tube_and_bound :
    ∃ (ε_nv M_k : ℝ), 0 < ε_nv ∧ ε_nv ≤ 1 ∧ 1 ≤ M_k ∧
      (∀ u ∈ ClosedD2, ∀ w ∈ Metric.closedBall (0 : Euc 2) ε_nv,
        Function.Bijective (fderiv ℝ altBdy2KinkBase (euc2ProdToEuc4 (u, w))) ∧
        ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1‖ ≤ M_k ∧
        ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2‖ ≤ M_k) := by
  have hF₀_bij0 : ∀ u ∈ ClosedD2, Function.Bijective (fderiv ℝ altBdy2KinkBase (euc2ProdToEuc4 (u, 0))) := by
    intro u _
    have hcomp := complexTwoToEuc4CLE_A8.hasFDerivAt.comp (euc2ProdToEuc4 (u, 0))
      (((CdxUltra25NativeKink.contDiff_multiKinkFramed altBdy2KinkSign).differentiable (by simp) _).hasFDerivAt.comp
        (euc2ProdToEuc4 (u, 0)) complexTwoToEuc4CLE_A8.symm.hasFDerivAt)
    change Function.Bijective (fderiv ℝ (⇑complexTwoToEuc4CLE_A8 ∘ CdxUltra25NativeKink.multiKinkFramed altBdy2KinkSign ∘
      ⇑complexTwoToEuc4CLE_A8.symm) (euc2ProdToEuc4 (u, 0)))
    rw [hcomp.fderiv, complexTwoToEuc4CLE_A8_symm_prod, map_zero]
    exact complexTwoToEuc4CLE_A8.bijective.comp
      ((CdxUltra25NativeKink.multiKinkFramed_fderiv_bijective altBdy2KinkSign _).comp complexTwoToEuc4CLE_A8.symm.bijective)
  have hdet_cont : Continuous (fun x : Euc4 => LinearMap.det (fderiv ℝ altBdy2KinkBase x).toLinearMap) :=
    continuous_det_euc4_clm_A8.comp (contDiff_altBdy2KinkBase.continuous_fderiv (by simp))
  let U_nz : Set Euc4 := {x : Euc4 | LinearMap.det (fderiv ℝ altBdy2KinkBase x).toLinearMap ≠ 0}
  have hU_open : IsOpen U_nz := isOpen_ne.preimage hdet_cont
  let K0 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc 2)})
  have hK0_comp : IsCompact K0 :=
    ((isCompact_closedBall (0 : Euc 2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hK0_sub : K0 ⊆ U_nz := by
    rintro _ ⟨⟨u, _⟩, ⟨hu, rfl⟩, rfl⟩
    exact (bijective_iff_det_ne_zero_A8 _).mp (hF₀_bij0 u hu)
  obtain ⟨ρ, hρ, hthick⟩ := hK0_comp.exists_thickening_subset_open hU_open hK0_sub
  let ε_nv : ℝ := min (ρ / 2) 1
  have hε_pos : 0 < ε_nv := lt_min (half_pos hρ) zero_lt_one
  have hε_le1 : ε_nv ≤ 1 := min_le_right _ _
  let K_box : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ Metric.closedBall (0 : Euc 2) ε_nv)
  have hKbox_cpt : IsCompact K_box :=
    ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) ε_nv)).image
      euc2ProdToEuc4CLM.continuous
  obtain ⟨C, hC⟩ := hKbox_cpt.exists_bound_of_continuousOn contDiff_altBdy2KinkBase.continuous.continuousOn
  refine ⟨ε_nv, max 1 C, hε_pos, hε_le1, le_max_left _ _, fun u hu w hw => ?_⟩
  have hbij : Function.Bijective (fderiv ℝ altBdy2KinkBase (euc2ProdToEuc4 (u, w))) := by
    apply (bijective_iff_det_ne_zero_A8 _).mpr
    apply hthick
    rw [Metric.mem_thickening_iff]
    refine ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨hu, rfl⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (u, w) - euc2ProdToEuc4 (u, 0) = euc2ProdToEuc4 (0, w) := by
      apply PiLp.ext; intro j; fin_cases j <;> simp [euc2ProdToEuc4, mkEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
    have hnw : ‖euc2ProdToEuc4 ((0 : Euc 2), w)‖ = ‖w‖ := by
      nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), w)), norm_nonneg w]
    rw [hnw]
    have hw_le : ‖w‖ ≤ ε_nv := mem_closedBall_zero_iff.mp hw
    have hε_le : ε_nv ≤ ρ / 2 := min_le_left _ _
    linarith
  have hnorm_le : ‖altBdy2KinkBase (euc2ProdToEuc4 (u, w))‖ ≤ C :=
    hC _ ⟨(u, w), ⟨hu, hw⟩, rfl⟩
  have hsq_split : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 = ‖z‖ ^ 2 := fun z => by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod]; ring
  have h1 : ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1‖ ≤ ‖altBdy2KinkBase (euc2ProdToEuc4 (u, w))‖ := by
    have hsq := hsq_split (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))
    nlinarith [norm_nonneg (euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1,
      norm_nonneg (altBdy2KinkBase (euc2ProdToEuc4 (u, w))),
      sq_nonneg ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2‖]
  have h2 : ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2‖ ≤ ‖altBdy2KinkBase (euc2ProdToEuc4 (u, w))‖ := by
    have hsq := hsq_split (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))
    nlinarith [norm_nonneg (euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).2,
      norm_nonneg (altBdy2KinkBase (euc2ProdToEuc4 (u, w))),
      sq_nonneg ‖(euc4ToEuc2Prod (altBdy2KinkBase (euc2ProdToEuc4 (u, w)))).1‖]
  exact ⟨hbij, h1.trans (hnorm_le.trans (le_max_right _ _)), h2.trans (hnorm_le.trans (le_max_right _ _))⟩

set_option maxHeartbeats 1600000 in
/-- **Fixed-Boundary Balanced 2-Kink Insertion (`exists_cap_insert_balanced_2kink_4d`)**:
Inserts one `+1` kink and one `-1` kink (`σ = ![true, false]`, `boolSignSum σ = 0`) inside an
arbitrarily small ball `B(u₀, 2 * ρ) ⊂ OpenD2` around any interior DP-free point `u₀` avoiding a
closed set `Z_avoid`:
- **Exact same boundary `b`** and identical framing outside `B(u₀, 2 * ρ)` (preserving any collar),
- **Stays 100% inside `range D.disc.framing` and `D.open`**,
- New points in `B(u₀, 2 * ρ)` avoid `Z_avoid`,
- Preserves `cap_sign`, `cap_finite`, `cap_no_triple`, AND `discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc`,
- **Guarantees `∃ x y : ClosedD2, x ≠ y ∧ D'.disc.core x = D'.disc.core y`**! -/
theorem cdxUltra25_exists_cap_insert_balanced_2kink_4d
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (D : SmoothCap4D b)
    (hD_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hD_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D.disc.core x = D.disc.core y → D.disc.core x ≠ D.disc.core z)
    {u₀ : Euc 2} (hu₀_open : u₀ ∈ OpenD2)
    (hu₀_nodp : ∀ v : ClosedD2, (v : Euc 2) ≠ u₀ →
      D.disc.core v ≠ D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩)
    {Z_avoid : Set M} (hZ_closed : IsClosed Z_avoid)
    (hu₀_avoid : D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩ ∉ Z_avoid) :
    ∃ (ρ : ℝ) (D' : SmoothCap4D b),
      0 < ρ ∧ ‖u₀‖ + 2 * ρ < 1 ∧
      (∀ p : StandardHandle, 2 * ρ ≤ ‖(p.1 : Euc 2) - u₀‖ → D'.disc.framing p = D.disc.framing p) ∧
      (∀ x : ClosedD2, ρ ≤ ‖(x : Euc 2) - u₀‖ → D'.disc.core x = D.disc.core x) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ ≤ ρ → D.disc.core x ∉ Z_avoid) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ < ρ → D'.disc.core x ∉ Z_avoid) ∧
      range D'.disc.framing ⊆ range D.disc.framing ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ∧
      (∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D'.disc.core x = D'.disc.core y → D'.disc.core x ≠ D'.disc.core z) ∧
      discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc ∧
      (∃ x y : ClosedD2, x ≠ y ∧ D'.disc.core x = D'.disc.core y) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨ε_nv, M_k, hεnv_pos, hεnv_le1, hMk_ge1, hBase_prop⟩ := exists_altBdy2Kink_tube_and_bound
  obtain ⟨r_D, e_D, hrD_pos, _, h2rD_open, heD_max, heD_tgt, heD_src, heD_inv⟩ :=
    disc_local_core_chart_4d D.disc D.bij_fderiv hu₀_open
  -- Separate `u₀` from all self-DPs of `D`, from `Z_avoid`, and from far core points `K_out`:
  let S_dp : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => (p.1 : Euc 2)) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}
  have hu₀_not_Sdp : u₀ ∉ S_dp := by
    rintro ⟨⟨a, c⟩, ⟨hac, hEq⟩, rfl⟩
    exact hu₀_nodp c (fun h => hac (Subtype.ext h.symm)) hEq.symm
  obtain ⟨r_dp, hrdp_pos, hrdp_sub⟩ :=
    Metric.isOpen_iff.mp (hD_fin.image _).isClosed.isOpen_compl u₀ hu₀_not_Sdp
  let K_out : Set M := D.disc.core '' {v : ClosedD2 | r_D / 2 ≤ ‖(v : Euc 2) - u₀‖}
  have hKout_cl : IsClosed K_out :=
    ((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).isCompact.image
      D.disc.core.continuous).isClosed
  have hu₀_not_Kout : D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩ ∉ K_out := by
    rintro ⟨v, hv, hEq⟩
    by_cases hvu : (v : Euc 2) = u₀
    · change r_D / 2 ≤ ‖(v : Euc 2) - u₀‖ at hv
      rw [hvu, sub_self, norm_zero] at hv; linarith
    · exact hu₀_nodp v hvu hEq
  let O_good : Set M := Z_avoidᶜ ∩ K_outᶜ
  have hOgood_open : IsOpen O_good := hZ_closed.isOpen_compl.inter hKout_cl.isOpen_compl
  have hu₀_Ogood : D.disc.extMap (euc2ProdToEuc4 (u₀, 0)) ∈ O_good := by
    have h0 : D.disc.extMap (euc2ProdToEuc4 (u₀, 0)) = D.disc.core ⟨u₀, ball_subset_closedBall hu₀_open⟩ :=
      D.disc.extMap_eq (⟨u₀, ball_subset_closedBall hu₀_open⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [h0]
    exact ⟨hu₀_avoid, hu₀_not_Kout⟩
  obtain ⟨r_good, hrgood_pos, hrgood_sub⟩ :=
    Metric.isOpen_iff.mp (hOgood_open.preimage D.disc.contMDiff_extMap.continuous)
      (euc2ProdToEuc4 (u₀, 0)) hu₀_Ogood
  have hu₀_lt1 : ‖u₀‖ < 1 := mem_ball_zero_iff.mp hu₀_open
  let R_lim : ℝ := min (min r_D (r_good / 2)) (min (r_dp / 2) (min (1 - ‖u₀‖) (1 / 2)))
  have hRlim_pos : 0 < R_lim :=
    lt_min (lt_min hrD_pos (half_pos hrgood_pos)) (lt_min (half_pos hrdp_pos) (lt_min (sub_pos.mpr hu₀_lt1) (by norm_num)))
  let ρ : ℝ := R_lim / (4 * M_k)
  have hρ_pos : 0 < ρ := by positivity
  have h2Mkρ_lt : 2 * M_k * ρ < R_lim := by
    have h1 : 2 * M_k * ρ = R_lim / 2 := by dsimp only [ρ]; field_simp [(by positivity : (0 : ℝ) < M_k).ne']; ring
    linarith
  have hρ_Mk_lt_rD : M_k * ρ < r_D :=
    lt_of_lt_of_le (by nlinarith) ((min_le_left _ _).trans (min_le_left _ _))
  have h2ρ_Mk_lt_rgood : 2 * M_k * ρ < r_good / 2 :=
    lt_of_lt_of_le h2Mkρ_lt ((min_le_left _ _).trans (min_le_right _ _))
  have h2ρ_lt_rdp : 2 * ρ < r_dp / 2 :=
    lt_of_lt_of_le (by nlinarith) ((min_le_right _ _).trans (min_le_left _ _))
  have h2ρ_u₀_lt1 : ‖u₀‖ + 2 * ρ < 1 := by
    have h1 : R_lim ≤ 1 - ‖u₀‖ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    nlinarith
  have hMkρ_u₀_lt1 : ‖u₀‖ + M_k * ρ < 1 := by
    have h1 : R_lim ≤ 1 - ‖u₀‖ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    nlinarith
  have hMkρ_lt1 : M_k * ρ < 1 := by
    have h1 : R_lim ≤ 1 / 2 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    nlinarith
  -- Smooth normal squeeze `ψ_w(u)` and local 2-kink map `K_mod`:
  let ε_sq : ℝ := min (ρ * ε_nv) (1 / 2)
  have hεsq_pos : 0 < ε_sq := lt_min (mul_pos hρ_pos hεnv_pos) (by norm_num)
  have hεsq_le_half : ε_sq ≤ 1 / 2 := min_le_right _ _
  have hεsq_le_ρ : ε_sq ≤ ρ * ε_nv := min_le_left _ _
  let ψ_w : Euc 2 → ℝ := fun u =>
    ε_sq + (1 - ε_sq) * Real.smoothTransition ((‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2))
  have hψw_cd : ContDiff ℝ ∞ ψ_w := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc 2 => ‖u - u₀‖ ^ 2) := by
      have heq : (fun u : Euc 2 => ‖u - u₀‖ ^ 2) = fun u => (u 0 - u₀ 0) ^ 2 + (u 1 - u₀ 1) ^ 2 := by
        funext u; rw [euc2_norm_sq_expand]; simp
      rw [heq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    have ht : ContDiff ℝ ∞ (fun u : Euc 2 => (‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2)) :=
      (hsq.sub contDiff_const).div_const _
    exact contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp ht))
  have hψw_bounds : ∀ u : Euc 2, ε_sq ≤ ψ_w u ∧ ψ_w u ≤ 1 := fun u => by
    dsimp only [ψ_w]
    have h0 := Real.smoothTransition.nonneg ((‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2))
    have h1 := Real.smoothTransition.le_one ((‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2))
    constructor <;> nlinarith
  have hψw_in : ∀ u : Euc 2, ‖u - u₀‖ ≤ ρ → ψ_w u = ε_sq := fun u hu => by
    dsimp only [ψ_w]
    have hle : (‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (u - u₀)]) (by positivity)
    rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero, add_zero]
  have hψw_out : ∀ u : Euc 2, 2 * ρ ≤ ‖u - u₀‖ → ψ_w u = 1 := fun u hu => by
    dsimp only [ψ_w]
    have hge : 1 ≤ (‖u - u₀‖ ^ 2 - ρ ^ 2) / (3 * ρ ^ 2) := by
      rw [one_le_div (by positivity : (0 : ℝ) < 3 * ρ ^ 2)]; nlinarith [norm_nonneg (u - u₀)]
    rw [Real.smoothTransition.one_of_one_le hge]; ring
  let S_w : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ψ_w (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  have hSw_cd : ContDiff ℝ ∞ S_w :=
    euc2ProdToEuc4CLM.contDiff.comp
      (euc4FstCLM.contDiff.prodMk ((hψw_cd.comp euc4FstCLM.contDiff).smul euc4SndCLM.contDiff))
  have hSw_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ S_w z) := fun z => by
    let u := (euc4ToEuc2Prod z).1
    let w := (euc4ToEuc2Prod z).2
    have h1 : HasFDerivAt (fun x : Euc4 => (euc4ToEuc2Prod x).1) euc4FstCLM z := euc4FstCLM.hasFDerivAt
    have hψd : HasFDerivAt (ψ_w ∘ fun x : Euc4 => (euc4ToEuc2Prod x).1)
        ((fderiv ℝ ψ_w u).comp euc4FstCLM) z :=
      (hψw_cd.differentiable (by simp) u).hasFDerivAt.comp z h1
    have h2 := hψd.smul euc4SndCLM.hasFDerivAt
    have hfd := (euc2ProdToEuc4CLM.hasFDerivAt.comp z (h1.prodMk h2)).fderiv
    have hSw_eq : S_w = euc2ProdToEuc4CLM ∘
        fun x : Euc4 => ((euc4ToEuc2Prod x).1, ((ψ_w ∘ fun y => (euc4ToEuc2Prod y).1) • (euc4SndCLM : Euc4 → Euc 2)) x) :=
      rfl
    have hinj : Function.Injective (fderiv ℝ S_w z) := fun v₁ v₂ hv => by
      rw [hSw_eq, hfd] at hv
      have hpr : (euc4FstCLM v₁, ((ψ_w u • euc4SndCLM + ((fderiv ℝ ψ_w u).comp euc4FstCLM).smulRight w) v₁)) =
          (euc4FstCLM v₂, ((ψ_w u • euc4SndCLM + ((fderiv ℝ ψ_w u).comp euc4FstCLM).smulRight w) v₂)) :=
        euc4ProdCLE.symm.injective hv
      have hf1 : (euc4ToEuc2Prod v₁).1 = (euc4ToEuc2Prod v₂).1 := (Prod.mk.inj hpr).1
      have hf2 := (Prod.mk.inj hpr).2
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        smul_apply] at hf2
      have hψ12 : (fderiv ℝ ψ_w u) (euc4FstCLM v₁) = (fderiv ℝ ψ_w u) (euc4FstCLM v₂) :=
        congrArg (fderiv ℝ ψ_w u) hf1
      rw [hψ12] at hf2
      have hsm : ψ_w u • euc4SndCLM v₁ = ψ_w u • euc4SndCLM v₂ := add_right_cancel hf2
      have hpos : 0 < ψ_w u := lt_of_lt_of_le hεsq_pos (hψw_bounds u).1
      have hs12 : (euc4ToEuc2Prod v₁).2 = (euc4ToEuc2Prod v₂).2 :=
        smul_right_injective (Euc 2) hpos.ne' hsm
      rw [← euc2ProdToEuc4_euc4ToEuc2Prod v₁, ← euc2ProdToEuc4_euc4ToEuc2Prod v₂]
      exact congrArg euc2ProdToEuc4 (Prod.ext hf1 hs12)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let z₀4 : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let K_mod : Euc4 → Euc4 := fun z =>
    if ‖(euc4ToEuc2Prod z).1 - u₀‖ < ρ then
      z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (z - z₀4))
    else z
  have hKmod_in : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1 - u₀‖ < ρ →
      K_mod z = z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (z - z₀4)) := fun z hz => by simp [K_mod, hz]
  have hKmod_out : ∀ z : Euc4, (7 / 8 : ℝ) * ρ ≤ ‖(euc4ToEuc2Prod z).1 - u₀‖ → K_mod z = z := fun z hz => by
    dsimp only [K_mod]
    split_ifs with hlt
    · have h1 : (euc4ToEuc2Prod (ρ⁻¹ • (z - z₀4))).1 = ρ⁻¹ • ((euc4ToEuc2Prod z).1 - u₀) := by
        ext i; fin_cases i <;> simp [euc4ToEuc2Prod, z₀4, euc2ProdToEuc4]
      have h78 : (7 / 8 : ℝ) ≤ ‖(euc4ToEuc2Prod (ρ⁻¹ • (z - z₀4))).1‖ := by
        rw [h1, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos, ← div_eq_inv_mul,
          le_div_iff₀ hρ_pos]
        exact hz
      rw [altBdy2KinkBase_outer h78, smul_inv_smul₀ hρ_pos.ne', add_sub_cancel]
    · rfl
  have hKmod_cd : ContDiff ℝ ∞ K_mod := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hlt : ‖(euc4ToEuc2Prod z).1 - u₀‖ < ρ
    · have hO : IsOpen {x : Euc4 | ‖(euc4ToEuc2Prod x).1 - u₀‖ < ρ} :=
        isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const
      have hcd : ContDiff ℝ ∞ (fun x : Euc4 => z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (x - z₀4))) :=
        contDiff_const.add ((contDiff_const_smul ρ).comp
          (contDiff_altBdy2KinkBase.comp ((contDiff_const_smul ρ⁻¹).comp (contDiff_id.sub contDiff_const))))
      exact hcd.contDiffAt.congr_of_eventuallyEq (Filter.eventually_of_mem (hO.mem_nhds hlt) hKmod_in)
    · have hgt : (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod z).1 - u₀‖ := by linarith [not_lt.mp hlt]
      have hO : IsOpen {x : Euc4 | (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod x).1 - u₀‖} :=
        isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
      exact contDiff_id.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hO.mem_nhds hgt) fun x hx => hKmod_out x hx.le)
  -- Check `K_mod (S_w (handleToEuc4 p))` lands in `StandardHandle` (and inside `OpenD2 × ClosedD2` for `p.1 ∈ OpenD2`) and is a local diffeo:
  have hKS_handle : ∀ p : StandardHandle,
      ∃ q : StandardHandle, K_mod (S_w (handleToEuc4 p)) = handleToEuc4 q ∧
        ((p.1 : Euc 2) ∈ OpenD2 → (q.1 : Euc 2) ∈ OpenD2) ∧
        (‖(p.1 : Euc 2) - u₀‖ < ρ →
          ‖(q.1 : Euc 2) - u₀‖ < r_D ∧ ‖(q.2 : Euc 2)‖ < r_D ∧
          D.disc.extMap (handleToEuc4 q) ∈ O_good) := by
    intro p
    have hS_val : S_w (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, ψ_w p.1.1 • p.2.1) := by
      dsimp only [S_w, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hS_fst : (euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 = p.1.1 := by
      rw [hS_val, euc4ToEuc2Prod_euc2ProdToEuc4]
    by_cases hlt : ‖(p.1 : Euc 2) - u₀‖ < ρ
    · have hψ : ψ_w p.1.1 = ε_sq := hψw_in p.1.1 hlt.le
      have harg : ρ⁻¹ • (S_w (handleToEuc4 p) - z₀4) =
          euc2ProdToEuc4 (ρ⁻¹ • (p.1.1 - u₀), ρ⁻¹ • (ε_sq • p.2.1)) := by
        rw [hS_val, hψ]
        ext i; fin_cases i <;>
          simp [z₀4, euc2ProdToEuc4, mul_sub]
      have hu'_cl : ρ⁻¹ • (p.1.1 - u₀) ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos,
          ← div_eq_inv_mul, div_le_one hρ_pos]; exact hlt.le
      have hw'_cl : ρ⁻¹ • (ε_sq • p.2.1) ∈ Metric.closedBall (0 : Euc 2) ε_nv := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_of_pos hρ_pos, abs_of_pos hεsq_pos]
        have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        have h1 : ρ⁻¹ * ε_sq ≤ ε_nv := by
          rw [← div_eq_inv_mul, div_le_iff₀ hρ_pos]; linarith [hεsq_le_ρ]
        nlinarith [norm_nonneg (p.2 : Euc 2), hεnv_pos, inv_pos.mpr hρ_pos]
      have hbp := hBase_prop _ hu'_cl _ hw'_cl
      set res := altBdy2KinkBase (euc2ProdToEuc4 (ρ⁻¹ • (p.1.1 - u₀), ρ⁻¹ • (ε_sq • p.2.1)))
      have hK_eq : K_mod (S_w (handleToEuc4 p)) =
          euc2ProdToEuc4 (u₀ + ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2) := by
        rw [hKmod_in _ (hS_fst.symm ▸ hlt), harg]
        change z₀4 + ρ • res = _
        ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, euc4ToEuc2Prod]
      have hq1_lt : ‖u₀ + ρ • (euc4ToEuc2Prod res).1‖ < 1 := by
        have htri := norm_add_le u₀ (ρ • (euc4ToEuc2Prod res).1)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos] at htri
        nlinarith [hbp.2.1, hMkρ_u₀_lt1]
      have hq2_lt : ‖ρ • (euc4ToEuc2Prod res).2‖ < 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [hbp.2.2, hMkρ_lt1]
      let q : StandardHandle := (⟨u₀ + ρ • (euc4ToEuc2Prod res).1, mem_closedBall_zero_iff.mpr hq1_lt.le⟩,
        ⟨ρ • (euc4ToEuc2Prod res).2, mem_closedBall_zero_iff.mpr hq2_lt.le⟩)
      refine ⟨q, hK_eq, fun _ => mem_ball_zero_iff.mpr hq1_lt, fun _ => ?_⟩
      have hd1 : ‖(q.1 : Euc 2) - u₀‖ < r_D := by
        change ‖u₀ + ρ • (euc4ToEuc2Prod res).1 - u₀‖ < r_D
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [hbp.2.1, hρ_Mk_lt_rD]
      have hd2 : ‖(q.2 : Euc 2)‖ < r_D := by
        change ‖ρ • (euc4ToEuc2Prod res).2‖ < r_D
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]
        nlinarith [hbp.2.2, hρ_Mk_lt_rD]
      have hgood : D.disc.extMap (handleToEuc4 q) ∈ O_good := by
        apply hrgood_sub
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : handleToEuc4 q - euc2ProdToEuc4 (u₀, 0) =
            euc2ProdToEuc4 (ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2) := by
          ext i; fin_cases i <;> simp [q, handleToEuc4, euc2ProdToEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 (ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2)‖ ^ 2 =
            ‖ρ • (euc4ToEuc2Prod res).1‖ ^ 2 + ‖ρ • (euc4ToEuc2Prod res).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [euc2ProdToEuc4]; ring
        have hle1 : ‖ρ • (euc4ToEuc2Prod res).1‖ ≤ M_k * ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [hbp.2.1]
        have hle2 : ‖ρ • (euc4ToEuc2Prod res).2‖ ≤ M_k * ρ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos]; nlinarith [hbp.2.2]
        nlinarith [hsq, hle1, hle2, h2ρ_Mk_lt_rgood,
          norm_nonneg (euc2ProdToEuc4 (ρ • (euc4ToEuc2Prod res).1, ρ • (euc4ToEuc2Prod res).2)),
          norm_nonneg (ρ • (euc4ToEuc2Prod res).1), norm_nonneg (ρ • (euc4ToEuc2Prod res).2)]
      exact ⟨hd1, hd2, hgood⟩
    · have hge : (7 / 8 : ℝ) * ρ ≤ ‖(euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 - u₀‖ := by
        rw [hS_fst]; linarith [not_lt.mp hlt]
      have hK_eq : K_mod (S_w (handleToEuc4 p)) = euc2ProdToEuc4 (p.1.1, ψ_w p.1.1 • p.2.1) := by
        rw [hKmod_out _ hge, hS_val]
      have hq2_cl : ψ_w p.1.1 • p.2.1 ∈ ClosedD2 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le hεsq_pos (hψw_bounds p.1.1).1)]
        nlinarith [(hψw_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]
      exact ⟨(p.1, ⟨ψ_w p.1.1 • p.2.1, hq2_cl⟩), hK_eq, fun ho => ho, fun h => absurd h hlt⟩
  let extM : Euc4 → M := fun z => D.disc.extMap (K_mod (S_w z))
  have hextM_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM :=
    D.disc.contMDiff_extMap.comp (hKmod_cd.comp hSw_cd).contMDiff
  have hextM_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    obtain ⟨q, hq_eq, _, _⟩ := hKS_handle p
    let c := chartAt Euc4 (extM (handleToEuc4 p))
    have hc_eq : c = chartAt Euc4 (D.disc.extMap (handleToEuc4 q)) := by
      dsimp only [c, extM]; rw [hq_eq]
    have hD_diff : DifferentiableAt ℝ (c ∘ D.disc.extMap) (K_mod (S_w (handleToEuc4 p))) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp (K_mod (S_w (handleToEuc4 p)))
          D.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hK_bij : Function.Bijective (fderiv ℝ K_mod (S_w (handleToEuc4 p))) := by
      have hS_fst : (euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 = p.1.1 := by
        simp [S_w, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
      by_cases hlt : ‖(p.1 : Euc 2) - u₀‖ < ρ
      · have hO : IsOpen {x : Euc4 | ‖(euc4ToEuc2Prod x).1 - u₀‖ < ρ} :=
          isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const
        have hev : K_mod =ᶠ[𝓝 (S_w (handleToEuc4 p))] fun x => z₀4 + ρ • altBdy2KinkBase (ρ⁻¹ • (x - z₀4)) :=
          Filter.eventually_of_mem (hO.mem_nhds (by change ‖(euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 - u₀‖ < ρ; rwa [hS_fst])) hKmod_in
        rw [hev.fderiv_eq]
        let f_in : Euc4 → Euc4 := fun x => ρ⁻¹ • (x - z₀4)
        let f_out : Euc4 → Euc4 := fun y => z₀4 + ρ • y
        have hd_in : HasFDerivAt f_in (ρ⁻¹ • ContinuousLinearMap.id ℝ Euc4) (S_w (handleToEuc4 p)) :=
          ((hasFDerivAt_id _).sub_const z₀4).const_smul ρ⁻¹
        have hd_out : HasFDerivAt f_out (ρ • ContinuousLinearMap.id ℝ Euc4) (altBdy2KinkBase (f_in (S_w (handleToEuc4 p)))) :=
          ((hasFDerivAt_id _).const_smul ρ).const_add z₀4
        have hcomp := (hd_out.comp (S_w (handleToEuc4 p))
          (((contDiff_altBdy2KinkBase.differentiable (by simp) _).hasFDerivAt).comp (S_w (handleToEuc4 p)) hd_in)).fderiv
        change Function.Bijective (fderiv ℝ (f_out ∘ altBdy2KinkBase ∘ f_in) (S_w (handleToEuc4 p)))
        rw [hcomp]
        have hψ : ψ_w p.1.1 = ε_sq := hψw_in p.1.1 hlt.le
        have hS_val : S_w (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, ε_sq • p.2.1) := by
          dsimp only [S_w, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hψ]
        have harg : f_in (S_w (handleToEuc4 p)) =
            euc2ProdToEuc4 (ρ⁻¹ • (p.1.1 - u₀), ρ⁻¹ • (ε_sq • p.2.1)) := by
          dsimp only [f_in]; rw [hS_val]
          ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, mul_sub]
        have hu'_cl : ρ⁻¹ • (p.1.1 - u₀) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ_pos,
            ← div_eq_inv_mul, div_le_one hρ_pos]; exact hlt.le
        have hw'_cl : ρ⁻¹ • (ε_sq • p.2.1) ∈ Metric.closedBall (0 : Euc 2) ε_nv := by
          rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_inv, abs_of_pos hρ_pos, abs_of_pos hεsq_pos]
          have h1 : ρ⁻¹ * ε_sq ≤ ε_nv := by rw [← div_eq_inv_mul, div_le_iff₀ hρ_pos]; linarith [hεsq_le_ρ]
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2), hεnv_pos, inv_pos.mpr hρ_pos]
        have hbij_b : Function.Bijective (fderiv ℝ altBdy2KinkBase (f_in (S_w (handleToEuc4 p)))) := by
          rw [harg]; exact (hBase_prop _ hu'_cl _ hw'_cl).1
        have hbij_smul : ∀ {s : ℝ}, s ≠ 0 → Function.Bijective (s • ContinuousLinearMap.id ℝ Euc4) := fun {s} hs =>
          ⟨fun a b h => smul_right_injective Euc4 hs h,
           fun y => ⟨s⁻¹ • y, by
             change s • (s⁻¹ • y) = y
             rw [smul_smul, mul_inv_cancel₀ hs, one_smul]⟩⟩
        exact (hbij_smul hρ_pos.ne').comp (hbij_b.comp (hbij_smul (inv_ne_zero hρ_pos.ne')))
      · have hgt : (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod (S_w (handleToEuc4 p))).1 - u₀‖ := by
          rw [hS_fst]; linarith [not_lt.mp hlt]
        have hO : IsOpen {x : Euc4 | (7 / 8 : ℝ) * ρ < ‖(euc4ToEuc2Prod x).1 - u₀‖} :=
          isOpen_lt continuous_const (euc4FstCLM.continuous.sub continuous_const).norm
        have hev : K_mod =ᶠ[𝓝 (S_w (handleToEuc4 p))] id :=
          Filter.eventually_of_mem (hO.mem_nhds hgt) fun x hx => hKmod_out x hx.le
        rw [hev.fderiv_eq, fderiv_id]
        exact Function.bijective_id
    have hc_comp : c ∘ extM = (c ∘ D.disc.extMap) ∘ (K_mod ∘ S_w) := rfl
    rw [hc_comp, fderiv_comp (handleToEuc4 p) hD_diff ((hKmod_cd.comp hSw_cd).differentiable (by simp) _),
      fderiv_comp (handleToEuc4 p) (hKmod_cd.differentiable (by simp) _) (hSw_cd.differentiable (by simp) _)]
    have hD_bij_q : Function.Bijective (fderiv ℝ (c ∘ D.disc.extMap) (K_mod (S_w (handleToEuc4 p)))) := by
      rw [hq_eq, hc_eq]; exact D.bij_fderiv q
    exact hD_bij_q.comp (hK_bij.comp (hSw_bij (handleToEuc4 p)))
  have hfr_out : ∀ p : StandardHandle, 2 * ρ ≤ ‖(p.1 : Euc 2) - u₀‖ →
      extM (handleToEuc4 p) = D.disc.framing p := fun p hp => by
    dsimp only [extM]
    have hS : S_w (handleToEuc4 p) = handleToEuc4 p := by
      simp [S_w, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, hψw_out p.1.1 hp]
    rw [hS, hKmod_out _ (by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; linarith), D.disc.extMap_eq]
  let hD'_disc : CInfFramedDisc b :=
    { framing := ⟨fun p => extM (handleToEuc4 p),
        hextM_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        have hge : 2 * ρ ≤ ‖(p.1.1 : Euc 2) - u₀‖ := by
          have htri := norm_sub_norm_le (p.1.1 : Euc 2) u₀
          linarith [le_abs_self (‖(p.1.1 : Euc 2)‖ - ‖u₀‖), h2ρ_u₀_lt1]
        exact (hfr_out p.1 hge).trans (D.disc.agrees_boundary p)
      disjoint_K := D.disc.disjoint_K.mono_left (by
        rintro _ ⟨p, rfl⟩; obtain ⟨q, hq, _, _⟩ := hKS_handle p
        exact ⟨q, (D.disc.extMap_eq q).symm.trans (congrArg D.disc.extMap hq.symm)⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU, hU_inj⟩ := locally_inj_of_bijective_fderiv hextM_cd.contMDiffAt (hextM_bij p)
        refine ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
          fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hU_inj hp₁ hp₂ hEq)⟩
      extMap := extM
      contMDiff_extMap := hextM_cd
      extMap_eq := fun _ => rfl }
  have hD'_open_sub : hD'_disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq_open, _⟩ := hKS_handle p
    exact ⟨q, hq_open hp, (D.disc.extMap_eq q).symm.trans (congrArg D.disc.extMap hq.symm)⟩
  let D' : SmoothCap4D b := ⟨hD'_disc, hextM_bij, D.open_disj_bdy.mono_left hD'_open_sub⟩
  -- Core formulas and double-point classification of `D'`:
  have hcore_out : ∀ x : ClosedD2, ρ ≤ ‖(x : Euc 2) - u₀‖ → D'.disc.core x = D.disc.core x := fun x hx => by
    change D.disc.extMap (K_mod (S_w (euc2ProdToEuc4 (x.1, 0)))) = D.disc.core x
    have hS : S_w (euc2ProdToEuc4 (x.1, 0)) = euc2ProdToEuc4 (x.1, 0) := by
      simp [S_w, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hS, hKmod_out _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith)]
    exact D.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hcore_in_avoid : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ < ρ → D'.disc.core x ∉ Z_avoid := fun x hx => by
    obtain ⟨q, hq, _, hq_prop⟩ := hKS_handle (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    change D.disc.extMap (K_mod (S_w (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)))) ∉ Z_avoid
    rw [hq]; exact (hq_prop hx).2.2.1
  let c_euc : Euc 2 → Euc4 := fun v =>
    complexTwoToEuc4CLE_A8 (CdxUltra25NativeKink.multiKinkCore altBdy2KinkSign (complexToEuc2CLE_A8.symm v))
  have hcore_in_chart : ∀ u : Euc 2, ‖u - u₀‖ < ρ →
      discCoreMap4D D'.disc u ∈ e_D.source ∧
      e_D (discCoreMap4D D'.disc u) = z₀4 + ρ • c_euc (ρ⁻¹ • (u - u₀)) := fun u hu => by
    have hu_cl : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      have htri := norm_add_le (u - u₀) u₀; rw [sub_add_cancel] at htri; linarith [h2ρ_u₀_lt1])
    obtain ⟨q, hq, _, hq_prop⟩ := hKS_handle (⟨u, hu_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hq_rD := hq_prop hu
    have harg : K_mod (S_w (euc2ProdToEuc4 (u, 0))) = z₀4 + ρ • c_euc (ρ⁻¹ • (u - u₀)) := by
      have hS : S_w (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
        simp [S_w, euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hS, hKmod_in _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hu)]
      congr 2
      dsimp only [altBdy2KinkBase, c_euc]
      congr 1
      have hsub : ρ⁻¹ • (euc2ProdToEuc4 (u, 0) - z₀4) = euc2ProdToEuc4 (ρ⁻¹ • (u - u₀), 0) := by
        ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, mul_sub]
      rw [hsub, complexTwoToEuc4CLE_A8_symm_prod, map_zero, CdxUltra25NativeKink.multiKinkFramed_zero]
    have hD'_eq : discCoreMap4D D'.disc u = D.disc.extMap (handleToEuc4 q) := by
      change D.disc.extMap (K_mod (S_w (euc2ProdToEuc4 (u, 0)))) = _
      exact congrArg D.disc.extMap hq
    have hsrc : discCoreMap4D D'.disc u ∈ e_D.source := by
      rw [hD'_eq, heD_src, heD_tgt]
      exact ⟨handleToEuc4 q, ⟨(q.1.1, q.2.1),
        ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hq_rD.1, mem_ball_zero_iff.mpr hq_rD.2.1⟩, rfl⟩, rfl⟩
    refine ⟨hsrc, ?_⟩
    have hq_e := (heD_inv q.1.1 q.2.1 hq_rD.1 hq_rD.2.1).2
    have hq_eq' : handleToEuc4 q = z₀4 + ρ • c_euc (ρ⁻¹ • (u - u₀)) := hq.symm.trans harg
    rw [hD'_eq, ← hq_eq']; exact hq_e
  let a_k : Fin 2 → Euc 2 := fun i => u₀ + ρ • complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP 2 i true)
  let b_k : Fin 2 → Euc 2 := fun i => u₀ + ρ • complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP 2 i false)
  have ha_dist : ∀ i, ‖a_k i - u₀‖ < ρ / 2 := fun i => by
    dsimp only [a_k]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
      complexToEuc2CLE_A8_norm]
    have hlt := mem_ball_zero_iff.mp (CdxUltra25NativeKink.multiKink_disk_subset_half i
      (ball_subset_closedBall (CdxUltra25NativeKink.multiKinkDP_mem_ball i true)))
    nlinarith
  have hb_dist : ∀ i, ‖b_k i - u₀‖ < ρ / 2 := fun i => by
    dsimp only [b_k]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos,
      complexToEuc2CLE_A8_norm]
    have hlt := mem_ball_zero_iff.mp (CdxUltra25NativeKink.multiKink_disk_subset_half i
      (ball_subset_closedBall (CdxUltra25NativeKink.multiKinkDP_mem_ball i false)))
    nlinarith
  have ha_open : ∀ i, a_k i ∈ OpenD2 := fun i => by
    rw [mem_ball_zero_iff]
    have htri := norm_add_le (a_k i - u₀) u₀; rw [sub_add_cancel] at htri
    linarith [ha_dist i, h2ρ_u₀_lt1]
  have hb_open : ∀ i, b_k i ∈ OpenD2 := fun i => by
    rw [mem_ball_zero_iff]
    have htri := norm_add_le (b_k i - u₀) u₀; rw [sub_add_cancel] at htri
    linarith [hb_dist i, h2ρ_u₀_lt1]
  have ha_ne_b : ∀ i, a_k i ≠ b_k i := fun i h => by
    have h1 := smul_right_injective (Euc 2) hρ_pos.ne' (add_left_cancel h)
    exact CdxUltra25NativeKink.multiKinkDP_ne i (complexToEuc2CLE_A8.injective h1)
  have hab_eq : ∀ i, discCoreMap4D D'.disc (a_k i) = discCoreMap4D D'.disc (b_k i) := fun i => by
    have h1 := hcore_in_chart (a_k i) (by linarith [ha_dist i])
    have h2 := hcore_in_chart (b_k i) (by linarith [hb_dist i])
    apply e_D.injOn h1.1 h2.1
    rw [h1.2, h2.2]
    congr 2
    dsimp only [a_k, b_k, c_euc]
    rw [add_sub_cancel_left, add_sub_cancel_left, inv_smul_smul₀ hρ_pos.ne', inv_smul_smul₀ hρ_pos.ne',
      complexToEuc2CLE_A8.symm_apply_apply, complexToEuc2CLE_A8.symm_apply_apply]
    congr 1
    exact (CdxUltra25NativeKink.multiKinkCore_eq_iff altBdy2KinkSign (CdxUltra25NativeKink.multiKinkDP_ne i)).mpr
      ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  -- Complete DP classification of `D'`:
  have hDP_iff : ∀ x y : ClosedD2, x ≠ y → D'.disc.core x = D'.disc.core y →
      (ρ < ‖(x : Euc 2) - u₀‖ ∧ ρ < ‖(y : Euc 2) - u₀‖ ∧ D.disc.core x = D.disc.core y) ∨
      (∃ i : Fin 2, (x.1 = a_k i ∧ y.1 = b_k i) ∨ (x.1 = b_k i ∧ y.1 = a_k i)) := by
    intro x y hxy hEq
    have hno_cross : ∀ p q : ClosedD2, ‖(p : Euc 2) - u₀‖ < ρ → ρ ≤ ‖(q : Euc 2) - u₀‖ →
        D'.disc.core p ≠ D'.disc.core q := by
      intro p q hp hq hE
      rw [hcore_out q hq] at hE
      obtain ⟨q_in, hqin_eq, _, hqin_prop⟩ := hKS_handle (p, ⟨0, mem_closedBall_self zero_le_one⟩)
      have hDp_good : D'.disc.core p ∈ O_good := by
        change D.disc.extMap (K_mod (S_w (handleToEuc4 (p, ⟨0, mem_closedBall_self zero_le_one⟩)))) ∈ O_good
        rw [hqin_eq]; exact (hqin_prop hp).2.2
      have hq_near : ‖(q : Euc 2) - u₀‖ < r_D / 2 := by
        by_contra hge; exact hDp_good.2 ⟨q, not_lt.mp hge, hE.symm⟩
      have hp_ch := hcore_in_chart p.1 hp
      have hq_src : discCoreMap4D D.disc q.1 ∈ e_D.source := by
        rw [heD_src, heD_tgt]
        exact ⟨euc2ProdToEuc4 (q.1, 0), ⟨(q.1, 0),
          ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, Metric.mem_ball_self hrD_pos⟩, rfl⟩, rfl⟩
      have he_eq : e_D (discCoreMap4D D'.disc p.1) = e_D (discCoreMap4D D.disc q.1) := by
        rw [← smoothCap_core_eq_discCoreMap4D D'.disc p, ← smoothCap_core_eq_discCoreMap4D D.disc q, hE]
      rw [hp_ch.2, discCoreMap4D, (heD_inv q.1 0 (by linarith) (by simpa using hrD_pos)).2] at he_eq
      have hsc_eq : c_euc (ρ⁻¹ • (p.1 - u₀)) = euc2ProdToEuc4 (ρ⁻¹ • (q.1 - u₀), 0) := by
        have h1 : ρ • c_euc (ρ⁻¹ • (p.1 - u₀)) = euc2ProdToEuc4 (q.1, 0) - z₀4 :=
          eq_sub_of_add_eq' he_eq
        have h2 : c_euc (ρ⁻¹ • (p.1 - u₀)) = ρ⁻¹ • (euc2ProdToEuc4 (q.1, 0) - z₀4) := by
          rw [← h1, inv_smul_smul₀ hρ_pos.ne']
        rw [h2]; ext i; fin_cases i <;> simp [z₀4, euc2ProdToEuc4, mul_sub]
      let z₁ : ℂ := complexToEuc2CLE_A8.symm (ρ⁻¹ • (p.1 - u₀))
      let z₂ : ℂ := complexToEuc2CLE_A8.symm (ρ⁻¹ • (q.1 - u₀))
      have hz1_lt : ‖z₁‖ < 1 := by
        simp only [z₁, complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hρ_pos, ← div_eq_inv_mul, div_lt_one hρ_pos]; exact hp
      have hz2_ge : 1 ≤ ‖z₂‖ := by
        simp only [z₂, complexToEuc2CLE_A8_symm_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hρ_pos, ← div_eq_inv_mul, one_le_div hρ_pos]; exact hq
      have hmk_eq : CdxUltra25NativeKink.multiKinkCore altBdy2KinkSign z₁ = CdxUltra25NativeKink.multiKinkCore altBdy2KinkSign z₂ := by
        rw [CdxUltra25NativeKink.multiKinkCore_eq_plane_of_half altBdy2KinkSign (z := z₂) (by linarith)]
        apply complexTwoToEuc4CLE_A8.injective
        change c_euc (ρ⁻¹ • (p.1 - u₀)) = complexTwoToEuc4CLE_A8 (z₂, 0)
        rw [hsc_eq, complexTwoToEuc4CLE_A8_apply, complexToEuc2CLE_A8.apply_symm_apply, map_zero]
      have hz12_ne : z₁ ≠ z₂ := fun h => by rw [h] at hz1_lt; linarith
      obtain ⟨i, ⟨_, h2⟩ | ⟨_, h2⟩⟩ := (CdxUltra25NativeKink.multiKinkCore_eq_iff altBdy2KinkSign hz12_ne).mp hmk_eq
      · have hlt := mem_ball_zero_iff.mp (CdxUltra25NativeKink.multiKink_disk_subset_half i
          (ball_subset_closedBall (CdxUltra25NativeKink.multiKinkDP_mem_ball i false)))
        rw [h2] at hz2_ge; linarith
      · have hlt := mem_ball_zero_iff.mp (CdxUltra25NativeKink.multiKink_disk_subset_half i
          (ball_subset_closedBall (CdxUltra25NativeKink.multiKinkDP_mem_ball i true)))
        rw [h2] at hz2_ge; linarith
    by_cases hx : ρ ≤ ‖(x : Euc 2) - u₀‖
    · by_cases hy : ρ ≤ ‖(y : Euc 2) - u₀‖
      · left
        have hD_eq : D.disc.core x = D.disc.core y := by rw [← hcore_out x hx, ← hcore_out y hy]; exact hEq
        have hx_gt : ρ < ‖(x : Euc 2) - u₀‖ := by
          have hm : x.1 ∈ S_dp := ⟨(x, y), ⟨hxy, hD_eq⟩, rfl⟩
          have hnotB : x.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        have hy_gt : ρ < ‖(y : Euc 2) - u₀‖ := by
          have hm : y.1 ∈ S_dp := ⟨(y, x), ⟨hxy.symm, hD_eq.symm⟩, rfl⟩
          have hnotB : y.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        exact ⟨hx_gt, hy_gt, hD_eq⟩
      · exact False.elim (hno_cross y x (lt_of_not_ge hy) hx hEq.symm)
    · by_cases hy : ρ ≤ ‖(y : Euc 2) - u₀‖
      · exact False.elim (hno_cross x y (lt_of_not_ge hx) hy hEq)
      · right
        have hx_lt := lt_of_not_ge hx
        have hy_lt := lt_of_not_ge hy
        have h1 := hcore_in_chart x.1 hx_lt
        have h2 := hcore_in_chart y.1 hy_lt
        have he_eq : e_D (discCoreMap4D D'.disc x.1) = e_D (discCoreMap4D D'.disc y.1) := by
          rw [← smoothCap_core_eq_discCoreMap4D D'.disc x, ← smoothCap_core_eq_discCoreMap4D D'.disc y, hEq]
        rw [h1.2, h2.2] at he_eq
        have hc_eq : c_euc (ρ⁻¹ • (x.1 - u₀)) = c_euc (ρ⁻¹ • (y.1 - u₀)) :=
          smul_right_injective Euc4 hρ_pos.ne' (add_left_cancel he_eq)
        have hne_z : complexToEuc2CLE_A8.symm (ρ⁻¹ • (x.1 - u₀)) ≠
            complexToEuc2CLE_A8.symm (ρ⁻¹ • (y.1 - u₀)) := fun h => hxy (Subtype.ext <|
          sub_left_inj.mp (smul_right_injective (Euc 2) (inv_ne_zero hρ_pos.ne')
            (complexToEuc2CLE_A8.symm.injective h)))
        have hmk := complexTwoToEuc4CLE_A8.injective hc_eq
        obtain ⟨i, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ := (CdxUltra25NativeKink.multiKinkCore_eq_iff altBdy2KinkSign hne_z).mp hmk
        · refine ⟨i, Or.inl ⟨?_, ?_⟩⟩
          · have h1'' := congrArg complexToEuc2CLE_A8 h1'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h1''
            have h1''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h1''
            simpa [a_k, smul_inv_smul₀ hρ_pos.ne'] using h1'''
          · have h2'' := congrArg complexToEuc2CLE_A8 h2'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h2''
            have h2''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h2''
            simpa [b_k, smul_inv_smul₀ hρ_pos.ne'] using h2'''
        · refine ⟨i, Or.inr ⟨?_, ?_⟩⟩
          · have h1'' := congrArg complexToEuc2CLE_A8 h1'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h1''
            have h1''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h1''
            simpa [b_k, smul_inv_smul₀ hρ_pos.ne'] using h1'''
          · have h2'' := congrArg complexToEuc2CLE_A8 h2'
            rw [complexToEuc2CLE_A8.apply_symm_apply] at h2''
            have h2''' := congrArg (fun v : Euc 2 => u₀ + ρ • v) h2''
            simpa [a_k, smul_inv_smul₀ hρ_pos.ne'] using h2'''
  -- Compute exact signs at the 2 new double points in the single chart `e_D`:
  have hD'_core_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D'.disc) :=
    D'.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hchart_sign_const : ∀ i : Fin 2,
      orient.chartSign e_D (discCoreMap4D D'.disc (a_k i)) =
        orient.chartSign e_D (discCoreMap4D D'.disc (a_k 0)) := fun i => by
    have hconn : IsPreconnected e_D.source := by
      have hsrc_eq : e_D.source = e_D.symm '' (euc2ProdToEuc4 '' (Metric.ball u₀ r_D ×ˢ Metric.ball (0 : Euc 2) r_D)) := by
        rw [← heD_tgt]; exact e_D.symm_image_target_eq_source.symm
      rw [hsrc_eq]
      exact (((convex_ball u₀ r_D).isPreconnected.prod (convex_ball (0 : Euc 2) r_D).isPreconnected).image _
        euc2ProdToEuc4CLM.continuous.continuousOn).image _ (heD_tgt ▸ e_D.continuousOn_symm)
    exact extSphere_chartSign_const_of_isPreconnected orient heD_max hconn Subset.rfl
      (hcore_in_chart (a_k i) (by linarith [ha_dist i])).1
      (hcore_in_chart (a_k 0) (by linarith [ha_dist 0])).1
  let c₀ : ℤ := orient.chartSign e_D (discCoreMap4D D'.disc (a_k 0))
  have hc₀_pm : c₀ = 1 ∨ c₀ = -1 :=
    orient.chartSign_eq_pm_one e_D heD_max _ (hcore_in_chart (a_k 0) (by linarith [ha_dist 0])).1
  have hnew_sign : ∀ i : Fin 2,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (a_k i) (b_k i) =
        c₀ * (if altBdy2KinkSign i then (1 : ℤ) else -1) := fun i => by
    have h1 := hcore_in_chart (a_k i) (by linarith [ha_dist i])
    rw [manifoldTransverseSign4D_eq_of_chart orient hD'_core_sm.contMDiffAt hD'_core_sm.contMDiffAt
      (hab_eq i) heD_max h1.1, hchart_sign_const i]
    congr 1
    have hfd_at : ∀ u : Euc 2, ‖u - u₀‖ < ρ →
        fderiv ℝ (e_D ∘ discCoreMap4D D'.disc) u = fderiv ℝ c_euc (ρ⁻¹ • (u - u₀)) := fun u hu => by
      have hO : IsOpen {q : Euc 2 | ‖q - u₀‖ < ρ} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      have hev : (e_D ∘ discCoreMap4D D'.disc) =ᶠ[𝓝 u] fun q => z₀4 + ρ • c_euc (ρ⁻¹ • (q - u₀)) :=
        Filter.eventually_of_mem (hO.mem_nhds hu) fun q hq => (hcore_in_chart q hq).2
      rw [hev.fderiv_eq]
      have hc_diff : DifferentiableAt ℝ c_euc (ρ⁻¹ • (u - u₀)) :=
        (complexTwoToEuc4CLE_A8.contDiff.comp
          ((CdxUltra25NativeKink.contDiff_multiKinkCore altBdy2KinkSign).comp complexToEuc2CLE_A8.symm.contDiff)
          |>.differentiable (by simp) _)
      have hd1 : HasFDerivAt (fun q : Euc 2 => ρ⁻¹ • (q - u₀)) (ρ⁻¹ • ContinuousLinearMap.id ℝ (Euc 2)) u :=
        ((hasFDerivAt_id u).sub_const u₀).const_smul ρ⁻¹
      have hd2 := ((hc_diff.hasFDerivAt.comp u hd1).const_smul ρ).const_add z₀4
      have hfun : (fun q : Euc 2 => z₀4 + ρ • c_euc (ρ⁻¹ • (q - u₀))) =
          fun q => z₀4 + (ρ • c_euc ∘ fun x => ρ⁻¹ • (x - u₀)) q := rfl
      rw [hfun, hd2.fderiv]
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
    unfold transverseSign
    have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e_D ∘ discCoreMap4D D'.disc)
        (e_D ∘ discCoreMap4D D'.disc) (a_k i) (b_k i) =
      transverseDiffMap (show 2 + 2 = 4 by norm_num) c_euc c_euc
        (complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP 2 i true))
        (complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP 2 i false)) := by
      unfold transverseDiffMap
      rw [hfd_at (a_k i) (by linarith [ha_dist i]), hfd_at (b_k i) (by linarith [hb_dist i])]
      simp only [a_k, b_k, add_sub_cancel_left, inv_smul_smul₀ hρ_pos.ne']
    rw [htd, det_transverseDiffMap_multiKinkCore_euc altBdy2KinkSign i]
    cases altBdy2KinkSign i <;> norm_num
  have hnew_sign_swap : ∀ i : Fin 2,
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) (b_k i) (a_k i) =
        c₀ * (if altBdy2KinkSign i then (1 : ℤ) else -1) := fun i =>
    (manifoldTransverseSign4D_symm orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc)
      (a_k i) (b_k i) (hab_eq i)).trans (hnew_sign i)
  -- Exact sign agreement on `D`'s old DPs (outside `ball u₀ ρ`):
  have hold_sign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      ρ < ‖(x : Euc 2) - u₀‖ → ρ < ‖(y : Euc 2) - u₀‖ →
      manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) x.1 y.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 := by
    intro x y hxy hEq hx hy
    obtain ⟨hx_o, hy_o⟩ := smoothCap_core_dp_open D hxy hEq
    have hnh : ∀ u : Euc 2, u ∈ OpenD2 → ρ < ‖u - u₀‖ → discCoreMap4D D'.disc =ᶠ[𝓝 u] discCoreMap4D D.disc :=
      fun u hu_o hu_gt => by
        have hO : IsOpen (OpenD2 ∩ {q : Euc 2 | ρ < ‖q - u₀‖}) :=
          Metric.isOpen_ball.inter (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
        filter_upwards [hO.mem_nhds ⟨hu_o, hu_gt⟩] with q ⟨hq_o, hq_gt⟩
        rw [← smoothCap_core_eq_discCoreMap4D D'.disc ⟨q, ball_subset_closedBall hq_o⟩,
          ← smoothCap_core_eq_discCoreMap4D D.disc ⟨q, ball_subset_closedBall hq_o⟩]
        exact hcore_out ⟨q, ball_subset_closedBall hq_o⟩ hq_gt.le
    exact manifoldTransverseSign4D_congr_nhds orient (hnh x.1 hx_o hx) (hnh y.1 hy_o hy)
  -- Build equivalence `orderedDPSet4D D ⊕ (Fin 2 × Bool) ≃ orderedDPSet4D D'`!
  have hS_fin : (orderedDPSet4D (discCoreMap4D D.disc)).Finite := by
    refine (hD_fin.image (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1))).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), ?_⟩, rfl⟩
    rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
  have hS'_fin : (orderedDPSet4D (discCoreMap4D D'.disc)).Finite := by
    let T_new : Set (Euc 2 × Euc 2) :=
      (⋃ i : Fin 2, {(a_k i, b_k i), (b_k i, a_k i)})
    have hT_fin : T_new.Finite := Set.finite_iUnion fun i => (Set.finite_singleton _).insert _
    refine (hS_fin.union hT_fin).subset ?_
    rintro ⟨u, v⟩ ⟨hu, hv, huv, hEq⟩
    have hEqC : D'.disc.core ⟨u, hu⟩ = D'.disc.core ⟨v, hv⟩ := by
      rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
    rcases hDP_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC with
      ⟨_, _, hD⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left; refine ⟨hu, hv, huv, ?_⟩
      rw [← smoothCap_core_eq_discCoreMap4D D.disc ⟨u, hu⟩, ← smoothCap_core_eq_discCoreMap4D D.disc ⟨v, hv⟩]; exact hD
    · right; exact mem_iUnion.mpr ⟨i, Or.inl rfl⟩
    · right; exact mem_iUnion.mpr ⟨i, Or.inr rfl⟩
  -- Distinctness among the 4 new DP endpoints:
  have hdp_distinct : ∀ (i j : Fin 2) (s₁ s₂ : Bool),
      (if s₁ then a_k i else b_k i) = (if s₂ then a_k j else b_k j) → i = j ∧ s₁ = s₂ := by
    intro i j s₁ s₂ hEq
    have hEq' : complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP 2 i s₁) =
        complexToEuc2CLE_A8 (CdxUltra25NativeKink.multiKinkDP 2 j s₂) := by
      apply smul_right_injective (Euc 2) hρ_pos.ne'
      apply add_left_cancel (a := u₀)
      cases s₁ <;> cases s₂ <;> simpa [a_k, b_k] using hEq
    have hC := complexToEuc2CLE_A8.injective hEq'
    by_cases hij : i = j
    · subst hij
      refine ⟨rfl, ?_⟩
      cases s₁ <;> cases s₂
      · rfl
      · exact absurd hC.symm (CdxUltra25NativeKink.multiKinkDP_ne i)
      · exact absurd hC (CdxUltra25NativeKink.multiKinkDP_ne i)
      · rfl
    · exfalso
      have h1 := CdxUltra25NativeKink.multiKinkDP_mem_ball i s₁
      have h2 := CdxUltra25NativeKink.multiKinkDP_mem_ball j s₂
      rw [← hC] at h2
      exact Set.disjoint_left.mp (CdxUltra25NativeKink.multiKink_disks_disjoint hij)
        (ball_subset_closedBall (Metric.ball_subset_ball (by linarith [CdxUltra25NativeKink.multiKinkRadius_pos 2]) h1))
        (ball_subset_closedBall (Metric.ball_subset_ball (by linarith [CdxUltra25NativeKink.multiKinkRadius_pos 2]) h2))
  have hBalEq : discSelfInterSignSum orient D'.disc = discSelfInterSignSum orient D.disc := by
    let _ : Fintype (orderedDPSet4D (discCoreMap4D D.disc)) := hS_fin.fintype
    let _ : Fintype (orderedDPSet4D (discCoreMap4D D'.disc)) := hS'_fin.fintype
    have hdef : ∀ (D₀ : CInfFramedDisc b) (h₀ : (orderedDPSet4D (discCoreMap4D D₀)).Finite),
        discSelfInterSignSum orient D₀ =
          (∑ p ∈ h₀.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D D₀) p.1 p.2) / 2 := by
      intro D₀ h₀; unfold discSelfInterSignSum selfInterSignSum4D
      rw [show (fun x : Euc 2 => D₀.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D₀ from rfl,
        dite_eq_left_of_eq_true (eq_true h₀)]
    rw [hdef D'.disc hS'_fin, hdef D.disc hS_fin]
    let toD' : orderedDPSet4D (discCoreMap4D D.disc) ⊕ (Fin 2 × Bool) → orderedDPSet4D (discCoreMap4D D'.disc)
      | Sum.inl p => ⟨p.1, by
          rcases p with ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
          have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
            rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
          have hu_gt : ρ < ‖u - u₀‖ := by
            have hm : u ∈ S_dp := ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
            have hnotB : u ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
          have hv_gt : ρ < ‖v - u₀‖ := by
            have hm : v ∈ S_dp := ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
            have hnotB : v ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
          refine ⟨hu, hv, huv, ?_⟩
          rw [← smoothCap_core_eq_discCoreMap4D D'.disc ⟨u, hu⟩, ← smoothCap_core_eq_discCoreMap4D D'.disc ⟨v, hv⟩,
            hcore_out ⟨u, hu⟩ hu_gt.le, hcore_out ⟨v, hv⟩ hv_gt.le]; exact hEqC⟩
      | Sum.inr (i, false) => ⟨(a_k i, b_k i),
          ⟨ball_subset_closedBall (ha_open i), ball_subset_closedBall (hb_open i), ha_ne_b i, hab_eq i⟩⟩
      | Sum.inr (i, true) => ⟨(b_k i, a_k i),
          ⟨ball_subset_closedBall (hb_open i), ball_subset_closedBall (ha_open i), (ha_ne_b i).symm, (hab_eq i).symm⟩⟩
    have hto_bij : Function.Bijective toD' := by
      constructor
      · intro s₁ s₂ hEq
        cases s₁ with
        | inl p₁ =>
          cases s₂ with
          | inl p₂ => exact congrArg Sum.inl (Subtype.ext (by simpa [toD'] using congrArg Subtype.val hEq))
          | inr q₂ =>
            exfalso
            have hm : p₁.1.1 ∈ S_dp := by
              refine ⟨(⟨p₁.1.1, p₁.2.1⟩, ⟨p₁.1.2, p₁.2.2.1⟩),
                ⟨fun h => p₁.2.2.2.1 (congrArg Subtype.val h), ?_⟩, rfl⟩
              rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact p₁.2.2.2.2
            have hnotB : p₁.1.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
            rcases q₂ with ⟨i, b₂⟩
            cases b₂ <;> {
              have hv := congrArg (fun z : orderedDPSet4D (discCoreMap4D D'.disc) => z.1.1) hEq
              dsimp only [toD'] at hv; rw [hv] at hnotB
              linarith [ha_dist i, hb_dist i, h2ρ_lt_rdp] }
        | inr q₁ =>
          cases s₂ with
          | inl p₂ =>
            exfalso
            have hm : p₂.1.1 ∈ S_dp := by
              refine ⟨(⟨p₂.1.1, p₂.2.1⟩, ⟨p₂.1.2, p₂.2.2.1⟩),
                ⟨fun h => p₂.2.2.2.1 (congrArg Subtype.val h), ?_⟩, rfl⟩
              rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact p₂.2.2.2.2
            have hnotB : p₂.1.1 ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
            rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB
            rcases q₁ with ⟨i, b₁⟩
            cases b₁ <;> {
              have hv := congrArg (fun z : orderedDPSet4D (discCoreMap4D D'.disc) => z.1.1) hEq
              dsimp only [toD'] at hv; rw [← hv] at hnotB
              linarith [ha_dist i, hb_dist i, h2ρ_lt_rdp] }
          | inr q₂ =>
            rcases q₁ with ⟨i, b₁⟩; rcases q₂ with ⟨j, b₂⟩
            have hv := congrArg (fun z : orderedDPSet4D (discCoreMap4D D'.disc) => z.1.1) hEq
            cases b₁ <;> cases b₂
            · have := hdp_distinct i j true true hv; simp [this.1]
            · have := hdp_distinct i j true false hv; exact absurd this.2 (by decide)
            · have := hdp_distinct i j false true hv; exact absurd this.2 (by decide)
            · have := hdp_distinct i j false false hv; simp [this.1]
      · rintro ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D'.disc.core ⟨u, hu⟩ = D'.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        rcases hDP_iff ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC with
          ⟨_, _, hD⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · refine ⟨Sum.inl ⟨(u, v), ⟨hu, hv, huv, ?_⟩⟩, Subtype.ext rfl⟩
          rw [← smoothCap_core_eq_discCoreMap4D D.disc ⟨u, hu⟩, ← smoothCap_core_eq_discCoreMap4D D.disc ⟨v, hv⟩]; exact hD
        · exact ⟨Sum.inr (i, false), Subtype.ext rfl⟩
        · exact ⟨Sum.inr (i, true), Subtype.ext rfl⟩
    have hsum_eq :
        (∑ p ∈ hS'_fin.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc) p.1 p.2) =
        (∑ p ∈ hS_fin.toFinset, manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1 p.2) := by
      rw [sum_toFinset_eq_fintype_sum hS'_fin, sum_toFinset_eq_fintype_sum hS_fin,
        ← Equiv.sum_comp (Equiv.ofBijective toD' hto_bij), Fintype.sum_sum_type,
        Fintype.sum_prod_type]
      have h1 : ∀ p : orderedDPSet4D (discCoreMap4D D.disc),
          manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc)
            (toD' (Sum.inl p)).1.1 (toD' (Sum.inl p)).1.2 =
          manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) p.1.1 p.1.2 := by
        rintro ⟨⟨u, v⟩, hu, hv, huv, hEq⟩
        have hEqC : D.disc.core ⟨u, hu⟩ = D.disc.core ⟨v, hv⟩ := by
          rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hEq
        have hu_gt : ρ < ‖u - u₀‖ := by
          have hm : u ∈ S_dp := ⟨(⟨u, hu⟩, ⟨v, hv⟩), ⟨fun h => huv (congrArg Subtype.val h), hEqC⟩, rfl⟩
          have hnotB : u ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        have hv_gt : ρ < ‖v - u₀‖ := by
          have hm : v ∈ S_dp := ⟨(⟨v, hv⟩, ⟨u, hu⟩), ⟨fun h => huv (congrArg Subtype.val h).symm, hEqC.symm⟩, rfl⟩
          have hnotB : v ∉ Metric.ball u₀ r_dp := fun hb => hrdp_sub hb hm
          rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnotB; linarith [h2ρ_lt_rdp]
        exact hold_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqC hu_gt hv_gt
      have h2 : (∑ i : Fin 2, ∑ b : Bool,
          manifoldTransverseSign4D orient (discCoreMap4D D'.disc) (discCoreMap4D D'.disc)
            (toD' (Sum.inr (i, b))).1.1 (toD' (Sum.inr (i, b))).1.2) = 0 := by
        simp only [Fin.sum_univ_two, Fintype.sum_bool, toD', hnew_sign, hnew_sign_swap, altBdy2KinkSign,
          Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte, Bool.false_eq_true]
        ring
      simp only [Equiv.ofBijective_apply, h1, h2, add_zero]
    rw [hsum_eq]
  -- Assemble all conclusions!
  have hD'_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.disc.core p.1 = D'.disc.core p.2}.Finite := by
    have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun _ _ h => Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine (hS'_fin.preimage hinj.injOn).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, hEq⟩
    refine ⟨x.2, y.2, fun h => hxy (Subtype.ext h), ?_⟩
    rw [← smoothCap_core_eq_discCoreMap4D, ← smoothCap_core_eq_discCoreMap4D]; exact hEq
  have hcore_old_avoid : ∀ x : ClosedD2, ‖(x : Euc 2) - u₀‖ ≤ ρ → D.disc.core x ∉ Z_avoid := fun x hx => by
    have hmem : euc2ProdToEuc4 (x.1, 0) ∈ Metric.ball (euc2ProdToEuc4 (u₀, 0)) r_good := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : euc2ProdToEuc4 (x.1, 0) - euc2ProdToEuc4 (u₀, 0) = euc2ProdToEuc4 (x.1 - u₀, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 (x.1 - u₀, 0)‖ ^ 2 = ‖x.1 - u₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, euc2_norm_sq_expand]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hn : ‖euc2ProdToEuc4 (x.1 - u₀, 0)‖ = ‖x.1 - u₀‖ := by
        nlinarith [norm_nonneg (euc2ProdToEuc4 (x.1 - u₀, 0)), norm_nonneg (x.1 - u₀)]
      rw [hn]; nlinarith [h2ρ_Mk_lt_rgood, hMk_ge1, hρ_pos]
    have hg := hrgood_sub hmem
    have h0 : D.disc.extMap (euc2ProdToEuc4 (x.1, 0)) = D.disc.core x :=
      D.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [Set.mem_preimage, h0] at hg
    exact hg.1
  refine ⟨ρ, D', hρ_pos, h2ρ_u₀_lt1, hfr_out, hcore_out, hcore_old_avoid, hcore_in_avoid, ?_, hD'_open_sub,
    ?_, hD'_fin, ?_, hBalEq,
    ⟨⟨a_k 0, ball_subset_closedBall (ha_open 0)⟩, ⟨b_k 0, ball_subset_closedBall (hb_open 0)⟩,
      fun h => ha_ne_b 0 (congrArg Subtype.val h), by
        rw [smoothCap_core_eq_discCoreMap4D, smoothCap_core_eq_discCoreMap4D]; exact hab_eq 0⟩⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨q, hq, _, _⟩ := hKS_handle p
    exact ⟨q, (D.disc.extMap_eq q).symm.trans (congrArg D.disc.extMap hq.symm)⟩
  · -- Self-transversality (`cap_sign`):
    intro x y hxy hEq
    rcases hDP_iff x y hxy hEq with ⟨hx, hy, hD⟩ | ⟨i, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · rw [hold_sign x y hxy hD hx hy]; exact hD_sign x y hxy hD
    · rw [hx, hy, hnew_sign i]
      rcases hc₀_pm with h1 | h1 <;> rw [h1] <;> cases altBdy2KinkSign i <;> norm_num
    · rw [hx, hy, hnew_sign_swap i]
      rcases hc₀_pm with h1 | h1 <;> rw [h1] <;> cases altBdy2KinkSign i <;> norm_num
  · -- Triple-freeness (`cap_no_triple`):
    intro x y z hxy hxz hyz hEq1 hEq2
    rcases hDP_iff x y hxy hEq1 with ⟨hx1, _, hD1⟩ | ⟨i, ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩⟩
    · rcases hDP_iff x z hxz hEq2 with ⟨_, _, hD2⟩ | ⟨j, ⟨hx2, _⟩ | ⟨hx2, _⟩⟩
      · exact hD_nt x y z hxy hxz hyz hD1 hD2
      · rw [hx2] at hx1; linarith [ha_dist j]
      · rw [hx2] at hx1; linarith [hb_dist j]
    · rcases hDP_iff x z hxz hEq2 with ⟨hx2, _, _⟩ | ⟨j, ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩⟩
      · rw [hx1] at hx2; linarith [ha_dist i]
      · have hij := (hdp_distinct i j true true (hx1.symm.trans hx2)).1
        subst hij; exact hyz (Subtype.ext (hy1.trans hz2.symm))
      · exact absurd (hdp_distinct i j true false (hx1.symm.trans hx2)).2 (by decide)
    · rcases hDP_iff x z hxz hEq2 with ⟨hx2, _, _⟩ | ⟨j, ⟨hx2, hz2⟩ | ⟨hx2, hz2⟩⟩
      · rw [hx1] at hx2; linarith [hb_dist i]
      · exact absurd (hdp_distinct i j false true (hx1.symm.trans hx2)).2 (by decide)
      · have hij := (hdp_distinct i j false false (hx1.symm.trans hx2)).1
        subst hij; exact hyz (Subtype.ext (hy1.trans hz2.symm))

end Balanced2Kink

#print axioms cdxUltra25_exists_cap_insert_balanced_2kink_4d
end Poincare4DModern.Core
