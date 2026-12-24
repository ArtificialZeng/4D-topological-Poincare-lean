import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ChartOrientation5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_CanonicalLiftModelCertificate5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The nonzero orientation sign of a smooth coordinate transition is
constant on any connected subdomain. This is needed for comparing endpoint
orientations after moving along a guide, not just at one chart point. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

theorem step3_derivativeDet_same_sign_of_preconnected
    {n : ℕ} {U S : Set (Euc n)} (hU : IsOpen U)
    (hS : IsPreconnected S) (hSU : S⊆U)
    {F : Euc n → Euc n} (hF : ContDiffOn ℝ ∞ F U)
    (hreg : ∀ z∈S, LinearMap.det (fderiv ℝ F z).toLinearMap ≠ 0)
    {x y : Euc n} (hx : x∈S) (hy : y∈S) :
    0 < LinearMap.det (fderiv ℝ F x).toLinearMap ↔
      0 < LinearMap.det (fderiv ℝ F y).toLinearMap := by
  let d : Euc n→ℝ := fun z => LinearMap.det (fderiv ℝ F z).toLinearMap
  have hdc : ContinuousOn d U := by
    exact ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hU (by simp))
  let A := U ∩ d ⁻¹' Ioi 0
  let B := U ∩ d ⁻¹' Iio 0
  have hAo : IsOpen A := hdc.isOpen_inter_preimage hU isOpen_Ioi
  have hBo : IsOpen B := hdc.isOpen_inter_preimage hU isOpen_Iio
  have hcov : S⊆A∪B := by
    intro z hz
    rcases lt_or_gt_of_ne (hreg z hz) with hn|hp
    · exact Or.inr ⟨hSU hz,hn⟩
    · exact Or.inl ⟨hSU hz,hp⟩
  have hab : ¬ ((S∩A).Nonempty ∧ (S∩B).Nonempty) := by
    rintro ⟨ha,hb⟩
    obtain ⟨z,hz,hza,hzb⟩ := hS A B hAo hBo hcov ha hb
    have hp : 0<d z := hza.2
    have hn : d z<0 := hzb.2
    exact (not_lt_of_ge hp.le) hn
  change 0<d x ↔ 0<d y
  constructor
  · intro hp
    by_contra hn
    exact hab ⟨⟨x,hx,hSU hx,hp⟩,⟨y,hy,hSU hy,lt_of_le_of_ne (le_of_not_gt hn) (hreg y hy)⟩⟩
  · intro hp
    by_contra hn
    exact hab ⟨⟨y,hy,hSU hy,hp⟩,⟨x,hx,hSU hx,lt_of_le_of_ne (le_of_not_gt hn) (hreg x hx)⟩⟩

/-- Both exact model arch crossings are transverse and opposite after
lifting into any of the actual Whitney collar charts. -/
theorem step3_liftedModelArchSigns
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    (E : Euc4→M)
    (hE : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E whitneyModelOuterThickOpen)
    (hbij : ∀ z∈whitneyModelOuterThickOpen,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E z) ∘ E) z))
    (hinj : Set.InjOn E whitneyModelOuterThickOpen)
    {m : ℕ} (hm : 1≤m)
    (hR : thinSuperEllipsoidArchHitRadius m (1/4096) < 1+1/4096) :
    let pNeg : Euc 2 := WithLp.toLp 2 ![0,-thinSuperEllipsoidArchHitRadius m (1/4096)]
    let pPos : Euc 2 := WithLp.toLp 2 ![0,thinSuperEllipsoidArchHitRadius m (1/4096)]
    let wNeg := thinSuperEllipsoidArchNegPt m (1/4096) hm (by norm_num)
    let wPos := thinSuperEllipsoidArchPosPt m (1/4096) hm (by norm_num)
    let L := thinSuperEllipsoidSphere4D m (1/4096) hm (by norm_num) (by norm_num)
    manifoldTransverseSign4D orient (E ∘ archSheet4D) (E ∘ sphereLocalCoreMap4D L wNeg)
      pNeg (sphereLocalCoord4D wNeg) ≠ 0 ∧
    manifoldTransverseSign4D orient (E ∘ archSheet4D) (E ∘ sphereLocalCoreMap4D L wNeg)
      pNeg (sphereLocalCoord4D wNeg) =
      -manifoldTransverseSign4D orient (E ∘ archSheet4D) (E ∘ sphereLocalCoreMap4D L wPos)
      pPos (sphereLocalCoord4D wPos) := by
  intro pNeg pPos wNeg wPos L
  let R := thinSuperEllipsoidArchHitRadius m (1/4096)
  have hRp : 0<R := mul_pos (by norm_num)
    (thinSuperEllipsoidArchXVal_pos hm (by norm_num : (0:ℝ)<1/4096))
  let F : ℝ→Euc4 := fun t => archSheet4D (WithLp.toLp 2 ![(0:ℝ),t])
  have hFc : Continuous F := contDiff_archSheet4D.continuous.comp
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> first | exact continuous_const | exact continuous_id))
  let S := F '' Icc (-R) R
  have hSc : IsPreconnected S := isPreconnected_Icc.image F hFc.continuousOn
  have hST : S⊆whitneyModelOuterThickOpen := by
    rintro _ ⟨t,ht,rfl⟩
    apply (show whitneyModelBigCollar⊆whitneyModelOuterThickOpen from by
      rw [← whitneyBigCollarTubeParam_image_Q3Closed_one]
      exact (Set.image_mono (Set.prod_mono Subset.rfl fun y hy =>
        lt_of_le_of_lt (show q3Gauge y≤1 from hy) (by norm_num))).trans
        whitneyBigCollarTubeParam_image_open_subset_outerThickOpen)
    apply thinBox_1_4096_subset_bigCollar
    simp only [Set.mem_setOf_eq,F,archSheet4D,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three]
    change |(0:ℝ)|<1/4096 ∧ 13/8-1/4096<2-2*0^2 ∧ 2-2*0^2<3+1/4096 ∧ t^2+0^2<(1+1/4096)^2
    have ht' : |t|≤R := abs_le.mpr ht
    refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
    rw [zero_pow (by decide : 2≠0),add_zero,← sq_abs t]
    exact sq_lt_sq' (by linarith [abs_nonneg t]) (ht'.trans_lt hR)
  have hsNeg : archSheet4D pNeg∈S := ⟨-R,⟨le_rfl,by linarith⟩,rfl⟩
  have hsPos : archSheet4D pPos∈S := ⟨R,⟨by linarith,le_rfl⟩,rfl⟩
  have hEqNeg : archSheet4D pNeg = sphereLocalCoreMap4D L wNeg (sphereLocalCoord4D wNeg) := by
    rw [sphereLocalCoreMap4D_apply_coord]
    exact (thinSuperEllipsoidArchNegPt_core_eq hm (by norm_num) (by norm_num)).symm
  have hEqPos : archSheet4D pPos = sphereLocalCoreMap4D L wPos (sphereLocalCoord4D wPos) := by
    rw [sphereLocalCoreMap4D_apply_coord]
    exact (thinSuperEllipsoidArchPosPt_core_eq hm (by norm_num) (by norm_num)).symm
  have hLsm (w : SphereS2) : ContDiff ℝ ∞ (sphereLocalCoreMap4D L w) :=
    (contDiff_thinSuperEllipsoidExt m (1/4096)).comp
      ((contDiff_sphereLocalParam4D w).prodMk contDiff_const)
  exact step3_oppositeTransverseSigns_chart_transport orient
    isOpen_whitneyModelOuterThickOpen hSc hST E hE hbij hinj
    contDiff_archSheet4D.contDiffAt contDiff_archSheet4D.contDiffAt
    (hLsm wNeg).contDiffAt (hLsm wPos).contDiffAt hEqNeg hEqPos hsNeg hsPos
    (archSheet_thinSuperEllipsoid_neg_transverseSign_eq_one hm (by norm_num) (by norm_num))
    (archSheet_thinSuperEllipsoid_pos_transverseSign_eq_neg_one hm (by norm_num) (by norm_num))

#print axioms step3_derivativeDet_same_sign_of_preconnected
#print axioms step3_liftedModelArchSigns
end Poincare4DModern.Outer
