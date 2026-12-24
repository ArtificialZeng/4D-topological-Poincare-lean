import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52A_LowSweepStandardPuncture4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_03A_FixedCompactHelpers

set_option maxSynthPendingDepth 3

noncomputable section


/-! Positive normal thickness of the standard round punctured low sweep.
The two normal directions are the large meridian radius and the second
factor's transverse coordinate. This constructs an injective smooth
map on the literal four-dimensional model domain, retaining clearance
from any closed set already avoided by its core. It does not fix a
prescribed attaching seam. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
private theorem rotByUnit_norm (a u : Euc 2) (ha : ‖a‖ = 1) :
    ‖cdxUltra25_rotByUnit a u‖ = ‖u‖ := by
  have h := EuclideanSpace.norm_sq_eq a
  rw [ha,Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs,sq_abs,one_pow] at h
  have hsq : ‖cdxUltra25_rotByUnit a u‖^2 = ‖u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,cdxUltra25_rotByUnit,
      WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one]
    calc
      _ = (a 0 ^ 2 + a 1 ^ 2)*(u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = _ := by rw [← h]; ring
  nlinarith [norm_nonneg (cdxUltra25_rotByUnit a u),norm_nonneg u]

private theorem rotByUnit_left_inv (a u : Euc 2) (ha : ‖a‖ = 1) :
    cdxUltra25_rotByUnit (WithLp.toLp 2 ![a 0,-a 1]) (cdxUltra25_rotByUnit a u) = u := by
  have h := EuclideanSpace.norm_sq_eq a
  rw [ha,Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs,sq_abs,one_pow] at h
  ext i; fin_cases i
  · change a 0*(a 0*u 0-a 1*u 1)-(-a 1)*(a 1*u 0+a 0*u 1)=u 0
    calc
      _ = (a 0^2+a 1^2)*u 0 := by ring
      _ = _ := by rw [← h]; ring
  · change -a 1*(a 0*u 0-a 1*u 1)+a 0*(a 1*u 0+a 0*u 1)=u 1
    calc
      _ = (a 0^2+a 1^2)*u 1 := by ring
      _ = _ := by rw [← h]; ring

private theorem rotByUnit_injective (a : Euc 2) (ha : ‖a‖ = 1) :
    Injective (cdxUltra25_rotByUnit a) :=
  Function.LeftInverse.injective (fun u => rotByUnit_left_inv a u ha)

private theorem rotByUnit_base (a : Euc 2) :
    cdxUltra25_rotByUnit a torusBaseE0 = a := by
  ext i; fin_cases i <;> simp [cdxUltra25_rotByUnit,torusBaseE0]

private theorem rotByUnit_contDiff (a : Euc 2) :
    ContDiff ℝ ∞ (cdxUltra25_rotByUnit a) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)



/-- Independent normal directions of the large sweep. -/
def cdxUltra25_lowSweepNormal (α : ℝ) (a b : Euc 2)
    (p : (Euc 2 × Euc 2) × Euc 2) : Euc4 :=
  euc2ProdToEuc4
    (((outCorT1Center α) 0 + (3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 0) •
      cdxUltra25_rotByUnit a p.1.1,
    WithLp.toLp 2 ![-((outCorT1Center α) 1 + (3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 1),p.2 1])

theorem cdxUltra25_lowSweepNormal_zero (α : ℝ) (a b : Euc 2) (p : Euc 2 × Euc 2) :
    cdxUltra25_lowSweepNormal α a b (p,0) = cdxUltra25_rotatedLowSweep α a b p := by
  unfold cdxUltra25_lowSweepNormal cdxUltra25_rotatedLowSweep cdxUltra25_lowSweep
  congr 1
  apply Prod.ext
  · simp
  · ext i; fin_cases i <;> simp [torusAntiE0]

theorem cdxUltra25_lowSweepNormal_contDiff (α : ℝ) (a b : Euc 2) :
    ContDiff ℝ ∞ (cdxUltra25_lowSweepNormal α a b) := by
  let T := (Euc 2 × Euc 2) × Euc 2
  have hq : ContDiff ℝ ∞ (fun p : T => cdxUltra25_rotByUnit b p.1.2) :=
    (rotByUnit_contDiff b).comp (contDiff_snd.comp contDiff_fst)
  have hq0 : ContDiff ℝ ∞ (fun p : T => (cdxUltra25_rotByUnit b p.1.2) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hq
  have hq1 : ContDiff ℝ ∞ (fun p : T => (cdxUltra25_rotByUnit b p.1.2) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hq
  have hn0 : ContDiff ℝ ∞ (fun p : T => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have hn1 : ContDiff ℝ ∞ (fun p : T => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hp : ContDiff ℝ ∞ (fun p : T => cdxUltra25_rotByUnit a p.1.1) :=
    (rotByUnit_contDiff a).comp (contDiff_fst.comp contDiff_fst)
  have hr1 : ContDiff ℝ ∞ (fun p : T => (outCorT1Center α) 0 +
      (3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 0) :=
    contDiff_const.add ((contDiff_const.add hn0).mul hq0)
  have hr2 : ContDiff ℝ ∞ (fun p : T => -((outCorT1Center α) 1 +
      (3/4 + p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 1)) :=
    (contDiff_const.add ((contDiff_const.add hn0).mul hq1)).neg
  have hs : ContDiff ℝ ∞ (fun p : T => WithLp.toLp 2
      ![-((outCorT1Center α) 1+(3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 1),p.2 1]) := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro i; fin_cases i
    · exact hr2
    · exact hn1
  exact euc2ProdToEuc4CLM.contDiff.comp ((hr1.smul hp).prodMk hs)

private lemma normal_center_bound53 (α : ℝ) :
    (63/64:ℝ) ≤ outCorT1Center α 0 := by
  have h := abs_le.mp (Real.abs_sin_le_one α)
  simp [outCorT1Center]
  linarith

private theorem normal_first_pos53 (α : ℝ) (b : Euc 2) (p : (Euc 2 × Euc 2) × Euc 2)
    (hb : ‖b‖ = 1) (hp : ‖p.1.2‖ = 1) (hn : ‖p.2‖ ≤ 1/8) :
    0 < outCorT1Center α 0+(3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 0 := by
  have h0 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.2 0).trans hn)
  have h1 := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le
    (cdxUltra25_rotByUnit b p.1.2) 0).trans
      (le_of_eq ((rotByUnit_norm b p.1.2 hb).trans hp)))
  have hmul := mul_nonneg (show 0 ≤ 3/4+p.2 0 by linarith)
      (show 0 ≤ (cdxUltra25_rotByUnit b p.1.2) 0+1 by linarith)
  nlinarith [normal_center_bound53 α]

private def normalDecodeRadial53 (α : ℝ) (z : Euc4) : Euc 2 :=
  WithLp.toLp 2 ![‖euc4FstCLM z‖ - outCorT1Center α 0,
    -(euc4SndCLM z) 0 - outCorT1Center α 1]

private lemma normal_decode_radial53 (α : ℝ) (a b : Euc 2) (p : (Euc 2 × Euc 2) × Euc 2)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p.1.1‖ = 1)
    (hq : ‖p.1.2‖ = 1) (hn : ‖p.2‖ ≤ 1/8) :
    normalDecodeRadial53 α (cdxUltra25_lowSweepNormal α a b p) =
      (3/4+p.2 0) • cdxUltra25_rotByUnit b p.1.2 := by
  have hF : ‖euc4FstCLM (cdxUltra25_lowSweepNormal α a b p)‖ =
      outCorT1Center α 0+(3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 0 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg
      (normal_first_pos53 α b p hb hq hn).le,rotByUnit_norm a p.1.1 ha,hp,mul_one]
  ext i; fin_cases i
  · change ‖euc4FstCLM (cdxUltra25_lowSweepNormal α a b p)‖-outCorT1Center α 0 =
      (3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 0
    rw [hF]; ring
  · change -((euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) 0-outCorT1Center α 1 =
      (3/4+p.2 0)*(cdxUltra25_rotByUnit b p.1.2) 1
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simp

theorem cdxUltra25_lowSweepNormal_injOn (α : ℝ) (a b : Euc 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    InjOn (cdxUltra25_lowSweepNormal α a b)
      ((sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1) ×ˢ closedBall (0:Euc 2) (1/8)) := by
  intro x hx y hy he
  have hx1 := mem_sphere_zero_iff_norm.mp hx.1.1
  have hx2 := mem_sphere_zero_iff_norm.mp hx.1.2
  have hxn := mem_closedBall_zero_iff.mp hx.2
  have hy1 := mem_sphere_zero_iff_norm.mp hy.1.1
  have hy2 := mem_sphere_zero_iff_norm.mp hy.1.2
  have hyn := mem_closedBall_zero_iff.mp hy.2
  have hx0 : 0 < 3/4+x.2 0 := by
    linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.2 0).trans hxn)).1]
  have hy0 : 0 < 3/4+y.2 0 := by
    linarith [(abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y.2 0).trans hyn)).1]
  have hr := congrArg (normalDecodeRadial53 α) he
  rw [normal_decode_radial53 α a b x ha hb hx1 hx2 hxn,
    normal_decode_radial53 α a b y ha hb hy1 hy2 hyn] at hr
  have hN := congrArg norm hr
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hx0.le,Real.norm_of_nonneg hy0.le,
    rotByUnit_norm b x.1.2 hb,rotByUnit_norm b y.1.2 hb,hx2,hy2,mul_one,mul_one] at hN
  have hn0 : x.2 0 = y.2 0 := by linarith
  rw [hn0] at hr
  have hq : x.1.2 = y.1.2 :=
    rotByUnit_injective b hb (smul_right_injective _ hy0.ne' hr)
  have hs := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2 1) he
  unfold cdxUltra25_lowSweepNormal at hs
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at hs
  have hn : x.2 = y.2 := by
    ext i; fin_cases i
    · exact hn0
    · exact hs
  have hf := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) he
  unfold cdxUltra25_lowSweepNormal at hf
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,hn0,hq] at hf
  have hp : x.1.1 = y.1.1 := rotByUnit_injective a ha
    (smul_right_injective _ (normal_first_pos53 α b y hb hy2 hyn).ne' hf)
  exact Prod.ext (Prod.ext hp hq) hn

/-- Map of the literal model thickened torus. -/
def cdxUltra25_lowSweepBodyMap (α : ℝ) (a b : Euc 2) (ε : ℝ) (z : Euc4) : Euc4 :=
  cdxUltra25_lowSweepNormal α a b
    ((torusThickInvTheta z,torusThickInvPhi z),ε • torusThickInvV z)

lemma cdxUltra25_lowSweepBodyMap_at (α : ℝ) (a b : Euc 2) (ε : ℝ)
    {p q n : Euc 2} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hn : ‖n‖ ≤ 1) :
    cdxUltra25_lowSweepBodyMap α a b ε (torusThickMap p q n) =
      cdxUltra25_lowSweepNormal α a b ((p,q), ε • n) := by
  obtain ⟨h1,h2,h3⟩ := torusThickInv_leftInverse hp hq hn
  unfold cdxUltra25_lowSweepBodyMap
  rw [h1,h2,h3]

theorem cdxUltra25_lowSweepBodyMap_smooth (α : ℝ) (a b : Euc 2) (ε : ℝ) :
    ContDiffOn ℝ ∞ (cdxUltra25_lowSweepBodyMap α a b ε) torusThickOpenDom := by
  have h := contDiffOn_torusThickInv
  exact (cdxUltra25_lowSweepNormal_contDiff α a b).comp_contDiffOn
    ((h.fst.prodMk h.snd.fst).prodMk ((contDiffOn_const (c := ε)).smul h.snd.snd))

theorem cdxUltra25_lowSweepBodyMap_injOn (α : ℝ) (a b : Euc 2)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/8) :
    InjOn (cdxUltra25_lowSweepBodyMap α a b ε) modelPuncturedTorus4D := by
  rintro _ ⟨⟨⟨p,q⟩,u⟩,_,rfl⟩ _ ⟨⟨⟨p',q'⟩,u'⟩,_,rfl⟩ he
  have hp := mem_sphere_zero_iff_norm.mp p.2
  have hq := mem_sphere_zero_iff_norm.mp q.2
  have hu := mem_closedBall_zero_iff.mp u.2
  have hp' := mem_sphere_zero_iff_norm.mp p'.2
  have hq' := mem_sphere_zero_iff_norm.mp q'.2
  have hu' := mem_closedBall_zero_iff.mp u'.2
  rw [cdxUltra25_lowSweepBodyMap_at α a b ε hp hq hu,
    cdxUltra25_lowSweepBodyMap_at α a b ε hp' hq' hu'] at he
  have hmem (p q : BoundaryS1) (u : ClosedD2) :
      (((p:Euc 2),(q:Euc 2)), ε • (u:Euc 2)) ∈
        (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1) ×ˢ closedBall (0:Euc 2) (1/8) :=
    ⟨⟨p.2,q.2⟩,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg hε.le]
      exact (mul_le_of_le_one_right hε.le (mem_closedBall_zero_iff.mp u.2)).trans hε')⟩
  have h := cdxUltra25_lowSweepNormal_injOn α a b ha hb (hmem p q u) (hmem p' q' u') he
  have h1 : p.1 = p'.1 := congrArg (fun x : (Euc 2 × Euc 2) × Euc 2 => x.1.1) h
  have h2 : q.1 = q'.1 := congrArg (fun x : (Euc 2 × Euc 2) × Euc 2 => x.1.2) h
  have h3 : u.1 = u'.1 := smul_right_injective _ hε.ne' (congrArg Prod.snd h)
  change torusThickMap p.1 q.1 u.1 = torusThickMap p'.1 q'.1 u'.1
  rw [h1,h2,h3]

/-- Compactness of the retained round puncture domain. -/
theorem cdxUltra25_roundPunctureDomain_compact : IsCompact cdxUltra25_roundPunctureDomain := by
  have h : IsClosed {p : Euc 2 × Euc 2 |
      (1/16:ℝ) ≤ ‖p.1-torusBaseE0‖^2+‖p.2-torusBaseE0‖^2} :=
    isClosed_le continuous_const
      (((continuous_fst.sub continuous_const).norm.pow 2).add
        ((continuous_snd.sub continuous_const).norm.pow 2))
  exact ((isCompact_sphere (0:Euc 2) 1).prod (isCompact_sphere (0:Euc 2) 1)).inter_right h

/-- If the rotated punctured core avoids a closed obstacle, a uniform
positive normal thickness of its literal four-dimensional body avoids
the same obstacle. -/
theorem cdxUltra25_exists_lowSweepBodyMap_clear_closed
    (α : ℝ) (a b : Euc 2) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (Z : Set Euc4) (hZ : IsClosed Z)
    (hCore : Disjoint (cdxUltra25_rotatedLowSweep α a b '' cdxUltra25_roundPunctureDomain) Z) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧
      InjOn (cdxUltra25_lowSweepBodyMap α a b ε) modelPuncturedTorus4D ∧
      ContDiffOn ℝ ∞ (cdxUltra25_lowSweepBodyMap α a b ε) torusThickOpenDom ∧
      Disjoint (cdxUltra25_lowSweepBodyMap α a b ε '' modelPuncturedTorus4D) Z := by
  let A := ↥cdxUltra25_roundPunctureDomain
  let : CompactSpace A := isCompact_iff_compactSpace.mp cdxUltra25_roundPunctureDomain_compact
  let F : A × Euc 2 → Euc4 := fun p => cdxUltra25_lowSweepNormal α a b (p.1.1,p.2)
  have hF : Continuous F := (cdxUltra25_lowSweepNormal_contDiff α a b).continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨δ,hδ,hsmall⟩ := swarmV5M2_compact_avoid_closed_of_c0_small hF hZ
    (fun p => by
      change cdxUltra25_lowSweepNormal α a b (p.1,0) ∉ Z
      rw [cdxUltra25_lowSweepNormal_zero]
      exact Set.disjoint_left.mp hCore ⟨p.1,p.2,rfl⟩)
  let ε := min (δ/2) (1/8)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε' : ε ≤ 1/8 := min_le_right _ _
  refine ⟨ε,hε,hε',cdxUltra25_lowSweepBodyMap_injOn α a b ha hb hε hε',
    cdxUltra25_lowSweepBodyMap_smooth α a b ε,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨_,⟨⟨⟨p,q⟩,u⟩,hpq,rfl⟩,rfl⟩ hz
  have hpn := mem_sphere_zero_iff_norm.mp p.2
  have hqn := mem_sphere_zero_iff_norm.mp q.2
  have hun := mem_closedBall_zero_iff.mp u.2
  have hd : ((p:Euc 2),(q:Euc 2)) ∈ cdxUltra25_roundPunctureDomain :=
    ⟨⟨p.2,q.2⟩,hpq.1⟩
  have hn : ‖ε • (u:Euc 2)‖ < δ := by
    rw [norm_smul,Real.norm_of_nonneg hε.le]
    exact ((mul_le_of_le_one_right hε.le hun).trans (min_le_left _ _)).trans_lt
      (half_lt_self hδ)
  have hclear := hsmall (⟨((p:Euc 2),(q:Euc 2)),hd⟩ : A) (ε • (u:Euc 2)) hn
  change cdxUltra25_lowSweepNormal α a b (((p:Euc 2),(q:Euc 2)),ε • (u:Euc 2)) ∉ Z at hclear
  apply hclear
  rw [← cdxUltra25_lowSweepBodyMap_at α a b ε hpn hqn hun]
  exact hz

/-- Raw model positive-thickness punctured body, clear of the complete
raw B core. The separated/pushed B disk and prescribed seam are *not*
claimed covered by this model result. -/
theorem cdxUltra25_exists_rawB_clear_lowSweepBody (α : ℝ) :
    ∃ a b : Euc 2, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧
      InjOn (cdxUltra25_lowSweepBodyMap α a b ε) modelPuncturedTorus4D ∧
      ContDiffOn ℝ ∞ (cdxUltra25_lowSweepBodyMap α a b ε) torusThickOpenDom ∧
      Disjoint (cdxUltra25_lowSweepBodyMap α a b ε '' modelPuncturedTorus4D)
        (Set.range swarmModelMeridianB.core) := by
  obtain ⟨a,b,ha,hb,hClear⟩ := cdxUltra25_exists_roundPuncturedLowSweep_clear_rawB α
  exact ⟨a,b,ha,hb,cdxUltra25_exists_lowSweepBodyMap_clear_closed α a b ha hb _
    (isCompact_range swarmModelMeridianB.core.continuous).isClosed hClear⟩

/-- Fixed obstacles in the pure corner model, including the raw B core
and the full B attaching wall. -/
def cdxUltra25_lowSweepRawObstacles (sgn : Bool) (α ρ : ℝ) : Set Euc4 :=
  swarmModelStage.toThickened.thickening ∪
  (swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D) ∪
  Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map ∪
  v0ModelNeckAndSlab ∪ v0ModelArchedCrescent ∪
  Set.range swarmModelMeridianA.framing ∪ Set.range swarmModelMeridianB.core

private lemma compactNeckSlab53 : IsCompact v0ModelNeckAndSlab := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hN_cpt : IsCompact v0ModelExactNeck := by
    have hcl : IsClosed swarmContractionNeck :=
      isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs) continuous_const
    have hcont : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)
    exact hcl.isCompact.image hcont
  have hS_cpt : IsCompact v0ModelOuterSlab := by
    have hcl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    exact hcl.isCompact.image swarmModelMeridianB.framing.continuous
  exact hN_cpt.union hS_cpt

theorem cdxUltra25_lowSweepRawObstacles_compact (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) :
    IsCompact (cdxUltra25_lowSweepRawObstacles sgn α ρ) := by
  have hpar : IsCompact (swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D) :=
    SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      ((contDiffOn_swarmParTorusMap sgn hα hρ0 hρ).continuousOn.mono swarmFullThickTorus4D_subset_openDom)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) : IsClosed attachingRegion).isCompact)
  have hbb := isCompact_range ((swarmModelStage.toThickened.basisB swarmModelIdx0).isEmbedding.continuous)
  unfold cdxUltra25_lowSweepRawObstacles
  exact (((((swarmModelStage.toThickened.isCompact_thickening.union hpar).union hbb).union
    compactNeckSlab53).union isCompact_v0ModelArchedCrescent).union
      (isCompact_range swarmModelMeridianA.framing.continuous)).union
      (isCompact_range swarmModelMeridianB.core.continuous)

theorem cdxUltra25_exists_lowSweepBody_clear_fixedRaw
    (sgn : Bool) {α ρ : ℝ} (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) :
    ∃ a b : Euc 2, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧
      InjOn (cdxUltra25_lowSweepBodyMap α a b ε) modelPuncturedTorus4D ∧
      ContDiffOn ℝ ∞ (cdxUltra25_lowSweepBodyMap α a b ε) torusThickOpenDom ∧
      (cdxUltra25_lowSweepBodyMap α a b ε '' modelPuncturedTorus4D) ⊆ ball (0:Euc4) 4 ∧
      Disjoint (cdxUltra25_lowSweepBodyMap α a b ε '' modelPuncturedTorus4D)
        (cdxUltra25_lowSweepRawObstacles sgn α ρ) := by
  obtain ⟨a,b,ha,hb,hB⟩ := cdxUltra25_exists_roundPuncturedLowSweep_clear_rawB α
  let Z := cdxUltra25_lowSweepRawObstacles sgn α ρ ∪ (ball (0:Euc4) 4)ᶜ
  have hZ : IsClosed Z := (cdxUltra25_lowSweepRawObstacles_compact sgn hα hρ0 hρ).isClosed.union
    isOpen_ball.isClosed_compl
  have hC : Disjoint (cdxUltra25_rotatedLowSweep α a b '' cdxUltra25_roundPunctureDomain) Z := by
    rw [Set.disjoint_left]
    rintro z ⟨p,hp,rfl⟩ hz
    let p' := (cdxUltra25_rotByUnit a p.1,cdxUltra25_rotByUnit b p.2)
    have hp1 : ‖p'.1‖ = 1 := (rotByUnit_norm a p.1 ha).trans (mem_sphere_zero_iff_norm.mp hp.1.1)
    have hp2 : ‖p'.2‖ = 1 := (rotByUnit_norm b p.2 hb).trans (mem_sphere_zero_iff_norm.mp hp.1.2)
    have hFix := cdxUltra25_lowSweep_clear_fixedModel α p' hp1 hp2 sgn hα hρ0 hρ
    change cdxUltra25_lowSweep α p' ∈ Z at hz
    rcases hz with hz|hz
    · rcases hz with ((((((hT|hP)|hbb)|hN)|hC)|hA)|hB')
      · exact hFix.1 hT
      · exact hFix.2.1 hP
      · exact hFix.2.2.1 hbb
      · exact hFix.2.2.2.1 hN
      · exact hFix.2.2.2.2.1 hC
      · exact hFix.2.2.2.2.2.1 hA
      · exact Set.disjoint_left.mp hB ⟨p,hp,rfl⟩ hB'
    · exact hz (cdxUltra25_lowSweep_ball4 α p' hp1 hp2)
  obtain ⟨ε,hε,hε',hI,hSm,hD⟩ := cdxUltra25_exists_lowSweepBodyMap_clear_closed α a b ha hb Z hZ hC
  refine ⟨a,b,ha,hb,ε,hε,hε',hI,hSm,?_,hD.mono_right subset_union_left⟩
  intro z hz
  by_contra hn
  exact Set.disjoint_left.mp hD hz (Or.inr hn)

#print axioms cdxUltra25_lowSweepRawObstacles_compact
#print axioms cdxUltra25_exists_lowSweepBody_clear_fixedRaw
#print axioms cdxUltra25_roundPunctureDomain_compact
#print axioms cdxUltra25_exists_lowSweepBodyMap_clear_closed
#print axioms cdxUltra25_exists_rawB_clear_lowSweepBody
#print axioms cdxUltra25_lowSweepNormal_zero
#print axioms cdxUltra25_lowSweepNormal_contDiff
#print axioms cdxUltra25_lowSweepNormal_injOn
#print axioms cdxUltra25_lowSweepBodyMap_at
#print axioms cdxUltra25_lowSweepBodyMap_smooth
#print axioms cdxUltra25_lowSweepBodyMap_injOn
end Poincare4DModern.Core
