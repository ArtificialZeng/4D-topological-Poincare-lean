import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_03_Stage1AndStage2MeridianCaps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Arbitrarily small translations of the full explicit low sweep
make its intersection with an arbitrary smooth compact two-dimensional
carrier finite, even when that carrier extends arbitrarily far beyond
the corner chart. Every prescribed closed obstacle already avoided
by the unshifted sweep remains avoided. This prepares a finite-set
puncture construction; no prescribed seam is asserted here. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private def lowSweepAngles54 (t : Euc2) : Euc2 × Euc2 :=
  (rotAngle2D (t 0) torusBaseE0, rotAngle2D (t 1) torusBaseE0)

private lemma lowSweepAngles54_smooth : ContDiff ℝ ∞ lowSweepAngles54 := by
  have hrot : ContDiff ℝ ∞ (fun t : ℝ => rotAngle2D t torusBaseE0) := by
    have hEq : (fun t : ℝ => rotAngle2D t torusBaseE0) =
        fun t => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos t, Real.sin t] := by
      funext t; ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i; exact Real.contDiff_cos; exact Real.contDiff_sin
  have h0 : ContDiff ℝ ∞ (fun t : Euc2 => t 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have h1 : ContDiff ℝ ∞ (fun t : Euc2 => t 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (hrot.comp h0).prodMk (hrot.comp h1)

private lemma lowSweepAngles54_surj {p : Euc2 × Euc2}
    (hp : p ∈ cdxUltra25_lowSweepDomain) :
    ∃ t ∈ closedBall (0:Euc2) (2*Real.pi), lowSweepAngles54 t = p := by
  obtain ⟨a,ha0,ha1,ha⟩ := s32c_exists_angle_boundaryS1 ⟨p.1,hp.1⟩
  obtain ⟨b,hb0,hb1,hb⟩ := s32c_exists_angle_boundaryS1 ⟨p.2,hp.2⟩
  let t : Euc2 := WithLp.toLp 2 ![a,b]
  have ha' : |a| ≤ Real.pi := abs_le.mpr ⟨ha0,ha1⟩
  have hb' : |b| ≤ Real.pi := abs_le.mpr ⟨hb0,hb1⟩
  have ht_sq : ‖t‖^2 = a^2+b^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [t,Real.norm_eq_abs,sq_abs]
  refine ⟨t,mem_closedBall_zero_iff.mpr ?_,Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)⟩
  nlinarith [sq_abs a,sq_abs b,Real.pi_pos,norm_nonneg t,
    mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ Real.pi+|a| by positivity),
    mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ Real.pi+|b| by positivity)]

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

def cdxUltra25_translatedLowSweep (C : SmoothChart4D M K) (α : ℝ) (v : Euc4) : Set M :=
  (fun z => C.e.symm (C.scaledAffine z + v)) '' cdxUltra25_lowSweepSet α

/-- Sard translation in one corner chart; only the portion of the
smooth carrier that meets the compact chart ball enters the Sard
argument. The closed forbidden set may have any global geometry. -/
theorem cdxUltra25_exists_translated_lowSweep_finite_hits
    (C : SmoothChart4D M K) (hC : 4*C.scale ≤ C.radius) (α : ℝ)
    (F : Euc2 → M) (hF : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ F)
    (D : Set Euc2) (hD : IsCompact D)
    (Z : Set M) (hZ : IsClosed Z)
    (hClear : Disjoint (C.scaledEmbed '' cdxUltra25_lowSweepSet α) Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ v : Euc4, ‖v‖ < ε ∧
      (∀ z ∈ cdxUltra25_lowSweepSet α, C.scaledAffine z+v ∈ C.e.target) ∧
      cdxUltra25_translatedLowSweep C α v ⊆ C.imgOpenBall ∧
      Disjoint (cdxUltra25_translatedLowSweep C α v) Z ∧
      (cdxUltra25_translatedLowSweep C α v ∩ F '' D).Finite := by
  let A := C.scaledAffine '' cdxUltra25_lowSweepSet α
  have hA : IsCompact A :=
    (((isCompact_sphere (0:Euc2) 1).prod (isCompact_sphere (0:Euc2) 1)).image
      (cdxUltra25_lowSweep_contDiff α).continuous).image C.scaledAffineHomeo.continuous
  let W := (C.e.target ∩ ball C.center C.radius) ∩ C.e.symm ⁻¹' Zᶜ
  have hW : IsOpen W := (C.e.continuousOn_symm.mono inter_subset_left).isOpen_inter_preimage
    (C.e.open_target.inter isOpen_ball) hZ.isOpen_compl
  have hAW : A ⊆ W := by
    rintro _ ⟨x,hx,rfl⟩
    have hR : (4:ℝ) ≤ C.radius/C.scale := (le_div_iff₀ C.scale_pos).mpr hC
    have hb := C.scaledAffine_mem_ball_of_mem_ball
      (ball_subset_ball hR (cdxUltra25_lowSweepSet_sub_ball4 α hx))
    exact ⟨⟨C.closedBall_subset_target (ball_subset_closedBall hb),hb⟩,
      fun h => Set.disjoint_left.mp hClear ⟨x,hx,rfl⟩ h⟩
  obtain ⟨δ,hδ,hδW⟩ := hA.exists_thickening_subset_open hW hAW
  let U₁ := F ⁻¹' C.e.source
  let K₁ := D ∩ F ⁻¹' C.imgBall
  have hU₁ : IsOpen U₁ := C.e.open_source.preimage hF.continuous
  have hK₁ : IsCompact K₁ := hD.inter_right (C.isCompact_imgBall.isClosed.preimage hF.continuous)
  have hKU : K₁ ⊆ U₁ := fun _ h => C.imgBall_subset_source h.2
  let f₁ := C.e ∘ F
  have hf₁ : ContDiffOn ℝ ∞ f₁ U₁ := contMDiffOn_iff_contDiffOn.mp
    ((contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).comp hF.contMDiffOn (fun _ h => h))
  let f₂ : Euc2 → Euc4 := fun t => C.scaledAffine (cdxUltra25_lowSweep α (lowSweepAngles54 t))
  have hf₂ : ContDiff ℝ ∞ f₂ := by
    change ContDiff ℝ ∞ (fun t => C.center + C.scale • cdxUltra25_lowSweep α (lowSweepAngles54 t))
    exact contDiff_const.add (((cdxUltra25_lowSweep_contDiff α).comp lowSweepAngles54_smooth).const_smul C.scale)
  obtain ⟨v,hv,ht⟩ := exists_small_translation_transverse (rfl : 2+2=4)
    hU₁ isOpen_univ (hf₁.differentiableOn (by simp)) (hf₂.differentiable (by simp)).differentiableOn
    (lt_min hε hδ)
  have hvδ := hv.trans_le (min_le_right ε δ)
  have hW_v (x : Euc4) (hx : x ∈ cdxUltra25_lowSweepSet α) : C.scaledAffine x+v ∈ W :=
    hδW (mem_thickening_iff.mpr ⟨C.scaledAffine x,⟨x,hx,rfl⟩,by
      rw [dist_eq_norm, show (C.scaledAffine x+v)-C.scaledAffine x = v by abel]; exact hvδ⟩)
  have hInside : cdxUltra25_translatedLowSweep C α v ⊆ C.imgOpenBall := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨C.scaledAffine x+v,(hW_v x hx).1.2,rfl⟩
  refine ⟨v,hv.trans_le (min_le_left ε δ),fun z hz => (hW_v z hz).1.1,hInside,?_,?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ hz
    exact (hW_v x hx).2 hz
  have hFin := finite_transverse_intersections (rfl : 2+2=4)
    hU₁ isOpen_univ (hf₁.of_le (by simp))
    ((hf₂.add contDiff_const).contDiffOn.of_le (by simp))
    hK₁ (isCompact_closedBall (0:Euc2) (2*Real.pi)) hKU (subset_univ _) ht
  refine (hFin.image (fun p : Euc2 × Euc2 => F p.1)).subset ?_
  rintro y ⟨⟨z,⟨p,hp,rfl⟩,hy⟩,⟨d,hd,hdy⟩⟩
  have hK : d ∈ K₁ := ⟨hd,by
    change F d ∈ C.imgBall
    rw [hdy]
    exact C.imgOpenBall_subset_imgBall (hInside
      ⟨cdxUltra25_lowSweep α p,⟨p,hp,rfl⟩,hy⟩)⟩
  obtain ⟨t,htK,htp⟩ := lowSweepAngles54_surj hp
  refine ⟨(d,t),⟨hK,htK,?_⟩,hdy⟩
  change C.e (F d) = C.scaledAffine (cdxUltra25_lowSweep α (lowSweepAngles54 t))+v
  rw [hdy,← hy,htp,C.e.right_inv (hW_v _ ⟨p,hp,rfl⟩).1.1]

#print axioms cdxUltra25_exists_translated_lowSweep_finite_hits

end Poincare4DModern.Core
