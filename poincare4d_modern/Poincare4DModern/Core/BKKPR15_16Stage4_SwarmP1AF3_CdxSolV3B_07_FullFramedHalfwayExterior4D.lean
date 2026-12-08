import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolV3B_06_FramedExteriorStripRims4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Prot_04A_ExteriorShellBaseBridge4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxSolUltra_02_SpliceRimsTo02F1AndTopCaps4D

/-!
# Full framed exterior rims in actual halfway-neck coordinates

The core-circle exterior annulus can be chosen to have exact *full*
framed formulas at the neck and at the prescribed retained donor pole.
The neck identity uses the compiled exact inverse seam chart; the
positive normal width is shrunk once to make the inverse valid uniformly
on the full attaching region. No extension across the donor pole itself
is inferred from this shell calculation.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Classical Manifold ContDiff

section Thin
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Restrict a regular annulus to uniformly thinned full normal disks.
The actual regularity domain is pulled back by the normal scale. -/
theorem cdxSolV3B_regularAnnulus_thin_normal (A : Cdx25B2RegularAnnulus M)
    {scaleF : ℝ} (hscale0 : 0 < scaleF) (hscale1 : scaleF ≤ 1) :
    ∃ A' : Cdx25B2RegularAnnulus M,
      (∀ u v : Euc 2, A'.F (euc2ProdToEuc4 (u,v)) =
        A.F (euc2ProdToEuc4 (u,scaleF • v))) ∧
      A'.F '' cdx25B_annulus ⊆ A.F '' cdx25B_annulus := by
  let s : Euc2 → ℝ := fun _ => scaleF
  let J := baseNormalScale4D s
  have hJcd : ContDiff ℝ ∞ J := contDiff_baseNormalScale4D contDiff_const
  have hJbij : ∀ z, Function.Bijective (fderiv ℝ J z) :=
    baseNormalScale4D_bijective_fderiv contDiff_const (fun _ => hscale0)
  have hJinj : Injective J := baseNormalScale4D_injective (fun _ => hscale0)
  have hJann : MapsTo J cdx25B_annulus cdx25B_annulus := by
    intro z hz
    change 1 ≤ ‖(euc4ToEuc2Prod (J z)).1‖ ∧
      ‖(euc4ToEuc2Prod (J z)).1‖ ≤ 3/2 ∧ ‖(euc4ToEuc2Prod (J z)).2‖ ≤ 1
    dsimp only [J, baseNormalScale4D, s]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    refine ⟨hz.1,hz.2.1,?_⟩
    rw [norm_smul,Real.norm_of_nonneg hscale0.le]
    exact (mul_le_mul_of_nonneg_right hscale1 (norm_nonneg _)).trans (by simpa using hz.2.2)
  obtain ⟨hU,hCd,hBij⟩ := cdx25B2_precomp_regular
    (U := (univ : Set Euc4)) isOpen_univ A.hU A.hcd A.hbij hJcd.contDiffOn (fun z _ => hJbij z)
  let A' : Cdx25B2RegularAnnulus M :=
    ⟨univ ∩ J ⁻¹' A.U,A.F ∘ J,hU,
      fun z hz => ⟨mem_univ _,A.hSub (hJann hz)⟩,hCd,hBij,
      fun z hz w hw he => hJinj (A.hinj (hJann hz) (hJann hw) he)⟩
  refine ⟨A',fun u v => ?_,?_⟩
  · change A.F (J (euc2ProdToEuc4 (u,v))) = _
    unfold J baseNormalScale4D
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨J z,hJann hz,rfl⟩

end Thin

section Actual
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- An actual exterior tube extending from a full framed rim in the
halfway-neck chart to the full framed vertical meridian in the retained
base chart at the prescribed donor pole. Unlike a core-only statement,
the output records the two transverse coordinates on the complete rims. -/
theorem cdxSolV3B_halfway_neck_full_rims
    (H : Sub24ProtStage1HalfwayNeck Qv hLift S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hp : S1.isParTorus k j)
    (θ : BoundaryS1) (z : Euc2) (hz : ‖z‖ < 1/2)
    (hzc : ∀ i, (S1.δ k).1 i < ‖z-(S1.C k).u i‖)
    {Z : Set M} (hZ : IsClosed Z)
    (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let F := (S1.B.base k).F (S1.ρ k)
    ∃ (b : Bool) (Ψ : SmoothEucDiffeo 2) (y d R e t : ℝ)
      (A : Cdx25B2RegularAnnulus M),
      1/4-1/1024 < t ∧ t < 1/4 ∧
      sub24Prot_collarQInv b ((S1.C k).u j) ((S1.δ k).1 j)
        (Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y])) = t • θ.1 ∧
      0 < d ∧ 0 < e ∧ 1 < R-e ∧ R+e < 9/8 ∧
      Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = z ∧
      (∀ q : attachingRegion,
        let u := Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ), y+d*q.1.2.1 0])
        let v := (R+e*q.1.2.1 1) • q.1.1.1
        let q' := sub24Prot_collarQInv b ((S1.C k).u j) ((S1.δ k).1 j) u
        1/4-1/1024 < ‖q'‖ ∧ ‖q'‖ < 1/4+1/1024 ∧
        A.F (handleToEuc4 q.1) = F (euc2ProdToEuc4 (u,v)) ∧
        A.F (handleToEuc4 q.1) =
          (S1.t k).torusMap j (torusChordMap (euc2ProdToEuc4 (q',v)))) ∧
      (∀ q : attachingRegion,
        A.F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) =
          F (euc2ProdToEuc4
            (Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y+d*q.1.2.1 0]),
              (R+e*q.1.2.1 1) • q.1.1.1))) ∧
      Disjoint (A.F '' cdx25B_annulus) (Z ∪ ⋃ l, (S1.T l).stage.toThickened.thickening) := by
  classical
  intro F
  obtain ⟨b,hMatch⟩ := sub24Prot_04A_outer_collar_inv_eq H k j hp
  let v := tgReflX2D b θ.1
  have hv : ‖v‖ = 1 := (tgReflX2D_norm _ _).trans (norm_eq_one_of_boundaryS1 _)
  let c := (S1.C k).u j
  let δ := (S1.δ k).1 j
  have hδ : 0 < δ := (S1.C k).size_pos (S1.δ k) j
  let a (s : ℝ) := c + (δ*s) • v
  have hac : Continuous a := continuous_const.add
    ((continuous_const.mul continuous_id).smul continuous_const)
  have hdist (s : ℝ) (hs : 0 ≤ s) : ‖a s - c‖ = δ*s := by
    simp only [a,add_sub_cancel_left,norm_smul,hv,mul_one]
    exact Real.norm_of_nonneg (mul_nonneg hδ.le hs)
  have hmid : ‖a 1-c‖ = δ := by rw [hdist 1 zero_le_one,mul_one]
  have hmidnorm : ‖a 1‖ < 1/2 := by
    have ht := norm_add_le (a 1-c) c
    rw [sub_add_cancel,hmid] at ht
    linarith [(S1.C k).size_half (S1.δ k) j]
  have hother (i : Fin (S1.C k).g) (hne : i ≠ j) :
      (S1.δ k).1 i < ‖a 1 - (S1.C k).u i‖ := by
    have ht := norm_sub_le_norm_sub_add_norm_sub c (a 1) ((S1.C k).u i)
    rw [norm_sub_rev c (a 1),hmid] at ht
    have hg := (S1.C k).size_gap (S1.δ k) hne.symm
    change δ + _ < ‖c-_‖ at hg
    linarith
  have hmne : a 1 ≠ z := by
    intro h
    rw [h] at hmid
    exact (ne_of_gt (hzc j)) hmid
  let O : Set ℝ := {s | s < 1+1/128} ∩ {s | ‖a s‖ < 1/2} ∩
    {s | a s ≠ z} ∩ ⋂ i : {i : Fin (S1.C k).g // i ≠ j},
      {s | (S1.δ k).1 i.1 < ‖a s-(S1.C k).u i.1‖}
  have hO : IsOpen O :=
    (((isOpen_lt continuous_id continuous_const).inter (isOpen_lt hac.norm continuous_const)).inter
      (isOpen_ne.preimage hac)).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hac.sub continuous_const).norm)
  have hmidO : (1:ℝ) ∈ O := ⟨⟨⟨by norm_num,hmidnorm⟩,hmne⟩,mem_iInter.mpr fun i => hother i.1 i.2⟩
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hO _ hmidO
  let s := 1+ε/2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hs : s ∈ O := hball (by rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs1)]; dsimp [s]; linarith)
  have hstrict (i : Fin (S1.C k).g) : (S1.δ k).1 i < ‖a s-(S1.C k).u i‖ := by
    by_cases hij : i = j
    · subst i
      rw [show (S1.C k).u j = c from rfl,hdist _ (by linarith)]
      nlinarith [mul_pos hδ (sub_pos.mpr hs1)]
    · exact mem_iInter.mp hs.2 ⟨i,hij⟩
  have hbandlo : (1-1/128 : ℝ)*δ < ‖a s-c‖ := by
    rw [hdist _ (by linarith)]
    nlinarith [mul_pos hδ (sub_pos.mpr hs1)]
  have hbandhi : ‖a s-c‖ < (1+1/128 : ℝ)*δ := by
    rw [hdist _ (by linarith)]
    exact mul_lt_mul_of_pos_left hs.1.1.1 hδ |>.trans_eq (mul_comm _ _)
  let t := (3-s)/8
  have hs_hi : s < 1+1/128 := hs.1.1.1
  have ht : 1/4-1/1024 < t := by dsimp [t]; linarith
  have ht' : t < 1/4 := by dsimp [t]; linarith
  have hcenter : sub24Prot_collarQInv b c δ (a s) = t • θ.1 := by
    have hw : δ⁻¹ • (a s-c) = s • v := by
      rw [show a s-c = (δ*s) • v by simp [a],smul_smul]
      rw [← mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul]
    unfold sub24Prot_collarQInv
    rw [hw]
    dsimp only
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ s),hv,mul_one,
      map_smul,show tgReflX2D b v = θ.1 from tgReflX2D_invol b _,smul_smul]
    have hcoef : (3-s)/8*s⁻¹*s = (3-s)/8 := by field_simp [show s ≠ 0 by linarith]
    rw [hcoef]
  obtain ⟨Ψ,y,d,R,e,A,hd,he,hRlo,hRhi,hA0,hA1,_,hInner,hOuter,_,hDisj⟩ :=
    cdxSolV3B_raw_base_annulus_full_rims S1 (k := k) (1/8) (by norm_num)
      hs.1.2 hs.1.1.2 hz hstrict hzc hZ hClear
  let f : ℝ → Euc 2 := fun t => Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y+d*t])
  have hf : Continuous f := Ψ.contDiff_toFun.continuous.comp
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i => by fin_cases i; exact continuous_const; all_goals
        exact continuous_const.add (continuous_const.mul continuous_id)))
  let B : Set ℝ := {t | (1-1/128 : ℝ)*δ < ‖f t-c‖} ∩
    {t | ‖f t-c‖ < (1+1/128 : ℝ)*δ}
  have hB : IsOpen B := (isOpen_lt continuous_const (hf.sub continuous_const).norm).inter
    (isOpen_lt (hf.sub continuous_const).norm continuous_const)
  have hf0 : f 0 = a s := by simpa [f] using hA0
  have hB0 : (0:ℝ) ∈ B := by
    change (1-1/128 : ℝ)*δ < ‖f 0-c‖ ∧ ‖f 0-c‖ < (1+1/128 : ℝ)*δ
    rw [hf0]; exact ⟨hbandlo,hbandhi⟩
  obtain ⟨a₀,ha₀,hsub⟩ := Metric.isOpen_iff.mp hB _ hB0
  let scaleF := min 1 (a₀/2)
  have hscale0 : 0 < scaleF := lt_min zero_lt_one (half_pos ha₀)
  have hscale1 : scaleF ≤ 1 := min_le_left _ _
  have hscalea : scaleF < a₀ := (min_le_right _ _).trans_lt (half_lt_self ha₀)
  obtain ⟨A',hA',hSub⟩ := cdxSolV3B_regularAnnulus_thin_normal A hscale0 hscale1
  let normalize (q : attachingRegion) : attachingRegion :=
    ⟨(q.1.1,⟨scaleF • q.1.2.1,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_of_nonneg hscale0.le]
      exact (mul_le_mul_of_nonneg_right hscale1 (norm_nonneg _)).trans (by simpa using mem_closedBall_zero_iff.mp q.1.2.2))⟩),q.2⟩
  have hInner' (q : attachingRegion) :
      A'.F (handleToEuc4 q.1) = F (euc2ProdToEuc4
        (Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y+(d*scaleF)*q.1.2.1 0]),
          (R+(e*scaleF)*q.1.2.1 1) • q.1.1.1)) := by
    rw [show handleToEuc4 q.1 = euc2ProdToEuc4 (q.1.1.1,q.1.2.1) from rfl,hA']
    have h := hInner (normalize q)
    change A.F (euc2ProdToEuc4 (q.1.1.1,scaleF • q.1.2.1)) = _ at h
    convert h using 2
    simp [normalize, mul_assoc]
  have hOuter' (q : attachingRegion) :
      A'.F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,q.1.2.1)) =
        F (euc2ProdToEuc4
          (Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y+(d*scaleF)*q.1.2.1 0]),
            (R+(e*scaleF)*q.1.2.1 1) • q.1.1.1)) := by
    rw [hA']
    have h := hOuter (normalize q)
    change A.F (euc2ProdToEuc4 ((3/2 : ℝ) • q.1.1.1,scaleF • q.1.2.1)) = _ at h
    convert h using 2
    simp [normalize, mul_assoc]
  have he_le : e*scaleF ≤ e := mul_le_of_le_one_right he.le hscale1
  refine ⟨b,Ψ,y,d*scaleF,R,e*scaleF,t,A',ht,ht',by rw [hA0]; exact hcenter,
    mul_pos hd hscale0,mul_pos he hscale0,by linarith,by linarith,
    hA1,?_,hOuter',hDisj.mono_left hSub⟩
  intro q u' v' q'
  have hCoord (i : Fin 2) : |q.1.2.1 i| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 i).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hW : scaleF * q.1.2.1 0 ∈ B := by
    apply hsub
    rw [mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hscale0]
    exact (mul_le_of_le_one_right hscale0.le (hCoord 0)).trans_lt hscalea
  have hu' : u' = f (scaleF*q.1.2.1 0) := by dsimp [u',f]; rw [mul_assoc]
  have hv' : ‖v'‖ < 9/8 := by
    have hrad : 0 < R+(e*scaleF)*q.1.2.1 1 := by
      nlinarith [mul_nonneg (mul_pos he hscale0).le (show 0 ≤ q.1.2.1 1 + 1 by linarith [(abs_le.mp (hCoord 1)).1])]
    dsimp [v']
    rw [norm_smul,Real.norm_of_nonneg hrad.le,mem_sphere_zero_iff_norm.mp q.2,mul_one]
    nlinarith [mul_nonneg (mul_pos he hscale0).le (show 0 ≤ 1-q.1.2.1 1 by linarith [(abs_le.mp (hCoord 1)).2])]
  have hM := hMatch u' v' (by rw [hu']; exact hW.1) (by rw [hu']; exact hW.2) hv'
  exact ⟨hM.1,hM.2.1,hInner' q,(hInner' q).trans hM.2.2.2⟩

end Actual
#print axioms cdxSolV3B_regularAnnulus_thin_normal
#print axioms cdxSolV3B_halfway_neck_full_rims
end Poincare4DModern.Core
