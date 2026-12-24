import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_32_StripAvoidOwnNeck4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B_22_LiftedBaseAnnulus4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The relative chart provides a genuine regular annulus whose full
image clears the old own-label neck/slab, in addition to the obstacles
already disjoint from the retained base. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

set_option maxHeartbeats 2200000 in
/-- A genuine base-annulus in a relative straightening. The additional
closed obstacle may include all Round-1 B-cap cores and foreign
neck/slabs; the own neck/slab is removed without assuming that it is
disjoint from the retained base. -/
theorem cdx25B_relative_lifted_base_annulus_of_strict_patch
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    (H : SmoothEucDiffeo 4)
    (hHsnd : ∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z)
    (hHfix : ∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
      H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v))
    {e₀ : ℝ} (he₀ : 0 < e₀) (he₀le : e₀ ≤ Sph.ε_punc)
    {x a b : Euc 2}
    (hneck : ∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1+e₀ →
      (((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (u,v)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = x))
    (hxs : x ∈ cdx25B_strictBase S1 k)
    (hab : a ≠ b) (ha : a ∈ cdx25B_strictBase S1 k) (hb : b ∈ cdx25B_strictBase S1 k)
    (hax : a ≠ x) (hbx : b ≠ x)
    {Z : Set M} (hZ : IsClosed Z) (hClear : ∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1 →
      ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u,v)) ∉ Z) :
    let Frel := (S1.B.base k).F (S1.ρ k) ∘ H.toEquiv
    ∃ (R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      1 < R ∧ R < 1+e₀ ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        Frel (euc2ProdToEuc4 (a,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        Frel (euc2ProdToEuc4 (b,R • u.1))) ∧
      Disjoint (F '' cdx25B_annulus)
        (Z ∪ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∧
      ∃ (Ψ : SmoothEucDiffeo 2) (y d w : ℝ),
        0 < d ∧ 0 < w ∧
        Ψ.toEquiv (WithLp.toLp 2 ![-(1/4 : ℝ),y]) = a ∧
        Ψ.toEquiv (WithLp.toLp 2 ![(1/4 : ℝ),y]) = b ∧
        (∀ z : Euc4, F z = Frel (cdx25B_baseAnnulusCoord Ψ y d R w z)) ∧
        ∃ e_band : ℝ, 0 < e_band ∧ 1 < R-e_band ∧ R+2*e_band < 1+e₀ ∧
          ∀ p : Euc 2, |p 0| ≤ 1/4+d → |p 1-y| ≤ d →
            ∀ v : Euc 2, R-e_band ≤ ‖v‖ → ‖v‖ ≤ R+e_band →
              Ψ.toEquiv p ∈ cdx25B_strictBase S1 k ∧
              Frel (euc2ProdToEuc4 (Ψ.toEquiv p,v)) ∉
                (Z ∪ ⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
                  SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∧
              Frel (euc2ProdToEuc4 (Ψ.toEquiv p,v)) ∉
                Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  intro Frel
  obtain ⟨Ψ,y,d,hd,ha',hb',hstrip⟩ :=
    cdx25B_exists_strip_avoid_point ((S1.C k).size_pos (S1.δ k))
      (fun j => ((S1.C k).size_half (S1.δ k) j).trans (by norm_num))
      ((S1.C k).size_gap (S1.δ k)) hab ha.1 hb.1 ha.2 hb.2 hax hbx hxs.2
  let B : Set (Euc 2) := {p | |p 0| ≤ 1/4+d ∧ |p 1-y| ≤ d}
  let A : Set (Euc 2) := Ψ.toEquiv '' B
  have hBcl : IsClosed B :=
    (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs) continuous_const).inter
      (isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).sub continuous_const).abs continuous_const)
  have hB : IsCompact B := by
    refine (isCompact_closedBall (0 : Euc 2) (1/4+2*d+|y|)).of_isClosed_subset hBcl ?_
    intro p hp
    rw [mem_closedBall_zero_iff]
    have hp0 : |p 0| ≤ 1/4+d := hp.1
    have hp1 : |p 1| ≤ d+|y| := by
      have h := abs_add_le (p 1-y) y
      rw [sub_add_cancel] at h
      linarith [hp.2]
    have hs : ‖p‖^2 = (p 0)^2+(p 1)^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]; simp [Real.norm_eq_abs,sq_abs]
    have h1 : ‖p‖ ≤ |p 0|+|p 1| := by
      nlinarith [norm_nonneg p,abs_nonneg (p 0),abs_nonneg (p 1),sq_abs (p 0),sq_abs (p 1),
        mul_nonneg (abs_nonneg (p 0)) (abs_nonneg (p 1))]
    linarith
  have hA : IsCompact A := hB.image Ψ.contDiff_toFun.continuous
  have hStrict (u : Euc 2) (hu : u ∈ A) : u ∈ cdx25B_strictBase S1 k ∧ u ≠ x := by
    rcases hu with ⟨p,hp,rfl⟩
    obtain ⟨hp1,hpx,hpc⟩ := hstrip p hp.1 hp.2
    exact ⟨⟨hp1,hpc⟩,hpx⟩
  let T := H.trans Sph.Φ_str.symm
  let D := cdx25B_strictBase S1 k
  have hSfix (u v : Euc 2) (hu : u ∉ D) :
      Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) :=
    Sph.hΦ_fix_out u v (fun h => hu (Sph.hBox_ret u (Metric.ball_subset_closedBall h)))
  have hTsnd (z : Euc4) : euc4SndCLM (T.toEquiv z) = euc4SndCLM z := by
    change euc4SndCLM (Sph.Φ_str.toEquiv.symm (H.toEquiv z)) = _
    rw [cdx25B_normal_preserving_symm Sph.Φ_str Sph.hΦ_snd,hHsnd]
  have hTfix (u v : Euc 2) (hu : u ∉ D) :
      T.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v) := by
    change Sph.Φ_str.toEquiv.symm (H.toEquiv (euc2ProdToEuc4 (u,v))) = _
    rw [hHfix u v hu,cdx25B_fixed_compl_symm Sph.Φ_str D hSfix u v hu]
  let A' := (fun z : Euc4 => euc4FstCLM (T.toEquiv z)) ''
    (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) (1+e₀)))
  have hA' : IsCompact A' :=
    ((hA.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image
      (euc4FstCLM.continuous.comp T.contDiff_toFun.continuous)
  have hStrict' (u : Euc 2) (hu : u ∈ A') :
      ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u-(S1.C k).u j‖ := by
    rcases hu with ⟨_,⟨⟨a,v⟩,⟨ha,_⟩,rfl⟩,rfl⟩
    exact cdx25B_fixed_compl_preserves T D hTsnd hTfix a v (hStrict a ha).1
  have hPatch : Disjoint (((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' (A' ×ˢ ClosedD2))) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨_,⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩,rfl⟩ hz
    exact hClear _ _ (hStrict' _ hu) (mem_closedBall_zero_iff.mp hv) hz
  obtain ⟨e,he,hele,hExt⟩ := cdx25B_strict_patch_exterior Sph hA' hStrict' hZ hPatch
  let ε := min e e₀
  have hε : 0 < ε := lt_min he he₀
  have hεe : ε ≤ e := min_le_left _ _
  have hε₀ : ε ≤ e₀ := min_le_right _ _
  let R := 1+ε/2
  let w := ε/4
  let L := cdx25B_baseAnnulusCoord Ψ y d R w
  let U₀ := cdx25B_baseAnnulusDom R w
  have hU₀ := cdx25B_baseAnnulusDom_open R w
  have hLcd := cdx25B_baseAnnulus_contDiffOn Ψ y d R w
  obtain ⟨hLinj,hLbij⟩ := cdx25B_baseAnnulus_regular Ψ y hd.ne'
    (show w ≠ 0 by dsimp [w]; positivity)
  have hAnn (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      z ∈ U₀ ∧ euc4FstCLM (L z) ∈ A ∧
      1 < ‖euc4SndCLM (L z)‖ ∧ ‖euc4SndCLM (L z)‖ ≤ 1+ε := by
    have hu : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hu' : ‖euc4FstCLM z‖ ≤ 3/2 := hz.2.1
    have hw (i : Fin 2) : |(euc4SndCLM z) i| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) i).trans hz.2.2
    have hr1 : 1 < R+w*(euc4SndCLM z) 1 := by
      dsimp [R,w]; nlinarith [(abs_le.mp (hw 1)).1,
        mul_nonneg hε.le (show 0 ≤ (euc4SndCLM z) 1+1 by linarith [(abs_le.mp (hw 1)).1])]
    have hr2 : R+w*(euc4SndCLM z) 1 ≤ 1+ε := by
      dsimp [R,w]; nlinarith [(abs_le.mp (hw 1)).2,
        mul_nonneg hε.le (show 0 ≤ 1-(euc4SndCLM z) 1 by linarith [(abs_le.mp (hw 1)).2])]
    have hzU : z ∈ U₀ := ⟨norm_ne_zero_iff.mp (by linarith),by linarith⟩
    refine ⟨hzU,?_,?_,?_⟩
    · let p : Euc 2 := WithLp.toLp 2 ![‖euc4FstCLM z‖-5/4, y+d*(euc4SndCLM z) 0]
      have hp : p ∈ B := by
        change |‖euc4FstCLM z‖-5/4| ≤ 1/4+d ∧ |y+d*(euc4SndCLM z) 0-y| ≤ d
        constructor
        · exact abs_le.mpr ⟨by linarith,by linarith⟩
        · rw [add_sub_cancel_left,abs_mul,abs_of_pos hd]
          exact mul_le_of_le_one_right hd.le (hw 0)
      refine ⟨p,hp,?_⟩
      change Ψ.toEquiv p = (euc4ToEuc2Prod (euc2ProdToEuc4 (Ψ.toEquiv p,_))).1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [cdx25B_baseAnnulus_norm Ψ y d R w hzU]; exact hr1
    · rw [cdx25B_baseAnnulus_norm Ψ y d R w hzU]; exact hr2
  have hAnnT (z : Euc4) (hz : z ∈ cdx25B_annulus) :
      euc4FstCLM (T.toEquiv (L z)) ∈ A' ∧
      1 < ‖euc4SndCLM (T.toEquiv (L z))‖ ∧
      ‖euc4SndCLM (T.toEquiv (L z))‖ ≤ 1+ε := by
    obtain ⟨_,ha,h1,h2⟩ := hAnn z hz
    refine ⟨⟨L z,⟨euc4ToEuc2Prod (L z),⟨ha,mem_closedBall_zero_iff.mpr (by
      change ‖euc4SndCLM (L z)‖ ≤ 1+e₀; linarith)⟩,
      euc2ProdToEuc4_euc4ToEuc2Prod _⟩,rfl⟩,?_⟩
    rw [hTsnd]
    exact ⟨h1,h2⟩
  obtain ⟨V,hV,hVsub,hFcd,hFbij,hFinj⟩ := Sph.hFstr_open_dom
  let J := T.toEquiv ∘ L
  have hJcd : ContDiffOn ℝ ∞ J U₀ := T.contDiff_toFun.contDiffOn.comp hLcd (fun _ _ => Set.mem_univ _)
  let U := U₀ ∩ J ⁻¹' V
  have hU : IsOpen U := hJcd.continuousOn.isOpen_inter_preimage hU₀ hV
  have hsub : cdx25B_annulus ⊆ U := by
    intro z hz
    obtain ⟨ha,hv1,hv2⟩ := hAnnT z hz
    refine ⟨(hAnn z hz).1,hVsub ?_⟩
    refine ⟨euc4ToEuc2Prod (J z),⟨⟨(hStrict' _ ha).1.le,fun j => ((hStrict' _ ha).2 j).le⟩,
      mem_closedBall_zero_iff.mpr ?_⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩
    change ‖euc4SndCLM (T.toEquiv (L z))‖ ≤ 1+2*Sph.ε_punc
    linarith
  let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
  let F := Fstr ∘ J
  have hF (z : Euc4) : F z = Frel (L z) := by
    change (S1.B.base k).F (S1.ρ k)
      (Sph.Φ_str.toEquiv (Sph.Φ_str.toEquiv.symm (H.toEquiv (L z)))) = _
    rw [Equiv.apply_symm_apply]; rfl
  refine ⟨R,U,F,by dsimp [R]; linarith,by dsimp [R]; linarith,hU,hsub,?_,?_,?_,?_,?_,?_,?_,⟨Ψ,y,d,w,hd,by dsimp [w]; positivity,ha',hb',hF,?_⟩⟩
  · exact hFcd.comp (hJcd.mono Set.inter_subset_left).contMDiffOn (fun z hz => hz.2)
  · intro z hz
    let c := chartAt Euc4 (Fstr (J z))
    have hDc : DifferentiableAt ℝ (c ∘ Fstr) (J z) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          (hFcd.contMDiffAt (hV.mem_nhds hz.2)))).differentiableAt (by simp)
    have hDL := (hLcd.contDiffAt (hU₀.mem_nhds hz.1)).differentiableAt (by simp)
    have hDJ := (hJcd.contDiffAt (hU₀.mem_nhds hz.1)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((c ∘ Fstr) ∘ J) z)
    rw [fderiv_comp _ hDc hDJ]
    have hJbij : Function.Bijective (fderiv ℝ J z) := by
      change Function.Bijective (fderiv ℝ (T.toEquiv ∘ L) z)
      rw [fderiv_comp _ (T.contDiff_toFun.differentiable (by simp) _) hDL]
      exact (T.bijective_fderiv (L z)).comp (hLbij _ hz.1)
    exact (hFbij _ hz.2).comp hJbij
  · intro z hz w hw heq
    exact hLinj (hsub hz).1 (hsub hw).1
      (T.toEquiv.injective (hFinj (hsub hz).2 (hsub hw).2 heq))
  · intro u
    rw [hF]
    have hu := norm_eq_one_of_boundaryS1 u
    congr 1
    unfold L cdx25B_baseAnnulusCoord
    change euc2ProdToEuc4 (Ψ.toEquiv (WithLp.toLp 2 ![‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1‖-5/4,
      y+d*(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).2 0]),
      ((R+w*(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).2 1)/‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1‖) •
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1) = _
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4,hu,PiLp.zero_apply,mul_zero,add_zero,div_one]
    rw [show (1 : ℝ)-5/4 = -(1/4) by norm_num,ha']
  · intro u
    rw [hF]
    have hu := norm_eq_one_of_boundaryS1 u
    congr 1
    have hpos : ‖(3/2 : ℝ) • u.1‖ = 3/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2),hu,mul_one]
    unfold L cdx25B_baseAnnulusCoord
    have hfst : euc4FstCLM (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) = (3/2 : ℝ) • u.1 := by
      ext i; fin_cases i <;> rfl
    have hsnd : euc4SndCLM (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) = 0 := by
      ext i; fin_cases i <;> rfl
    simp only [hfst,hsnd,hpos,PiLp.zero_apply,mul_zero,add_zero]
    rw [show (3/2 : ℝ)-5/4 = 1/4 by norm_num,hb',smul_smul]
    rw [show R/(3/2)*(3/2) = R by ring]
  · rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ (hbad | hneckbad)
    · obtain ⟨ha,hv1,hv2⟩ := hAnnT z hz
      have hh := hExt _ ha _ hv1 (hv2.trans (by linarith : 1+ε ≤ 1+e))
      change Fstr (euc2ProdToEuc4 (euc4ToEuc2Prod (J z))) ∉ _ at hh
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hh
      exact hh hbad
    · obtain ⟨_,ha,_,hv2⟩ := hAnn z hz
      rw [hF] at hneckbad
      have hn := (hneck _ _ (hStrict _ ha).1 (hv2.trans (by linarith : 1+ε ≤ 1+e₀))).1
      change Frel (euc2ProdToEuc4 (euc4ToEuc2Prod (L z))) ∈ _ → _ at hn
      rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hn
      exact (hStrict _ ha).2 (hn hneckbad)
  · rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hhit
    obtain ⟨ha,hv1,hv2⟩ := hAnnT z hz
    have hmem : F z ∈ Fstr ''
      (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1+Sph.ε_punc})) := by
      exact ⟨J z,⟨euc4ToEuc2Prod (J z),⟨⟨(hStrict' _ ha).1.le,fun j => ((hStrict' _ ha).2 j).le⟩,
        hv1,hv2.trans (by linarith)⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩,rfl⟩
    exact Set.disjoint_left.mp Sph.hOpen_disj_innerShell hhit hmem

  · let e_band := ε/8
    refine ⟨e_band,by dsimp [e_band]; positivity,by dsimp [R,e_band]; linarith,
      by dsimp [R,e_band]; linarith,?_⟩
    intro p hp hq v hv₁ hv₂
    have ha : Ψ.toEquiv p ∈ A := ⟨p,⟨hp,hq⟩,rfl⟩
    have hvlo : 1 < ‖v‖ := by dsimp [R,e_band] at hv₁; linarith
    have hvhi : ‖v‖ ≤ 1+ε := by dsimp [R,e_band] at hv₂; linarith
    let z := T.toEquiv (euc2ProdToEuc4 (Ψ.toEquiv p,v))
    let u' := euc4FstCLM z
    have hu'A : u' ∈ A' := by
      refine ⟨_,⟨(Ψ.toEquiv p,v),⟨ha,mem_closedBall_zero_iff.mpr ?_⟩,rfl⟩,rfl⟩
      linarith
    have hTv := cdx25B_normal_preserving_apply T hTsnd (Ψ.toEquiv p) v
    have hEq : Frel (euc2ProdToEuc4 (Ψ.toEquiv p,v)) = Fstr (euc2ProdToEuc4 (u',v)) := by
      have he : Fstr z = Frel (euc2ProdToEuc4 (Ψ.toEquiv p,v)) := by
        change (S1.B.base k).F (S1.ρ k) (Sph.Φ_str.toEquiv (Sph.Φ_str.toEquiv.symm
          (H.toEquiv (euc2ProdToEuc4 (Ψ.toEquiv p,v))))) = _
        rw [Equiv.apply_symm_apply]; rfl
      rw [← he]
      exact congrArg Fstr hTv
    refine ⟨(hStrict _ ha).1,?_,?_⟩
    · rintro (hbad | hbad)
      · rw [hEq] at hbad
        exact hExt u' hu'A v hvlo (hvhi.trans (by linarith)) hbad
      · exact (hStrict _ ha).2 ((hneck _ _ (hStrict _ ha).1 (by linarith)).1 hbad)
    · intro hbad
      rw [hEq] at hbad
      have hmem : Fstr (euc2ProdToEuc4 (u',v)) ∈ Fstr ''
        (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖} ×ˢ
          {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1+Sph.ε_punc})) :=
        ⟨_,⟨(u',v),⟨⟨(hStrict' _ hu'A).1.le,fun j => ((hStrict' _ hu'A).2 j).le⟩,
          hvlo,hvhi.trans (by linarith)⟩,rfl⟩,rfl⟩
      exact Set.disjoint_left.mp Sph.hOpen_disj_innerShell hbad hmem

theorem cdx25B_relative_lifted_base_annulus
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k)
    (H : SmoothEucDiffeo 4)
    (hHsnd : ∀ z : Euc4, euc4SndCLM (H.toEquiv z) = euc4SndCLM z)
    (hHfix : ∀ u v : Euc 2, u ∉ cdx25B_strictBase S1 k →
      H.toEquiv (euc2ProdToEuc4 (u,v)) = euc2ProdToEuc4 (u,v))
    {e₀ : ℝ} (he₀ : 0 < e₀) (he₀le : e₀ ≤ Sph.ε_punc)
    {x a b : Euc 2}
    (hneck : ∀ u v : Euc 2, u ∈ cdx25B_strictBase S1 k → ‖v‖ ≤ 1+e₀ →
      (((S1.B.base k).F (S1.ρ k) ∘ H.toEquiv) (euc2ProdToEuc4 (u,v)) ∈
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ↔ u = x))
    (hxs : x ∈ cdx25B_strictBase S1 k)
    (hab : a ≠ b) (ha : a ∈ cdx25B_strictBase S1 k) (hb : b ∈ cdx25B_strictBase S1 k)
    (hax : a ≠ x) (hbx : b ≠ x)
    {Z : Set M} (hZ : IsClosed Z) (hClear : Disjoint (S1.B.swarmRetainedBase S1.ρ k) Z) :
    let Frel := (S1.B.base k).F (S1.ρ k) ∘ H.toEquiv
    ∃ (R : ℝ) (U : Set Euc4) (F : Euc4 → M),
      1 < R ∧ R < 1+e₀ ∧
      IsOpen U ∧ cdx25B_annulus ⊆ U ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U ∧
      (∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      Set.InjOn F cdx25B_annulus ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 (u.1,0)) =
        Frel (euc2ProdToEuc4 (a,R • u.1))) ∧
      (∀ u : BoundaryS1, F (euc2ProdToEuc4 ((3/2 : ℝ) • u.1,0)) =
        Frel (euc2ProdToEuc4 (b,R • u.1))) ∧
      Disjoint (F '' cdx25B_annulus)
        (Z ∪ (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
      Disjoint (F '' cdx25B_annulus)
        (Sph.D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  intro Frel
  have hClear' (u v : Euc 2) (hu : u ∈ cdx25B_strictBase S1 k) (hv : ‖v‖ ≤ 1) :
      ((S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv) (euc2ProdToEuc4 (u,v)) ∉ Z := by
    intro hz
    have he := cdx25B_straightening_image_retained Sph
    let E := {u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u-(S1.C k).u j‖}
    have hm : Sph.Φ_str.toEquiv (euc2ProdToEuc4 (u,v)) ∈ euc2ProdToEuc4 '' (E ×ˢ ClosedD2) := by
      rw [← he]
      exact ⟨_,⟨(u,v),⟨⟨hu.1.le,fun j => (hu.2 j).le⟩,mem_closedBall_zero_iff.mpr hv⟩,rfl⟩,rfl⟩
    rcases hm with ⟨⟨u',v'⟩,⟨hu',hv'⟩,heq⟩
    let p : StandardHandle := (⟨u',mem_closedBall_zero_iff.mpr hu'.1⟩,⟨v',hv'⟩)
    exact Set.disjoint_left.mp hClear ⟨handleToEuc4 p,⟨p,hu'.2,rfl⟩,
      congrArg ((S1.B.base k).F (S1.ρ k)) heq⟩ hz
  obtain ⟨R,U,F,hR,hR',hU,hAnn,hcd,hbij,hinj,hIn,hOut,hDisj,hSph,_⟩ :=
    cdx25B_relative_lifted_base_annulus_of_strict_patch Sph H hHsnd hHfix he₀ he₀le
      hneck hxs hab ha hb hax hbx hZ hClear'
  exact ⟨R,U,F,hR,hR',hU,hAnn,hcd,hbij,hinj,hIn,hOut,hDisj,hSph⟩

end

#print axioms cdx25B_relative_lifted_base_annulus_of_strict_patch
#print axioms cdx25B_relative_lifted_base_annulus
end Poincare4DModern.Core
