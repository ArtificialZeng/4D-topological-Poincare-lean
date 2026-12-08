import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_01_SmoothExteriorTube4D

/-! A projection obstruction in the whole radius-four corner chart. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A disk map pointing strictly inward along every boundary radius has a zero. -/
private theorem inward_zero (f : ClosedD2 → Euc 2) (hf : Continuous f)
    (hb : ∀ u : ClosedD2, ‖u.1‖ = 1 → ∃ a : ℝ, a < 0 ∧ f u = a • u.1) :
    ∃ u : ClosedD2, ‖u.1‖ < 1 ∧ f u = 0 := by
  have hb_ne (u : ClosedD2) (hu : ‖u.1‖ = 1) : f u ≠ 0 := by
    obtain ⟨a,ha,he⟩ := hb u hu
    rw [he]
    exact smul_ne_zero ha.ne (fun h => by simp [h] at hu)
  suffices h : ∃ u : ClosedD2, f u = 0 by
    obtain ⟨u,hu⟩ := h
    exact ⟨u, lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2)
      (fun h => hb_ne u h hu),hu⟩
  by_contra! h
  let g (u : ClosedD2) := ‖f u‖⁻¹ • f u
  have hg (u : ClosedD2) : ‖g u‖ = 1 := by
    dsimp [g]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h u))]
  let G (u : ClosedD2) : ClosedD2 := ⟨g u,mem_closedBall_zero_iff.mpr (hg u).le⟩
  have hG : Continuous G :=
    ((hf.norm.inv₀ fun u => norm_ne_zero_iff.mpr (h u)).smul hf).subtype_mk _
  obtain ⟨u,hu⟩ := brouwer_fixed_point_closedBall G hG
  have he : g u = u.1 := congrArg Subtype.val hu
  have hun : ‖u.1‖ = 1 := he ▸ hg u
  obtain ⟨a,ha,hfu⟩ := hb u hun
  have hneg : g u = (-1 : ℝ) • u.1 := by
    dsimp [g]
    rw [hfu,norm_smul,Real.norm_eq_abs,abs_of_neg ha,hun,mul_one,smul_smul]
    congr 1
    field_simp [ha.ne]
  have heq : (2 : ℝ) • u.1 = 0 := by
    have hneg' : u.1 = -u.1 := he.symm.trans (hneg.trans (neg_one_smul ℝ u.1))
    calc (2 : ℝ) • u.1 = u.1 + u.1 := two_smul _ _
         _ = -u.1 + u.1 := congrArg (fun v : Euc 2 => v + u.1) hneg'
         _ = 0 := neg_add_cancel _
  rcases smul_eq_zero.mp heq with htwo | hzero
  · norm_num at htwo
  · simp [hzero] at hun

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {η_cap η_pre2 η_sep : ControlRadius} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}

/-- Every smooth B replacement agreeing only on the radius-one-half circle
has a strict-inner point outside the radius-four corner chart, or on its
coordinate first plane at radius strictly greater than one. -/
theorem cdxAstra25_inner_corner_escape
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k)))
    (C : SmoothCap4D ((S1.T k).stage.toThickened.basisB j))
    (hseam : ∀ u : ClosedD2, ‖u.1‖ = 1 / 2 →
      C.disc.core u = (sep.C_parB k j h).disc.core u) :
    let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
    let L := (Qv.Q.cornerChart m).chart.scaledEmbed
    ∃ u : ClosedD2, ‖u.1‖ < 1 / 2 ∧
      (C.disc.core u ∉ L '' Metric.closedBall (0 : Euc4) 4 ∨
        ∃ z : Euc4, z ∈ PlaneA ∧ 1 < ‖z‖ ∧ ‖z‖ ≤ 4 ∧ C.disc.core u = L z) := by
  intro m L
  let B := Metric.closedBall (0 : Euc4) 4
  let ψ := swarmPuncDiskDiffeo2D.toEquiv
  have hψ (z : Euc 2) : ‖ψ.symm z‖ = ‖z‖ := by
    have hn := norm_swarmPuncDiskDiffeo2D (ψ.symm z)
    change ‖ψ (ψ.symm z)‖ = _ at hn
    rw [ψ.apply_symm_apply] at hn
    exact hn.symm
  let s (u : ClosedD2) : ClosedD2 := ⟨ψ.symm ((1/2 : ℝ) • u.1), by
    rw [mem_closedBall_zero_iff,hψ,norm_smul]
    rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith [mem_closedBall_zero_iff.mp u.2]⟩
  have hs0 : Continuous (fun u : ClosedD2 => (1/2 : ℝ) • u.1) :=
    continuous_subtype_val.const_smul (1/2 : ℝ)
  have hs : Continuous s :=
    (swarmPuncDiskDiffeo2D.contDiff_invFun.continuous.comp hs0).subtype_mk _
  have hsn (u : ClosedD2) : ‖(s u).1‖ = (1/2 : ℝ) * ‖u.1‖ := by
    change ‖ψ.symm _‖ = _
    rw [hψ,norm_smul,Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
  have hseam' (u : ClosedD2) (hu : ‖u.1‖ = 1) :
      ∃ v w : ClosedD2, v.1 = (1/2 : ℝ) • u.1 ∧
        C.disc.core (s u) = L (swarmModelMeridianB.framing (v,w)) := by
    have hn : ‖(s u).1‖ = 1/2 := by rw [hsn,hu,mul_one]
    obtain ⟨v,w,hv,he⟩ := cdxUltra25B_parallelB_outer_raw (sep := sep) k j h (s u) hn.ge
    exact ⟨v,w,hv.trans (ψ.apply_symm_apply _),(hseam _ hn).trans he⟩
  by_cases hall : ∀ u : ClosedD2, ‖u.1‖ < 1/2 → C.disc.core u ∈ L '' B
  · let T := B.domRestrict L
    let e := ((Qv.Q.cornerChart m).chart.scaledEmbed_isEmbedding
      (Qv.Q.cornerChart m).scale_four.le).toHomeomorph
    have hsub (u : ClosedD2) : C.disc.core (s u) ∈ Set.range T := by
      have hu : C.disc.core (s u) ∈ L '' B := by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp u.2) with hlt | heq
        · exact hall _ (by rw [hsn]; linarith)
        · obtain ⟨v,w,_,he⟩ := hseam' u heq
          exact ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball
            (by norm_num : (2 : ℝ) ≤ 4) (swarmModelMeridianB_framing_subset_ball2 ⟨(v,w),rfl⟩)),he.symm⟩
      obtain ⟨z,hz,he⟩ := hu
      exact ⟨⟨z,hz⟩,he⟩
    let Y (u : ClosedD2) : Set.range T := ⟨C.disc.core (s u),hsub u⟩
    have hY : Continuous Y := (C.disc.core.continuous.comp hs).subtype_mk _
    let Z (u : ClosedD2) : B := e.symm (Y u)
    have hZ : Continuous Z := e.symm.continuous.comp hY
    have hL (u : ClosedD2) : L (Z u).1 = C.disc.core (s u) :=
      congrArg Subtype.val (e.apply_symm_apply (Y u))
    let f (u : ClosedD2) := euc4SndCLM (Z u).1
    have hf : Continuous f := euc4SndCLM.continuous.comp (continuous_subtype_val.comp hZ)
    have hfb (u : ClosedD2) (hu : ‖u.1‖ = 1) : ∃ a : ℝ, a < 0 ∧ f u = a • u.1 := by
      obtain ⟨v,w,hv,he⟩ := hseam' u hu
      have hcoord := (Qv.Q.cornerChart m).chart.scaledEmbed_injOn
        (Qv.Q.cornerChart m).scale_four.le (Z u).2
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨(v,w),rfl⟩))) ((hL u).trans he)
      let t := (w.1 1) / 8
      let a := 1 - (Real.cos t - Real.sin t) / 64
      have ha : 0 < a := by
        dsimp [a]
        linarith [(abs_le.mp (Real.abs_cos_le_one t)).2,(abs_le.mp (Real.abs_sin_le_one t)).1]
      refine ⟨-a * (1/2), by linarith, ?_⟩
      change euc4SndCLM (Z u).1 = _
      rw [hcoord]
      change euc4SndCLM (swarmMeridianBExt (handleToEuc4 (v,w))) = _
      simp only [swarmMeridianBExt,handleToEuc4,euc4SndCLM,euc4FstCLM,
        ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk,euc4ToEuc2Prod_euc2ProdToEuc4]
      change a • swarmDiskShift2D (-v.1) = _
      rw [swarmDiskShift2D_eq_self (by rw [norm_neg,hv,norm_smul,hu]; norm_num),
        hv,smul_neg,smul_smul,← neg_smul]
      congr 1
      ring
    obtain ⟨u,hu,hzero⟩ := inward_zero f hf hfb
    have hplane : (Z u).1 ∈ PlaneA :=
      ⟨congrArg (fun z : Euc 2 => z 0) hzero,congrArg (fun z : Euc 2 => z 1) hzero⟩
    have hrad : 1 < ‖(Z u).1‖ := by
      by_contra! hrad
      have hit := (Qv.Q.cornerChart m).planeA_subset
        ⟨(Z u).1,⟨hplane,mem_closedBall_zero_iff.mpr hrad⟩,rfl⟩
      exact Set.disjoint_left.mp C.disc.disjoint_K (C.disc.range_core_subset ⟨s u,rfl⟩)
        (Or.inr (mem_iUnion.mpr ⟨(Qv.Q.S.whitneyPair m).firstDisc,hL u ▸ hit⟩))
    exact ⟨s u,by rw [hsn]; linarith,Or.inr ⟨(Z u).1,hplane,hrad,
      mem_closedBall_zero_iff.mp (Z u).2,(hL u).symm⟩⟩
  · push Not at hall
    obtain ⟨u,hu,he⟩ := hall
    exact ⟨u,hu,Or.inl he⟩

/-- A single positive ambient distance from the raw carrier is forced for
every replacement on the given branch. The distance depends on the corner
chart and the ambient metric and is uniform over the replacement caps. -/
theorem cdxAstra25_uniform_inner_raw_clearance
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
    let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
    let R := Set.range (cdxUltra25B_rawModel (Qv := Qv) m)
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : SmoothCap4D ((S1.T k).stage.toThickened.basisB j),
      (∀ u : ClosedD2, ‖u.1‖ = 1/2 → C.disc.core u = (sep.C_parB k j h).disc.core u) →
      ∃ u : ClosedD2, ‖u.1‖ < 1/2 ∧ C.disc.core u ∉ Metric.cthickening δ R := by
  intro m R
  let T := (Qv.Q.cornerChart m).chart
  let V := Metric.ball (0 : Euc4) 3 ∩ {z | ‖euc4FstCLM z‖ < 1}
  have hV : IsOpen V := isOpen_ball.inter (isOpen_lt euc4FstCLM.continuous.norm continuous_const)
  have h4 : (4 : ℝ) ≤ T.radius / T.scale :=
    (le_div_iff₀ T.scale_pos).mpr (Qv.Q.cornerChart m).scale_four.le
  have hU : IsOpen (T.scaledEmbed '' V) := T.scaledEmbed_isOpen_of_subset_ball hV
    (fun _ hz => Metric.ball_subset_ball (by linarith : (3 : ℝ) ≤ T.radius / T.scale) hz.1)
  have hR : R ⊆ T.scaledEmbed '' V := by
    rintro _ ⟨p,rfl⟩
    refine ⟨_,⟨Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p,rfl⟩),?_⟩,rfl⟩
    change ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ < 1
    linarith [outCor_meridianB_framing_fst_norm_le ⟨p,rfl⟩]
  have hc : IsCompact R := isCompact_range
    (cdxUltra25B_rawModel_embedding (Qv := Qv) m).continuous
  obtain ⟨δ,hδ,hUδ⟩ := hc.exists_cthickening_subset_open hU hR
  refine ⟨δ,hδ,?_⟩
  intro C hseam
  obtain ⟨u,hu,he⟩ := cdxAstra25_inner_corner_escape (sep := sep) k j h C hseam
  refine ⟨u,hu,?_⟩
  intro hthick
  obtain ⟨w,hw,hwe⟩ := hUδ hthick
  have hw4 := Metric.ball_subset_closedBall (Metric.ball_subset_ball
    (by norm_num : (3 : ℝ) ≤ 4) hw.1)
  rcases he with hOut | ⟨z,hA,h1,hz4,hz⟩
  · exact hOut ⟨w,hw4,hwe⟩
  · have hwz := T.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le hw4
      (mem_closedBall_zero_iff.mpr hz4) (hwe.trans hz)
    have hfst : ‖euc4FstCLM z‖ < 1 := hwz ▸ hw.2
    have hsnd : euc4SndCLM z = 0 := by
      ext i
      fin_cases i
      · exact hA.1
      · exact hA.2
    have hsquare := v0_euc4_norm_sq_split z
    rw [hsnd,norm_zero] at hsquare
    nlinarith [norm_nonneg (euc4FstCLM z)]

/-- When the first sheet contains its whole coordinate plane through radius four,
a strict-inner point leaves that chart ball. For every smaller compact chart
ball this gives a positive clearance uniform over all candidate caps. -/
theorem cdxAstra25_clean_chart_inner_escape
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k)))
    (ρ : ℝ) (hρ : ρ < 4) :
    let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
    let T := (Qv.Q.cornerChart m).chart
    (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
      T.scaledEmbed z ∈ Set.range (Qv.Q.S.F' (Qv.Q.S.whitneyPair m).firstDisc).core) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : SmoothCap4D ((S1.T k).stage.toThickened.basisB j),
      (∀ u : ClosedD2, ‖u.1‖ = 1/2 → C.disc.core u = (sep.C_parB k j h).disc.core u) →
      ∃ u : ClosedD2, ‖u.1‖ < 1/2 ∧
        C.disc.core u ∉ T.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∧
        C.disc.core u ∉ Metric.cthickening δ (T.scaledEmbed '' Metric.closedBall (0 : Euc4) ρ) := by
  intro m T hplane
  have h4 : (4 : ℝ) ≤ T.radius / T.scale :=
    (le_div_iff₀ T.scale_pos).mpr (Qv.Q.cornerChart m).scale_four.le
  have hopen := T.scaledEmbed_isOpen_of_subset_ball isOpen_ball (Metric.ball_subset_ball h4)
  have hc := (isCompact_closedBall (0 : Euc4) ρ).image_of_continuousOn
    (T.scaledEmbed_continuousOn ((mul_le_mul_of_nonneg_right hρ.le T.scale_pos.le).trans
      (Qv.Q.cornerChart m).scale_four.le))
  obtain ⟨δ,hδ,hsub⟩ := hc.exists_cthickening_subset_open hopen
    (Set.image_mono (Metric.closedBall_subset_ball hρ))
  refine ⟨δ,hδ,?_⟩
  intro C hseam
  obtain ⟨u,hu,he⟩ := cdxAstra25_inner_corner_escape (sep := sep) k j h C hseam
  have hOut : C.disc.core u ∉ T.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    rcases he with he | ⟨z,hz,_,hz4,he⟩
    · exact he
    · have hhit := hplane z (mem_closedBall_zero_iff.mpr hz4) hz
      exact False.elim (Set.disjoint_left.mp C.disc.disjoint_K (C.disc.range_core_subset ⟨u,rfl⟩)
        (Or.inr (mem_iUnion.mpr ⟨(Qv.Q.S.whitneyPair m).firstDisc,he ▸ hhit⟩)))
  exact ⟨u,hu,hOut,fun hbad => hOut (Set.image_mono Metric.ball_subset_closedBall (hsub hbad))⟩

section Canonical
variable (S3 : SwarmW09Stage3Package η P) (Caps : SwarmV5TubedCapsPackage S3)
variable {liftc : SwarmCliffordModelLiftEq_v5 (swarmV5_assemble_v5_canon S3 Caps).1}
  {oc : Sub24OutwardCapsGen η_cap η_pre2 (swarmV5_assemble_v5_canon S3 Caps).1 liftc}
  {S : SwarmV5.SwarmTorusStage1NeckHandoff (swarmV5_assemble_v5_canon S3 Caps).1 liftc}
  (sepC : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep (swarmV5_assemble_v5_canon S3 Caps).1 liftc oc S)

/-- For every actual canonical V5 assembly the radius-four hypothesis is
supplied by the clean corner chart used by that assembly. -/
theorem cdxAstra25_canonical_inner_leaves_corner4
    (k : S3.S.κ) (j : Fin (S.T k).stage.toThickened.genus)
    (h : S.isParTorus k (j.cast (sepC.hG_eq k))) (ρ : ℝ) (hρ : ρ < 4) :
    let m := S.parTorusLabel k (j.cast (sepC.hG_eq k)) h
    let T := (S3.pkg.CC.chart m).chart
    ∃ δ : ℝ, 0 < δ ∧ ∀ C : SmoothCap4D ((S.T k).stage.toThickened.basisB j),
      (∀ u : ClosedD2, ‖u.1‖ = 1/2 → C.disc.core u = (sepC.C_parB k j h).disc.core u) →
      ∃ u : ClosedD2, ‖u.1‖ < 1/2 ∧
        C.disc.core u ∉ T.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ∧
        C.disc.core u ∉ Metric.cthickening δ (T.scaledEmbed '' Metric.closedBall (0 : Euc4) ρ) :=
  cdxAstra25_clean_chart_inner_escape (sep := sepC) k j h ρ hρ
    (S3.pkg.CC.planeA (S.parTorusLabel k (j.cast (sepC.hG_eq k)) h))
end Canonical

#print axioms cdxAstra25_inner_corner_escape
#print axioms cdxAstra25_uniform_inner_raw_clearance
#print axioms cdxAstra25_clean_chart_inner_escape
#print axioms cdxAstra25_canonical_inner_leaves_corner4
end Poincare4DModern.Core
