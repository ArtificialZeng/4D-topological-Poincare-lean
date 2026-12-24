import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H_ThinF_PolarPatches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PipingAndGluedMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 04H ThinF Part 2 — Step-2 Radial Thinning, Pushout Tubes & Twisted-Model Match

Completes AGY #29's exclusive mission on Frontier #2 (`P1AWhitneyCompletionHyp_v4_canon`), building
cleanly on `SwarmWhitney04H_ThinF_PolarPatches4D` (Step-1 polar normal reframing) and `04G`'s
`SwarmW04GWholeFamily` outer collars without touching `Close2_02` / `Close2_03B` / `Close2_03C`.

Given any smooth twisted outer-collar datum `col : SwarmW04HCollarData A` (directly constructible
from `04G`'s `SwarmW04GWholeFamily A` via `SwarmW04HCollarData.ofWholeFamily` or
`swarmW04H_thinF_exists_collarData_of_wholeFamily`):

1. **Step-2 smooth radial thinning** (`swarmW04H_thinF_exists_reframedFamily`):
   Applies smooth radial normal thinning `normalThinMap4D (boostRadialThinProfile (c i) (δ_bdy i))`
   to `pol.A_polar` (keeping `(R.A_final.F i).core = (A.F i).core`,
   `discCoreMap4D (R.A_final.F i) = discCoreMap4D (A.F i)`, and `R.A_final.G = A.G` verbatim!),
   choosing `c i, δ_bdy i` below all Voronoi, outer-collar, twisted-pullback (`δ_tw`), inner-half
   (`δ_in`), and double-point separation (`δ_sep`) margins.
2. **Master export** (`swarmW04H_thinF_charts_and_pushTubes`):
   For ANY `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` matching `R.A_final.F`,
   `col.outerCollar`, `R.movingDisc`, and `R.movingPatch` (up to an index equivalence
   `e : S.κ ≃ col.D.κ`), delivers unconditionally:
   - `Nonempty S.Stage3FramingPushoutTubes` (including inner-half avoidance `{‖p.1.1.1‖ ≤ 1/2}`),
   - `S.OuterCollarMatchesTwistedModel` (`moving_sheet` into `thickModelSheetA'`, `moving_frontier`,
     `collisions_covered`, `stationary_sheet` into `thickModelSheetB`, `stationary_injective`).
3. **Zero-transport Stage 3 builder & direct `04G` collar adapter**:
   - `swarmW04H_thinF_buildStage3` + `swarmW04H_thinF_buildStage3_charts_and_pushTubes`:
     definitionally preserves `S.F' = R.A_final.F`, `S.G' = A.G`, `(S.outerCollar k).collarMap`,
     and `(S.whitney k).framing` / `.core` / `.extMap` for any matched Whitney disc family `Wd`
     (e.g., band-tubed discs from `04H_BandTube`), ready to plug into `04H` / `09C` / `10_DirectSeal`.
   - `swarmW04H_thinF_exists_stage3_of_collar`, `swarmW04H_thinF_exists_collarData_of_wholeFamily`,
     and `swarmW04H_thinF_exists_reframed_of_wholeFamily`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Twisted Handle Coordinates & Monotonicity of Radial Thinning -/

section TwistedCoordsAndMonotonicity

/-- Handle-coordinate embedding of `twistedWhitneyModel.symm` into `Euc4`. -/
def swarmW04HThinFTwH (x : Euc4) : Euc4 :=
  handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))

lemma swarmW04H_thinF_twisted_outer_gt_half {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain) :
    1 / 2 < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)).1.1‖ := by
  have hx2 : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ := hx.2
  change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖)⁻¹ •
    (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
  exact (lt_div_iff₀ (by positivity)).2 (by linarith)

lemma swarmW04H_thinF_twH_mem_outerCollarBox {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain) :
    swarmW04HThinFTwH x ∈ close2OuterCollarBox := by
  have hgt := swarmW04H_thinF_twisted_outer_gt_half hx
  unfold swarmW04HThinFTwH
  refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
  · linarith only [hgt]
  · exact norm_le_one_of_closedD2 _
  · exact norm_le_one_of_closedD2 _

lemma swarmW04H_thinF_twH_mem_collarDomain {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain) :
    swarmW04HThinFTwH x ∈ close2CollarDomain := by
  have hbox := swarmW04H_thinF_twH_mem_outerCollarBox hx
  exact ⟨by linarith only [hbox.1], by linarith only [hbox.2.1], by linarith only [hbox.2.2]⟩

lemma swarmW04H_thinF_isOpenEmbedding_twH : IsOpenEmbedding swarmW04HThinFTwH := by
  have h1 : IsOpenEmbedding (fun z : Euc4 => handleToEuc4 (Outer.euc4ToHandleInterior z)) := by
    have hopen_int : IsOpenEmbedding (fun p : handleInterior => handleToEuc4 p.1) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
        (fun a b h => Subtype.ext (isEmbedding_handleToEuc4.injective h)) ?_
      intro V hV
      have hOpenBall : IsOpen (Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1) :=
        Metric.isOpen_ball.prod Metric.isOpen_ball
      let hhomeo : Euc4 ≃ₜ (Euc 2 × Euc 2) :=
        { toFun := euc4ToEuc2Prod
          invFun := euc2ProdToEuc4
          left_inv := euc2ProdToEuc4_euc4ToEuc2Prod
          right_inv := euc4ToEuc2Prod_euc2ProdToEuc4
          continuous_toFun := continuous_euc4ToEuc2Prod
          continuous_invFun := continuous_euc2ProdToEuc4 }
      have hcomp : (fun p : handleInterior => handleToEuc4 p.1) =
          hhomeo.symm ∘ (fun p : handleInterior => ((p.1.1 : Euc 2), (p.1.2 : Euc 2))) := by
        funext p
        change handleToEuc4 p.1 = euc2ProdToEuc4 ((p.1.1 : Euc 2), (p.1.2 : Euc 2))
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod (handleToEuc4 p.1), euc4ToEuc2Prod_handleToEuc4]
      have hmap_open : IsOpen ((fun p : handleInterior => ((p.1.1 : Euc 2), (p.1.2 : Euc 2))) '' V) := by
        let incl : handleInterior → Euc 2 × Euc 2 := fun p => ((p.1.1 : Euc 2), (p.1.2 : Euc 2))
        have hrange : Set.range incl = Metric.ball (0 : Euc 2) 1 ×ˢ Metric.ball (0 : Euc 2) 1 := by
          ext ⟨u, v⟩; constructor
          · rintro ⟨p, hp⟩
            have hp1 : (p.1.1 : Euc 2) = u := congrArg Prod.fst hp
            have hp2 : (p.1.2 : Euc 2) = v := congrArg Prod.snd hp
            rw [← hp1, ← hp2]; exact p.2
          · rintro ⟨hu, hv⟩
            exact ⟨⟨(⟨u, Metric.ball_subset_closedBall hu⟩, ⟨v, Metric.ball_subset_closedBall hv⟩),
              ⟨hu, hv⟩⟩, rfl⟩
        have hemb : IsEmbedding incl := by
          have h1 : IsEmbedding (fun p : StandardHandle => ((p.1 : Euc 2), (p.2 : Euc 2))) :=
            IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
          exact h1.comp IsEmbedding.subtypeVal
        have hopen_incl : IsOpenEmbedding incl := ⟨hemb, hrange.symm ▸ hOpenBall⟩
        exact hopen_incl.isOpenMap V hV
      rw [hcomp, Set.image_comp]
      exact hhomeo.symm.isOpenMap _ hmap_open
    let f : Euc4 → handleInterior := fun z => ⟨Outer.euc4ToHandleInterior z, by
      have h1 : ‖(Outer.euc4ToHandleInterior z).1.1‖ < 1 := by
        change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).1‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).1‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul,
          div_lt_one (by positivity)]
        linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 z).1]
      have h2 : ‖(Outer.euc4ToHandleInterior z).2.1‖ < 1 := by
        change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).2‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).2‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul,
          div_lt_one (by positivity)]
        linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 z).2]
      exact ⟨mem_ball_zero_iff.mpr h1, mem_ball_zero_iff.mpr h2⟩⟩
    have hf_open : IsOpenEmbedding f := by
      have hsurj : Function.Surjective f := fun ⟨⟨⟨u, _⟩, ⟨v, _⟩⟩, ⟨hu, hv⟩⟩ => by
        have hu1 : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
        have hv1 : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
        let z := Outer.euc4HomeoEuc2ProdEuc2.symm ((1 - ‖u‖)⁻¹ • u, (1 - ‖v‖)⁻¹ • v)
        refine ⟨z, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
        · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).1‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).1 = u
          have hz1 : (Outer.euc4HomeoEuc2ProdEuc2 z).1 = (1 - ‖u‖)⁻¹ • u := by simp [z]
          rw [hz1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), smul_smul]
          have hfac : (1 + (1 - ‖u‖)⁻¹ * ‖u‖)⁻¹ * (1 - ‖u‖)⁻¹ = 1 := by
            have hne : 1 - ‖u‖ ≠ 0 := by linarith
            field_simp [hne]; ring
          rw [hfac, one_smul]
        · change (1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).2‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).2 = v
          have hz2 : (Outer.euc4HomeoEuc2ProdEuc2 z).2 = (1 - ‖v‖)⁻¹ • v := by simp [z]
          rw [hz2, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith)), smul_smul]
          have hfac : (1 + (1 - ‖v‖)⁻¹ * ‖v‖)⁻¹ * (1 - ‖v‖)⁻¹ = 1 := by
            have hne : 1 - ‖v‖ ≠ 0 := by linarith
            field_simp [hne]; ring
          rw [hfac, one_smul]
      have hf_emb : IsEmbedding f :=
        IsEmbedding.subtypeVal.of_comp_iff.mp Outer.isEmbedding_euc4ToHandleInterior
      exact (hf_emb.toHomeomorphOfSurjective hsurj).isOpenEmbedding
    exact hopen_int.comp hf_open
  exact h1.comp twistedWhitneyModel.symm.isOpenEmbedding

lemma swarmW04H_thinF_isOpen_twH_collarDomain :
    IsOpen (swarmW04HThinFTwH '' twistedWhitneyCollarDomain) := by
  have hdom_open : IsOpen twistedWhitneyCollarDomain :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const
      (continuous_fst.comp (Outer.euc4HomeoEuc2ProdEuc2.continuous.comp
        twistedWhitneyModel.symm.continuous)).norm)
  exact swarmW04H_thinF_isOpenEmbedding_twH.isOpenMap _ hdom_open

/-- `boostRadialThinProfile c δ u` is monotone increasing in BOTH `c` and `δ` for `‖u‖ < 1`. -/
lemma swarmW04H_thinF_boostRadialThinProfile_mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : Euc 2}
    (hc12 : c₁ ≤ c₂) (hc2_le1 : c₂ ≤ 1) (hδ1_pos : 0 < δ₁) (hδ12 : δ₁ ≤ δ₂) (hu : ‖u‖ < 1) :
    boostRadialThinProfile c₁ δ₁ u ≤ boostRadialThinProfile c₂ δ₂ u := by
  unfold boostRadialThinProfile
  have hδ2_pos : 0 < δ₂ := lt_of_lt_of_le hδ1_pos hδ12
  have harg : (‖u‖ - (1 - δ₁)) / δ₁ ≤ (‖u‖ - (1 - δ₂)) / δ₂ := by
    have h1 : (‖u‖ - (1 - δ₁)) / δ₁ = 1 - (1 - ‖u‖) / δ₁ := by field_simp [hδ1_pos.ne']; ring
    have h2 : (‖u‖ - (1 - δ₂)) / δ₂ = 1 - (1 - ‖u‖) / δ₂ := by field_simp [hδ2_pos.ne']; ring
    rw [h1, h2]
    have hdiv : (1 - ‖u‖) / δ₂ ≤ (1 - ‖u‖) / δ₁ :=
      div_le_div_of_nonneg_left (by linarith) hδ1_pos hδ12
    linarith
  have hst_mono : Real.smoothTransition ((‖u‖ - (1 - δ₁)) / δ₁) ≤
      Real.smoothTransition ((‖u‖ - (1 - δ₂)) / δ₂) := Real.smoothTransition.monotone harg
  have hst1_le1 : Real.smoothTransition ((‖u‖ - (1 - δ₁)) / δ₁) ≤ 1 := Real.smoothTransition.le_one _
  nlinarith only [hc12, hc2_le1, hst_mono, hst1_le1]

/-- `boostTubeRadius c δ u` is monotone increasing in BOTH `c` and `δ` for `‖u‖ < 1`. -/
lemma swarmW04H_thinF_boostTubeRadius_mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : Euc 2}
    (hc12 : c₁ ≤ c₂) (hc2_le1 : c₂ ≤ 1) (hδ1_pos : 0 < δ₁) (hδ12 : δ₁ ≤ δ₂) (hu : ‖u‖ < 1) :
    boostTubeRadius c₁ δ₁ u ≤ boostTubeRadius c₂ δ₂ u := by
  have hρ := swarmW04H_thinF_boostRadialThinProfile_mono hc12 hc2_le1 hδ1_pos hδ12 hu
  unfold boostTubeRadius
  exact min_le_min (by linarith only [hρ]) (by linarith only [hρ])

end TwistedCoordsAndMonotonicity

/-! ## Section 2: Collar Geometry Lemmas for `SwarmW04HCollarData` -/

section CollarGeometry

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Closed set of core preimages on disc `i` hitting any outer collar in `col`. -/
def swarmW04HThinFCollarPreimageBase (col : SwarmW04HCollarData A) (i : ι) : Set (Euc 2) :=
  {u : Euc 2 | ∃ (hu : u ∈ ClosedD2) (k : col.D.κ),
    (A.F i).core ⟨u, hu⟩ ∈ Set.range (col.outerCollar k).collarMap}

/-- Exact double-point image in `col.collarExt`: `collarExt k (twH (fingerPos/Neg)) = core (firstPoint sb)`. -/
lemma swarmW04H_thinF_collarExt_doublePoint (col : SwarmW04HCollarData A) (k : col.D.κ) (sb : Bool) :
    col.collarExt k (swarmW04HThinFTwH (if sb then fingerPosPt else fingerNegPt)) =
      (A.F (col.D.pair k).firstDisc).core ((col.D.pair k).firstPoint sb) := by
  have hr_pos := col.hr_e_pos k
  have hr_le := col.hr_e_le k
  rw [col.collarExt_def k]
  have hce_dp : close2CollarEmbed (col.r_e k) (swarmW04HThinFTwH (if sb then fingerPosPt else fingerNegPt)) =
      mkEuc4 0 (if sb then 1 else -1) 0 0 := by
    cases sb
    · exact (close2CollarEmbed_doublePoints hr_pos hr_le).2
    · exact (close2CollarEmbed_doublePoints hr_pos hr_le).1
  rw [hce_dp, topTwistDiffeo_eq_self_of_abs_ge (col.m_twist k) (by cases sb <;> norm_num)]
  have hEq := swarmW04H_strip_sheet_eq col k true (w := mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0)
    (by cases sb <;> norm_num <;> linarith [col.ρ_c_pos k])
    (by simp; linarith [col.ρ_c_pos k])
  simp only [↓reduceIte] at hEq
  have harg : parabSheetF (WithLp.toLp 2 ![4 * (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0,
      if col.orient k then -(mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1
      else (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1]) =
      mkEuc4 0 (if sb then 1 else -1) 0 0 := by
    cases sb <;> cases col.orient k <;> ext j <;> fin_cases j <;> simp [parabSheetF, mkEuc4, mkEuc2]
  rw [← harg, hEq]
  have hbase : swarmW04HStripDiffeo col k true (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) =
      ((col.D.pair k).firstPoint sb : Euc 2) := by
    rw [swarmW04HStripDiffeo_apply]
    have h2 : mkEuc2 ((mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0)
          (col.D.stripY k true + (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1) =
        WithLp.toLp 2 ![(if sb then 1 / 4 else -(1 / 4) : ℝ), col.D.stripY k true] := by
      ext j; fin_cases j <;> simp [mkEuc2]
    rw [h2]; cases sb; exact col.D.stripLo k true; exact col.D.stripHi k true
  rw [hbase]
  exact (A.F (col.D.pair k).firstDisc).extMap_eq ((col.D.pair k).firstPoint sb, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- `col.collarExt k '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain)` is OPEN in `M`
and contained in `Set.range (col.outerCollar k).collarMap`. -/
lemma swarmW04H_thinF_isOpen_twistedCollarImg (col : SwarmW04HCollarData A) (k : col.D.κ) :
    IsOpen (col.collarExt k '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain)) ∧
    col.collarExt k '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain) ⊆
      Set.range (col.outerCollar k).collarMap := by
  have hsub_dom : swarmW04HThinFTwH '' twistedWhitneyCollarDomain ⊆ close2CollarDomain := by
    rintro _ ⟨x, hx, rfl⟩; exact swarmW04H_thinF_twH_mem_collarDomain hx
  obtain ⟨e, _, he_src, he_tgt, he_symm, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
      (col.collarExt_smooth k) (col.collarExt_injOn k) (col.collarExt_regular k)
  refine ⟨?_, ?_⟩
  · have hEq : col.collarExt k '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain) =
        e.source ∩ e ⁻¹' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨he_src.symm ▸ ⟨z, hsub_dom hz, rfl⟩,
          by rw [Set.mem_preimage, he_apply z (hsub_dom hz)]; exact hz⟩
      · rintro ⟨hy_src, hy_pre⟩
        refine ⟨e y, hy_pre, ?_⟩
        have hey_dom : e y ∈ close2CollarDomain := by rw [← he_tgt]; exact e.map_source hy_src
        rw [← he_symm (e y) hey_dom, e.left_inv hy_src]
    rw [hEq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source
      swarmW04H_thinF_isOpen_twH_collarDomain
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hgt := swarmW04H_thinF_twisted_outer_gt_half hx
    let p : outerCollarAnnulus :=
      ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x),
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hgt.le⟩
    exact ⟨p, (col.collarExt_eq k p).symm⟩

/-- The union of all outer collars in `col` is CLOSED in `M`. -/
lemma swarmW04H_thinF_isClosed_iUnion_outerCollar (col : SwarmW04HCollarData A) :
    IsClosed (⋃ k : col.D.κ, Set.range (col.outerCollar k).collarMap) := by
  refine col.outerCollar_lf.isClosed_iUnion fun k => ?_
  have hAnn_cpt : IsCompact (Set.univ : Set outerCollarAnnulus) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_univ
  have hrange : Set.range (col.outerCollar k).collarMap =
      (col.outerCollar k).collarMap '' Set.univ := (Set.image_univ).symm
  rw [hrange]
  exact (hAnn_cpt.image (col.outerCollar k).isEmbedding.continuous).isClosed

/-- `swarmW04HThinFCollarPreimageBase col i` is compact (hence closed) and contained in `OpenD2`. -/
lemma swarmW04H_thinF_collarPreimageBase_compact_and_open (col : SwarmW04HCollarData A) (i : ι) :
    IsCompact (swarmW04HThinFCollarPreimageBase col i) ∧
    IsClosed (swarmW04HThinFCollarPreimageBase col i) ∧
    swarmW04HThinFCollarPreimageBase col i ⊆ OpenD2 := by
  have hU_cl := swarmW04H_thinF_isClosed_iUnion_outerCollar col
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_sub : Set ClosedD2 :=
    (A.F i).core ⁻¹' (⋃ k : col.D.κ, Set.range (col.outerCollar k).collarMap)
  have hK_sub_cpt : IsCompact K_sub := (hU_cl.preimage (A.F i).core.continuous).isCompact
  have hEq : swarmW04HThinFCollarPreimageBase col i = Subtype.val '' K_sub := by
    ext u; constructor
    · rintro ⟨hu, k, hk⟩; exact ⟨⟨u, hu⟩, mem_iUnion.mpr ⟨k, hk⟩, rfl⟩
    · rintro ⟨⟨u, hu⟩, hk, rfl⟩
      obtain ⟨k, hk'⟩ := mem_iUnion.mp hk
      exact ⟨hu, k, hk'⟩
  have hcpt : IsCompact (swarmW04HThinFCollarPreimageBase col i) := by
    rw [hEq]; exact hK_sub_cpt.image continuous_subtype_val
  refine ⟨hcpt, hcpt.isClosed, ?_⟩
  rintro u ⟨hu, k, hk⟩
  have hle : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  by_cases h1 : ‖u‖ = 1
  · exfalso
    let p_att : attachingRegion :=
      ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hcore_bdy : (A.F i).core ⟨u, hu⟩ = (P.boundary i).map p_att := (A.F i).agrees_boundary p_att
    rw [hcore_bdy] at hk
    exact Set.disjoint_left.mp (col.outerCollar_avoid_bdy k i) hk ⟨p_att, rfl⟩
  · exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hle h1)

end CollarGeometry

/-! ## Section 3: Step-2 Radially Thinned Family `SwarmW04HThinFReframedFamily` -/

section Step2Reframing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Bundled Step-2 radially thinned Casson disc family `A_final` over `col : SwarmW04HCollarData A`,
preserving `(A_final.F i).core = (A.F i).core`, `discCoreMap4D`, and `A_final.G = A.G` verbatim,
and carrying all pushout-tube, inner-half avoidance, and twisted-model outer-collar invariants. -/
structure SwarmW04HThinFReframedFamily (col : SwarmW04HCollarData A) where
  pol : SwarmW04HPolarReframedFamily col
  A_final : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))
  core_eq : ∀ i, (A_final.F i).core = (A.F i).core
  coreMap_eq : ∀ i, discCoreMap4D (A_final.F i) = discCoreMap4D (A.F i)
  G_eq : A_final.G = A.G
  c : ι → ℝ
  δ_bdy : ι → ℝ
  hc_pos : ∀ i, 0 < c i
  hc_lt1 : ∀ i, c i < 1
  hδ_pos : ∀ i, 0 < δ_bdy i
  hδ_lt1 : ∀ i, δ_bdy i < 1
  U_vor : ι → Set M
  hU_pw : Pairwise (Disjoint on U_vor)
  hF'_eq_thin : ∀ i (u : ClosedD2) (v : ClosedD2),
    u.1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i →
    (A_final.F i).framing (u, v) =
      (pol.A_polar.F i).extMap (euc2ProdToEuc4 (u.1, boostRadialThinProfile (c i) (δ_bdy i) u.1 • v.1))
  hΩ_inj : ∀ i, Set.InjOn (pol.A_polar.F i).extMap
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1}
  hΩ_vor : ∀ i, (pol.A_polar.F i).extMap ''
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆ U_vor i
  hΩ_int : ∀ i, (pol.A_polar.F i).extMap ''
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆
      (pol.A_polar.F i).framing '' handleInterior
  hΩ_core : ∀ i z,
    (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i →
    ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
    (pol.A_polar.F i).extMap z ∈ (⋃ j, Set.range (pol.A_polar.F j).core) →
    (euc4ToEuc2Prod z).2 = 0
  hK_in_collar : ∀ i (p : StandardHandle), p.1.1 ∈ swarmW04HThinFCollarPreimageBase col i →
    (A_final.F i).framing p ∈ ⋃ k, Set.range (col.outerCollar k).collarMap
  hΩ_avoid_collar : ∀ i z,
    (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i →
    0 < ‖(euc4ToEuc2Prod z).2‖ →
    ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
    (pol.A_polar.F i).extMap z ∉ ⋃ k, Set.range (col.outerCollar k).collarMap
  havoids_inner : ∀ i k, Disjoint (Set.range (A_final.F i).framing)
    ((col.outerCollar k).collarMap '' {p : outerCollarAnnulus | ‖p.1.1.1‖ ≤ 1 / 2})
  movingDisc : col.D.κ → ι
  movingPatch : col.D.κ → Set StandardHandle
  movingDisc_def : ∀ k, movingDisc k = (col.D.pair k).secondDisc
  movingPatch_def : ∀ k, movingPatch k =
    {p : StandardHandle | p.1.1 ∈ interior (pol.patch k false).C_disc ∧
      (A_final.F (movingDisc k)).framing p ∈
        col.collarExt k '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain)}
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  moving_inj : ∀ k, Set.InjOn (A_final.F (movingDisc k)).framing (movingPatch k)
  hloc_collar : ∀ (i : ι) (p : StandardHandle) (k : col.D.κ),
    (A_final.F i).framing p ∈ Set.range (col.outerCollar k).collarMap →
    ∃ side : Bool, pairArcIndex A col.D.pair (k, side) = i ∧
      p.1.1 ∈ interior (pol.patch k side).C_disc ∧
      (pol.patch k side).γ_disc p.1.1 ∈ close2OuterCollarBox ∧
      (A_final.F i).framing p = col.collarExt k
        (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1)
          (mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))))
  hframing_inj_on_C : ∀ (k : col.D.κ) (side : Bool),
    Set.InjOn (A_final.F (pairArcIndex A col.D.pair (k, side))).framing
      {p : StandardHandle | p.1.1 ∈ (pol.patch k side).C_disc}
  δ_tw : ℝ
  hδ_tw_pos : 0 < δ_tw
  hδ_tw_F : ∀ x ∈ twistedWhitneyCollarDomain,
    (∃ y ∈ close2SheetF, dist (swarmW04HThinFTwH x) y < δ_tw) → x ∈ thickModelSheetB
  hδ_tw_G : ∀ x ∈ twistedWhitneyCollarDomain,
    (∃ y ∈ close2SheetG, dist (swarmW04HThinFTwH x) y < δ_tw) → x ∈ thickModelSheetA'
  h_tw_bound : ∀ i, 170 * (pol.c_0 i * c i) < δ_tw
  U_dp : Set Euc4
  δ_sep : ℝ
  hδ_sep_pos : 0 < δ_sep
  hUdp_sub : U_dp ⊆ swarmW04HThinFTwH '' twistedWhitneyCollarDomain
  hUdp_sep : ∀ x ∈ close2SheetF, ∀ y ∈ close2SheetG,
    ‖(euc4ToEuc2Prod x).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod x).2‖ ≤ 9 / 8 →
    ‖(euc4ToEuc2Prod y).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod y).2‖ ≤ 9 / 8 →
    dist x y < δ_sep → Metric.ball x δ_sep ⊆ U_dp
  h_sep_bound : ∀ i, 170 * (pol.c_0 i * c i) < δ_sep / 2

/-- Moving-patch bundle extracted from `R` for direct use with `swarmW02CleanDualOutput`. -/
def SwarmW04HThinFReframedFamily.movingData {col : SwarmW04HCollarData A}
    (R : SwarmW04HThinFReframedFamily col) : SwarmW02MovingData R.A_final.F col.D.κ where
  movingDisc := R.movingDisc
  movingPatch := R.movingPatch
  movingPatch_open := R.movingPatch_open
  moving_inj := R.moving_inj

/-- Voronoi open neighborhoods `U_vor` and Step-2 boundary-collar tube parameters `(δ₁, c₁)` and
`(δ₂, c₂)` for `pol : SwarmW04HPolarReframedFamily col`. -/
private lemma swarmW04H_thinF_exists_voronoi_and_tube_params
    (col : SwarmW04HCollarData A) (pol : SwarmW04HPolarReframedFamily col) :
    ∃ (U_vor : ι → Set M) (δ₁ c₁ δ₂ c₂ : ι → ℝ),
      Pairwise (Disjoint on U_vor) ∧
      (∀ i, 0 < δ₁ i ∧ δ₁ i < 1 / 4 ∧ 0 < c₁ i ∧ c₁ i ≤ 1 / 4) ∧
      (∀ i, 0 < δ₂ i ∧ δ₂ i < 1 / 4 ∧ 0 < c₂ i ∧ c₂ i ≤ 1 / 4) ∧
      (∀ i {c : ℝ}, 0 < c → c ≤ c₁ i →
        let Ω₁ : Set Euc4 := {z : Euc4 |
          (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₁ i) (euc4ToEuc2Prod z).1}
        Set.InjOn (pol.A_polar.F i).extMap Ω₁ ∧
        (pol.A_polar.F i).extMap '' Ω₁ ⊆ U_vor i ∧
        (pol.A_polar.F i).extMap '' Ω₁ ⊆ (pol.A_polar.F i).framing '' handleInterior ∧
        (∀ z ∈ Ω₁, (pol.A_polar.F i).extMap z ∈ (⋃ j, Set.range (pol.A_polar.F j).core) →
          (euc4ToEuc2Prod z).2 = 0)) ∧
      (∀ i {c : ℝ}, 0 < c → c ≤ c₂ i →
        let Ω₂ : Set Euc4 := {z : Euc4 |
          (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧
          (∀ (k : col.D.κ) (side : Bool), pairArcIndex A col.D.pair (k, side) = i →
            (euc4ToEuc2Prod z).1 ∉ interior (pol.patch k side).C_disc) ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₂ i) (euc4ToEuc2Prod z).1}
        (pol.A_polar.F i).extMap '' Ω₂ ⊆ (⋃ l : col.D.κ, Set.range (col.outerCollar l).collarMap)ᶜ) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let V_dp (k : col.D.κ) : Set M :=
    col.collarExt k '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain)
  have hVdp_open (k : col.D.κ) : IsOpen (V_dp k) :=
    (swarmW04H_thinF_isOpen_twistedCollarImg col k).1
  have hVdp_sub (k : col.D.κ) : V_dp k ⊆ Set.range (col.outerCollar k).collarMap :=
    (swarmW04H_thinF_isOpen_twistedCollarImg col k).2
  let V_all : Set M := ⋃ k : col.D.κ, V_dp k
  have hVall_open : IsOpen V_all := isOpen_iUnion hVdp_open
  let C_keep (i : ι) : Set ClosedD2 := {u : ClosedD2 | (pol.A_polar.F i).core u ∉ V_all}
  have hCkeep_cpt (i : ι) : IsCompact (C_keep i) :=
    (hVall_open.isClosed_compl.preimage (pol.A_polar.F i).core.continuous).isCompact
  have hCkeep_bdy (i : ι) : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → u ∈ C_keep i := fun u hu1 hmem => by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    let p_att : attachingRegion :=
      ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    have hEq : (pol.A_polar.F i).core u = (P.boundary i).map p_att :=
      (pol.A_polar.F i).agrees_boundary p_att
    exact Set.disjoint_left.mp (col.outerCollar_avoid_bdy k i) (hVdp_sub k hk) ⟨p_att, hEq.symm⟩
  have hCkeep_clean (i : ι) : ∀ u ∈ C_keep i, ∀ j (w : ClosedD2), (i, u) ≠ (j, w) →
      (pol.A_polar.F i).core u ≠ (pol.A_polar.F j).core w := fun u hu j w hne hEq => by
    rw [pol.core_eq i, pol.core_eq j] at hEq
    obtain ⟨k, sb, hcas⟩ := col.D.covers i j u w hne hEq
    have hpt_eq : (A.F i).core u = (A.F (col.D.pair k).firstDisc).core ((col.D.pair k).firstPoint sb) := by
      rcases hcas with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hi : (col.D.pair k).firstDisc = i := (Prod.mk.inj h1).1
        have hu' : (col.D.pair k).firstPoint sb = u := (Prod.mk.inj h1).2
        subst hi; rw [hu']
      · have hi : (col.D.pair k).secondDisc = i := (Prod.mk.inj h2).1
        have hu' : (col.D.pair k).secondPoint sb = u := (Prod.mk.inj h2).2
        subst hi; rw [← hu']; exact ((col.D.pair k).same_image sb).symm
    have hdp_mem : (pol.A_polar.F i).core u ∈ V_dp k := by
      rw [pol.core_eq i, hpt_eq, ← swarmW04H_thinF_collarExt_doublePoint col k sb]
      refine ⟨swarmW04HThinFTwH (if sb then fingerPosPt else fingerNegPt),
        ⟨if sb then fingerPosPt else fingerNegPt, ?_, rfl⟩, rfl⟩
      cases sb; exact twistedWhitneyModel_doublePoints.2; exact twistedWhitneyModel_doublePoints.1
    exact hu (mem_iUnion.mpr ⟨k, hdp_mem⟩)
  let E (i : ι) : Set M := ((pol.A_polar.F i).core '' C_keep i) ∪ Set.range (P.boundary i).map
  have hE_sub (i : ι) : E i ⊆ Set.range (pol.A_polar.F i).framing ∪ Set.range (pol.A_polar.G i).framing := by
    rintro y (⟨u, _, rfl⟩ | ⟨p, rfl⟩)
    · exact Or.inl ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · exact Or.inl ⟨p.1, (pol.A_polar.F i).agrees_boundary p⟩
  have hE_lf : LocallyFinite E := pol.A_polar.FG_lf.subset hE_sub
  have hAtt_cpt : IsCompact (Set.univ : Set attachingRegion) := by
    have : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed {p : StandardHandle | p.1.1 ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_univ
  have hE_cl (i : ι) : IsClosed (E i) :=
    ((hCkeep_cpt i).image (pol.A_polar.F i).core.continuous).isClosed.union
      (by rw [← Set.image_univ]; exact (hAtt_cpt.image (P.boundary i).isEmbedding.continuous).isClosed)
  have hE_ne (i : ι) : (E i).Nonempty := by
    let u1 : ClosedD2 := ⟨mkEuc2 1 0, mem_closedBall_zero_iff.mpr (by
      have hsq : ‖mkEuc2 1 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [mkEuc2]
      nlinarith only [hsq, norm_nonneg (mkEuc2 1 0)])⟩
    have hu1 : ‖(u1 : Euc 2)‖ = 1 := by
      have hsq : ‖(u1 : Euc 2)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u1, mkEuc2]
      nlinarith only [hsq, norm_nonneg (u1 : Euc 2)]
    let p_att : attachingRegion :=
      ⟨(u1, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    exact ⟨(P.boundary i).map p_att, Or.inr ⟨p_att, rfl⟩⟩
  have hE_pw : Pairwise (Disjoint on E) := by
    intro i j hij
    change Disjoint (E i) (E j)
    rw [Set.disjoint_left]
    rintro y (⟨u, hu, rfl⟩ | ⟨p, rfl⟩) (⟨w, _, hEq⟩ | ⟨q, hEq⟩)
    · exact hCkeep_clean i u hu j w (fun h => hij (Prod.mk.inj h).1) hEq.symm
    · have hmem : (pol.A_polar.F i).core u ∈ Set.range (pol.A_polar.F i).framing :=
        ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact Set.disjoint_left.mp (pol.A_polar.F_disj_bdy_ne i j hij) hmem ⟨q, hEq⟩
    · have hmem : (pol.A_polar.F j).core w ∈ Set.range (pol.A_polar.F j).framing :=
        ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact Set.disjoint_left.mp (pol.A_polar.F_disj_bdy_ne j i hij.symm) hmem ⟨p, hEq.symm⟩
    · have hmem : (P.boundary i).map p ∈ Set.range (pol.A_polar.F i).framing :=
        ⟨p.1, (pol.A_polar.F i).agrees_boundary p⟩
      exact Set.disjoint_left.mp (pol.A_polar.F_disj_bdy_ne i j hij) hmem ⟨q, hEq⟩
  obtain ⟨U_vor, hU_open, hE_sub_U, hU_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost E hE_lf hE_cl hE_ne hE_pw
  -- Call 1: `exists_boundary_collar_tube_params_Boost` on `(C_keep i, U_vor i)`
  have hcall1 : ∀ i, ∃ δ₁ c₁, (0 < δ₁ ∧ δ₁ < 1 / 4 ∧ 0 < c₁ ∧ c₁ ≤ 1 / 4) ∧
      ∀ {c : ℝ}, 0 < c → c ≤ c₁ →
        let Ω : Set Euc4 := {z : Euc4 |
          (∃ u ∈ C_keep i, u.1 = (euc4ToEuc2Prod z).1) ∧
          ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c δ₁ (euc4ToEuc2Prod z).1}
        Set.InjOn (pol.A_polar.F i).extMap Ω ∧
        (pol.A_polar.F i).extMap '' Ω ⊆ U_vor i ∧
        (pol.A_polar.F i).extMap '' Ω ⊆ (pol.A_polar.F i).framing '' handleInterior ∧
        (∀ z ∈ Ω, (pol.A_polar.F i).extMap z ∈ (⋃ j, Set.range (pol.A_polar.F j).core) →
          (euc4ToEuc2Prod z).2 = 0) := fun i => by
    obtain ⟨δ₁, c₁, h1, h2, h3, h4, h5⟩ := exists_boundary_collar_tube_params_Boost pol.A_polar i
      (hCkeep_cpt i) (hCkeep_bdy i) (hCkeep_clean i) (hU_open i) (hE_sub_U i)
    exact ⟨δ₁, c₁, ⟨h1, h2, h3, h4⟩, h5⟩
  choose δ₁ c₁ hδc₁ hΩ₁_prop using hcall1
  -- Call 2: `exists_boundary_collar_tube_params_Boost` on `(C_out i, (⋃ l, Set.range outerCollar l)ᶜ)`
  let U_out : Set M := (⋃ l : col.D.κ, Set.range (col.outerCollar l).collarMap)ᶜ
  have hUout_open : IsOpen U_out := (swarmW04H_thinF_isClosed_iUnion_outerCollar col).isOpen_compl
  let IntUnion (i : ι) : Set (Euc 2) :=
    ⋃ (k : col.D.κ) (side : Bool) (_ : pairArcIndex A col.D.pair (k, side) = i),
      interior (pol.patch k side).C_disc
  have hIntUnion_open (i : ι) : IsOpen (IntUnion i) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  let C_out (i : ι) : Set ClosedD2 := {u : ClosedD2 | u.1 ∉ IntUnion i}
  have hCout_cpt (i : ι) : IsCompact (C_out i) :=
    ((hIntUnion_open i).isClosed_compl.preimage continuous_subtype_val).isCompact
  have hCout_sub_keep (i : ι) : C_out i ⊆ C_keep i := fun u hu hmem => by
    obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
    have hcol : (A.F i).core u ∈ Set.range (col.outerCollar l).collarMap := by
      rw [← pol.core_eq i]; exact hVdp_sub l hl
    obtain ⟨side, hside, hbox, _⟩ := (swarmW04H_core_in_collar_iff col i u l).mp hcol
    have hint : u.1 ∈ interior (pol.patch l side).C_disc := by
      have hcol'' : (A.F (pairArcIndex A col.D.pair (l, side))).core u ∈
          Set.range (col.outerCollar l).collarMap := by rwa [hside]
      exact (pol.patch l side).hCol_in_intC u hbox hcol''
    exact hu (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨side, mem_iUnion.mpr ⟨hside, hint⟩⟩⟩)
  have hCout_bdy (i : ι) : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → u ∈ C_out i := fun u hu1 hmem => by
    obtain ⟨l, h1⟩ := mem_iUnion.mp hmem
    obtain ⟨side, h2⟩ := mem_iUnion.mp h1
    obtain ⟨_, hint⟩ := mem_iUnion.mp h2
    have hopen : u.1 ∈ OpenD2 := swarmW04HStripOpenBox_subset_openD2 col l side
      ((pol.patch l side).hC_sub_box (interior_subset hint))
    exact (mem_ball_zero_iff.mp hopen).ne hu1
  have hCout_clean (i : ι) : ∀ u ∈ C_out i, ∀ j (w : ClosedD2), (i, u) ≠ (j, w) →
      (pol.A_polar.F i).core u ≠ (pol.A_polar.F j).core w := fun u hu =>
    hCkeep_clean i u (hCout_sub_keep i hu)
  have hCout_in_Uout (i : ι) : ((pol.A_polar.F i).core '' C_out i) ∪ Set.range (P.boundary i).map ⊆ U_out := by
    rintro y (⟨u, hu, rfl⟩ | ⟨p, rfl⟩) hmem
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
      rw [pol.core_eq i] at hl
      obtain ⟨side, hside, hbox, _⟩ := (swarmW04H_core_in_collar_iff col i u l).mp hl
      have hint : u.1 ∈ interior (pol.patch l side).C_disc := by
        have hcol'' : (A.F (pairArcIndex A col.D.pair (l, side))).core u ∈
            Set.range (col.outerCollar l).collarMap := by rwa [hside]
        exact (pol.patch l side).hCol_in_intC u hbox hcol''
      exact hu (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨side, mem_iUnion.mpr ⟨hside, hint⟩⟩⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
      exact Set.disjoint_left.mp (col.outerCollar_avoid_bdy l i) hl ⟨p, rfl⟩
  have hcall2 : ∀ i, ∃ δ₂ c₂, (0 < δ₂ ∧ δ₂ < 1 / 4 ∧ 0 < c₂ ∧ c₂ ≤ 1 / 4) ∧
      ∀ {c : ℝ}, 0 < c → c ≤ c₂ →
        let Ω : Set Euc4 := {z : Euc4 |
          (∃ u ∈ C_out i, u.1 = (euc4ToEuc2Prod z).1) ∧
          ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c δ₂ (euc4ToEuc2Prod z).1}
        (pol.A_polar.F i).extMap '' Ω ⊆ U_out := fun i => by
    obtain ⟨δ₂, c₂, h1, h2, h3, h4, h5⟩ := exists_boundary_collar_tube_params_Boost pol.A_polar i
      (hCout_cpt i) (hCout_bdy i) (hCout_clean i) hUout_open (hCout_in_Uout i)
    exact ⟨δ₂, c₂, ⟨h1, h2, h3, h4⟩, fun hc1 hc2 => (h5 hc1 hc2).2.1⟩
  choose δ₂ c₂ hδc₂ hΩ₂_prop using hcall2
  refine ⟨U_vor, δ₁, c₁, δ₂, c₂, hU_pw, hδc₁, hδc₂, ?_, ?_⟩
  · intro i c hc1 hc2
    have hsub : {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₁ i) (euc4ToEuc2Prod z).1} ⊆
        {z : Euc4 | (∃ u ∈ C_keep i, u.1 = (euc4ToEuc2Prod z).1) ∧
          ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₁ i) (euc4ToEuc2Prod z).1} := by
      intro z hz
      have hu_lt : ‖(euc4ToEuc2Prod z).1‖ < 1 := mem_ball_zero_iff.mp hz.1.1
      let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu_lt.le⟩
      have hu_keep : u ∈ C_keep i := fun hmem => by
        obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
        have hcol : (A.F i).core u ∈ Set.range (col.outerCollar k).collarMap := by
          rw [← pol.core_eq i]; exact hVdp_sub k hk
        exact hz.1.2 ⟨u.2, k, hcol⟩
      exact ⟨⟨u, hu_keep, rfl⟩, hu_lt, hz.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := hΩ₁_prop i hc1 hc2
    exact ⟨h1.mono hsub, (Set.image_mono hsub).trans h2, (Set.image_mono hsub).trans h3,
      fun z hz => h4 z (hsub hz)⟩
  · intro i c hc1 hc2
    have hsub : {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧
          (∀ (k : col.D.κ) (side : Bool), pairArcIndex A col.D.pair (k, side) = i →
            (euc4ToEuc2Prod z).1 ∉ interior (pol.patch k side).C_disc) ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₂ i) (euc4ToEuc2Prod z).1} ⊆
        {z : Euc4 | (∃ u ∈ C_out i, u.1 = (euc4ToEuc2Prod z).1) ∧
          ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₂ i) (euc4ToEuc2Prod z).1} := by
      intro z hz
      have hu_lt : ‖(euc4ToEuc2Prod z).1‖ < 1 := mem_ball_zero_iff.mp hz.1
      let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu_lt.le⟩
      have hu_out : u ∈ C_out i := fun hmem => by
        obtain ⟨k, h1⟩ := mem_iUnion.mp hmem
        obtain ⟨side, h2⟩ := mem_iUnion.mp h1
        obtain ⟨hidx, hint⟩ := mem_iUnion.mp h2
        exact hz.2.1 k side hidx hint
      exact ⟨⟨u, hu_out, rfl⟩, hu_lt, hz.2.2⟩
    exact (Set.image_mono hsub).trans (hΩ₂_prop i hc1 hc2)

/-- **Unconditional existence of Step-2 radially thinned family `SwarmW04HThinFReframedFamily col`**
for any smooth twisted outer-collar datum `col : SwarmW04HCollarData A`. -/
theorem swarmW04H_thinF_exists_reframedFamily (col : SwarmW04HCollarData A) :
    Nonempty (SwarmW04HThinFReframedFamily col) := by
  classical
  obtain ⟨pol⟩ := swarmW04H_exists_polarReframedFamily col
  obtain ⟨U_vor, δ₁, c₁, δ₂, c₂, hU_pw, hδc₁, hδc₂, hΩ₁, hΩ₂⟩ :=
    swarmW04H_thinF_exists_voronoi_and_tube_params col pol
  obtain ⟨δ_tw, hδ_tw_pos, hδ_tw_F, hδ_tw_G⟩ := close2_exists_twisted_pullback_margin
  obtain ⟨δ_in, hδ_in_pos, hδ_in_sep⟩ := close2_exists_inner_half_margin
  obtain ⟨U_dp, δ_sep, _, hδ_sep_pos, hUdp_sub, hUdp_sep⟩ :=
    close2_exists_doublePoint_separation_margin
  let δ_bdy (i : ι) : ℝ := min (δ₁ i) (min (δ₂ i) (pol.δ_0 i))
  let c (i : ι) : ℝ :=
    min (c₁ i) (min (c₂ i) (min (1 / 4)
      (min (1 / (180000 * pol.c_0 i))
        (min (δ_tw / (340 * pol.c_0 i))
          (min (δ_in / (340 * pol.c_0 i))
            (δ_sep / (680 * pol.c_0 i)))))))
  have hδ_pos (i : ι) : 0 < δ_bdy i :=
    lt_min (hδc₁ i).1 (lt_min (hδc₂ i).1 (pol.hδ0_pos i))
  have hδ_lt4 (i : ι) : δ_bdy i < 1 / 4 :=
    lt_of_le_of_lt (min_le_left _ _) (hδc₁ i).2.1
  have hδ_lt1 (i : ι) : δ_bdy i < 1 := (hδ_lt4 i).trans (by norm_num)
  have hδ_le1 (i : ι) : δ_bdy i ≤ δ₁ i := min_le_left _ _
  have hδ_le2 (i : ι) : δ_bdy i ≤ δ₂ i := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le0 (i : ι) : δ_bdy i ≤ pol.δ_0 i := (min_le_right _ _).trans (min_le_right _ _)
  have hc_pos (i : ι) : 0 < c i := by
    have hc0 := pol.hc0_pos i
    exact lt_min (hδc₁ i).2.2.1 (lt_min (hδc₂ i).2.2.1 (lt_min (by norm_num)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  have hc_le1 (i : ι) : c i ≤ c₁ i := min_le_left _ _
  have hc_le2 (i : ι) : c i ≤ c₂ i := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le4 (i : ι) : c i ≤ 1 / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_lt1 (i : ι) : c i < 1 := (hc_le4 i).trans_lt (by norm_num)
  have h_box_bound (i : ι) : pol.c_0 i * (2 * c i) < 1 / 60000 := by
    have hc0 := pol.hc0_pos i
    have hle : c i ≤ 1 / (180000 * pol.c_0 i) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul : c i * (180000 * pol.c_0 i) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
    linarith only [hmul]
  have h_tw_bound (i : ι) : 170 * (pol.c_0 i * c i) < δ_tw := by
    have hc0 := pol.hc0_pos i
    have hle : c i ≤ δ_tw / (340 * pol.c_0 i) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hmul : c i * (340 * pol.c_0 i) ≤ δ_tw := (le_div_iff₀ (by positivity)).mp hle
    linarith only [hmul, hδ_tw_pos]
  have h_in_bound (i : ι) : 170 * (pol.c_0 i * c i) < δ_in := by
    have hc0 := pol.hc0_pos i
    have hle : c i ≤ δ_in / (340 * pol.c_0 i) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have hmul : c i * (340 * pol.c_0 i) ≤ δ_in := (le_div_iff₀ (by positivity)).mp hle
    linarith only [hmul, hδ_in_pos]
  have h_sep_bound (i : ι) : 170 * (pol.c_0 i * c i) < δ_sep / 2 := by
    have hc0 := pol.hc0_pos i
    have hle : c i ≤ δ_sep / (680 * pol.c_0 i) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hmul : c i * (680 * pol.c_0 i) ≤ δ_sep := (le_div_iff₀ (by positivity)).mp hle
    linarith only [hmul, hδ_sep_pos]
  -- Build Step-2 radial normal thinning `A_final`
  let ρ (i : ι) : Euc 2 → ℝ := boostRadialThinProfile (c i) (δ_bdy i)
  have hρ_cd (i : ι) : ContDiff ℝ ∞ (ρ i) := contDiff_boostRadialThinProfile (hδ_pos i) (hδ_lt1 i)
  have hρ_pos (i : ι) (u : Euc 2) : 0 < ρ i u :=
    (hc_pos i).trans_le (boostRadialThinProfile_bounds (δ_bdy := δ_bdy i) (hc_lt1 i).le u).1
  have hρ_le1 (i : ι) (u : Euc 2) : ρ i u ≤ 1 :=
    (boostRadialThinProfile_bounds (δ_bdy := δ_bdy i) (hc_lt1 i).le u).2
  let Ψ₂ (i : ι) : Euc4 → Euc4 := normalThinMap4D (ρ i)
  have hΨ₂_cd (i : ι) : ContDiff ℝ ∞ (Ψ₂ i) := contDiff_normalThinMap4D (hρ_cd i)
  have hΨ₂_core (i : ι) (u : Euc 2) : Ψ₂ i (euc2ProdToEuc4 (u, 0)) = euc2ProdToEuc4 (u, 0) := by
    unfold Ψ₂ normalThinMap4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp
  have hΨ₂_bdy (i : ι) (p : attachingRegion) : Ψ₂ i (handleToEuc4 p.1) = handleToEuc4 p.1 := by
    have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hρ1 : ρ i p.1.1 = 1 := boostRadialThinProfile_eq_one (hδ_pos i) h1.ge
    unfold Ψ₂ normalThinMap4D handleToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only; rw [hρ1, one_smul]
  have hΨ₂_handle (i : ι) (p : StandardHandle) :=
    normalThinMap4D_maps_handle (hρ_pos i) (hρ_le1 i) p
  have hΨ₂_bij (i : ι) (p : StandardHandle) :=
    bijective_fderiv_normalThinMap4D (hρ_cd i) (hρ_pos i) (handleToEuc4 p)
  let A_final := pol.A_polar.reframeFramings Ψ₂ hΨ₂_cd hΨ₂_core hΨ₂_bdy hΨ₂_handle hΨ₂_bij
  have hcore_eq (i : ι) : (A_final.F i).core = (A.F i).core := by
    rw [← pol.core_eq i]
    exact ContinuousMap.ext fun u =>
      reframeCInfFramedDisc_core (pol.A_polar.F i) (pol.A_polar.F_bij i) (Ψ₂ i)
        (hΨ₂_cd i) (hΨ₂_bdy i) (hΨ₂_handle i) (hΨ₂_bij i) (hΨ₂_core i) u
  have hcoreMap_eq (i : ι) : discCoreMap4D (A_final.F i) = discCoreMap4D (A.F i) := by
    rw [← pol.coreMap_eq i]
    exact reframeCInfFramedDisc_discCoreMap4D (pol.A_polar.F i) (pol.A_polar.F_bij i) (Ψ₂ i)
      (hΨ₂_cd i) (hΨ₂_bdy i) (hΨ₂_handle i) (hΨ₂_bij i) (hΨ₂_core i)
  have hF'_eval (i : ι) (p : StandardHandle) :
      (A_final.F i).framing p =
        (pol.A_polar.F i).extMap (euc2ProdToEuc4 (p.1.1, ρ i p.1.1 • p.2.1)) := by
    change (pol.A_polar.F i).extMap (Ψ₂ i (handleToEuc4 p)) = _
    unfold Ψ₂ normalThinMap4D handleToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hρ_on_C : ∀ (k : col.D.κ) (side : Bool) (u : Euc 2),
      u ∈ (pol.patch k side).C_disc →
      ρ (pairArcIndex A col.D.pair (k, side)) u = c (pairArcIndex A col.D.pair (k, side)) := by
    intro k side u hu
    set i := pairArcIndex A col.D.pair (k, side)
    have hcb : ‖u‖ ≤ 1 - 2 * pol.δ_0 i := mem_closedBall_zero_iff.mp (pol.hC_inside_flat k side hu)
    exact boostRadialThinProfile_eq_c (hδ_pos i) (by linarith only [hcb, hδ_le0 i, pol.hδ0_pos i])
  have hPolar_on_C : ∀ (k : col.D.κ) (side : Bool) (p : StandardHandle),
      p.1.1 ∈ (pol.patch k side).C_disc →
      let i := pairArcIndex A col.D.pair (k, side)
      (A_final.F i).framing p = col.collarExt k
        (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1)
          (mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1))))) := by
    intro k side p hp i
    rw [hF'_eval i p, hρ_on_C k side p.1.1 hp]
    have hv_le : ‖c i • (p.2 : Euc 2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      have h1 : c i * ‖(p.2 : Euc 2)‖ ≤ c i :=
        mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)
      exact h1.trans (hc_lt1 i).le
    simpa [PiLp.smul_apply, smul_eq_mul] using pol.extMap_on_C k side p.1.1 (c i • p.2.1) hp hv_le
  have hPolar_w_norm : ∀ (k : col.D.κ) (side : Bool) (v : Euc 2),
      let i := pairArcIndex A col.D.pair (k, side)
      ‖mkEuc2 (pol.c_0 i * (v 0)) ((pol.patch k side).σ * (pol.c_0 i * (v 1)))‖ = pol.c_0 i * ‖v‖ := by
    intro k side v i
    have hsq : ‖mkEuc2 (pol.c_0 i * v 0) ((pol.patch k side).σ * (pol.c_0 i * v 1))‖ ^ 2 =
        (pol.c_0 i * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      rcases (pol.patch k side).hσ with h | h <;> (rw [h]; ring)
    nlinarith only [hsq, norm_nonneg (mkEuc2 (pol.c_0 i * v 0) ((pol.patch k side).σ * (pol.c_0 i * v 1))),
      mul_nonneg (pol.hc0_pos i).le (norm_nonneg v)]
  have hframing_inj_on_C : ∀ (k : col.D.κ) (side : Bool),
      Set.InjOn (A_final.F (pairArcIndex A col.D.pair (k, side))).framing
        {p : StandardHandle | p.1.1 ∈ (pol.patch k side).C_disc} := by
    intro k side p₁ hp₁ p₂ hp₂ hEq
    set i := pairArcIndex A col.D.pair (k, side)
    rw [hF'_eval i p₁, hF'_eval i p₂, hρ_on_C k side p₁.1.1 hp₁, hρ_on_C k side p₂.1.1 hp₂] at hEq
    have hm : ∀ p : StandardHandle, p.1.1 ∈ (pol.patch k side).C_disc →
        euc2ProdToEuc4 (p.1.1, c i • p.2.1) ∈
          {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ (pol.patch k side).C_disc ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} :=
      fun p hp => by
        rw [mem_ofPred_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
        refine ⟨hp, ?_⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
        exact (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)).trans (hc_lt1 i).le
    have hz_eq := pol.extMap_inj_on_C k side (hm p₁ hp₁) (hm p₂ hp₂) hEq
    have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hz_eq
    have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hz_eq
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    have h2' := smul_right_injective (Euc 2) (hc_pos i).ne' h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2')
  have hΩ_sub1 (i : ι) :
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ₁ i) (euc4ToEuc2Prod z).1} := fun z hz =>
    ⟨hz.1, hz.2.trans_le (swarmW04H_thinF_boostTubeRadius_mono le_rfl (hc_lt1 i).le (hδ_pos i)
      (hδ_le1 i) (mem_ball_zero_iff.mp hz.1.1))⟩
  have hΩ₁_inst (i : ι) := hΩ₁ i (hc_pos i) (hc_le1 i)
  have hΩ_avoid_all : ∀ i (z : Euc4),
      (euc4ToEuc2Prod z).1 ∈ OpenD2 \ swarmW04HThinFCollarPreimageBase col i →
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
      (pol.A_polar.F i).extMap z ∉ ⋃ l : col.D.κ, Set.range (col.outerCollar l).collarMap := by
    intro i z hz_base hz_v
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    by_cases h_in : ∃ (k : col.D.κ) (side : Bool), pairArcIndex A col.D.pair (k, side) = i ∧
        u ∈ interior (pol.patch k side).C_disc
    · rcases h_in with ⟨k, side, hidx, hint⟩
      have huC : u ∈ (pol.patch k side).C_disc := interior_subset hint
      have hcb : ‖u‖ ≤ 1 - 2 * pol.δ_0 i := by
        rw [← hidx]; exact mem_closedBall_zero_iff.mp (pol.hC_inside_flat k side huC)
      have hrad : boostTubeRadius (c i) (δ_bdy i) u = 2 * c i :=
        boostTubeRadius_eq_two_c (hc_le4 i) (hδ_pos i) (by linarith only [hcb, hδ_le0 i, pol.hδ0_pos i])
      have hv_lt : ‖v‖ < 2 * c i := by rwa [hrad] at hz_v
      have hv_le1 : ‖v‖ ≤ 1 := by linarith only [hv_lt, hc_le4 i]
      have hExt : (pol.A_polar.F i).extMap z = col.collarExt k
          (close2PolarFrame (!side) ((pol.patch k side).γ_disc u)
            (mkEuc2 (pol.c_0 i * v 0) ((pol.patch k side).σ * (pol.c_0 i * v 1)))) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, ← hidx]
        exact pol.extMap_on_C k side u v huC hv_le1
      rw [hExt]
      set w' : Euc 2 := mkEuc2 (pol.c_0 i * v 0) ((pol.patch k side).σ * (pol.c_0 i * v 1))
      have hw'_norm : ‖w'‖ = pol.c_0 i * ‖v‖ := by
        have := hPolar_w_norm k side v; rwa [hidx] at this
      have hw'_lt : ‖w'‖ < 1 / 60000 := by
        rw [hw'_norm]
        have h1 : pol.c_0 i * ‖v‖ < pol.c_0 i * (2 * c i) :=
          mul_lt_mul_of_pos_left hv_lt (pol.hc0_pos i)
        exact h1.trans (h_box_bound i)
      have hγ_mem := (pol.patch k side).hγ_mem u huC
      have hγ_dom : close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w' ∈ close2CollarDomain := by
        have := pol.polar_dom_on_C k side u v huC hv_le1
        rwa [hidx] at this
      rintro hmem
      obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
      by_cases hlk : l = k
      · subst hlk
        rcases hl with ⟨p, hp⟩
        have hx_eq : close2PolarFrame (!side) ((pol.patch l side).γ_disc u) w' = handleToEuc4 p.1 :=
          col.collarExt_injOn l hγ_dom (outerCollarAnnulus_mem_close2CollarDomain p)
            (hp.symm.trans (col.collarExt_eq l p).symm)
        have hbox_pol : close2PolarFrame (!side) ((pol.patch l side).γ_disc u) w' ∈ close2OuterCollarBox := by
          rw [hx_eq]; refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
          · exact p.2
          · exact norm_le_one_of_closedD2 p.1.1
          · exact norm_le_one_of_closedD2 p.1.2
        have hγ_gt : 1 / 2 < ‖(euc4ToEuc2Prod ((pol.patch l side).γ_disc u)).1‖ :=
          close2Sheets_norm_u_gt_half (by cases side; exact Or.inr hγ_mem.2; exact Or.inl hγ_mem.2)
            hγ_mem.1.2.2.le
        have hγ_box : (pol.patch l side).γ_disc u ∈ close2OuterCollarBox :=
          (close2PolarFrame_mem_outerCollarBox_iff (!side) hγ_gt hw'_lt).mp hbox_pol
        let u_cd : ClosedD2 := ⟨u, ball_subset_closedBall hz_base.1⟩
        have hcore_col : (A.F i).core u_cd ∈ Set.range (col.outerCollar l).collarMap := by
          rw [← hidx]; exact ((pol.patch l side).hγ_box_iff u_cd huC).mp hγ_box
        exact hz_base.2 ⟨u_cd.2, l, hcore_col⟩
      · have hNk : col.collarExt k (close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w') ∈ col.N k :=
          interior_subset (col.collarExt_sub_N k ⟨_, hγ_dom, rfl⟩)
        have hNl : col.collarExt k (close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w') ∈ col.N l := by
          rcases hl with ⟨p, hp⟩
          rw [← hp, ← col.collarExt_eq l p]
          exact interior_subset (col.collarExt_sub_N l ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
        exact Set.disjoint_left.mp (col.N_pw (Ne.symm hlk)) hNk hNl
    · push Not at h_in
      have hz_in2 : z ∈ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧
          (∀ (k : col.D.κ) (side : Bool), pairArcIndex A col.D.pair (k, side) = i →
            (euc4ToEuc2Prod z).1 ∉ interior (pol.patch k side).C_disc) ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ₂ i) (euc4ToEuc2Prod z).1} :=
        ⟨hz_base.1, h_in, hz_v.trans_le (swarmW04H_thinF_boostTubeRadius_mono le_rfl (hc_lt1 i).le
          (hδ_pos i) (hδ_le2 i) (mem_ball_zero_iff.mp hz_base.1))⟩
      exact hΩ₂ i (hc_pos i) (hc_le2 i) ⟨z, hz_in2, rfl⟩
  have hK_in_collar : ∀ i (p : StandardHandle), p.1.1 ∈ swarmW04HThinFCollarPreimageBase col i →
      (A_final.F i).framing p ∈ ⋃ k, Set.range (col.outerCollar k).collarMap := by
    intro i p ⟨hu_cb, k, hk⟩
    have hu_eq : (⟨p.1.1, hu_cb⟩ : ClosedD2) = p.1 := Subtype.ext rfl
    rw [hu_eq] at hk
    obtain ⟨side, hside, hbox, _⟩ := (swarmW04H_core_in_collar_iff col i p.1 k).mp hk
    have hk' : (A.F (pairArcIndex A col.D.pair (k, side))).core p.1 ∈
        Set.range (col.outerCollar k).collarMap := by rwa [hside]
    have hint : p.1.1 ∈ interior (pol.patch k side).C_disc := (pol.patch k side).hCol_in_intC p.1 hbox hk'
    have huC : p.1.1 ∈ (pol.patch k side).C_disc := interior_subset hint
    have hγ_box : (pol.patch k side).γ_disc p.1.1 ∈ close2OuterCollarBox :=
      ((pol.patch k side).hγ_box_iff p.1 huC).mpr hk'
    have hγ_mem := (pol.patch k side).hγ_mem p.1.1 huC
    have hγ_gt : 1 / 2 < ‖(euc4ToEuc2Prod ((pol.patch k side).γ_disc p.1.1)).1‖ :=
      close2Sheets_norm_u_gt_half (by cases side; exact Or.inr hγ_mem.2; exact Or.inl hγ_mem.2)
        hγ_mem.1.2.2.le
    set w' : Euc 2 :=
      mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))
    have hw'_norm : ‖w'‖ = pol.c_0 i * ‖c i • (p.2 : Euc 2)‖ := by
      have := hPolar_w_norm k side (c i • p.2.1); rw [hside] at this
      simpa [w', PiLp.smul_apply, smul_eq_mul] using this
    have hw'_lt : ‖w'‖ < 1 / 60000 := by
      rw [hw'_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      have h1 : pol.c_0 i * (c i * ‖(p.2 : Euc 2)‖) ≤ pol.c_0 i * c i :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)) (pol.hc0_pos i).le
      linarith only [h1, h_box_bound i, hc_pos i, pol.hc0_pos i]
    have hpol_box : close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w' ∈ close2OuterCollarBox :=
      (close2PolarFrame_mem_outerCollarBox_iff (!side) hγ_gt hw'_lt).mpr hγ_box
    have hEq := hPolar_on_C k side p huC
    rw [hside] at hEq
    refine mem_iUnion.mpr ⟨k, ?_⟩
    rw [hEq]
    let q : outerCollarAnnulus :=
      ⟨(⟨(euc4ToEuc2Prod (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w')).1,
          mem_closedBall_zero_iff.mpr hpol_box.2.1⟩,
        ⟨(euc4ToEuc2Prod (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w')).2,
          mem_closedBall_zero_iff.mpr hpol_box.2.2⟩), hpol_box.1⟩
    exact ⟨q, (col.collarExt_eq k q).symm.trans
      (congrArg (col.collarExt k) (euc2ProdToEuc4_euc4ToEuc2Prod _))⟩
  have hloc_collar : ∀ (i : ι) (p : StandardHandle) (k : col.D.κ),
      (A_final.F i).framing p ∈ Set.range (col.outerCollar k).collarMap →
      ∃ side : Bool, pairArcIndex A col.D.pair (k, side) = i ∧
        p.1.1 ∈ interior (pol.patch k side).C_disc ∧
        (pol.patch k side).γ_disc p.1.1 ∈ close2OuterCollarBox ∧
        (A_final.F i).framing p = col.collarExt k
          (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1)
            (mkEuc2 (pol.c_0 i * (c i * p.2.1 0))
              ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1))))) := by
    intro i p k hp_col
    have hp_in_K : p.1.1 ∈ swarmW04HThinFCollarPreimageBase col i := by
      by_contra hnotK
      by_cases h1 : ‖(p.1 : Euc 2)‖ = 1
      · let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        have hbdy : (A_final.F i).framing p = (P.boundary i).map p_att :=
          (A_final.F i).agrees_boundary p_att
        rw [hbdy] at hp_col
        exact Set.disjoint_left.mp (col.outerCollar_avoid_bdy k i) hp_col ⟨p_att, rfl⟩
      · have hu_lt : ‖(p.1 : Euc 2)‖ < 1 := lt_of_le_of_ne (norm_le_one_of_closedD2 p.1) h1
        have hv_lt : ‖ρ i p.1.1 • (p.2 : Euc 2)‖ < boostTubeRadius (c i) (δ_bdy i) p.1.1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ_pos i p.1.1)]
          exact (mul_le_of_le_one_right (hρ_pos i p.1.1).le (norm_le_one_of_closedD2 p.2)).trans_lt
            (boostTubeRadius_gt_profile (hc_pos i) (hc_lt1 i) (hδ_pos i) hu_lt)
        have havoid := hΩ_avoid_all i (euc2ProdToEuc4 (p.1.1, ρ i p.1.1 • p.2.1))
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨mem_ball_zero_iff.mpr hu_lt, hnotK⟩)
          (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv_lt)
        rw [← hF'_eval i p] at havoid
        exact havoid (mem_iUnion.mpr ⟨k, hp_col⟩)
    rcases hp_in_K with ⟨hu_cb, l, hl⟩
    have hu_eq : (⟨p.1.1, hu_cb⟩ : ClosedD2) = p.1 := Subtype.ext rfl
    rw [hu_eq] at hl
    obtain ⟨side, hside, hbox, _⟩ := (swarmW04H_core_in_collar_iff col i p.1 l).mp hl
    have hl' : (A.F (pairArcIndex A col.D.pair (l, side))).core p.1 ∈
        Set.range (col.outerCollar l).collarMap := by rwa [hside]
    have hint : p.1.1 ∈ interior (pol.patch l side).C_disc := (pol.patch l side).hCol_in_intC p.1 hbox hl'
    have huC : p.1.1 ∈ (pol.patch l side).C_disc := interior_subset hint
    have hEq := hPolar_on_C l side p huC
    rw [hside] at hEq
    have hlk : l = k := by
      by_contra hne
      have hv_le1 : ‖c i • (p.2 : Euc 2)‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
        exact (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)).trans (hc_lt1 i).le
      have hdom := pol.polar_dom_on_C l side p.1.1 (c i • p.2.1) huC hv_le1
      rw [hside] at hdom
      have hNl : (A_final.F i).framing p ∈ col.N l := by
        rw [hEq]
        exact interior_subset (col.collarExt_sub_N l
          ⟨_, by simpa [PiLp.smul_apply, smul_eq_mul] using hdom, rfl⟩)
      have hNk : (A_final.F i).framing p ∈ col.N k := by
        rcases hp_col with ⟨q, hq⟩
        rw [← hq, ← col.collarExt_eq k q]
        exact interior_subset (col.collarExt_sub_N k ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
      exact Set.disjoint_left.mp (col.N_pw hne) hNl hNk
    subst hlk
    exact ⟨side, hside, hint, ((pol.patch l side).hγ_box_iff p.1 huC).mpr hl', hEq⟩
  have havoids_inner : ∀ i k, Disjoint (Set.range (A_final.F i).framing)
      ((col.outerCollar k).collarMap '' {p : outerCollarAnnulus | ‖p.1.1.1‖ ≤ 1 / 2}) := by
    intro i k
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq_le, hq_eq⟩
    obtain ⟨side, hside, hint, _, hEq⟩ := hloc_collar i p k ⟨q, hq_eq⟩
    have huC : p.1.1 ∈ (pol.patch k side).C_disc := interior_subset hint
    have hγ_mem := (pol.patch k side).hγ_mem p.1.1 huC
    set w' : Euc 2 :=
      mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))
    have hv_le1 : ‖c i • (p.2 : Euc 2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      exact (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)).trans (hc_lt1 i).le
    have hdom : close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w' ∈ close2CollarDomain := by
      have := pol.polar_dom_on_C k side p.1.1 (c i • p.2.1) huC hv_le1
      rw [hside] at this
      simpa [w', PiLp.smul_apply, smul_eq_mul] using this
    have hx_eq : close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w' = handleToEuc4 q.1 :=
      col.collarExt_injOn k hdom (outerCollarAnnulus_mem_close2CollarDomain q)
        (hEq.symm.trans (hq_eq.symm.trans (col.collarExt_eq k q).symm))
    have hdist_le : dist (handleToEuc4 q.1) ((pol.patch k side).γ_disc p.1.1) ≤ 170 * (pol.c_0 i * c i) := by
      rw [← hx_eq]
      have h1 := dist_close2PolarFrame_le (!side) hγ_mem.1 w'
      have hw'_norm : ‖w'‖ = pol.c_0 i * ‖c i • (p.2 : Euc 2)‖ := by
        have := hPolar_w_norm k side (c i • p.2.1); rw [hside] at this
        simpa [w', PiLp.smul_apply, smul_eq_mul] using this
      rw [hw'_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)] at h1
      have h2 : pol.c_0 i * (c i * ‖(p.2 : Euc 2)‖) ≤ pol.c_0 i * c i :=
        mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)) (pol.hc0_pos i).le
      linarith only [h1, h2]
    have hdist_ge : δ_in ≤ dist ((pol.patch k side).γ_disc p.1.1) (handleToEuc4 q.1) :=
      hδ_in_sep _ (by cases side; exact Or.inr hγ_mem.2; exact Or.inl hγ_mem.2) (handleToEuc4 q.1)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hq_le)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 q.1.2)
    rw [dist_comm] at hdist_le
    linarith only [hdist_le, hdist_ge, h_in_bound i]
  let movingDisc (k : col.D.κ) : ι := (col.D.pair k).secondDisc
  let movingPatch (k : col.D.κ) : Set StandardHandle :=
    {p : StandardHandle | p.1.1 ∈ interior (pol.patch k false).C_disc ∧
      (A_final.F (movingDisc k)).framing p ∈
        col.collarExt k '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain)}
  have hmovingPatch_open (k : col.D.κ) : IsOpen (movingPatch k) :=
    (isOpen_interior.preimage (continuous_subtype_val.comp continuous_fst)).inter
      ((swarmW04H_thinF_isOpen_twistedCollarImg col k).1.preimage
        (A_final.F (movingDisc k)).framing.continuous)
  have hmoving_inj (k : col.D.κ) : Set.InjOn (A_final.F (movingDisc k)).framing (movingPatch k) :=
    (hframing_inj_on_C k false).mono
      (fun _ hp => (interior_subset : interior (pol.patch k false).C_disc ⊆ _) hp.1)
  exact ⟨{
    pol := pol
    A_final := A_final
    core_eq := hcore_eq
    coreMap_eq := hcoreMap_eq
    G_eq := pol.G_eq
    c := c
    δ_bdy := δ_bdy
    hc_pos := hc_pos
    hc_lt1 := hc_lt1
    hδ_pos := hδ_pos
    hδ_lt1 := hδ_lt1
    U_vor := U_vor
    hU_pw := hU_pw
    hF'_eq_thin := fun i u v _ => hF'_eval i (u, v)
    hΩ_inj := fun i => (hΩ₁_inst i).1.mono (hΩ_sub1 i)
    hΩ_vor := fun i => (Set.image_mono (hΩ_sub1 i)).trans (hΩ₁_inst i).2.1
    hΩ_int := fun i => (Set.image_mono (hΩ_sub1 i)).trans (hΩ₁_inst i).2.2.1
    hΩ_core := fun i z hz1 hz2 => (hΩ₁_inst i).2.2.2 z (hΩ_sub1 i ⟨hz1, hz2⟩)
    hK_in_collar := hK_in_collar
    hΩ_avoid_collar := fun i z hz _ hzv => hΩ_avoid_all i z hz hzv
    havoids_inner := havoids_inner
    movingDisc := movingDisc
    movingPatch := movingPatch
    movingDisc_def := fun _ => rfl
    movingPatch_def := fun _ => rfl
    movingPatch_open := hmovingPatch_open
    moving_inj := hmoving_inj
    hloc_collar := hloc_collar
    hframing_inj_on_C := hframing_inj_on_C
    δ_tw := δ_tw
    hδ_tw_pos := hδ_tw_pos
    hδ_tw_F := hδ_tw_F
    hδ_tw_G := hδ_tw_G
    h_tw_bound := h_tw_bound
    U_dp := U_dp
    δ_sep := δ_sep
    hδ_sep_pos := hδ_sep_pos
    hUdp_sub := hUdp_sub
    hUdp_sep := hUdp_sep
    h_sep_bound := h_sep_bound
  }⟩

end Step2Reframing

/-! ## Section 4: Master Export `swarmW04H_thinF_charts_and_pushTubes` & Stage 3 Builders -/

section MasterExports

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW04H_thinF_w_norm_bound
    {col : SwarmW04HCollarData A} (R : SwarmW04HThinFReframedFamily col)
    (l : col.D.κ) (side : Bool) (p : StandardHandle) :
    let i := pairArcIndex A col.D.pair (l, side)
    ‖mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
      ((R.pol.patch l side).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))‖ ≤ R.pol.c_0 i * R.c i := by
  intro i
  have hsq : ‖mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
      ((R.pol.patch l side).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))‖ ^ 2 =
      (R.pol.c_0 i * R.c i * ‖(p.2 : Euc 2)‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, mul_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    rcases (R.pol.patch l side).hσ with h | h <;> (rw [h]; ring)
  have hle1 : ‖(p.2 : Euc 2)‖ ≤ 1 := norm_le_one_of_closedD2 p.2
  have hnn : 0 ≤ R.pol.c_0 i * R.c i := mul_nonneg (R.pol.hc0_pos i).le (R.hc_pos i).le
  have hle2 : R.pol.c_0 i * R.c i * ‖(p.2 : Euc 2)‖ ≤ R.pol.c_0 i * R.c i :=
    mul_le_of_le_one_right hnn hle1
  have hnorm_eq : ‖mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
      ((R.pol.patch l side).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))‖ =
      R.pol.c_0 i * R.c i * ‖(p.2 : Euc 2)‖ := by
    nlinarith only [hsq, norm_nonneg (mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
      ((R.pol.patch l side).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))),
      mul_nonneg hnn (norm_nonneg (p.2 : Euc 2))]
  linarith only [hnorm_eq, hle2]

private lemma swarmW04H_thinF_pol_dom
    {col : SwarmW04HCollarData A} (R : SwarmW04HThinFReframedFamily col)
    (l : col.D.κ) (side : Bool) (p : StandardHandle)
    (hpC : p.1.1 ∈ (R.pol.patch l side).C_disc) :
    let i := pairArcIndex A col.D.pair (l, side)
    close2PolarFrame (!side) ((R.pol.patch l side).γ_disc p.1.1)
      (mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
        ((R.pol.patch l side).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))) ∈ close2CollarDomain := by
  intro i
  have hv_le1 : ‖R.c i • (p.2 : Euc 2)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (R.hc_pos i)]
    exact (mul_le_of_le_one_right (R.hc_pos i).le (norm_le_one_of_closedD2 p.2)).trans (R.hc_lt1 i).le
  simpa [PiLp.smul_apply, smul_eq_mul] using
    R.pol.polar_dom_on_C l side p.1.1 (R.c i • p.2.1) hpC hv_le1

private def swarmW04HThinFWeakenCassonData
    {δ₁ δ₂ : ControlRadius} (hle : ∀ t, δ₁ t ≤ δ₂ t)
    (B : Stage3CassonGeometricData P δ₁) : Stage3CassonGeometricData P δ₂ where
  F := B.F
  G := B.G
  F_small := fun i => hasControlDiameter_mono_radius hle (B.F_small i)
  G_small := fun i => hasControlDiameter_mono_radius hle (B.G_small i)
  FG_lf := B.FG_lf
  F_int_disj_bdy := B.F_int_disj_bdy
  F_disj_bdy_ne := B.F_disj_bdy_ne
  G_disj_bdy := B.G_disj_bdy
  F_bij := B.F_bij
  G_bij := B.G_bij
  F_dp_open := B.F_dp_open
  diag := B.diag
  diag_unique := B.diag_unique
  off_diag := B.off_diag
  FG_transv := B.FG_transv
  FF_ne_balanced := B.FF_ne_balanced
  FF_self_balanced := B.FF_self_balanced
  GG_ne_balanced := B.GG_ne_balanced
  GG_self_balanced := B.GG_self_balanced
  no_triple := B.no_triple

private lemma swarmW04H_thinF_pushoutTubes_part
    {col : SwarmW04HCollarData A} (R : SwarmW04HThinFReframedFamily col)
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (e : S.κ ≃ col.D.κ)
    (hF'_eq : ∀ i, (S.F' i).framing = (R.A_final.F i).framing)
    (hCol_eq : ∀ k : S.κ, (S.outerCollar k).collarMap = (col.outerCollar (e k)).collarMap) :
    Nonempty S.Stage3FramingPushoutTubes ∧
    (∀ i j (p q : StandardHandle), (i, p) ≠ (j, q) →
      (S.F' i).framing p = (S.F' j).framing q →
      (S.F' i).framing p ∈ ⋃ k : S.κ, Set.range (S.outerCollar k).collarMap) := by
  have hS_core (i : ι) : Set.range (S.F' i).core = Set.range (R.pol.A_polar.F i).core := by
    have hfun : (S.F' i).core = (R.pol.A_polar.F i).core := by
      apply ContinuousMap.ext; intro u
      change (S.F' i).framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
        (R.pol.A_polar.F i).core u
      rw [hF'_eq i]
      change (R.A_final.F i).core u = (R.pol.A_polar.F i).core u
      rw [R.core_eq i, R.pol.core_eq i]
    rw [hfun]
  have hUnion_col : (⋃ k : S.κ, Set.range (S.outerCollar k).collarMap) =
      ⋃ l : col.D.κ, Set.range (col.outerCollar l).collarMap := by
    ext y; simp only [mem_iUnion]; constructor
    · rintro ⟨k, hk⟩; exact ⟨e k, by rwa [← hCol_eq k]⟩
    · rintro ⟨l, hl⟩; exact ⟨e.symm l, by rw [hCol_eq, e.apply_symm_apply]; exact hl⟩
  have hrad_le : ∀ t : HalfLine,
      p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤ stage4PieceRadius_A3 η_fill t := fun t =>
    (stage3WhitneySourceRadius_le_loop _ t).trans
      (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill) t)
  let A_polar_w : Stage3CassonGeometricData P (stage4PieceRadius_A3 η_fill) :=
    swarmW04HThinFWeakenCassonData hrad_le R.pol.A_polar
  exact exists_stage3FramingPushoutTubes_of_thinned_Boost
    A_polar_w S hS_core (swarmW04HThinFCollarPreimageBase col)
    (fun i => (swarmW04H_thinF_collarPreimageBase_compact_and_open col i).2.1)
    R.U_vor R.hU_pw R.c R.δ_bdy R.hc_pos R.hc_lt1 R.hδ_pos R.hδ_lt1
    (fun i u v huv => by rw [hF'_eq i]; exact R.hF'_eq_thin i u v huv)
    R.hΩ_inj R.hΩ_vor R.hΩ_int R.hΩ_core
    (fun i p hp => by rw [hF'_eq i, hUnion_col]; exact R.hK_in_collar i p hp)
    (fun i z hz1 hz2 hz3 => by rw [hUnion_col]; exact R.hΩ_avoid_collar i z hz1 hz2 hz3)
    (fun i k => by
      have h1 : Set.range (S.F' i).framing = Set.range (R.A_final.F i).framing := by rw [hF'_eq i]
      rw [h1, hCol_eq k]; exact R.havoids_inner i (e k))

/-- **Master Theorem (`swarmW04H_thinF_charts_and_pushTubes`)**:
For ANY `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` whose thinned disc framings,
outer collars, moving discs, and moving patches agree with `R : SwarmW04HThinFReframedFamily col`
(up to an index equivalence `e : S.κ ≃ col.D.κ`), delivers UNCONDITIONALLY:
- `Nonempty S.Stage3FramingPushoutTubes` (including inner-half avoidance `{‖p.1.1.1‖ ≤ 1/2}`), and
- `S.OuterCollarMatchesTwistedModel`! -/
theorem swarmW04H_thinF_charts_and_pushTubes
    {col : SwarmW04HCollarData A} (R : SwarmW04HThinFReframedFamily col)
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (e : S.κ ≃ col.D.κ)
    (hF'_eq : ∀ i, (S.F' i).framing = (R.A_final.F i).framing)
    (hCol_eq : ∀ k : S.κ, (S.outerCollar k).collarMap = (col.outerCollar (e k)).collarMap)
    (hMD_eq : ∀ k : S.κ, S.movingDisc k = R.movingDisc (e k))
    (hMP_eq : ∀ k : S.κ, S.movingPatch k = R.movingPatch (e k)) :
    Nonempty S.Stage3FramingPushoutTubes ∧ S.OuterCollarMatchesTwistedModel := by
  obtain ⟨hTubes, hColl_col⟩ := swarmW04H_thinF_pushoutTubes_part R S e hF'_eq hCol_eq
  have hUnion_col : (⋃ k : S.κ, Set.range (S.outerCollar k).collarMap) =
      ⋃ l : col.D.κ, Set.range (col.outerCollar l).collarMap := by
    ext y; simp only [mem_iUnion]; constructor
    · rintro ⟨k, hk⟩; exact ⟨e k, by rwa [← hCol_eq k]⟩
    · rintro ⟨l, hl⟩; exact ⟨e.symm l, by rw [hCol_eq, e.apply_symm_apply]; exact hl⟩
  have htwChart_eq : ∀ (k : S.κ) (x : twistedWhitneyCollarDomain),
      S.outerCollarTwistedChart k x = col.collarExt (e k) (swarmW04HThinFTwH x.1) := fun k x => by
    unfold Stage3CleanDualOutput.outerCollarTwistedChart
    rw [hCol_eq k, ← col.collarExt_eq (e k)]; rfl
  have htwRange_eq : ∀ k : S.κ,
      Set.range (S.outerCollarTwistedChart k) =
        col.collarExt (e k) '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain) := fun k => by
    ext y; constructor
    · rintro ⟨x, rfl⟩; rw [htwChart_eq k x]; exact ⟨swarmW04HThinFTwH x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x, hx⟩, htwChart_eq k ⟨x, hx⟩⟩
  have hw_norm_bound := swarmW04H_thinF_w_norm_bound R
  have hpol_dom := swarmW04H_thinF_pol_dom R
  refine ⟨hTubes, {
    moving_sheet := by
      intro k
      rintro y ⟨p, hp, rfl⟩
      rw [hMP_eq k, R.movingPatch_def (e k)] at hp
      rw [hMD_eq k, hF'_eq (R.movingDisc (e k))]
      obtain ⟨_, ⟨x, hx_dom, rfl⟩, hx_eq⟩ := hp.2
      have hmem_col : (R.A_final.F (R.movingDisc (e k))).framing p ∈
          Set.range (col.outerCollar (e k)).collarMap :=
        (swarmW04H_thinF_isOpen_twistedCollarImg col (e k)).2 ⟨swarmW04HThinFTwH x, ⟨x, hx_dom, rfl⟩, hx_eq⟩
      obtain ⟨side, hside, hint, _, hEq⟩ := R.hloc_collar (R.movingDisc (e k)) p (e k) hmem_col
      have hside_false : side = false := by
        cases side
        · rfl
        · exfalso
          have hsame : pairArcIndex A col.D.pair (e k, true) = pairArcIndex A col.D.pair (e k, false) :=
            hside.trans (R.movingDisc_def (e k))
          exact Set.disjoint_left.mp (swarmW04HStripOpenBox_disjoint col (by simp) hsame)
            ((R.pol.patch (e k) true).hC_sub_box (interior_subset hint))
            ((R.pol.patch (e k) false).hC_sub_box (interior_subset hp.1))
      subst hside_false
      have huC : p.1.1 ∈ (R.pol.patch (e k) false).C_disc := interior_subset hp.1
      have hγ_mem := (R.pol.patch (e k) false).hγ_mem p.1.1 huC
      set i := R.movingDisc (e k)
      set w' := mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
        ((R.pol.patch (e k) false).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))
      have hz_dom : close2PolarFrame true ((R.pol.patch (e k) false).γ_disc p.1.1) w' ∈ close2CollarDomain := by
        have := hpol_dom (e k) false p huC; rwa [hside] at this
      have htw_eq : swarmW04HThinFTwH x =
          close2PolarFrame true ((R.pol.patch (e k) false).γ_disc p.1.1) w' :=
        col.collarExt_injOn (e k) (swarmW04H_thinF_twH_mem_collarDomain hx_dom) hz_dom (hx_eq.trans hEq)
      have hdist : dist (swarmW04HThinFTwH x) ((R.pol.patch (e k) false).γ_disc p.1.1) < R.δ_tw := by
        rw [htw_eq]
        have h1 := dist_close2PolarFrame_le true hγ_mem.1 w'
        have h2 : ‖w'‖ ≤ R.pol.c_0 i * R.c i := by
          have := hw_norm_bound (e k) false p; rwa [hside] at this
        linarith only [h1, h2, R.h_tw_bound i]
      have hx_A : x ∈ thickModelSheetA' := R.hδ_tw_G x hx_dom ⟨_, hγ_mem.2, hdist⟩
      exact ⟨⟨x, hx_dom⟩, hx_A, (htwChart_eq k ⟨x, hx_dom⟩).trans hx_eq⟩
    moving_frontier := by
      intro k p ⟨hp_cl, hp_not⟩ hp_tw
      rw [hMP_eq k] at hp_cl hp_not
      rw [hMD_eq k, hF'_eq (R.movingDisc (e k)), htwRange_eq k] at hp_tw
      set i := R.movingDisc (e k)
      let K_kf : Set (Euc 2) := (R.pol.patch (e k) false).C_disc ∩
        Subtype.val '' ((A.F i).core ⁻¹' Set.range (col.outerCollar (e k)).collarMap)
      have hK_kf_cl : IsClosed K_kf := by
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        have hcol_cl : IsClosed (Set.range (col.outerCollar (e k)).collarMap) := by
          have hAnn_cpt : IsCompact (Set.univ : Set outerCollarAnnulus) := by
            have : CompactSpace StandardHandle := inferInstance
            have hcl : IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
              isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
            have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hcl.isCompact
            exact isCompact_univ
          rw [← Set.image_univ]
          exact (hAnn_cpt.image (col.outerCollar (e k)).isEmbedding.continuous).isClosed
        exact (R.pol.patch (e k) false).hC_cpt.isClosed.inter
          (((hcol_cl.preimage (A.F i).core.continuous).isCompact.image continuous_subtype_val).isClosed)
      have hMP_sub : R.movingPatch (e k) ⊆ {q : StandardHandle | q.1.1 ∈ K_kf} := by
        intro q hq
        rw [R.movingPatch_def (e k)] at hq
        have hq_col : (R.A_final.F i).framing q ∈ Set.range (col.outerCollar (e k)).collarMap :=
          (swarmW04H_thinF_isOpen_twistedCollarImg col (e k)).2 hq.2
        obtain ⟨side, hside, hint, hγ_box, _⟩ := R.hloc_collar i q (e k) hq_col
        have hside_false : side = false := by
          cases side
          · rfl
          · exfalso
            have hsame : pairArcIndex A col.D.pair (e k, true) = pairArcIndex A col.D.pair (e k, false) :=
              hside.trans (R.movingDisc_def (e k))
            exact Set.disjoint_left.mp (swarmW04HStripOpenBox_disjoint col (by simp) hsame)
              ((R.pol.patch (e k) true).hC_sub_box (interior_subset hint))
              ((R.pol.patch (e k) false).hC_sub_box (interior_subset hq.1))
        subst hside_false
        have hcore_col : (A.F i).core q.1 ∈ Set.range (col.outerCollar (e k)).collarMap := by
          rw [← hside]; exact ((R.pol.patch (e k) false).hγ_box_iff q.1 (interior_subset hq.1)).mp hγ_box
        exact ⟨interior_subset hq.1, ⟨q.1, hcore_col, rfl⟩⟩
      have hp_K : p.1.1 ∈ K_kf :=
        closure_minimal hMP_sub (hK_kf_cl.preimage (continuous_subtype_val.comp continuous_fst)) hp_cl
      have hp_int : p.1.1 ∈ interior (R.pol.patch (e k) false).C_disc := by
        rcases hp_K.2 with ⟨u, hu_col, hu_val⟩
        have hu_eq : u = p.1 := Subtype.ext hu_val
        rw [hu_eq] at hu_col
        have hidx : pairArcIndex A col.D.pair (e k, false) = i := (R.movingDisc_def (e k)).symm
        have hcol' : (A.F (pairArcIndex A col.D.pair (e k, false))).core p.1 ∈
            Set.range (col.outerCollar (e k)).collarMap := by rwa [hidx]
        exact (R.pol.patch (e k) false).hCol_in_intC p.1
          ((R.pol.patch (e k) false).hC_sub_box hp_K.1) hcol'
      exact hp_not (by rw [R.movingPatch_def (e k)]; exact ⟨hp_int, hp_tw⟩)
    collisions_covered := by
      intro i j p q hne hEq
      have hcol_mem := hColl_col i j p q hne hEq
      rw [hF'_eq i, hF'_eq j] at hEq
      rw [hF'_eq i, hUnion_col] at hcol_mem
      obtain ⟨l, hl⟩ := mem_iUnion.mp hcol_mem
      obtain ⟨side₁, hside₁, hint₁, hbox₁, hEq₁⟩ := R.hloc_collar i p l hl
      obtain ⟨side₂, hside₂, hint₂, hbox₂, hEq₂⟩ := R.hloc_collar j q l (hEq ▸ hl)
      have hne_side : side₁ ≠ side₂ := by
        intro hsame
        subst hsame
        have hij : i = j := hside₁.symm.trans hside₂
        subst hij
        have hpq : p = q := by
          have h1 := R.hframing_inj_on_C l side₁
          rw [hside₁] at h1
          exact h1 ((interior_subset : interior (R.pol.patch l side₁).C_disc ⊆ _) hint₁)
            ((interior_subset : interior (R.pol.patch l side₁).C_disc ⊆ _) hint₂) hEq
        exact hne (Prod.ext rfl hpq)
      have hcover : ∃ (pF pG : StandardHandle),
          let iF := pairArcIndex A col.D.pair (l, true)
          let iG := pairArcIndex A col.D.pair (l, false)
          pF.1.1 ∈ (R.pol.patch l true).C_disc ∧ pG.1.1 ∈ (R.pol.patch l false).C_disc ∧
          (R.pol.patch l true).γ_disc pF.1.1 ∈ close2OuterCollarBox ∧
          (R.pol.patch l false).γ_disc pG.1.1 ∈ close2OuterCollarBox ∧
          (R.A_final.F i).framing p = col.collarExt l
            (close2PolarFrame false ((R.pol.patch l true).γ_disc pF.1.1)
              (mkEuc2 (R.pol.c_0 iF * (R.c iF * pF.2.1 0))
                ((R.pol.patch l true).σ * (R.pol.c_0 iF * (R.c iF * pF.2.1 1))))) ∧
          (R.A_final.F i).framing p = col.collarExt l
            (close2PolarFrame true ((R.pol.patch l false).γ_disc pG.1.1)
              (mkEuc2 (R.pol.c_0 iG * (R.c iG * pG.2.1 0))
                ((R.pol.patch l false).σ * (R.pol.c_0 iG * (R.c iG * pG.2.1 1))))) := by
        cases side₁ <;> cases side₂
        · exact (hne_side rfl).elim
        · subst hside₁; subst hside₂
          exact ⟨q, p, interior_subset hint₂, interior_subset hint₁, hbox₂, hbox₁, hEq.trans hEq₂, hEq₁⟩
        · subst hside₁; subst hside₂
          exact ⟨p, q, interior_subset hint₁, interior_subset hint₂, hbox₁, hbox₂, hEq₁, hEq.trans hEq₂⟩
        · exact (hne_side rfl).elim
      rcases hcover with ⟨pF, pG, hpFC, hpGC, hboxF, hboxG, hF_col, hG_col⟩
      set iF := pairArcIndex A col.D.pair (l, true)
      set iG := pairArcIndex A col.D.pair (l, false)
      set xF := (R.pol.patch l true).γ_disc pF.1.1
      set xG := (R.pol.patch l false).γ_disc pG.1.1
      set wF := mkEuc2 (R.pol.c_0 iF * (R.c iF * pF.2.1 0))
        ((R.pol.patch l true).σ * (R.pol.c_0 iF * (R.c iF * pF.2.1 1)))
      set wG := mkEuc2 (R.pol.c_0 iG * (R.c iG * pG.2.1 0))
        ((R.pol.patch l false).σ * (R.pol.c_0 iG * (R.c iG * pG.2.1 1)))
      have hxF_mem := (R.pol.patch l true).hγ_mem pF.1.1 hpFC
      have hxG_mem := (R.pol.patch l false).hγ_mem pG.1.1 hpGC
      have hzF_dom : close2PolarFrame false xF wF ∈ close2CollarDomain := hpol_dom l true pF hpFC
      have hzG_dom : close2PolarFrame true xG wG ∈ close2CollarDomain := hpol_dom l false pG hpGC
      have hz_eq : close2PolarFrame false xF wF = close2PolarFrame true xG wG :=
        col.collarExt_injOn l hzF_dom hzG_dom (hF_col.symm.trans hG_col)
      have hdF : dist (close2PolarFrame false xF wF) xF < R.δ_sep / 2 := by
        have h1 := dist_close2PolarFrame_le false hxF_mem.1 wF
        have h2 := hw_norm_bound l true pF
        linarith only [h1, h2, R.h_sep_bound iF]
      have hdG : dist (close2PolarFrame true xG wG) xG < R.δ_sep / 2 := by
        have h1 := dist_close2PolarFrame_le true hxG_mem.1 wG
        have h2 := hw_norm_bound l false pG
        linarith only [h1, h2, R.h_sep_bound iG]
      have hdFG : dist xF xG < R.δ_sep := by
        have htri : dist xF xG ≤ dist (close2PolarFrame false xF wF) xF + dist (close2PolarFrame true xG wG) xG := by
          calc dist xF xG
              ≤ dist xF (close2PolarFrame false xF wF) + dist (close2PolarFrame false xF wF) xG := dist_triangle _ _ _
            _ = dist (close2PolarFrame false xF wF) xF + dist (close2PolarFrame true xG wG) xG := by
                rw [dist_comm xF _, hz_eq]
        linarith only [htri, hdF, hdG]
      have hball_sub := R.hUdp_sep xF hxF_mem.2 xG hxG_mem.2
        (hboxF.2.1.trans (by norm_num)) (hboxF.2.2.trans (by norm_num))
        (hboxG.2.1.trans (by norm_num)) (hboxG.2.2.trans (by norm_num)) hdFG
      have hz_in_tw : close2PolarFrame false xF wF ∈ swarmW04HThinFTwH '' twistedWhitneyCollarDomain :=
        R.hUdp_sub (hball_sub (Metric.mem_ball.mpr (by linarith only [hdF, R.hδ_sep_pos])))
      refine mem_iUnion.mpr ⟨e.symm l, ?_⟩
      rw [hF'_eq i, hF_col, htwRange_eq (e.symm l), e.apply_symm_apply]
      exact ⟨_, hz_in_tw, rfl⟩
    stationary_sheet := by
      intro k i p hp_tw hnot_mov
      rw [hF'_eq i, htwRange_eq k] at hp_tw
      obtain ⟨_, ⟨x, hx_dom, rfl⟩, hx_eq⟩ := hp_tw
      have hp_col : (R.A_final.F i).framing p ∈ Set.range (col.outerCollar (e k)).collarMap :=
        (swarmW04H_thinF_isOpen_twistedCollarImg col (e k)).2
          ⟨swarmW04HThinFTwH x, ⟨x, hx_dom, rfl⟩, hx_eq⟩
      obtain ⟨side, hside, hint, _, hEq⟩ := R.hloc_collar i p (e k) hp_col
      have hside_true : side = true := by
        cases side
        · exfalso
          apply hnot_mov
          have hi_eq : S.movingDisc k = i := by rw [hMD_eq k, R.movingDisc_def (e k)]; exact hside
          refine ⟨hi_eq, ?_⟩
          rw [hMP_eq k, R.movingPatch_def (e k)]
          refine ⟨hint, ?_⟩
          have : R.movingDisc (e k) = i := (hMD_eq k).symm.trans hi_eq
          rw [this]; exact ⟨swarmW04HThinFTwH x, ⟨x, hx_dom, rfl⟩, hx_eq⟩
        · rfl
      subst hside_true
      have huC : p.1.1 ∈ (R.pol.patch (e k) true).C_disc := interior_subset hint
      have hγ_mem := (R.pol.patch (e k) true).hγ_mem p.1.1 huC
      set w' := mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
        ((R.pol.patch (e k) true).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))
      have hz_dom : close2PolarFrame false ((R.pol.patch (e k) true).γ_disc p.1.1) w' ∈ close2CollarDomain := by
        have := hpol_dom (e k) true p huC; rwa [hside] at this
      have htw_eq : swarmW04HThinFTwH x =
          close2PolarFrame false ((R.pol.patch (e k) true).γ_disc p.1.1) w' :=
        col.collarExt_injOn (e k) (swarmW04H_thinF_twH_mem_collarDomain hx_dom) hz_dom (hx_eq.trans hEq)
      have hdist : dist (swarmW04HThinFTwH x) ((R.pol.patch (e k) true).γ_disc p.1.1) < R.δ_tw := by
        rw [htw_eq]
        have h1 := dist_close2PolarFrame_le false hγ_mem.1 w'
        have h2 : ‖w'‖ ≤ R.pol.c_0 i * R.c i := by
          have := hw_norm_bound (e k) true p; rwa [hside] at this
        linarith only [h1, h2, R.h_tw_bound i]
      have hx_B : x ∈ thickModelSheetB := R.hδ_tw_F x hx_dom ⟨_, hγ_mem.2, hdist⟩
      rw [hF'_eq i]
      exact ⟨⟨x, hx_dom⟩, hx_B, (htwChart_eq k ⟨x, hx_dom⟩).trans hx_eq⟩
    stationary_injective := by
      intro k i j p q hp_tw hnot_p hnot_q hEq
      rw [hF'_eq i, htwRange_eq k] at hp_tw
      rw [hF'_eq i, hF'_eq j] at hEq
      have hq_tw : (R.A_final.F j).framing q ∈
          col.collarExt (e k) '' (swarmW04HThinFTwH '' twistedWhitneyCollarDomain) :=
        hEq ▸ hp_tw
      have hp_col := (swarmW04H_thinF_isOpen_twistedCollarImg col (e k)).2 hp_tw
      have hq_col := (swarmW04H_thinF_isOpen_twistedCollarImg col (e k)).2 hq_tw
      obtain ⟨side₁, hside₁, hint₁, _, _⟩ := R.hloc_collar i p (e k) hp_col
      obtain ⟨side₂, hside₂, hint₂, _, _⟩ := R.hloc_collar j q (e k) hq_col
      have hs1 : side₁ = true := by
        cases side₁
        · exfalso; apply hnot_p
          have hi_eq : S.movingDisc k = i := by rw [hMD_eq k, R.movingDisc_def (e k)]; exact hside₁
          refine ⟨hi_eq, ?_⟩
          rw [hMP_eq k, R.movingPatch_def (e k)]
          have : R.movingDisc (e k) = i := (hMD_eq k).symm.trans hi_eq
          exact ⟨hint₁, by rwa [this]⟩
        · rfl
      have hs2 : side₂ = true := by
        cases side₂
        · exfalso; apply hnot_q
          have hj_eq : S.movingDisc k = j := by rw [hMD_eq k, R.movingDisc_def (e k)]; exact hside₂
          refine ⟨hj_eq, ?_⟩
          rw [hMP_eq k, R.movingPatch_def (e k)]
          have : R.movingDisc (e k) = j := (hMD_eq k).symm.trans hj_eq
          exact ⟨hint₂, by rwa [this]⟩
        · rfl
      subst hs1; subst hs2
      have hij : i = j := hside₁.symm.trans hside₂
      subst hij
      have hinj := R.hframing_inj_on_C (e k) true
      rw [hside₁] at hinj
      exact ⟨rfl, hinj ((interior_subset : interior (R.pol.patch (e k) true).C_disc ⊆ _) hint₁)
        ((interior_subset : interior (R.pol.patch (e k) true).C_disc ⊆ _) hint₂) hEq⟩
  }⟩

/-- Zero-transport boundary obstacle cast (definitionally preserves `.map`). -/
def swarmW04HThinFCastBoundary {Z₁ Z₂ : Set M} (hZ : Z₁ = Z₂) (b : FramedDiskBoundary M Z₁) :
    FramedDiskBoundary M Z₂ where
  map := b.map
  isEmbedding := b.isEmbedding
  disjoint_obstacle := hZ ▸ b.disjoint_obstacle

/-- Zero-transport framed disc obstacle cast (definitionally preserves `.framing`, `.core`, `.extMap`). -/
def swarmW04HThinFCastDisc {Z₁ Z₂ : Set M} (hZ : Z₁ = Z₂) {b : FramedDiskBoundary M Z₁}
    (D : CInfFramedDisc b) : CInfFramedDisc (swarmW04HThinFCastBoundary hZ b) where
  framing := D.framing
  agrees_boundary := D.agrees_boundary
  disjoint_K := hZ ▸ D.disjoint_K
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

/-- Zero-transport outer collar obstacle cast (definitionally preserves `.collarMap`). -/
def swarmW04HThinFCastOuterCollar {Z₁ Z₂ : Set M} (hZ : Z₁ = Z₂)
    {b : FramedDiskBoundary M Z₁} {d : FramedDiskBoundary M K}
    (C : OuterWhitneyCollar4D b d) :
    OuterWhitneyCollar4D (swarmW04HThinFCastBoundary hZ b) d where
  hK_sub := hZ ▸ C.hK_sub
  collarMap := C.collarMap
  isEmbedding := C.isEmbedding
  isOpen_collarInt := C.isOpen_collarInt
  seam_eq := C.seam_eq
  outer_eq := C.outer_eq
  disjoint_K := C.disjoint_K

/-- **Concrete zero-transport `Stage3CleanDualOutput` assembly** from `col : SwarmW04HCollarData A`,
`R : SwarmW04HThinFReframedFamily col`, and any matched Whitney disc family `Wd` (such as
band-localized discs from `04H_BandTube`). Definitionally preserves `S.F' = R.A_final.F`,
`S.G' = R.A_final.G` (`= A.G`), `(S.outerCollar k).collarMap = (col.outerCollar k).collarMap`,
`(S.whitney k).framing = (Wd k).framing`, `(S.whitney k).core = (Wd k).core`,
`S.movingDisc = R.movingDisc`, and `S.movingPatch = R.movingPatch`. -/
def swarmW04H_thinF_buildStage3
    (col : SwarmW04HCollarData A) (R : SwarmW04HThinFReframedFamily col)
    (Wd : ∀ k : col.D.κ, CInfFramedDisc (col.b_W k))
    (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) :
    Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
  let hobs : stage3WhitneyObstacle P A.F = stage3WhitneyObstacle P R.A_final.F := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp [R.core_eq]
  let pair' : col.D.κ → Stage3WhitneyDoublePointPair P R.A_final.F := fun k =>
    { firstDisc := (col.D.pair k).firstDisc
      secondDisc := (col.D.pair k).secondDisc
      firstPoint := (col.D.pair k).firstPoint
      secondPoint := (col.D.pair k).secondPoint
      distinct := (col.D.pair k).distinct
      same_image := fun s => by rw [R.core_eq, R.core_eq]; exact (col.D.pair k).same_image s
      signed := fun s => by rw [R.coreMap_eq, R.coreMap_eq]; exact (col.D.pair k).signed s }
  let hcov' : SwarmW02PairCovers R.A_final.F pair' := fun i j x y hne hEq => by
    rw [R.core_eq i, R.core_eq j] at hEq
    obtain ⟨k, s, h | h⟩ := col.D.covers i j x y hne hEq
    · refine ⟨k, s, ?_⟩
      rw [R.core_eq i, R.core_eq (col.D.pair k).firstDisc]
      have h1 : (col.D.pair k).firstDisc = i := (Prod.mk.inj h.1).1
      have h2 : (col.D.pair k).firstPoint s = x := (Prod.mk.inj h.1).2
      subst h1; rw [h2]
    · refine ⟨k, s, ?_⟩
      rw [R.core_eq i, R.core_eq (col.D.pair k).firstDisc]
      have h1 : (col.D.pair k).secondDisc = i := (Prod.mk.inj h.2).1
      have h2 : (col.D.pair k).secondPoint s = x := (Prod.mk.inj h.2).2
      subst h1; rw [← h2]; exact ((col.D.pair k).same_image s).symm
  let Wdata : SwarmW02WhitneyDiscData R.A_final.F (stage4PieceRadius_A3 η_fill) pair' :=
    { b_W := fun k => swarmW04HThinFCastBoundary hobs (col.b_W k)
      b_W_pw := col.b_W_pw
      whitney := fun k => swarmW04HThinFCastDisc hobs (Wd k)
      whitney_small := hsmall
      whitney_lf := hlf
      whitney_bij_fderiv := hbij
      whitney_dp_open := hdo
      whitney_finite_dp := hdf
      b_W_K := col.b_W_K
      outerCollar := fun k => swarmW04HThinFCastOuterCollar hobs (col.outerCollar k)
      pair_in_collar := fun k s => by
        change (R.A_final.F (col.D.pair k).firstDisc).core ((col.D.pair k).firstPoint s) ∈
          (col.outerCollar k).collarMap '' outerCollarClosedHalf
        rw [R.core_eq]; exact col.pair_in_collar k s
      outerCollar_small := col.outerCollar_small
      outerCollar_lf := col.outerCollar_lf
      outerCollar_pw := col.outerCollar_pw
      outerCollar_avoid_bdy := col.outerCollar_avoid_bdy }
  swarmW02CleanDualOutput R.A_final (swarmW02_cassonRadius_le_piece η_fill) pair' hcov' Wdata R.movingData

/-- Direct discharge of BOTH `Stage3FramingPushoutTubes` AND `OuterCollarMatchesTwistedModel`
on `swarmW04H_thinF_buildStage3 col R Wd ...`. -/
theorem swarmW04H_thinF_buildStage3_charts_and_pushTubes
    (col : SwarmW04HCollarData A) (R : SwarmW04HThinFReframedFamily col)
    (Wd : ∀ k : col.D.κ, CInfFramedDisc (col.b_W k))
    (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) :
    let S := swarmW04H_thinF_buildStage3 col R Wd hsmall hlf hbij hdo hdf
    Nonempty S.Stage3FramingPushoutTubes ∧ S.OuterCollarMatchesTwistedModel :=
  swarmW04H_thinF_charts_and_pushTubes R
    (swarmW04H_thinF_buildStage3 col R Wd hsmall hlf hbij hdo hdf)
    (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- **One-shot Stage 3 + Thinned Framings Producer from `SwarmW04HCollarData`**:
Given any smooth twisted outer-collar datum `col : SwarmW04HCollarData A` and any matched Whitney
disc family `Wd`, unconditionally constructs `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)`
preserving `(S.F' i).core = (A.F i).core` and `(S.G' i).core = (A.G i).core` together with BOTH
`Nonempty S.Stage3FramingPushoutTubes` AND `S.OuterCollarMatchesTwistedModel`. -/
theorem swarmW04H_thinF_exists_stage3_of_collar
    (col : SwarmW04HCollarData A)
    (Wd : ∀ k : col.D.κ, CInfFramedDisc (col.b_W k))
    (hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hlf : LocallyFinite (fun k => Set.range (Wd k).framing))
    (hbij : ∀ k (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2)
    (hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) :
    ∃ (R : SwarmW04HThinFReframedFamily col),
      let S := swarmW04H_thinF_buildStage3 col R Wd hsmall hlf hbij hdo hdf
      (∀ i, (S.F' i).core = (A.F i).core) ∧
      (∀ i, (S.G' i).core = (A.G i).core) ∧
      Nonempty S.Stage3FramingPushoutTubes ∧
      S.OuterCollarMatchesTwistedModel := by
  obtain ⟨R⟩ := swarmW04H_thinF_exists_reframedFamily col
  obtain ⟨hTubes, hCharts⟩ :=
    swarmW04H_thinF_buildStage3_charts_and_pushTubes col R Wd hsmall hlf hbij hdo hdf
  refine ⟨R, R.core_eq, fun i => ?_, hTubes, hCharts⟩
  change (R.A_final.G i).core = (A.G i).core
  rw [R.G_eq]

end MasterExports

/-! ## Section 5: Direct Adapter from `04G`'s `SwarmW04GWholeFamily` -/

section DirectWholeFamilyAdapter

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

omit [SecondCountableTopology M] in
private lemma swarmW04H_thinF_bij_comp_euc4 {U V : Set Euc4} (hU : IsOpen U) (hV : IsOpen V)
    {Φ : Euc4 → M} {g : Euc4 → Euc4}
    (hΦ : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ V)
    (hg : ContDiffOn ℝ ∞ g U) (hmap : Set.MapsTo g U V)
    (hΦ_bij : ∀ y ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ y) ∘ Φ) y))
    (hg_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ g z))
    {z : Euc4} (hz : z ∈ U) :
    Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ g) z) ∘ (Φ ∘ g)) z) :=
  swarmW04D_bij_comp (hΦ.contMDiffAt (hV.mem_nhds (hmap hz))) (hΦ_bij _ (hmap hz))
    ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)) (hg_bij z hz)

/-- **Direct `04G` Collar Constructor with Arbitrary Radius Cap**:
Given `F : SwarmW04GWholeFamily A` and any per-pair positive upper cap `r_cap : F.D.κ → ℝ`
(for example `min (δ_dp k / 2) (cornerMargin k)`), unconditionally builds a smooth twisted
outer-collar datum `col : SwarmW04HCollarData A` with `col.D = F.D`, `col.Φ_col = F.Φ_col`,
`col.N = F.N`, `col.r_e k ≤ r_cap k`, and `col.collarExt k z = (F.W k).Ψ_W (close2CollarEmbed (col.r_e k) z)`
on `close2CollarDomain`. -/
theorem swarmW04H_thinF_exists_collarData_of_wholeFamily
    (F : SwarmW04GWholeFamily A) (r_cap : F.D.κ → ℝ) (hr_cap : ∀ k, 0 < r_cap k) :
    ∃ (r_e : F.D.κ → ℝ)
      (collarExt : F.D.κ → Euc4 → M)
      (b_W : F.D.κ → FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
      (b_W_K : F.D.κ → FramedDiskBoundary M K)
      (outerCollar : ∀ k, OuterWhitneyCollar4D (b_W k) (b_W_K k))
      (hr0 : ∀ k, 0 < r_e k) (hr4 : ∀ k, r_e k ≤ 1 / 4)
      (hrρ : ∀ k, r_e k < F.ρ_c k / 4)
      (hrm : ∀ k (side : Bool), r_e k < F.D.stripMargin k side / 2)
      (hdef : ∀ k z, collarExt k z = F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed (r_e k) z)))
      (hsm : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (collarExt k) close2CollarDomain)
      (hbij : ∀ k, ∀ z ∈ close2CollarDomain,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z))
      (hinj : ∀ k, Set.InjOn (collarExt k) close2CollarDomain)
      (hsubN : ∀ k, collarExt k '' close2CollarDomain ⊆ interior (F.N k))
      (hobs : ∀ k, ∀ z ∈ close2CollarDomain,
        collarExt k z ∈ stage3WhitneyObstacle P A.F ↔
          close2CollarEmbed (r_e k) z ∈ Set.range parabSheetF ∪ Set.range parabSheetG)
      (heq : ∀ k (p : outerCollarAnnulus), collarExt k (handleToEuc4 p.1) = (outerCollar k).collarMap p)
      (hpair : ∀ k (s : Bool), (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
        (outerCollar k).collarMap '' outerCollarClosedHalf),
      let col := SwarmW04HCollarData.ofWholeFamily F r_e collarExt b_W b_W_K outerCollar
        hr0 hr4 hrρ hrm hdef hsm hbij hinj hsubN hobs heq hpair
      (∀ k, r_e k ≤ r_cap k) ∧
      (∀ k, r_e k ≤ (F.W k).r_top) ∧
      (∀ k, ∀ z ∈ close2CollarDomain,
        collarExt k z = (F.W k).Ψ_W (close2CollarEmbed (r_e k) z)) ∧
      Nonempty (SwarmW04HThinFReframedFamily col) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hpair_build : ∀ k : F.D.κ,
      ∃ (r_e : ℝ) (collarExt : Euc4 → M)
        (b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F))
        (b_W_K : FramedDiskBoundary M K)
        (outerCollar : OuterWhitneyCollar4D b_W b_W_K),
        0 < r_e ∧ r_e ≤ r_cap k ∧ r_e ≤ 1 / 4 ∧ r_e < F.ρ_c k / 4 ∧
        (∀ side : Bool, r_e < F.D.stripMargin k side / 2) ∧
        r_e ≤ (F.W k).r_top ∧
        (∀ z, collarExt z = F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed r_e z))) ∧
        (∀ z ∈ close2CollarDomain, collarExt z = (F.W k).Ψ_W (close2CollarEmbed r_e z)) ∧
        ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain ∧
        (∀ z ∈ close2CollarDomain,
          Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt z) ∘ collarExt) z)) ∧
        Set.InjOn collarExt close2CollarDomain ∧
        collarExt '' close2CollarDomain ⊆ interior (F.N k) ∧
        (∀ z ∈ close2CollarDomain,
          collarExt z ∈ stage3WhitneyObstacle P A.F ↔
            close2CollarEmbed r_e z ∈ Set.range parabSheetF ∪ Set.range parabSheetG) ∧
        (∀ p : outerCollarAnnulus, collarExt (handleToEuc4 p.1) = outerCollar.collarMap p) ∧
        (∀ s : Bool, (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
          outerCollar.collarMap '' outerCollarClosedHalf) := by
    intro k
    let Φ := F.Φ_col k
    let W := F.W k
    have hρlim0 : 0 < min (F.ρ_cl k) (1 / 8) := lt_min (F.ρ_cl_pos k) (by norm_num)
    have hρlim_lt : min (F.ρ_cl k) (1 / 8) < 1 / 4 :=
      lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    obtain ⟨ρ'_top, hρ'_pos, hρ'_le, htw_maps, htw_inv, htw_inj⟩ :=
      topTwistDiffeo_inv_on_thickening W.m hρlim0 hρlim_lt
    let r_e : ℝ := min (r_cap k) (min (F.ρ_c k / 8)
      (min (F.D.stripMargin k true / 4) (min (F.D.stripMargin k false / 4)
        (min (ρ'_top / 2) (min (W.r_top / 2) (1 / 4))))))
    have hr_e0 : 0 < r_e :=
      lt_min (hr_cap k) (lt_min (by linarith [F.ρ_c_pos k])
        (lt_min (by linarith [F.D.stripMargin_pos k true])
          (lt_min (by linarith [F.D.stripMargin_pos k false])
            (lt_min (by positivity) (lt_min (by linarith [W.hrtop_pos]) (by norm_num))))))
    have hr_cap_le : r_e ≤ r_cap k := min_le_left _ _
    have hr_ρc : r_e < F.ρ_c k / 4 := by
      have hle : r_e ≤ F.ρ_c k / 8 := (min_le_right _ _).trans (min_le_left _ _)
      linarith [F.ρ_c_pos k]
    have hr_margin : ∀ side : Bool, r_e < F.D.stripMargin k side / 2 := fun side => by
      cases side
      · have hle : r_e ≤ F.D.stripMargin k false / 4 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
        linarith [F.D.stripMargin_pos k false]
      · have hle : r_e ≤ F.D.stripMargin k true / 4 :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith [F.D.stripMargin_pos k true]
    have hr_ρ' : r_e ≤ ρ'_top := by
      have hle : r_e ≤ ρ'_top / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _))))
      linarith
    have hr_top : r_e ≤ W.r_top := by
      have hle : r_e ≤ W.r_top / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      linarith [W.hrtop_pos]
    have hr_e4 : r_e ≤ 1 / 4 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
    have hρ'_lt4 : ρ'_top < 1 / 4 := lt_of_le_of_lt (hρ'_le.trans (min_le_right _ _)) (by norm_num)
    let collarExt : Euc4 → M := fun z => Φ (topTwistDiffeo W.m (close2CollarEmbed r_e z))
    have hce_th : Set.MapsTo (close2CollarEmbed r_e) close2CollarDomain
        (Metric.thickening ρ'_top parabLensBdry4D) := fun z hz =>
      Metric.thickening_mono hr_ρ' _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz)
    have htw_sub_cl : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
        (Metric.thickening (F.ρ_cl k) parabLensBdry4D) := fun y hy =>
      Metric.thickening_mono (min_le_left _ _) _ (htw_maps ⟨y, hy, rfl⟩)
    have htw_sub_ρc : Set.MapsTo (topTwistDiffeo W.m) (Metric.thickening ρ'_top parabLensBdry4D)
        (Metric.thickening (F.ρ_c k) parabLensBdry4D) := fun y hy =>
      Metric.thickening_mono (F.ρ_cl_le k) _ (htw_sub_cl hy)
    have hΦtw_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ topTwistDiffeo W.m)
        (Metric.thickening ρ'_top parabLensBdry4D) :=
      (F.Φ_smooth k).comp (topTwistDiffeo_contDiffOn W.m hρ'_lt4).contMDiffOn htw_sub_ρc
    have hce_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ collarExt close2CollarDomain :=
      hΦtw_sm.comp (contDiff_close2CollarEmbed hr_e0 hr_e4).contMDiff.contMDiffOn hce_th
    have hΦtw_bij : ∀ y ∈ Metric.thickening ρ'_top parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 ((Φ ∘ topTwistDiffeo W.m) y) ∘
          (Φ ∘ topTwistDiffeo W.m)) y) := fun y hy =>
      swarmW04H_thinF_bij_comp_euc4 Metric.isOpen_thickening Metric.isOpen_thickening
        (F.Φ_smooth k) (topTwistDiffeo_contDiffOn W.m hρ'_lt4) htw_sub_ρc (F.Φ_bij k)
        (fun w hw => topTwistDiffeo_bijective_fderiv W.m hρ'_lt4 hw) hy
    have hce_bij : ∀ z ∈ close2CollarDomain,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt z) ∘ collarExt) z) := fun z hz =>
      swarmW04H_thinF_bij_comp_euc4 isOpen_close2CollarDomain Metric.isOpen_thickening
        hΦtw_sm (contDiff_close2CollarEmbed hr_e0 hr_e4).contDiffOn hce_th hΦtw_bij
        (fun w _ => bijective_fderiv_close2CollarEmbed hr_e0 hr_e4 w) hz
    have hce_inj : Set.InjOn collarExt close2CollarDomain := fun z₁ hz₁ z₂ hz₂ hEq =>
      injective_close2CollarEmbed hr_e0 hr_e4
        (htw_inj (hce_th hz₁) (hce_th hz₂)
          (F.Φ_inj k (htw_sub_ρc (hce_th hz₁)) (htw_sub_ρc (hce_th hz₂)) hEq))
    have hce_sub_N : collarExt '' close2CollarDomain ⊆ interior (F.N k) := by
      rintro _ ⟨z, hz, rfl⟩
      exact F.Φ_sub k ⟨topTwistDiffeo W.m (close2CollarEmbed r_e z), htw_sub_ρc (hce_th hz), rfl⟩
    have hce_eq_W : ∀ z ∈ close2CollarDomain, collarExt z = W.Ψ_W (close2CollarEmbed r_e z) :=
      fun z hz =>
        (W.eq_topTwist_near_bdry (close2CollarEmbed r_e z)
          (Metric.thickening_mono hr_top _ (close2CollarEmbed_mem_thickening hr_e0 hr_e4 hz))).symm
    have hce_obs_iff : ∀ z ∈ close2CollarDomain,
        collarExt z ∈ stage3WhitneyObstacle P A.F ↔
          close2CollarEmbed r_e z ∈ Set.range parabSheetF ∪ Set.range parabSheetG := fun z hz => by
      change Φ (topTwistDiffeo W.m (close2CollarEmbed r_e z)) ∈ stage3WhitneyObstacle P A.F ↔ _
      rw [F.clean_sheets k _ (htw_sub_cl (hce_th hz)),
        swarmW04G_topTwistDiffeo_mem_sheets_iff W.m (htw_inv _ (hce_th hz))]
    have hAtt_sub_dom : ∀ p : attachingRegion,
        handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2) ∈ close2CollarDomain := fun p => by
      refine ⟨?_, ?_, ?_⟩
      · rw [euc4ToEuc2Prod_handleToEuc4]
        change 3 / 16 < ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num
      · rw [euc4ToEuc2Prod_handleToEuc4]
        change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ < 5 / 4
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num
      · rw [euc4ToEuc2Prod_handleToEuc4]; linarith [norm_le_one_of_closedD2 p.1.2]
    have hAtt_full_sub_dom : ∀ p : attachingRegion, handleToEuc4 p.1 ∈ close2CollarDomain := fun p =>
      outerCollarAnnulus_mem_close2CollarDomain ⟨p.1, by
        change (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖; rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩
    let b_W : FramedDiskBoundary M (stage3WhitneyObstacle P A.F) := {
      map := fun p => collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion =>
            collarExt (handleToEuc4 (⟨(1 / 2 : ℝ) • (p.1.1 : Euc 2), by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
                mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2))) := by
          refine hce_sm.continuousOn.comp_continuous ?_ hAtt_sub_dom
          have h1 : Continuous (fun p : attachingRegion => (1 / 2 : ℝ) • (p.1.1 : Euc 2)) :=
            (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul (1 / 2 : ℝ)
          have h2 : Continuous (fun p : attachingRegion => (p.1.2 : Euc 2)) :=
            continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
          exact continuous_euc2ProdToEuc4.comp (h1.prodMk h2)
        refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
        have h1 := hce_inj (hAtt_sub_dom p₁) (hAtt_sub_dom p₂) hEq
        have h2 := isEmbedding_handleToEuc4.injective h1
        apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext
          have hu : (1 / 2 : ℝ) • (p₁.1.1 : Euc 2) = (1 / 2 : ℝ) • (p₂.1.1 : Euc 2) :=
            congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h2
          exact smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hu
        · exact (Prod.mk.inj h2).2
      disjoint_obstacle := by
        rw [Set.disjoint_left]
        rintro _ ⟨p, rfl⟩ hmem
        rw [hce_obs_iff _ (hAtt_sub_dom p)] at hmem
        refine close2CollarEmbed_inner_disj_sheets hr_e0 hr_e4 ?_ hmem
        rw [euc4ToEuc2Prod_handleToEuc4]
        change ‖(1 / 2 : ℝ) • (p.1.1 : Euc 2)‖ ≤ 1 / 2
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num
    }
    let b_W_K : FramedDiskBoundary M K := {
      map := fun p => collarExt (handleToEuc4 p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => collarExt (handleToEuc4 p.1)) :=
          hce_sm.continuousOn.comp_continuous
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val) hAtt_full_sub_dom
        refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
        exact Subtype.ext (isEmbedding_handleToEuc4.injective
          (hce_inj (hAtt_full_sub_dom p₁) (hAtt_full_sub_dom p₂) hEq))
      disjoint_obstacle :=
        ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
          (by rintro _ ⟨p, rfl⟩; exact interior_subset (hce_sub_N ⟨_, hAtt_full_sub_dom p, rfl⟩))
    }
    obtain ⟨e_col, _, _, he_col_tgt, he_col_symm, _⟩ :=
      openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain hce_sm hce_inj hce_bij
    let outerCollar : OuterWhitneyCollar4D b_W b_W_K := {
      hK_sub := Set.subset_union_left.trans Set.subset_union_left
      collarMap := fun p => collarExt (handleToEuc4 p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) :=
          hce_sm.continuousOn.comp_continuous
            (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)
            outerCollarAnnulus_mem_close2CollarDomain
        refine (hcont.isClosedEmbedding fun p₁ p₂ hEq => ?_).isEmbedding
        exact Subtype.ext (isEmbedding_handleToEuc4.injective
          (hce_inj (outerCollarAnnulus_mem_close2CollarDomain p₁)
            (outerCollarAnnulus_mem_close2CollarDomain p₂) hEq))
      isOpen_collarInt := by
        let U_int : Set Euc4 :=
          {x : Euc4 | 1 / 4 < ‖(euc4ToEuc2Prod x).1‖ ∧ ‖(euc4ToEuc2Prod x).1‖ < 1 ∧
            ‖(euc4ToEuc2Prod x).2‖ < 1}
        have hU_open : IsOpen U_int :=
          (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
            ((isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const).inter
              (isOpen_lt (continuous_snd.comp continuous_euc4ToEuc2Prod).norm continuous_const))
        have hU_sub : U_int ⊆ close2CollarDomain := fun x ⟨h1, h2, h3⟩ =>
          ⟨by linarith only [h1], by linarith only [h2], by linarith only [h3]⟩
        have hImg_eq : (fun p : outerCollarAnnulus => collarExt (handleToEuc4 p.1)) ''
            {p : outerCollarAnnulus | (1 / 4 : ℝ) < ‖(p.1.1 : Euc 2)‖ ∧
              ‖(p.1.1 : Euc 2)‖ < 1 ∧ ‖(p.1.2 : Euc 2)‖ < 1} = e_col.symm '' U_int := by
          ext y; constructor
          · rintro ⟨p, ⟨h1, h2, h3⟩, rfl⟩
            have hp_mem : handleToEuc4 p.1 ∈ U_int := by
              change 1 / 4 < _ ∧ _ ∧ _
              rw [euc4ToEuc2Prod_handleToEuc4]
              exact ⟨h1, h2, h3⟩
            exact ⟨handleToEuc4 p.1, hp_mem, he_col_symm _ (hU_sub hp_mem)⟩
          · rintro ⟨x, hx, rfl⟩
            let p : outerCollarAnnulus :=
              ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr hx.2.1.le⟩,
                ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr hx.2.2.le⟩), hx.1.le⟩
            have hpx : handleToEuc4 p.1 = x := euc2ProdToEuc4_euc4ToEuc2Prod x
            refine ⟨p, ⟨hx.1, hx.2.1, hx.2.2⟩, ?_⟩
            dsimp only
            rw [hpx, he_col_symm x (hU_sub hx)]
        rw [hImg_eq]
        have hU_tgt : U_int ⊆ e_col.target := by rw [he_col_tgt]; exact hU_sub
        exact (e_col.symm.isOpen_image_iff_of_subset_source (by simpa using hU_tgt)).mpr hU_open
      seam_eq := fun _ => rfl
      outer_eq := fun _ => rfl
      disjoint_K :=
        ((F.N_avoid k).mono_right (Set.subset_union_left.trans Set.subset_union_left)).mono_left
          (by rintro _ ⟨p, rfl⟩
              exact interior_subset (hce_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩))
    }
    have hPair_col : ∀ s : Bool,
        (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint s) ∈
          outerCollar.collarMap '' outerCollarClosedHalf := by
      intro s
      let pt : Euc4 := if s then fingerPosPt else fingerNegPt
      have hpt_dom : pt ∈ twistedWhitneyCollarDomain := by
        cases s
        · exact twistedWhitneyModel_doublePoints.2
        · exact twistedWhitneyModel_doublePoints.1
      let h := Outer.euc4ToHandleInterior (twistedWhitneyModel.symm pt)
      have h12 : (1 / 2 : ℝ) < ‖(h.1 : Euc 2)‖ := swarmW04H_thinF_twisted_outer_gt_half hpt_dom
      let p : outerCollarAnnulus := ⟨h, by change (1 / 4 : ℝ) ≤ ‖(h.1 : Euc 2)‖; linarith only [h12]⟩
      refine ⟨p, h12.le, ?_⟩
      change Φ (topTwistDiffeo W.m (close2CollarEmbed r_e (handleToEuc4 h))) = _
      have hdp : close2CollarEmbed r_e (handleToEuc4 h) = mkEuc4 0 (if s then 1 else -1) 0 0 := by
        cases s
        · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).2
        · exact (close2CollarEmbed_doublePoints hr_e0 hr_e4).1
      rw [hdp, topTwistDiffeo_eq_self_of_abs_ge W.m (by cases s <;> norm_num)]
      let sval : ℝ := if s then 1 else -1
      have hpt : mkEuc4 0 sval 0 0 = parabSheetF (WithLp.toLp 2 ![sval, 0]) := by
        ext i; fin_cases i <;> cases s <;> simp [sval, parabSheetF]
      dsimp only [Φ]
      rw [hpt, F.Φ_F k sval 0 (by cases s <;> norm_num [sval] <;> linarith [F.ρ_c_pos k])
        (by rw [abs_zero]; linarith [F.ρ_c_pos k])]
      have hbase_eq : F.D.firstStripBase k (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
          ((F.D.pair k).firstPoint s : Euc 2) := by
        change F.D.stripMap k true (stage3ArcAffine (F.D.stripY k true) false
          (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)]))) = _
        have harg2 : stage3ArcAffine (F.D.stripY k true) false
            (flipEuc2 (F.orient k) (WithLp.toLp 2 ![sval, (0 : ℝ)])) =
            WithLp.toLp 2 ![(if s then 1 / 4 else -(1 / 4) : ℝ), F.D.stripY k true] := by
          cases F.orient k <;> cases s <;> ext j <;> fin_cases j <;>
            simp [sval, stage3ArcAffine, flipEuc2] <;> norm_num
        rw [harg2]
        cases s
        · exact F.D.stripLo k true
        · exact F.D.stripHi k true
      have hz : (WithLp.toLp 2 ![sval, (0 : ℝ), 0, 0] : Euc4) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![sval, (0 : ℝ)], 0) := by
        ext j; fin_cases j <;> rfl
      unfold Stage3DiscWhitneyArcs_A4.orientedFirstStripMap Stage3DiscWhitneyArcs_A4.firstStripMap
        stage3StripBaseLift
      rw [hz]
      simp only [Function.comp_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have harg : euc2ProdToEuc4 (F.D.firstStripBase k (flipEuc2 (F.orient k)
          (WithLp.toLp 2 ![sval, (0 : ℝ)])), 0) =
          handleToEuc4 ((F.D.pair k).firstPoint s, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        rw [hbase_eq]; rfl
      rw [harg]
      exact (A.F (F.D.pair k).firstDisc).extMap_eq _
    exact ⟨r_e, collarExt, b_W, b_W_K, outerCollar, hr_e0, hr_cap_le, hr_e4, hr_ρc, hr_margin,
      hr_top, fun _ => rfl, hce_eq_W, hce_sm, hce_bij, hce_inj, hce_sub_N, hce_obs_iff,
      fun _ => rfl, hPair_col⟩
  choose r_e collarExt b_W b_W_K outerCollar hr0 hrcap hr4 hrρ hrm hrtop hdef heqW hsm hbij hinj
    hsubN hobs heq hpair using hpair_build
  exact ⟨r_e, collarExt, b_W, b_W_K, outerCollar,
    hr0, hr4, hrρ, hrm, hdef, hsm, hbij, hinj, hsubN, hobs, heq, hpair,
    hrcap, hrtop, heqW,
    swarmW04H_thinF_exists_reframedFamily
      (SwarmW04HCollarData.ofWholeFamily F r_e collarExt b_W b_W_K outerCollar
        hr0 hr4 hrρ hrm hdef hsm hbij hinj hsubN hobs heq hpair)⟩

end DirectWholeFamilyAdapter

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04H_thinF_boostRadialThinProfile_mono
#print axioms Poincare4DModern.Core.swarmW04H_thinF_boostTubeRadius_mono
#print axioms Poincare4DModern.Core.swarmW04H_thinF_exists_reframedFamily
#print axioms Poincare4DModern.Core.swarmW04H_thinF_charts_and_pushTubes
#print axioms Poincare4DModern.Core.swarmW04H_thinF_buildStage3
#print axioms Poincare4DModern.Core.swarmW04H_thinF_buildStage3_charts_and_pushTubes
#print axioms Poincare4DModern.Core.swarmW04H_thinF_exists_stage3_of_collar
#print axioms Poincare4DModern.Core.swarmW04H_thinF_exists_collarData_of_wholeFamily
