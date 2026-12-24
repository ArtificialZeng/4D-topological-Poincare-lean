import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16_Close2_03B_StripPolarPatches4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PipingAndGluedMatch4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Close2 Module 03C: Step-2 Radial Thinning, Pushout Tubes & Twisted-Model Outer-Collar Match

Given `fam : Close2CollarCornerFamily A` (`Close2_02`) and its polar-reframed Casson family
`pol : Close2PolarReframedFamily fam` (`Close2_03B`), this file performs Step-2 radial thinning:

  `A_final := pol.A_polar.reframeFramings (fun i => normalThinMap4D (boostRadialThinProfile (c i) (δ_bdy i))) ...`

and proves UNCONDITIONALLY (with ZERO `sorry`, strictly standard axioms, default `maxHeartbeats`):
1. `boostRadialThinProfile_mono` / `boostTubeRadius_mono`: monotonicity of the radial thinning profile
   and tube radius in both `c` and `δ_bdy` on `OpenD2`.
2. `exists_close2ReframedFamily`: existence of `R : Close2ReframedFamily fam` with `A_final`,
   `movingDisc k := (fam.D.pair k).secondDisc`, open `movingPatch k`, injective `moving_inj`,
   and all pushout-tube and outer-collar clearance invariants.
3. `close2_pushoutTubes_and_outerCollarMatch`: for ANY `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)`
   matching `R.A_final.F`, `(fam.item ·).outerCollar`, `R.movingDisc`, and `R.movingPatch` (up to
   an index equivalence `e : S.κ ≃ fam.D.κ`), delivers BOTH:
   - `Nonempty S.Stage3FramingPushoutTubes`
   - `S.OuterCollarMatchesTwistedModel`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Monotonicity of Radial Thinning & Openness of Twisted Collar Domain -/

section MonotonicityAndTwistedOpen

/-- Handle-coordinate embedding of `twistedWhitneyModel.symm` into `Euc4`. -/
def close2TwH (x : Euc4) : Euc4 :=
  handleToEuc4 (Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x))

lemma close2_twisted_outer_gt_half {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain) :
    1 / 2 < ‖(Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x)).1.1‖ := by
  have hx2 : 1 < ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖ := hx.2
  change 1 / 2 < ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖)⁻¹ •
    (Outer.euc4HomeoEuc2ProdEuc2 (twistedWhitneyModel.symm x)).1‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul]
  exact (lt_div_iff₀ (by positivity)).2 (by linarith)

lemma close2TwH_mem_outerCollarBox {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain) :
    close2TwH x ∈ close2OuterCollarBox := by
  have hgt := close2_twisted_outer_gt_half hx
  unfold close2TwH
  refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
  · linarith only [hgt]
  · exact norm_le_one_of_closedD2 _
  · exact norm_le_one_of_closedD2 _

lemma close2TwH_mem_collarDomain {x : Euc4} (hx : x ∈ twistedWhitneyCollarDomain) :
    close2TwH x ∈ close2CollarDomain := by
  have hbox := close2TwH_mem_outerCollarBox hx
  exact ⟨by linarith only [hbox.1], by linarith only [hbox.2.1], by linarith only [hbox.2.2]⟩

lemma isOpenEmbedding_close2TwH : IsOpenEmbedding close2TwH := by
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
            exact ⟨⟨(⟨u, Metric.ball_subset_closedBall hu⟩, ⟨v, Metric.ball_subset_closedBall hv⟩), ⟨hu, hv⟩⟩, rfl⟩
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
          div_lt_one (by positivity)]; linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 z).1]
      have h2 : ‖(Outer.euc4ToHandleInterior z).2.1‖ < 1 := by
        change ‖(1 + ‖(Outer.euc4HomeoEuc2ProdEuc2 z).2‖)⁻¹ • (Outer.euc4HomeoEuc2ProdEuc2 z).2‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity)), ← div_eq_inv_mul,
          div_lt_one (by positivity)]; linarith [norm_nonneg (Outer.euc4HomeoEuc2ProdEuc2 z).2]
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

lemma isOpen_close2TwH_collarDomain : IsOpen (close2TwH '' twistedWhitneyCollarDomain) := by
  have hdom_open : IsOpen twistedWhitneyCollarDomain :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const
      (continuous_fst.comp (Outer.euc4HomeoEuc2ProdEuc2.continuous.comp twistedWhitneyModel.symm.continuous)).norm)
  exact isOpenEmbedding_close2TwH.isOpenMap _ hdom_open

/-- `boostRadialThinProfile c δ u` is monotone increasing in BOTH `c` and `δ` for `‖u‖ < 1`. -/
lemma boostRadialThinProfile_mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : Euc 2}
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
lemma boostTubeRadius_mono {c₁ c₂ δ₁ δ₂ : ℝ} {u : Euc 2}
    (hc12 : c₁ ≤ c₂) (hc2_le1 : c₂ ≤ 1) (hδ1_pos : 0 < δ₁) (hδ12 : δ₁ ≤ δ₂) (hu : ‖u‖ < 1) :
    boostTubeRadius c₁ δ₁ u ≤ boostTubeRadius c₂ δ₂ u := by
  have hρ := boostRadialThinProfile_mono hc12 hc2_le1 hδ1_pos hδ12 hu
  unfold boostTubeRadius
  exact min_le_min (by linarith only [hρ]) (by linarith only [hρ])

end MonotonicityAndTwistedOpen

/-! ## Section 2: Step-2 Reframed Family `A_final` & Unconditional Pushout/Twisted-Model Theorem -/

section Step2Reframing

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- The closed set of core preimages on disc `i` hitting ANY outer collar. -/
def close2CollarPreimageBase (fam : Close2CollarCornerFamily A) (i : ι) : Set (Euc 2) :=
  {u : Euc 2 | ∃ (hu : u ∈ ClosedD2) (k : fam.D.κ),
    (A.F i).core ⟨u, hu⟩ ∈ Set.range (fam.item k).outerCollar.collarMap}

/-- Double-point exact collar image: `collarExt (close2TwH (fingerPos/Neg)) = core (firstPoint sb)`. -/
lemma close2_collarExt_doublePoint (fam : Close2CollarCornerFamily A) (k : fam.D.κ) (sb : Bool) :
    (fam.item k).collarExt (close2TwH (if sb then fingerPosPt else fingerNegPt)) =
      (A.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint sb) := by
  have hr_pos := (fam.item k).hr_e_pos
  have hr_le := (fam.item k).hr_e_le
  rw [(fam.item k).collarExt_def]
  have hce_dp : close2CollarEmbed (fam.item k).r_e (close2TwH (if sb then fingerPosPt else fingerNegPt)) =
      mkEuc4 0 (if sb then 1 else -1) 0 0 := by
    cases sb
    · exact (close2CollarEmbed_doublePoints hr_pos hr_le).2
    · exact (close2CollarEmbed_doublePoints hr_pos hr_le).1
  rw [hce_dp, topTwistDiffeo_eq_self_of_abs_ge (fam.W k).m (by cases sb <;> norm_num)]
  have hEq := close2_strip_sheet_eq fam k true (w := mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0)
    (by cases sb <;> norm_num <;> linarith [(fam.hρ k).1])
    (by simp; linarith [(fam.hρ k).1])
  simp only [↓reduceIte] at hEq
  have harg : parabSheetF (WithLp.toLp 2 ![4 * (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0,
      if fam.b k then -(mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1
      else (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1]) =
      mkEuc4 0 (if sb then 1 else -1) 0 0 := by
    cases sb <;> cases fam.b k <;> ext j <;> fin_cases j <;> simp [parabSheetF, mkEuc4, mkEuc2]
  rw [← harg, hEq]
  have hbase : close2StripDiffeo fam k true (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) =
      ((fam.D.pair k).firstPoint sb : Euc 2) := by
    rw [close2StripDiffeo_apply]
    have h2 : mkEuc2 ((mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 0)
          (fam.D.stripY k true + (mkEuc2 (if sb then 1 / 4 else -(1 / 4)) 0) 1) =
        WithLp.toLp 2 ![(if sb then 1 / 4 else -(1 / 4) : ℝ), fam.D.stripY k true] := by
      ext j; fin_cases j <;> simp [mkEuc2]
    rw [h2]; cases sb; exact fam.D.stripLo k true; exact fam.D.stripHi k true
  rw [hbase]
  exact (A.F (fam.D.pair k).firstDisc).extMap_eq ((fam.D.pair k).firstPoint sb, ⟨0, mem_closedBall_self zero_le_one⟩)

/-- `(fam.item k).collarExt '' (close2TwH '' twistedWhitneyCollarDomain)` is OPEN in `M`
and contained in `Set.range (fam.item k).outerCollar.collarMap`. -/
lemma close2_isOpen_twistedCollarImg (fam : Close2CollarCornerFamily A) (k : fam.D.κ) :
    IsOpen ((fam.item k).collarExt '' (close2TwH '' twistedWhitneyCollarDomain)) ∧
    (fam.item k).collarExt '' (close2TwH '' twistedWhitneyCollarDomain) ⊆
      Set.range (fam.item k).outerCollar.collarMap := by
  have hsub_dom : close2TwH '' twistedWhitneyCollarDomain ⊆ close2CollarDomain := by
    rintro _ ⟨x, hx, rfl⟩; exact close2TwH_mem_collarDomain hx
  obtain ⟨e, _, he_src, he_tgt, he_symm, he_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv isOpen_close2CollarDomain
      (fam.item k).collarExt_smooth (fam.item k).collarExt_injOn (fam.item k).collarExt_regular
  refine ⟨?_, ?_⟩
  · have hEq : (fam.item k).collarExt '' (close2TwH '' twistedWhitneyCollarDomain) =
        e.source ∩ e ⁻¹' (close2TwH '' twistedWhitneyCollarDomain) := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨he_src.symm ▸ ⟨z, hsub_dom hz, rfl⟩, by rw [Set.mem_preimage, he_apply z (hsub_dom hz)]; exact hz⟩
      · rintro ⟨hy_src, hy_pre⟩
        refine ⟨e y, hy_pre, ?_⟩
        have hey_dom : e y ∈ close2CollarDomain := by rw [← he_tgt]; exact e.map_source hy_src
        rw [← he_symm (e y) hey_dom, e.left_inv hy_src]
    rw [hEq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source isOpen_close2TwH_collarDomain
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have hgt := close2_twisted_outer_gt_half hx
    let p : outerCollarAnnulus :=
      ⟨Outer.euc4ToHandleInterior (twistedWhitneyModel.symm x),
        (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2).trans hgt.le⟩
    exact ⟨p, ((fam.item k).collarExt_eq p).symm⟩

/-- The union of all outer collars is CLOSED in `M`. -/
lemma close2_isClosed_iUnion_outerCollar (fam : Close2CollarCornerFamily A) :
    IsClosed (⋃ k : fam.D.κ, Set.range (fam.item k).outerCollar.collarMap) := by
  refine fam.outerCollar_lf.isClosed_iUnion fun k => ?_
  have hAnn_cpt : IsCompact (Set.univ : Set outerCollarAnnulus) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace StandardHandle := inferInstance
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_univ
  have hrange : Set.range (fam.item k).outerCollar.collarMap =
      (fam.item k).outerCollar.collarMap '' Set.univ := (Set.image_univ).symm
  rw [hrange]
  exact (hAnn_cpt.image (fam.item k).outerCollar.isEmbedding.continuous).isClosed

/-- `close2CollarPreimageBase fam i` is compact (hence closed) and contained in `OpenD2`. -/
lemma close2_collarPreimageBase_compact_and_open (fam : Close2CollarCornerFamily A) (i : ι) :
    IsCompact (close2CollarPreimageBase fam i) ∧
    IsClosed (close2CollarPreimageBase fam i) ∧
    close2CollarPreimageBase fam i ⊆ OpenD2 := by
  have hU_cl := close2_isClosed_iUnion_outerCollar fam
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K_sub : Set ClosedD2 := (A.F i).core ⁻¹' (⋃ k : fam.D.κ, Set.range (fam.item k).outerCollar.collarMap)
  have hK_sub_cpt : IsCompact K_sub := (hU_cl.preimage (A.F i).core.continuous).isCompact
  have hEq : close2CollarPreimageBase fam i = Subtype.val '' K_sub := by
    ext u; constructor
    · rintro ⟨hu, k, hk⟩; exact ⟨⟨u, hu⟩, mem_iUnion.mpr ⟨k, hk⟩, rfl⟩
    · rintro ⟨⟨u, hu⟩, hk, rfl⟩
      obtain ⟨k, hk'⟩ := mem_iUnion.mp hk
      exact ⟨hu, k, hk'⟩
  have hcpt : IsCompact (close2CollarPreimageBase fam i) := by
    rw [hEq]; exact hK_sub_cpt.image continuous_subtype_val
  refine ⟨hcpt, hcpt.isClosed, ?_⟩
  rintro u ⟨hu, k, hk⟩
  have hle : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
  by_cases h1 : ‖u‖ = 1
  · exfalso
    let p_att : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hcore_bdy : (A.F i).core ⟨u, hu⟩ = (P.boundary i).map p_att := (A.F i).agrees_boundary p_att
    rw [hcore_bdy] at hk
    exact Set.disjoint_left.mp (fam.outerCollar_avoid_bdy k i) hk ⟨p_att, rfl⟩
  · exact mem_ball_zero_iff.mpr (lt_of_le_of_ne hle h1)

/-- Bundled Step-2 reframed Casson disc family `A_final`, with all pushout-tube and
twisted-model outer-collar match invariants proved unconditionally. -/
structure Close2ReframedFamily (fam : Close2CollarCornerFamily A) where
  pol : Close2PolarReframedFamily fam
  A_final : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))
  core_eq : ∀ i, (A_final.F i).core = (A.F i).core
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
    u.1 ∈ OpenD2 \ close2CollarPreimageBase fam i →
    (A_final.F i).framing (u, v) =
      (pol.A_polar.F i).extMap (euc2ProdToEuc4 (u.1, boostRadialThinProfile (c i) (δ_bdy i) u.1 • v.1))
  hΩ_inj : ∀ i, Set.InjOn (pol.A_polar.F i).extMap
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1}
  hΩ_vor : ∀ i, (pol.A_polar.F i).extMap ''
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆ U_vor i
  hΩ_int : ∀ i, (pol.A_polar.F i).extMap ''
    {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i ∧
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆
      (pol.A_polar.F i).framing '' handleInterior
  hΩ_core : ∀ i z,
    (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i →
    ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
    (pol.A_polar.F i).extMap z ∈ (⋃ j, Set.range (pol.A_polar.F j).core) →
    (euc4ToEuc2Prod z).2 = 0
  hK_in_collar : ∀ i (p : StandardHandle), p.1.1 ∈ close2CollarPreimageBase fam i →
    (A_final.F i).framing p ∈ ⋃ k, Set.range (fam.item k).outerCollar.collarMap
  hΩ_avoid_collar : ∀ i z,
    (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i →
    0 < ‖(euc4ToEuc2Prod z).2‖ →
    ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
    (pol.A_polar.F i).extMap z ∉ ⋃ k, Set.range (fam.item k).outerCollar.collarMap
  havoids_inner : ∀ i k, Disjoint (Set.range (A_final.F i).framing)
    ((fam.item k).outerCollar.collarMap '' {p : outerCollarAnnulus | ‖p.1.1.1‖ ≤ 1 / 2})
  movingDisc : fam.D.κ → ι
  movingPatch : fam.D.κ → Set StandardHandle
  movingDisc_def : ∀ k, movingDisc k = (fam.D.pair k).secondDisc
  movingPatch_def : ∀ k, movingPatch k =
    {p : StandardHandle | p.1.1 ∈ interior (pol.patch k false).C_disc ∧
      (A_final.F (movingDisc k)).framing p ∈
        (fam.item k).collarExt '' (close2TwH '' twistedWhitneyCollarDomain)}
  movingPatch_open : ∀ k, IsOpen (movingPatch k)
  moving_inj : ∀ k, Set.InjOn (A_final.F (movingDisc k)).framing (movingPatch k)
  hloc_collar : ∀ (i : ι) (p : StandardHandle) (k : fam.D.κ),
    (A_final.F i).framing p ∈ Set.range (fam.item k).outerCollar.collarMap →
    ∃ side : Bool, pairArcIndex A fam.D.pair (k, side) = i ∧
      p.1.1 ∈ interior (pol.patch k side).C_disc ∧
      (pol.patch k side).γ_disc p.1.1 ∈ close2OuterCollarBox ∧
      (A_final.F i).framing p = (fam.item k).collarExt
        (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1)
          (mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))))
  hframing_inj_on_C : ∀ (k : fam.D.κ) (side : Bool),
    Set.InjOn (A_final.F (pairArcIndex A fam.D.pair (k, side))).framing
      {p : StandardHandle | p.1.1 ∈ (pol.patch k side).C_disc}
  δ_tw : ℝ
  hδ_tw_pos : 0 < δ_tw
  hδ_tw_F : ∀ x ∈ twistedWhitneyCollarDomain,
    (∃ y ∈ close2SheetF, dist (close2TwH x) y < δ_tw) → x ∈ thickModelSheetB
  hδ_tw_G : ∀ x ∈ twistedWhitneyCollarDomain,
    (∃ y ∈ close2SheetG, dist (close2TwH x) y < δ_tw) → x ∈ thickModelSheetA'
  h_tw_bound : ∀ i, 170 * (pol.c_0 i * c i) < δ_tw
  U_dp : Set Euc4
  δ_sep : ℝ
  hδ_sep_pos : 0 < δ_sep
  hUdp_sub : U_dp ⊆ close2TwH '' twistedWhitneyCollarDomain
  hUdp_sep : ∀ x ∈ close2SheetF, ∀ y ∈ close2SheetG,
    ‖(euc4ToEuc2Prod x).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod x).2‖ ≤ 9 / 8 →
    ‖(euc4ToEuc2Prod y).1‖ ≤ 9 / 8 → ‖(euc4ToEuc2Prod y).2‖ ≤ 9 / 8 →
    dist x y < δ_sep → Metric.ball x δ_sep ⊆ U_dp
  h_sep_bound : ∀ i, 170 * (pol.c_0 i * c i) < δ_sep / 2

/-- Helper: Voronoi open neighborhoods `U_vor` and Step-2 tube parameters `(δ₁, c₁)` and `(δ₂, c₂)`
from `exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost` and two calls to
`exists_boundary_collar_tube_params_Boost`. -/
private lemma close2_exists_voronoi_and_tube_params
    (fam : Close2CollarCornerFamily A) (pol : Close2PolarReframedFamily fam) :
    ∃ (U_vor : ι → Set M) (δ₁ c₁ δ₂ c₂ : ι → ℝ),
      Pairwise (Disjoint on U_vor) ∧
      (∀ i, 0 < δ₁ i ∧ δ₁ i < 1 / 4 ∧ 0 < c₁ i ∧ c₁ i ≤ 1 / 4) ∧
      (∀ i, 0 < δ₂ i ∧ δ₂ i < 1 / 4 ∧ 0 < c₂ i ∧ c₂ i ≤ 1 / 4) ∧
      (∀ i {c : ℝ}, 0 < c → c ≤ c₁ i →
        let Ω₁ : Set Euc4 := {z : Euc4 |
          (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₁ i) (euc4ToEuc2Prod z).1}
        Set.InjOn (pol.A_polar.F i).extMap Ω₁ ∧
        (pol.A_polar.F i).extMap '' Ω₁ ⊆ U_vor i ∧
        (pol.A_polar.F i).extMap '' Ω₁ ⊆ (pol.A_polar.F i).framing '' handleInterior ∧
        (∀ z ∈ Ω₁, (pol.A_polar.F i).extMap z ∈ (⋃ j, Set.range (pol.A_polar.F j).core) →
          (euc4ToEuc2Prod z).2 = 0)) ∧
      (∀ i {c : ℝ}, 0 < c → c ≤ c₂ i →
        let Ω₂ : Set Euc4 := {z : Euc4 |
          (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧
          (∀ (k : fam.D.κ) (side : Bool), pairArcIndex A fam.D.pair (k, side) = i →
            (euc4ToEuc2Prod z).1 ∉ interior (pol.patch k side).C_disc) ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₂ i) (euc4ToEuc2Prod z).1}
        (pol.A_polar.F i).extMap '' Ω₂ ⊆ (⋃ l : fam.D.κ, Set.range (fam.item l).outerCollar.collarMap)ᶜ) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let V_dp (k : fam.D.κ) : Set M := (fam.item k).collarExt '' (close2TwH '' twistedWhitneyCollarDomain)
  have hVdp_open (k : fam.D.κ) : IsOpen (V_dp k) := (close2_isOpen_twistedCollarImg fam k).1
  have hVdp_sub (k : fam.D.κ) : V_dp k ⊆ Set.range (fam.item k).outerCollar.collarMap :=
    (close2_isOpen_twistedCollarImg fam k).2
  let V_all : Set M := ⋃ k : fam.D.κ, V_dp k
  have hVall_open : IsOpen V_all := isOpen_iUnion hVdp_open
  let C_keep (i : ι) : Set ClosedD2 := {u : ClosedD2 | (pol.A_polar.F i).core u ∉ V_all}
  have hCkeep_cpt (i : ι) : IsCompact (C_keep i) :=
    (hVall_open.isClosed_compl.preimage (pol.A_polar.F i).core.continuous).isCompact
  have hCkeep_bdy (i : ι) : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → u ∈ C_keep i := fun u hu1 hmem => by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
    let p_att : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    have hEq : (pol.A_polar.F i).core u = (P.boundary i).map p_att := (pol.A_polar.F i).agrees_boundary p_att
    exact Set.disjoint_left.mp (fam.outerCollar_avoid_bdy k i) (hVdp_sub k hk) ⟨p_att, hEq.symm⟩
  have hCkeep_clean (i : ι) : ∀ u ∈ C_keep i, ∀ j (w : ClosedD2), (i, u) ≠ (j, w) →
      (pol.A_polar.F i).core u ≠ (pol.A_polar.F j).core w := fun u hu j w hne hEq => by
    rw [pol.core_eq i, pol.core_eq j] at hEq
    obtain ⟨k, sb, hcas⟩ := fam.D.covers i j u w hne hEq
    have hpt_eq : (A.F i).core u = (A.F (fam.D.pair k).firstDisc).core ((fam.D.pair k).firstPoint sb) := by
      rcases hcas with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hi : (fam.D.pair k).firstDisc = i := (Prod.mk.inj h1).1
        have hu' : (fam.D.pair k).firstPoint sb = u := (Prod.mk.inj h1).2
        subst hi; rw [hu']
      · have hi : (fam.D.pair k).secondDisc = i := (Prod.mk.inj h2).1
        have hu' : (fam.D.pair k).secondPoint sb = u := (Prod.mk.inj h2).2
        subst hi; rw [← hu']; exact ((fam.D.pair k).same_image sb).symm
    have hdp_mem : (pol.A_polar.F i).core u ∈ V_dp k := by
      rw [pol.core_eq i, hpt_eq, ← close2_collarExt_doublePoint fam k sb]
      refine ⟨close2TwH (if sb then fingerPosPt else fingerNegPt),
        ⟨if sb then fingerPosPt else fingerNegPt, ?_, rfl⟩, rfl⟩
      cases sb; exact twistedWhitneyModel_doublePoints.2; exact twistedWhitneyModel_doublePoints.1
    exact hu (mem_iUnion.mpr ⟨k, hdp_mem⟩)
  -- Build Voronoi open neighborhoods `U_vor` around `E i := ((pol.A_polar.F i).core '' C_keep i) ∪ Set.range (P.boundary i).map`:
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
    let p_att : attachingRegion := ⟨(u1, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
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
  -- Call 1: `exists_boundary_collar_tube_params_Boost` on `(C_keep i, U_vor i)`:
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
  -- Call 2: `exists_boundary_collar_tube_params_Boost` on `(C_out i, (⋃ l, Set.range outerCollar l)ᶜ)`:
  let U_out : Set M := (⋃ l : fam.D.κ, Set.range (fam.item l).outerCollar.collarMap)ᶜ
  have hUout_open : IsOpen U_out := (close2_isClosed_iUnion_outerCollar fam).isOpen_compl
  let IntUnion (i : ι) : Set (Euc 2) :=
    ⋃ (k : fam.D.κ) (side : Bool) (_ : pairArcIndex A fam.D.pair (k, side) = i),
      interior (pol.patch k side).C_disc
  have hIntUnion_open (i : ι) : IsOpen (IntUnion i) :=
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_interior
  let C_out (i : ι) : Set ClosedD2 := {u : ClosedD2 | u.1 ∉ IntUnion i}
  have hCout_cpt (i : ι) : IsCompact (C_out i) :=
    ((hIntUnion_open i).isClosed_compl.preimage continuous_subtype_val).isCompact
  have hCout_sub_keep (i : ι) : C_out i ⊆ C_keep i := fun u hu hmem => by
    obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
    have hcol : (A.F i).core u ∈ Set.range (fam.item l).outerCollar.collarMap := by
      rw [← pol.core_eq i]; exact hVdp_sub l hl
    obtain ⟨side, hside, hbox, hcol'⟩ := (close2_core_in_collar_iff fam i u l).mp hcol
    have hint : u.1 ∈ interior (pol.patch l side).C_disc := by
      have hcol'' : (A.F (pairArcIndex A fam.D.pair (l, side))).core u ∈
          Set.range (fam.item l).outerCollar.collarMap := by rwa [hside]
      exact (pol.patch l side).hCol_in_intC u hbox hcol''
    exact hu (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨side, mem_iUnion.mpr ⟨hside, hint⟩⟩⟩)
  have hCout_bdy (i : ι) : ∀ u : ClosedD2, ‖(u : Euc 2)‖ = 1 → u ∈ C_out i := fun u hu1 hmem => by
    obtain ⟨l, h1⟩ := mem_iUnion.mp hmem
    obtain ⟨side, h2⟩ := mem_iUnion.mp h1
    obtain ⟨_, hint⟩ := mem_iUnion.mp h2
    have hopen : u.1 ∈ OpenD2 := close2StripOpenBox_subset_openD2 fam l side
      ((pol.patch l side).hC_sub_box (interior_subset hint))
    exact (mem_ball_zero_iff.mp hopen).ne hu1
  have hCout_clean (i : ι) : ∀ u ∈ C_out i, ∀ j (w : ClosedD2), (i, u) ≠ (j, w) →
      (pol.A_polar.F i).core u ≠ (pol.A_polar.F j).core w := fun u hu =>
    hCkeep_clean i u (hCout_sub_keep i hu)
  have hCout_in_Uout (i : ι) : ((pol.A_polar.F i).core '' C_out i) ∪ Set.range (P.boundary i).map ⊆ U_out := by
    rintro y (⟨u, hu, rfl⟩ | ⟨p, rfl⟩) hmem
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
      rw [pol.core_eq i] at hl
      obtain ⟨side, hside, hbox, hcol'⟩ := (close2_core_in_collar_iff fam i u l).mp hl
      have hint : u.1 ∈ interior (pol.patch l side).C_disc := by
        have hcol'' : (A.F (pairArcIndex A fam.D.pair (l, side))).core u ∈
            Set.range (fam.item l).outerCollar.collarMap := by rwa [hside]
        exact (pol.patch l side).hCol_in_intC u hbox hcol''
      exact hu (mem_iUnion.mpr ⟨l, mem_iUnion.mpr ⟨side, mem_iUnion.mpr ⟨hside, hint⟩⟩⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
      exact Set.disjoint_left.mp (fam.outerCollar_avoid_bdy l i) hl ⟨p, rfl⟩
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
    have hsub : {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₁ i) (euc4ToEuc2Prod z).1} ⊆
        {z : Euc4 | (∃ u ∈ C_keep i, u.1 = (euc4ToEuc2Prod z).1) ∧
          ‖(euc4ToEuc2Prod z).1‖ < 1 ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius c (δ₁ i) (euc4ToEuc2Prod z).1} := by
      intro z hz
      have hu_lt : ‖(euc4ToEuc2Prod z).1‖ < 1 := mem_ball_zero_iff.mp hz.1.1
      let u : ClosedD2 := ⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hu_lt.le⟩
      have hu_keep : u ∈ C_keep i := fun hmem => by
        obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
        have hcol : (A.F i).core u ∈ Set.range (fam.item k).outerCollar.collarMap := by
          rw [← pol.core_eq i]; exact hVdp_sub k hk
        exact hz.1.2 ⟨u.2, k, hcol⟩
      exact ⟨⟨u, hu_keep, rfl⟩, hu_lt, hz.2⟩
    obtain ⟨h1, h2, h3, h4⟩ := hΩ₁_prop i hc1 hc2
    exact ⟨h1.mono hsub, (Set.image_mono hsub).trans h2, (Set.image_mono hsub).trans h3,
      fun z hz => h4 z (hsub hz)⟩
  · intro i c hc1 hc2
    have hsub : {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧
          (∀ (k : fam.D.κ) (side : Bool), pairArcIndex A fam.D.pair (k, side) = i →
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

/-- **Unconditional Existence of Step-2 Reframed Family `Close2ReframedFamily fam`**! -/
theorem exists_close2ReframedFamily (fam : Close2CollarCornerFamily A) :
    Nonempty (Close2ReframedFamily fam) := by
  classical
  obtain ⟨pol⟩ := exists_close2PolarReframedFamily fam
  obtain ⟨U_vor, δ₁, c₁, δ₂, c₂, hU_pw, hδc₁, hδc₂, hΩ₁, hΩ₂⟩ :=
    close2_exists_voronoi_and_tube_params fam pol
  obtain ⟨δ_tw, hδ_tw_pos, hδ_tw_F, hδ_tw_G⟩ := close2_exists_twisted_pullback_margin
  obtain ⟨δ_in, hδ_in_pos, hδ_in_sep⟩ := close2_exists_inner_half_margin
  obtain ⟨U_dp, δ_sep, _, hδ_sep_pos, hUdp_sub, hUdp_sep⟩ := close2_exists_doublePoint_separation_margin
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
  have hc_le4 (i : ι) : c i ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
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
  -- Build Step-2 reframing `A_final`:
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
  have hΨ₂_handle (i : ι) (p : StandardHandle) := normalThinMap4D_maps_handle (hρ_pos i) (hρ_le1 i) p
  have hΨ₂_bij (i : ι) (p : StandardHandle) := bijective_fderiv_normalThinMap4D (hρ_cd i) (hρ_pos i) (handleToEuc4 p)
  let A_final := pol.A_polar.reframeFramings Ψ₂ hΨ₂_cd hΨ₂_core hΨ₂_bdy hΨ₂_handle hΨ₂_bij
  have hcore_eq (i : ι) : (A_final.F i).core = (A.F i).core := by
    rw [← pol.core_eq i]
    exact ContinuousMap.ext fun u =>
      reframeCInfFramedDisc_core (pol.A_polar.F i) (pol.A_polar.F_bij i) (Ψ₂ i)
        (hΨ₂_cd i) (hΨ₂_bdy i) (hΨ₂_handle i) (hΨ₂_bij i) (hΨ₂_core i) u
  have hF'_eval (i : ι) (p : StandardHandle) :
      (A_final.F i).framing p = (pol.A_polar.F i).extMap (euc2ProdToEuc4 (p.1.1, ρ i p.1.1 • p.2.1)) := by
    change (pol.A_polar.F i).extMap (Ψ₂ i (handleToEuc4 p)) = _
    unfold Ψ₂ normalThinMap4D handleToEuc4
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  -- On every strip `C_disc`, `ρ i u = c i`, so `(A_final.F i).framing` evaluates via `close2PolarFrame`!
  have hρ_on_C : ∀ (k : fam.D.κ) (side : Bool) (u : Euc 2),
      u ∈ (pol.patch k side).C_disc → ρ (pairArcIndex A fam.D.pair (k, side)) u = c (pairArcIndex A fam.D.pair (k, side)) := by
    intro k side u hu
    set i := pairArcIndex A fam.D.pair (k, side)
    have hcb : ‖u‖ ≤ 1 - 2 * pol.δ_0 i := mem_closedBall_zero_iff.mp (pol.hC_inside_flat k side hu)
    exact boostRadialThinProfile_eq_c (hδ_pos i) (by linarith only [hcb, hδ_le0 i, pol.hδ0_pos i])
  have hPolar_on_C : ∀ (k : fam.D.κ) (side : Bool) (p : StandardHandle),
      p.1.1 ∈ (pol.patch k side).C_disc →
      let i := pairArcIndex A fam.D.pair (k, side)
      (A_final.F i).framing p = (fam.item k).collarExt
        (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1)
          (mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1))))) := by
    intro k side p hp i
    rw [hF'_eval i p, hρ_on_C k side p.1.1 hp]
    have hv_le : ‖c i • (p.2 : Euc 2)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      have h1 : c i * ‖(p.2 : Euc 2)‖ ≤ c i := mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)
      exact h1.trans (hc_lt1 i).le
    exact pol.extMap_on_C k side p.1.1 (c i • p.2.1) hp hv_le
  have hPolar_w_norm : ∀ (k : fam.D.κ) (side : Bool) (v : Euc 2),
      let i := pairArcIndex A fam.D.pair (k, side)
      ‖mkEuc2 (pol.c_0 i * (v 0)) ((pol.patch k side).σ * (pol.c_0 i * (v 1)))‖ = pol.c_0 i * ‖v‖ := by
    intro k side v i
    have hsq : ‖mkEuc2 (pol.c_0 i * v 0) ((pol.patch k side).σ * (pol.c_0 i * v 1))‖ ^ 2 = (pol.c_0 i * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [mkEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      rcases (pol.patch k side).hσ with h | h <;> (rw [h]; ring)
    nlinarith only [hsq, norm_nonneg (mkEuc2 (pol.c_0 i * v 0) ((pol.patch k side).σ * (pol.c_0 i * v 1))),
      mul_nonneg (pol.hc0_pos i).le (norm_nonneg v)]
  have hframing_inj_on_C : ∀ (k : fam.D.κ) (side : Bool),
      Set.InjOn (A_final.F (pairArcIndex A fam.D.pair (k, side))).framing
        {p : StandardHandle | p.1.1 ∈ (pol.patch k side).C_disc} := by
    intro k side p₁ hp₁ p₂ hp₂ hEq
    set i := pairArcIndex A fam.D.pair (k, side)
    rw [hF'_eval i p₁, hF'_eval i p₂, hρ_on_C k side p₁.1.1 hp₁, hρ_on_C k side p₂.1.1 hp₂] at hEq
    have hm : ∀ p : StandardHandle, p.1.1 ∈ (pol.patch k side).C_disc →
        euc2ProdToEuc4 (p.1.1, c i • p.2.1) ∈
          {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ (pol.patch k side).C_disc ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun p hp => by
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
  -- Verify `hΩ_inj`, `hΩ_vor`, `hΩ_int`, `hΩ_core` by monotonicity `δ_bdy i ≤ δ₁ i`:
  have hΩ_sub1 (i : ι) :
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1} ⊆
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i ∧
        ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ₁ i) (euc4ToEuc2Prod z).1} := fun z hz =>
    ⟨hz.1, hz.2.trans_le (boostTubeRadius_mono le_rfl (hc_lt1 i).le (hδ_pos i) (hδ_le1 i) (mem_ball_zero_iff.mp hz.1.1))⟩
  have hΩ₁_inst (i : ι) := hΩ₁ i (hc_pos i) (hc_le1 i)
  -- Verify `hΩ_avoid_collar` for ALL `z` over `OpenD2 \ close2CollarPreimageBase fam i` (even when `‖v‖ = 0`!):
  have hΩ_avoid_all : ∀ i (z : Euc4),
      (euc4ToEuc2Prod z).1 ∈ OpenD2 \ close2CollarPreimageBase fam i →
      ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ_bdy i) (euc4ToEuc2Prod z).1 →
      (pol.A_polar.F i).extMap z ∉ ⋃ l : fam.D.κ, Set.range (fam.item l).outerCollar.collarMap := by
    intro i z hz_base hz_v
    set u := (euc4ToEuc2Prod z).1
    set v := (euc4ToEuc2Prod z).2
    by_cases h_in : ∃ (k : fam.D.κ) (side : Bool), pairArcIndex A fam.D.pair (k, side) = i ∧
        u ∈ interior (pol.patch k side).C_disc
    · rcases h_in with ⟨k, side, hidx, hint⟩
      have huC : u ∈ (pol.patch k side).C_disc := interior_subset hint
      have hcb : ‖u‖ ≤ 1 - 2 * pol.δ_0 i := by
        rw [← hidx]; exact mem_closedBall_zero_iff.mp (pol.hC_inside_flat k side huC)
      have hrad : boostTubeRadius (c i) (δ_bdy i) u = 2 * c i :=
        boostTubeRadius_eq_two_c (hc_le4 i) (hδ_pos i) (by linarith only [hcb, hδ_le0 i, pol.hδ0_pos i])
      have hv_lt : ‖v‖ < 2 * c i := by rwa [hrad] at hz_v
      have hv_le1 : ‖v‖ ≤ 1 := by linarith only [hv_lt, hc_le4 i]
      have hExt : (pol.A_polar.F i).extMap z = (fam.item k).collarExt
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
        have h1 : pol.c_0 i * ‖v‖ < pol.c_0 i * (2 * c i) := mul_lt_mul_of_pos_left hv_lt (pol.hc0_pos i)
        exact h1.trans (h_box_bound i)
      have hγ_mem := (pol.patch k side).hγ_mem u huC
      have hγ_dom : close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w' ∈ close2CollarDomain := by
        have hvc : ‖pol.c_0 i • v‖ ≤ 2 * (pol.patch k side).c₀ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pol.hc0_pos i)]
          have hc0_le : pol.c_0 i ≤ (pol.patch k side).c₀ := by rw [← hidx]; exact pol.hc0_le_patch k side
          nlinarith only [hv_le1, hc0_le, pol.hc0_pos i]
        have hdom := (pol.patch k side).hPolar_dom u huC (pol.c_0 i • v) hvc
        simpa [w', PiLp.smul_apply, smul_eq_mul] using hdom
      rintro hmem
      obtain ⟨l, hl⟩ := mem_iUnion.mp hmem
      by_cases hlk : l = k
      · subst hlk
        rcases hl with ⟨p, hp⟩
        have hx_eq : close2PolarFrame (!side) ((pol.patch l side).γ_disc u) w' = handleToEuc4 p.1 :=
          (fam.item l).collarExt_injOn hγ_dom (outerCollarAnnulus_mem_close2CollarDomain p) (hp.symm.trans ((fam.item l).collarExt_eq p).symm)
        have hbox_pol : close2PolarFrame (!side) ((pol.patch l side).γ_disc u) w' ∈ close2OuterCollarBox := by
          rw [hx_eq]; refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_handleToEuc4]
          · exact p.2
          · exact norm_le_one_of_closedD2 p.1.1
          · exact norm_le_one_of_closedD2 p.1.2
        have hγ_gt : 1 / 2 < ‖(euc4ToEuc2Prod ((pol.patch l side).γ_disc u)).1‖ :=
          close2Sheets_norm_u_gt_half (by cases side; exact Or.inr hγ_mem.2; exact Or.inl hγ_mem.2) hγ_mem.1.2.2.le
        have hγ_box : (pol.patch l side).γ_disc u ∈ close2OuterCollarBox :=
          (close2PolarFrame_mem_outerCollarBox_iff (!side) hγ_gt hw'_lt).mp hbox_pol
        let u_cd : ClosedD2 := ⟨u, ball_subset_closedBall hz_base.1⟩
        have hcore_col : (A.F i).core u_cd ∈ Set.range (fam.item l).outerCollar.collarMap := by
          rw [← hidx]; exact ((pol.patch l side).hγ_box_iff u_cd huC).mp hγ_box
        exact hz_base.2 ⟨u_cd.2, l, hcore_col⟩
      · have hNk : (fam.item k).collarExt (close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w') ∈ fam.N k :=
          interior_subset ((fam.item k).collarExt_sub_N ⟨_, hγ_dom, rfl⟩)
        have hNl : (fam.item k).collarExt (close2PolarFrame (!side) ((pol.patch k side).γ_disc u) w') ∈ fam.N l := by
          rcases hl with ⟨p, hp⟩
          rw [← hp, ← (fam.item l).collarExt_eq p]
          exact interior_subset ((fam.item l).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩)
        exact Set.disjoint_left.mp (fam.N_pw (Ne.symm hlk)) hNk hNl
    · push Not at h_in
      have hz_in2 : z ∈ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧
          (∀ (k : fam.D.κ) (side : Bool), pairArcIndex A fam.D.pair (k, side) = i →
            (euc4ToEuc2Prod z).1 ∉ interior (pol.patch k side).C_disc) ∧
          ‖(euc4ToEuc2Prod z).2‖ < boostTubeRadius (c i) (δ₂ i) (euc4ToEuc2Prod z).1} :=
        ⟨hz_base.1, h_in, hz_v.trans_le (boostTubeRadius_mono le_rfl (hc_lt1 i).le (hδ_pos i) (hδ_le2 i)
          (mem_ball_zero_iff.mp hz_base.1))⟩
      exact hΩ₂ i (hc_pos i) (hc_le2 i) ⟨z, hz_in2, rfl⟩
  -- Verify `hK_in_collar`:
  have hK_in_collar : ∀ i (p : StandardHandle), p.1.1 ∈ close2CollarPreimageBase fam i →
      (A_final.F i).framing p ∈ ⋃ k, Set.range (fam.item k).outerCollar.collarMap := by
    intro i p ⟨hu_cb, k, hk⟩
    have hu_eq : (⟨p.1.1, hu_cb⟩ : ClosedD2) = p.1 := Subtype.ext rfl
    rw [hu_eq] at hk
    obtain ⟨side, hside, hbox, _⟩ := (close2_core_in_collar_iff fam i p.1 k).mp hk
    have hk' : (A.F (pairArcIndex A fam.D.pair (k, side))).core p.1 ∈ Set.range (fam.item k).outerCollar.collarMap := by
      rwa [hside]
    have hint : p.1.1 ∈ interior (pol.patch k side).C_disc := (pol.patch k side).hCol_in_intC p.1 hbox hk'
    have huC : p.1.1 ∈ (pol.patch k side).C_disc := interior_subset hint
    have hγ_box : (pol.patch k side).γ_disc p.1.1 ∈ close2OuterCollarBox :=
      ((pol.patch k side).hγ_box_iff p.1 huC).mpr hk'
    have hγ_mem := (pol.patch k side).hγ_mem p.1.1 huC
    have hγ_gt : 1 / 2 < ‖(euc4ToEuc2Prod ((pol.patch k side).γ_disc p.1.1)).1‖ :=
      close2Sheets_norm_u_gt_half (by cases side; exact Or.inr hγ_mem.2; exact Or.inl hγ_mem.2) hγ_mem.1.2.2.le
    set w' : Euc 2 := mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))
    have hw'_norm : ‖w'‖ = pol.c_0 i * ‖c i • (p.2 : Euc 2)‖ := by
      have := hPolar_w_norm k side (c i • p.2.1); rw [hside] at this; exact this
    have hw'_lt : ‖w'‖ < 1 / 60000 := by
      rw [hw'_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)]
      have h1 : pol.c_0 i * (c i * ‖(p.2 : Euc 2)‖) ≤ pol.c_0 i * c i :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)) (pol.hc0_pos i).le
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
    exact ⟨q, ((fam.item k).collarExt_eq q).symm.trans (congrArg (fam.item k).collarExt (euc2ProdToEuc4_euc4ToEuc2Prod _))⟩
  -- Key localization lemma `hloc_collar`:
  have hloc_collar : ∀ (i : ι) (p : StandardHandle) (k : fam.D.κ),
      (A_final.F i).framing p ∈ Set.range (fam.item k).outerCollar.collarMap →
      ∃ side : Bool, pairArcIndex A fam.D.pair (k, side) = i ∧
        p.1.1 ∈ interior (pol.patch k side).C_disc ∧
        (pol.patch k side).γ_disc p.1.1 ∈ close2OuterCollarBox ∧
        (A_final.F i).framing p = (fam.item k).collarExt
          (close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1)
            (mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1))))) := by
    intro i p k hp_col
    have hp_in_K : p.1.1 ∈ close2CollarPreimageBase fam i := by
      by_contra hnotK
      by_cases h1 : ‖(p.1 : Euc 2)‖ = 1
      · let p_att : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        have hbdy : (A_final.F i).framing p = (P.boundary i).map p_att := (A_final.F i).agrees_boundary p_att
        rw [hbdy] at hp_col
        exact Set.disjoint_left.mp (fam.outerCollar_avoid_bdy k i) hp_col ⟨p_att, rfl⟩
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
    obtain ⟨side, hside, hbox, _⟩ := (close2_core_in_collar_iff fam i p.1 l).mp hl
    have hl' : (A.F (pairArcIndex A fam.D.pair (l, side))).core p.1 ∈ Set.range (fam.item l).outerCollar.collarMap := by
      rwa [hside]
    have hint : p.1.1 ∈ interior (pol.patch l side).C_disc := (pol.patch l side).hCol_in_intC p.1 hbox hl'
    have huC : p.1.1 ∈ (pol.patch l side).C_disc := interior_subset hint
    have hEq := hPolar_on_C l side p huC
    rw [hside] at hEq
    -- Show `l = k` because `N l` and `N k` are disjoint for `l ≠ k`!
    have hlk : l = k := by
      by_contra hne
      have hvc : ‖pol.c_0 i • (c i • (p.2 : Euc 2))‖ ≤ 2 * (pol.patch l side).c₀ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pol.hc0_pos i), abs_of_pos (hc_pos i)]
        have hc0_le : pol.c_0 i ≤ (pol.patch l side).c₀ := by rw [← hside]; exact pol.hc0_le_patch l side
        have h1 : c i * ‖(p.2 : Euc 2)‖ ≤ 1 := (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)).trans (hc_lt1 i).le
        nlinarith only [h1, hc0_le, pol.hc0_pos i]
      have hdom := (pol.patch l side).hPolar_dom p.1.1 huC (pol.c_0 i • (c i • p.2.1)) hvc
      have hNl : (A_final.F i).framing p ∈ fam.N l := by
        rw [hEq]; exact interior_subset ((fam.item l).collarExt_sub_N ⟨_, by simpa [PiLp.smul_apply, smul_eq_mul] using hdom, rfl⟩)
      have hNk : (A_final.F i).framing p ∈ fam.N k := by
        rcases hp_col with ⟨q, hq⟩
        rw [← hq, ← (fam.item k).collarExt_eq q]
        exact interior_subset ((fam.item k).collarExt_sub_N ⟨_, outerCollarAnnulus_mem_close2CollarDomain q, rfl⟩)
      exact Set.disjoint_left.mp (fam.N_pw hne) hNl hNk
    subst hlk
    exact ⟨side, hside, hint, ((pol.patch l side).hγ_box_iff p.1 huC).mpr hl', hEq⟩
  -- Verify `havoids_inner`:
  have havoids_inner : ∀ i k, Disjoint (Set.range (A_final.F i).framing)
      ((fam.item k).outerCollar.collarMap '' {p : outerCollarAnnulus | ‖p.1.1.1‖ ≤ 1 / 2}) := by
    intro i k
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq_le, hq_eq⟩
    obtain ⟨side, hside, hint, _, hEq⟩ := hloc_collar i p k ⟨q, hq_eq⟩
    have huC : p.1.1 ∈ (pol.patch k side).C_disc := interior_subset hint
    have hγ_mem := (pol.patch k side).hγ_mem p.1.1 huC
    set w' : Euc 2 := mkEuc2 (pol.c_0 i * (c i * p.2.1 0)) ((pol.patch k side).σ * (pol.c_0 i * (c i * p.2.1 1)))
    have hvc : ‖pol.c_0 i • (c i • (p.2 : Euc 2))‖ ≤ 2 * (pol.patch k side).c₀ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pol.hc0_pos i), abs_of_pos (hc_pos i)]
      have hc0_le : pol.c_0 i ≤ (pol.patch k side).c₀ := by rw [← hside]; exact pol.hc0_le_patch k side
      have h1 : c i * ‖(p.2 : Euc 2)‖ ≤ 1 := (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)).trans (hc_lt1 i).le
      nlinarith only [h1, hc0_le, pol.hc0_pos i]
    have hdom : close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w' ∈ close2CollarDomain := by
      simpa [w', PiLp.smul_apply, smul_eq_mul] using (pol.patch k side).hPolar_dom p.1.1 huC (pol.c_0 i • (c i • p.2.1)) hvc
    have hx_eq : close2PolarFrame (!side) ((pol.patch k side).γ_disc p.1.1) w' = handleToEuc4 q.1 :=
      (fam.item k).collarExt_injOn hdom (outerCollarAnnulus_mem_close2CollarDomain q)
        (hEq.symm.trans (hq_eq.symm.trans ((fam.item k).collarExt_eq q).symm))
    have hdist_le : dist (handleToEuc4 q.1) ((pol.patch k side).γ_disc p.1.1) ≤ 170 * (pol.c_0 i * c i) := by
      rw [← hx_eq]
      have h1 := dist_close2PolarFrame_le (!side) hγ_mem.1 w'
      have hw'_norm : ‖w'‖ = pol.c_0 i * ‖c i • (p.2 : Euc 2)‖ := by
        have := hPolar_w_norm k side (c i • p.2.1); rw [hside] at this; exact this
      rw [hw'_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (hc_pos i)] at h1
      have h2 : pol.c_0 i * (c i * ‖(p.2 : Euc 2)‖) ≤ pol.c_0 i * c i :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hc_pos i).le (norm_le_one_of_closedD2 p.2)) (pol.hc0_pos i).le
      linarith only [h1, h2]
    have hdist_ge : δ_in ≤ dist ((pol.patch k side).γ_disc p.1.1) (handleToEuc4 q.1) :=
      hδ_in_sep _ (by cases side; exact Or.inr hγ_mem.2; exact Or.inl hγ_mem.2) (handleToEuc4 q.1)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact hq_le)
        (by rw [euc4ToEuc2Prod_handleToEuc4]; exact norm_le_one_of_closedD2 q.1.2)
    rw [dist_comm] at hdist_le
    linarith only [hdist_le, hdist_ge, h_in_bound i]
  -- Define `movingDisc` and `movingPatch`:
  let movingDisc (k : fam.D.κ) : ι := (fam.D.pair k).secondDisc
  let movingPatch (k : fam.D.κ) : Set StandardHandle :=
    {p : StandardHandle | p.1.1 ∈ interior (pol.patch k false).C_disc ∧
      (A_final.F (movingDisc k)).framing p ∈
        (fam.item k).collarExt '' (close2TwH '' twistedWhitneyCollarDomain)}
  have hmovingPatch_open (k : fam.D.κ) : IsOpen (movingPatch k) :=
    (isOpen_interior.preimage (continuous_subtype_val.comp continuous_fst)).inter
      ((close2_isOpen_twistedCollarImg fam k).1.preimage (A_final.F (movingDisc k)).framing.continuous)
  have hmoving_inj (k : fam.D.κ) : Set.InjOn (A_final.F (movingDisc k)).framing (movingPatch k) :=
    (hframing_inj_on_C k false).mono (fun _ hp => (interior_subset : interior (pol.patch k false).C_disc ⊆ _) hp.1)
  exact ⟨{
    pol := pol
    A_final := A_final
    core_eq := hcore_eq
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

private lemma close2_w_norm_bound
    {fam : Close2CollarCornerFamily A} (R : Close2ReframedFamily fam)
    (l : fam.D.κ) (side : Bool) (p : StandardHandle) :
    let i := pairArcIndex A fam.D.pair (l, side)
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

private lemma close2_pol_dom
    {fam : Close2CollarCornerFamily A} (R : Close2ReframedFamily fam)
    (l : fam.D.κ) (side : Bool) (p : StandardHandle)
    (hpC : p.1.1 ∈ (R.pol.patch l side).C_disc) :
    let i := pairArcIndex A fam.D.pair (l, side)
    close2PolarFrame (!side) ((R.pol.patch l side).γ_disc p.1.1)
      (mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
        ((R.pol.patch l side).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))) ∈ close2CollarDomain := by
  intro i
  have hvc : ‖R.pol.c_0 i • (R.c i • (p.2 : Euc 2))‖ ≤ 2 * (R.pol.patch l side).c₀ := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (R.pol.hc0_pos i), abs_of_pos (R.hc_pos i)]
    have hc0_le := R.pol.hc0_le_patch l side
    have h1 : R.c i * ‖(p.2 : Euc 2)‖ ≤ 1 :=
      (mul_le_of_le_one_right (R.hc_pos i).le (norm_le_one_of_closedD2 p.2)).trans (R.hc_lt1 i).le
    nlinarith only [h1, hc0_le, R.pol.hc0_pos i]
  simpa [PiLp.smul_apply, smul_eq_mul] using
    (R.pol.patch l side).hPolar_dom p.1.1 hpC (R.pol.c_0 i • (R.c i • p.2.1)) hvc

private def close2WeakenCassonData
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

private lemma close2_pushoutTubes_part
    {fam : Close2CollarCornerFamily A} (R : Close2ReframedFamily fam)
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (e : S.κ ≃ fam.D.κ)
    (hF'_eq : ∀ i, (S.F' i).framing = (R.A_final.F i).framing)
    (hCol_eq : ∀ k : S.κ, (S.outerCollar k).collarMap = (fam.item (e k)).outerCollar.collarMap) :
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
      ⋃ l : fam.D.κ, Set.range (fam.item l).outerCollar.collarMap := by
    ext y; simp only [mem_iUnion]; constructor
    · rintro ⟨k, hk⟩; exact ⟨e k, by rwa [← hCol_eq k]⟩
    · rintro ⟨l, hl⟩; exact ⟨e.symm l, by rw [hCol_eq, e.apply_symm_apply]; exact hl⟩
  have hrad_le : ∀ t : HalfLine,
      p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill) t ≤ stage4PieceRadius_A3 η_fill t := fun t =>
    (stage3WhitneySourceRadius_le_loop _ t).trans
      (p1aPreparedDiscWhitneyLoopRadius_le_piece (stage4PieceRadius_A3 η_fill) t)
  let A_polar_w : Stage3CassonGeometricData P (stage4PieceRadius_A3 η_fill) :=
    close2WeakenCassonData hrad_le R.pol.A_polar
  exact exists_stage3FramingPushoutTubes_of_thinned_Boost
    A_polar_w S hS_core (close2CollarPreimageBase fam)
    (fun i => (close2_collarPreimageBase_compact_and_open fam i).2.1)
    R.U_vor R.hU_pw R.c R.δ_bdy R.hc_pos R.hc_lt1 R.hδ_pos R.hδ_lt1
    (fun i u v huv => by rw [hF'_eq i]; exact R.hF'_eq_thin i u v huv)
    R.hΩ_inj R.hΩ_vor R.hΩ_int R.hΩ_core
    (fun i p hp => by rw [hF'_eq i, hUnion_col]; exact R.hK_in_collar i p hp)
    (fun i z hz1 hz2 hz3 => by rw [hUnion_col]; exact R.hΩ_avoid_collar i z hz1 hz2 hz3)
    (fun i k => by
      have h1 : Set.range (S.F' i).framing = Set.range (R.A_final.F i).framing := by rw [hF'_eq i]
      rw [h1, hCol_eq k]; exact R.havoids_inner i (e k))

/-- **Master Theorem of Close2_03C**:
For ANY `S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)` whose disc framings, outer collars,
moving discs, and moving patches agree with `R : Close2ReframedFamily fam` (up to an index equivalence
`e : S.κ ≃ fam.D.κ`), BOTH `Nonempty S.Stage3FramingPushoutTubes` AND `S.OuterCollarMatchesTwistedModel`
hold unconditionally! -/
theorem close2_pushoutTubes_and_outerCollarMatch
    {fam : Close2CollarCornerFamily A} (R : Close2ReframedFamily fam)
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (e : S.κ ≃ fam.D.κ)
    (hF'_eq : ∀ i, (S.F' i).framing = (R.A_final.F i).framing)
    (hCol_eq : ∀ k : S.κ, (S.outerCollar k).collarMap = (fam.item (e k)).outerCollar.collarMap)
    (hMD_eq : ∀ k : S.κ, S.movingDisc k = R.movingDisc (e k))
    (hMP_eq : ∀ k : S.κ, S.movingPatch k = R.movingPatch (e k)) :
    Nonempty S.Stage3FramingPushoutTubes ∧ S.OuterCollarMatchesTwistedModel := by
  obtain ⟨hTubes, hColl_col⟩ := close2_pushoutTubes_part R S e hF'_eq hCol_eq
  have hUnion_col : (⋃ k : S.κ, Set.range (S.outerCollar k).collarMap) =
      ⋃ l : fam.D.κ, Set.range (fam.item l).outerCollar.collarMap := by
    ext y; simp only [mem_iUnion]; constructor
    · rintro ⟨k, hk⟩; exact ⟨e k, by rwa [← hCol_eq k]⟩
    · rintro ⟨l, hl⟩; exact ⟨e.symm l, by rw [hCol_eq, e.apply_symm_apply]; exact hl⟩
  have htwChart_eq : ∀ (k : S.κ) (x : twistedWhitneyCollarDomain),
      S.outerCollarTwistedChart k x = (fam.item (e k)).collarExt (close2TwH x.1) := fun k x => by
    unfold Stage3CleanDualOutput.outerCollarTwistedChart
    rw [hCol_eq k, ← (fam.item (e k)).collarExt_eq]; rfl
  have htwRange_eq : ∀ k : S.κ,
      Set.range (S.outerCollarTwistedChart k) =
        (fam.item (e k)).collarExt '' (close2TwH '' twistedWhitneyCollarDomain) := fun k => by
    ext y; constructor
    · rintro ⟨x, rfl⟩; rw [htwChart_eq k x]; exact ⟨close2TwH x.1, ⟨x.1, x.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨⟨x, hx⟩, htwChart_eq k ⟨x, hx⟩⟩
  have hw_norm_bound := close2_w_norm_bound R
  have hpol_dom := close2_pol_dom R
  -- Part 2: Prove all 5 fields of `S.OuterCollarMatchesTwistedModel`!
  refine ⟨hTubes, {
    moving_sheet := by
      intro k
      rintro y ⟨p, hp, rfl⟩
      rw [hMP_eq k, R.movingPatch_def (e k)] at hp
      rw [hMD_eq k, hF'_eq (R.movingDisc (e k))]
      obtain ⟨_, ⟨x, hx_dom, rfl⟩, hx_eq⟩ := hp.2
      have hmem_col : (R.A_final.F (R.movingDisc (e k))).framing p ∈ Set.range (fam.item (e k)).outerCollar.collarMap :=
        (close2_isOpen_twistedCollarImg fam (e k)).2 ⟨close2TwH x, ⟨x, hx_dom, rfl⟩, hx_eq⟩
      obtain ⟨side, hside, hint, _, hEq⟩ := R.hloc_collar (R.movingDisc (e k)) p (e k) hmem_col
      -- Since `p.1.1 ∈ interior (patch (e k) false).C_disc` AND `p.1.1 ∈ interior (patch (e k) side).C_disc`,
      -- pairwise disjointness of strip boxes forces `side = false`!
      have hside_false : side = false := by
        cases side
        · rfl
        · exfalso
          have hsame : pairArcIndex A fam.D.pair (e k, true) = pairArcIndex A fam.D.pair (e k, false) :=
            hside.trans (R.movingDisc_def (e k))
          exact Set.disjoint_left.mp (close2StripOpenBox_disjoint fam (by simp) hsame)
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
      have htw_eq : close2TwH x = close2PolarFrame true ((R.pol.patch (e k) false).γ_disc p.1.1) w' :=
        (fam.item (e k)).collarExt_injOn (close2TwH_mem_collarDomain hx_dom) hz_dom (hx_eq.trans hEq)
      have hdist : dist (close2TwH x) ((R.pol.patch (e k) false).γ_disc p.1.1) < R.δ_tw := by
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
      -- Every `q ∈ R.movingPatch (e k)` lies in the CLOSED set `{q | q.1.1 ∈ K_kf}`, where `K_kf ⊆ interior C_disc`!
      let K_kf : Set (Euc 2) := (R.pol.patch (e k) false).C_disc ∩
        Subtype.val '' ((A.F i).core ⁻¹' Set.range (fam.item (e k)).outerCollar.collarMap)
      have hK_kf_cl : IsClosed K_kf := by
        have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
        have hcol_cl : IsClosed (Set.range (fam.item (e k)).outerCollar.collarMap) := by
          have hAnn_cpt : IsCompact (Set.univ : Set outerCollarAnnulus) := by
            have : CompactSpace StandardHandle := inferInstance
            have hcl : IsClosed {q : StandardHandle | (1 / 4 : ℝ) ≤ ‖(q.1 : Euc 2)‖} :=
              isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
            have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hcl.isCompact
            exact isCompact_univ
          rw [← Set.image_univ]; exact (hAnn_cpt.image (fam.item (e k)).outerCollar.isEmbedding.continuous).isClosed
        exact (R.pol.patch (e k) false).hC_cpt.isClosed.inter
          (((hcol_cl.preimage (A.F i).core.continuous).isCompact.image continuous_subtype_val).isClosed)
      have hMP_sub : R.movingPatch (e k) ⊆ {q : StandardHandle | q.1.1 ∈ K_kf} := by
        intro q hq
        rw [R.movingPatch_def (e k)] at hq
        have hq_col : (R.A_final.F i).framing q ∈ Set.range (fam.item (e k)).outerCollar.collarMap :=
          (close2_isOpen_twistedCollarImg fam (e k)).2 hq.2
        obtain ⟨side, hside, hint, hγ_box, _⟩ := R.hloc_collar i q (e k) hq_col
        have hside_false : side = false := by
          cases side
          · rfl
          · exfalso
            have hsame : pairArcIndex A fam.D.pair (e k, true) = pairArcIndex A fam.D.pair (e k, false) :=
              hside.trans (R.movingDisc_def (e k))
            exact Set.disjoint_left.mp (close2StripOpenBox_disjoint fam (by simp) hsame)
              ((R.pol.patch (e k) true).hC_sub_box (interior_subset hint))
              ((R.pol.patch (e k) false).hC_sub_box (interior_subset hq.1))
        subst hside_false
        have hcore_col : (A.F i).core q.1 ∈ Set.range (fam.item (e k)).outerCollar.collarMap := by
          rw [← hside]; exact ((R.pol.patch (e k) false).hγ_box_iff q.1 (interior_subset hq.1)).mp hγ_box
        exact ⟨interior_subset hq.1, ⟨q.1, hcore_col, rfl⟩⟩
      have hp_K : p.1.1 ∈ K_kf :=
        closure_minimal hMP_sub (hK_kf_cl.preimage (continuous_subtype_val.comp continuous_fst)) hp_cl
      have hp_int : p.1.1 ∈ interior (R.pol.patch (e k) false).C_disc := by
        rcases hp_K.2 with ⟨u, hu_col, hu_val⟩
        have hu_eq : u = p.1 := Subtype.ext hu_val
        rw [hu_eq] at hu_col
        have hidx : pairArcIndex A fam.D.pair (e k, false) = i := (R.movingDisc_def (e k)).symm
        have hcol' : (A.F (pairArcIndex A fam.D.pair (e k, false))).core p.1 ∈
            Set.range (fam.item (e k)).outerCollar.collarMap := by rwa [hidx]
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
      -- WLOG extract the `true` (`close2SheetF`) and `false` (`close2SheetG`) points!
      have hcover : ∃ (pF pG : StandardHandle),
          let iF := pairArcIndex A fam.D.pair (l, true)
          let iG := pairArcIndex A fam.D.pair (l, false)
          pF.1.1 ∈ (R.pol.patch l true).C_disc ∧ pG.1.1 ∈ (R.pol.patch l false).C_disc ∧
          (R.pol.patch l true).γ_disc pF.1.1 ∈ close2OuterCollarBox ∧
          (R.pol.patch l false).γ_disc pG.1.1 ∈ close2OuterCollarBox ∧
          (R.A_final.F i).framing p = (fam.item l).collarExt
            (close2PolarFrame false ((R.pol.patch l true).γ_disc pF.1.1)
              (mkEuc2 (R.pol.c_0 iF * (R.c iF * pF.2.1 0))
                ((R.pol.patch l true).σ * (R.pol.c_0 iF * (R.c iF * pF.2.1 1))))) ∧
          (R.A_final.F i).framing p = (fam.item l).collarExt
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
      set iF := pairArcIndex A fam.D.pair (l, true)
      set iG := pairArcIndex A fam.D.pair (l, false)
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
        (fam.item l).collarExt_injOn hzF_dom hzG_dom (hF_col.symm.trans hG_col)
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
      have hz_in_tw : close2PolarFrame false xF wF ∈ close2TwH '' twistedWhitneyCollarDomain :=
        R.hUdp_sub (hball_sub (Metric.mem_ball.mpr (by linarith only [hdF, R.hδ_sep_pos])))
      refine mem_iUnion.mpr ⟨e.symm l, ?_⟩
      rw [hF'_eq i, hF_col, htwRange_eq (e.symm l), e.apply_symm_apply]
      exact ⟨_, hz_in_tw, rfl⟩
    stationary_sheet := by
      intro k i p hp_tw hnot_mov
      rw [hF'_eq i, htwRange_eq k] at hp_tw
      obtain ⟨_, ⟨x, hx_dom, rfl⟩, hx_eq⟩ := hp_tw
      have hp_col : (R.A_final.F i).framing p ∈ Set.range (fam.item (e k)).outerCollar.collarMap :=
        (close2_isOpen_twistedCollarImg fam (e k)).2 ⟨close2TwH x, ⟨x, hx_dom, rfl⟩, hx_eq⟩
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
          rw [this]; exact ⟨close2TwH x, ⟨x, hx_dom, rfl⟩, hx_eq⟩
        · rfl
      subst hside_true
      have huC : p.1.1 ∈ (R.pol.patch (e k) true).C_disc := interior_subset hint
      have hγ_mem := (R.pol.patch (e k) true).hγ_mem p.1.1 huC
      set w' := mkEuc2 (R.pol.c_0 i * (R.c i * p.2.1 0))
        ((R.pol.patch (e k) true).σ * (R.pol.c_0 i * (R.c i * p.2.1 1)))
      have hz_dom : close2PolarFrame false ((R.pol.patch (e k) true).γ_disc p.1.1) w' ∈ close2CollarDomain := by
        have := hpol_dom (e k) true p huC; rwa [hside] at this
      have htw_eq : close2TwH x = close2PolarFrame false ((R.pol.patch (e k) true).γ_disc p.1.1) w' :=
        (fam.item (e k)).collarExt_injOn (close2TwH_mem_collarDomain hx_dom) hz_dom (hx_eq.trans hEq)
      have hdist : dist (close2TwH x) ((R.pol.patch (e k) true).γ_disc p.1.1) < R.δ_tw := by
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
      have hq_tw : (R.A_final.F j).framing q ∈ (fam.item (e k)).collarExt '' (close2TwH '' twistedWhitneyCollarDomain) :=
        hEq ▸ hp_tw
      have hp_col := (close2_isOpen_twistedCollarImg fam (e k)).2 hp_tw
      have hq_col := (close2_isOpen_twistedCollarImg fam (e k)).2 hq_tw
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

end Step2Reframing

#print axioms boostRadialThinProfile_mono
#print axioms boostTubeRadius_mono
#print axioms exists_close2ReframedFamily
#print axioms close2_pushoutTubes_and_outerCollarMatch

end Poincare4DModern.Core
