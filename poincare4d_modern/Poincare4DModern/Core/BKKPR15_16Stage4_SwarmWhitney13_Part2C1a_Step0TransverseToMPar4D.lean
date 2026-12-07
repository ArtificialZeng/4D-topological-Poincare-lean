import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C0c3_FamilyEpsStability4D

/-!
# Swarm Whitney 13 (Part 2C1a) — M2 Step 0: Independent `W₀ → W_s0` Transversality to `M_par`

`SwarmV5FinalM1Pre` delegates `W_transverse_M` and `M_bad` avoidance to M2 Step 0, supplying the
exact clean corner-chart guard `pre.M_par_avoid_corner_W` plus `fb.hQNF_own_inj`.
Because Stage 1's domain-localized multi-sphere ribbon push-off only requires `W_s0 l ⋔ MA_par k, MB_par k`
and `u ∉ pre.M_bad k side` (no mutual `W_s0 l₁ ∩ W_s0 l₂` interaction), every disc `W₀ l` is perturbed
**independently** in a single call to `swarmW13_cutoff_make_transverse_to_discs_and_avoid`, preserving:
- `Set.range (W_s0 l).framing ⊆ Set.range (W₀ l).framing` (hence double-fine diameter & local finiteness),
- `BandRadialScaled (W₀ l) (W_s0 l) (bandStart l)`, `band_eq`, and `band_avoid`,
- exact freezing (forward, backward, and `=ᶠ[𝓝]`) on `(CC.chart l).chart.scaledEmbed '' closedBall 0 4`
  (covering `body ∪ punc`, `q l`, `sym_q l`, `swarmV5SealBodyModelDisc`, and `C_par l '' closedBall 0 2`),
- `foreign_corner` disjointness, `foreign_collar`, `central_collar`, `outer_meridian_disj`, and
  `avoid_rib_and_Mcollar`,
- hence `x_sym_unique_model` for `W_s0` verbatim for ALL `0 < ε ≤ 1 / 64`!

**Zero extra hypotheses.** Depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section Step0Transverse

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- Normal-fiber thinning of `D` making ONLY `Set.range b_s.map` disjoint from a closed set `C`
that misses `D.core '' {x | ‖x‖ = 1}`, preserving `.core` and `discCoreMap4D` identically! -/
lemma swarmW13_part2C_thin_disc_bdy_avoid_closed {K₀ : Set M} {b : FramedDiskBoundary M K₀}
    (D : CInfFramedDisc b) {C : Set M} (hC_cl : IsClosed C)
    (hC_disj : ∀ x : ClosedD2, ‖(x : Euc 2)‖ = 1 → D.core x ∉ C) :
    ∃ (b_s : FramedDiskBoundary M K₀) (D_s : CInfFramedDisc b_s),
      D_s.core = D.core ∧ discCoreMap4D D_s = discCoreMap4D D ∧
      Disjoint C (Set.range b_s.map) := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let BdyD := {x : ClosedD2 // ‖(x : Euc 2)‖ = 1}
  let : CompactSpace BdyD := isCompact_iff_compactSpace.mp
    ((isClosed_eq continuous_subtype_val.norm continuous_const).isCompact)
  have hF_cont : Continuous fun zv : BdyD × Euc 2 => D.extMap (euc2ProdToEuc4 (zv.1.1.1, zv.2)) :=
    D.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd))
  obtain ⟨ε, hε_pos, hε_spec⟩ := swarmW13_c0_avoid_closed hF_cont hC_cl fun x hx => by
    rw [swarmW13_disc_extMap_core D x.1] at hx; exact hC_disj x.1 x.2 hx
  let s : ℝ := min (ε / 2) 1
  have hs_pos : 0 < s := lt_min (half_pos hε_pos) zero_lt_one
  have hs_le1 : s ≤ 1 := min_le_right _ _
  have hs_lt : s < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  let scaleV : ClosedD2 → ClosedD2 := fun v =>
    ⟨s • v.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp v.2) hs_pos.le).trans
        (by linarith))⟩
  let scaleH : StandardHandle → StandardHandle := fun p => (p.1, scaleV p.2)
  have hscaleH_cont : Continuous scaleH :=
    continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul s).subtype_mk _)
  have hscaleH_inj : Function.Injective scaleH := fun p₁ p₂ hEq => by
    have hEq' : (p₁.1, scaleV p₁.2) = (p₂.1, scaleV p₂.2) := hEq
    exact Prod.ext (Prod.mk.inj hEq').1
      (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne'
        (congrArg Subtype.val (Prod.mk.inj hEq').2)))
  let scaleAtt : attachingRegion → attachingRegion := fun p => ⟨scaleH p.1, p.2⟩
  have hscaleAtt_emb : IsEmbedding scaleAtt := by
    let : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
    exact (((hscaleH_cont.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
      fun a b h => Subtype.ext (hscaleH_inj (congrArg Subtype.val h))).isEmbedding
  let b_s : FramedDiskBoundary M K₀ := {
    map := b.map ∘ scaleAtt
    isEmbedding := b.isEmbedding.comp hscaleAtt_emb
    disjoint_obstacle := b.disjoint_obstacle.mono_left (Set.range_comp_subset_range _ _) }
  let L_s_lin : Euc4 →ₗ[ℝ] Euc4 := {
    toFun := fun z => WithLp.toLp 2 ![z 0, z 1, s * z 2, s * z 3]
    map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
    map_smul' := fun c a => by ext i; fin_cases i <;> simp [mul_left_comm] }
  let L_s : Euc4 →L[ℝ] Euc4 := L_s_lin.toContinuousLinearMap
  have hLs_apply : ∀ z : Euc4,
      L_s z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2) := fun z => by
    ext i; fin_cases i <;> simp [L_s, L_s_lin, euc2ProdToEuc4, euc4ToEuc2Prod]
  let D_s : CInfFramedDisc b_s := {
    framing := D.framing.comp ⟨scaleH, hscaleH_cont⟩
    agrees_boundary := fun p => D.agrees_boundary (scaleAtt p)
    disjoint_K := D.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨scaleH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hInj⟩ := D.locally_injective (scaleH p)
      exact ⟨scaleH ⁻¹' U, hscaleH_cont.continuousAt.preimage_mem_nhds hU,
        fun a ha b hb hEq => hscaleH_inj (hInj ha hb hEq)⟩
    extMap := D.extMap ∘ L_s
    contMDiff_extMap := D.contMDiff_extMap.comp L_s.contDiff.contMDiff
    extMap_eq := fun p => by
      change D.extMap (L_s (handleToEuc4 p)) = D.framing (scaleH p)
      have hL : L_s (handleToEuc4 p) = handleToEuc4 (scaleH p) := by
        rw [hLs_apply]; simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      rw [hL, D.extMap_eq] }
  refine ⟨b_s, D_s, ?_, ?_, ?_⟩
  · ext x; change D.framing (x, scaleV ⟨0, _⟩) = D.framing (x, ⟨0, _⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero s))
  · funext u; change D.extMap (L_s (euc2ProdToEuc4 (u, 0))) = D.extMap (euc2ProdToEuc4 (u, 0))
    rw [hLs_apply, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  · rw [Set.disjoint_left]; rintro _ hyC ⟨p, rfl⟩
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hnorm : ‖s • (p.1.2 : Euc 2)‖ < ε := by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact (mul_le_of_le_one_right hs_pos.le (mem_closedBall_zero_iff.mp p.1.2.2)).trans_lt hs_lt
    have heq : b_s.map p = D.extMap (euc2ProdToEuc4 (p.1.1.1, s • p.1.2.1)) :=
      (D.agrees_boundary (scaleAtt p)).symm.trans (D.extMap_eq (scaleH p)).symm
    exact hε_spec ⟨p.1.1, hp1⟩ (s • p.1.2.1) hnorm (heq ▸ hyC)

/-- `swarmV5SealBodyModelDisc` is compact and sits inside `Metric.closedBall 0 4`. -/
lemma swarmW13_part2C_bodyModelDisc_compact_sub_cl4 :
    IsCompact swarmV5SealBodyModelDisc ∧ swarmV5SealBodyModelDisc ⊆ Metric.closedBall (0 : Euc4) 4 := by
  have hsub : swarmV5SealBodyModelDisc ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [mem_closedBall_zero_iff]
    rcases hz with ⟨⟨_, h1, _, h3⟩, hsq⟩
    have h0 : (z 0) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (z 2 - 1)]
    have h2 : (z 2) ^ 2 ≤ 4 := by nlinarith [sq_nonneg (z 0 - 1)]
    have hn : ‖z‖ ^ 2 ≤ 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp only [Real.norm_eq_abs, sq_abs, h1, h3]; nlinarith
    nlinarith [norm_nonneg z]
  refine ⟨(isCompact_closedBall (0 : Euc4) 4).of_isClosed_subset ?_ hsub, hsub⟩
  have hp : ∀ i : Fin 4, Continuous (fun z : Euc4 => z i) := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ((isClosed_le continuous_const (hp 0)).inter
    ((isClosed_eq (hp 1) continuous_const).inter
      ((isClosed_le continuous_const (hp 2)).inter (isClosed_eq (hp 3) continuous_const)))).inter
    (isClosed_le ((((hp 0).sub continuous_const).pow 2).add (((hp 2).sub continuous_const).pow 2))
      continuous_const)

/-- Output of M2 Step 0: Whitney disc family `W_s0` transverse to all `MA_par, MB_par` and avoiding
all `M_bad`, frozen on every own corner chart `closedBall 0 4` and preserving all base clearances. -/
structure SwarmW13Part2CStep0Data
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) where
  W_s0 : ∀ l : fb.B.S3.S.κ, CInfFramedDisc (fb.B.S3.S.b_W l)
  sub : ∀ l, Set.range (W_s0 l).framing ⊆ Set.range (fb.B.S3.S.whitney l).framing
  band_eq : ∀ l (p : StandardHandle), fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (W_s0 l).framing p = (fb.B.S3.S.whitney l).framing p
  br : ∀ l, BandRadialScaled (fb.B.S3.S.whitney l) (W_s0 l) (fb.B.S3.bandStart l)
  band_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W_s0 l).core x ∉ (fb.B.S3.S.whitney l).framing ''
      {q : StandardHandle | fb.B.S3.bandStart l ≤ ‖(q.1 : Euc 2)‖}
  bij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W_s0 l).extMap (handleToEuc4 p)) ∘ (W_s0 l).extMap) (handleToEuc4 p))
  self_central : ∀ l (x y : ClosedD2), x ≠ y → (W_s0 l).core x = (W_s0 l).core y →
    ‖x.1‖ < fb.B.S3.bandStart l ∧ ‖y.1‖ < fb.B.S3.bandStart l
  corner_fwd : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
    (W_s0 l).core x = (fb.B.S3.S.whitney l).core x
  corner_bwd : ∀ l (x : ClosedD2),
    (W_s0 l).core x ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
    (W_s0 l).core x = (fb.B.S3.S.whitney l).core x
  corner_ev : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ ≤ fb.B.S3.bandStart l →
    (fb.B.S3.S.whitney l).core x ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
    discCoreMap4D (W_s0 l) =ᶠ[𝓝 x.1] discCoreMap4D (fb.B.S3.S.whitney l)
  foreign_collar : ∀ l m, l ≠ m →
    Disjoint (Set.range (W_s0 l).core) (Set.range (fb.B.S3.S.outerCollar m).collarMap)
  central_collar : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W_s0 l).core x ∉ (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf
  foreign_corner : ∀ k l, k ≠ l →
    Disjoint (Set.range (W_s0 l).core)
      ((fb.B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
  outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W_s0 l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  avoid_rib_and_Mcollar : ∀ k l (x : ClosedD2),
    (W_s0 l).core x ∉ (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∧
    ∀ (side : Bool) (u : ClosedD2), 1 / 2 ≤ ‖(u : Euc 2)‖ →
      (W_s0 l).core x ≠ (swarmW13_part2C_Mdisc pre k side).core u
  transverse_M : ∀ l k (side : Bool) (x u : ClosedD2),
    IsManifoldTransverseAt 4 (discCoreMap4D (W_s0 l))
      (discCoreMap4D (swarmW13_part2C_Mdisc pre k side)) x.1 u.1
  hit_not_bad : ∀ l k (side : Bool) (x u : ClosedD2),
    (W_s0 l).core x = (swarmW13_part2C_Mdisc pre k side).core u → u.1 ∉ pre.M_bad k side

/-- Derived cap-cutout-guarded `x_sym_unique_model` for `st0.W_s0` (all `0 < ε ≤ 1 / 64`!). -/
lemma SwarmW13Part2CStep0Data.x_sym_unique_model
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (st0 : SwarmW13Part2CStep0Data fb pre) (k l : fb.B.S3.S.κ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 64) (x : ClosedD2) (q : SphereS2)
    (hB : 1 / 128 < symRadSqB q.1) (hA : 1 / 128 < symRadSqA q.1)
    (hHit : (st0.W_s0 l).core x = (pre.C_par k).scaledEmbed (symCore ε q.1)) :
    l = k ∧ x = pre.x_sym k ∧ q = symHitPole := by
  have hmem4 : (pre.C_par k).scaledEmbed (symCore ε q.1) ∈
      (fb.B.S3.pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
    pre.C_par_ball2_sub_corner4 k ⟨symCore ε q.1,
      Metric.ball_subset_closedBall (symCore_mem_ball2 hε0 (hε1.trans (by norm_num)) q), rfl⟩
  by_cases hlk : l = k
  · subst hlk
    have h0 := st0.corner_bwd l x (hHit ▸ hmem4)
    exact pre.x_sym_unique_model l l ε hε0 hε1 x q hB hA (h0.symm.trans hHit)
  · exact absurd hmem4 (Set.disjoint_left.mp (st0.foreign_corner k l (Ne.symm hlk)) ⟨x, hHit⟩)

/-- **Unconditional M2 Step 0 (`swarmW13_part2C_exists_step0`)**:
Perturbs each `W₀ l` independently to achieve transversality to all `MA_par k, MB_par k` and avoid
all `pre.M_bad k side`, freezing every corner chart `closedBall 0 4`. **Zero extra hypotheses!** -/
theorem swarmW13_part2C_exists_step0
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) :
    Nonempty (SwarmW13Part2CStep0Data fb pre) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let κ := fb.B.S3.S.κ
  let W₀ := fb.B.S3.S.whitney
  let bS := fb.B.S3.bandStart
  let Corner4 : κ → Set M := fun m =>
    (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  have hCorner4_cpt : ∀ m : κ, IsCompact (Corner4 m) := fun m =>
    (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((fb.B.S3.pkg.CC.chart m).chart.scaledEmbed_continuousOn (fb.B.S3.pkg.CC.chart m).scale_four.le)
  have hCorner4_lf : LocallyFinite Corner4 :=
    fb.B.S3.pkg.CC.locally_finite.subset fun m =>
      (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed_subset_imgBall (fb.B.S3.pkg.CC.chart m).scale_four.le
  have hObs_cl : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') :=
    P.isClosed_K_union_bdy.union
      ((fb.B.hF_lf.subset fun i => (fb.B.S3.S.F' i).range_core_subset).isClosed_iUnion fun i =>
        (isCompact_range (fb.B.S3.S.F' i).core.continuous).isClosed)
  have hCol_cpt : ∀ m : κ, IsCompact (Set.range (fb.B.S3.S.outerCollar m).collarMap) := fun m => by
    let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
        (Set.subset_univ _))
    exact isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous
  have hOuterMer_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      (isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
        (Set.subset_univ _)
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool,
        fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
      fb.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => by
        rintro _ ⟨p, hp, rfl⟩; cases b
        · left; right; exact ⟨p, fb.U.meridianA_tubed_outer_eq m p hp⟩
        · right; exact ⟨p, fb.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun b => by
      cases b
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have hRibMCol_cl : IsClosed (⋃ k : κ,
      (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∪
      ⋃ s : Bool, (swarmW13_part2C_Mdisc pre k s).core ''
        {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun k : κ =>
        (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∪
        ⋃ s : Bool, (swarmW13_part2C_Mdisc pre k s).core ''
          {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖}) :=
      pre.env_lf.subset fun k => Set.union_subset
        (by rintro _ ⟨z, hz, rfl⟩; refine Or.inr ⟨z, mem_closedBall_zero_iff.mpr ?_, rfl⟩
            exact hz.elim (fun h => h.1) (fun h => h.1))
        (Set.iUnion_subset fun s => by
          cases s
          · exact (Set.image_subset_range _ _).trans
              ((pre.MA_par k).range_core_subset.trans (Set.subset_union_left.trans Set.subset_union_left))
          · exact (Set.image_subset_range _ _).trans
              ((pre.MB_par k).range_core_subset.trans (Set.subset_union_right.trans Set.subset_union_left)))
    have hdom : IsCompact {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖} :=
      (isClosed_le continuous_const continuous_subtype_val.norm).isCompact
    exact hlf.isClosed_iUnion fun k =>
      (((isCompact_symRibBoxB.union isCompact_symRibBoxA).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (Set.union_subset symRibBoxB_subset_ball4 symRibBoxA_subset_ball4))).isClosed).union
        (isClosed_iUnion_of_finite fun s =>
          (hdom.image (swarmW13_part2C_Mdisc pre k s).core.continuous).isClosed)
  -- Per-disc independent perturbation `W₀ l → D_l`:
  have hOne : ∀ l : κ, ∃ D' : CInfFramedDisc (fb.B.S3.S.b_W l),
      Set.range D'.framing ⊆ Set.range (W₀ l).framing ∧
      (∀ p : StandardHandle, bS l ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = (W₀ l).framing p) ∧
      BandRadialScaled (W₀ l) D' (bS l) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < bS l →
        D'.core x ∉ (W₀ l).framing '' {q : StandardHandle | bS l ≤ ‖(q.1 : Euc 2)‖}) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y → ‖x.1‖ < bS l ∧ ‖y.1‖ < bS l) ∧
      (∀ x : ClosedD2, (W₀ l).core x ∈ Corner4 l → D'.core x = (W₀ l).core x) ∧
      (∀ x : ClosedD2, D'.core x ∈ Corner4 l → D'.core x = (W₀ l).core x) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ bS l → (W₀ l).core x ∈ Corner4 l →
        discCoreMap4D D' =ᶠ[𝓝 x.1] discCoreMap4D (W₀ l)) ∧
      (∀ m, l ≠ m → Disjoint (Set.range D'.core) (Set.range (fb.B.S3.S.outerCollar m).collarMap)) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ < 1 →
        D'.core x ∉ (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf) ∧
      (∀ k, k ≠ l → Disjoint (Set.range D'.core) (Corner4 k)) ∧
      (∀ k (b : Bool), Disjoint (Set.range D'.core)
        (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) ∧
      (∀ k (x : ClosedD2), D'.core x ∉ (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∧
        ∀ (side : Bool) (u : ClosedD2), 1 / 2 ≤ ‖(u : Euc 2)‖ →
          D'.core x ≠ (swarmW13_part2C_Mdisc pre k side).core u) ∧
      (∀ k (side : Bool) (x u : ClosedD2), IsManifoldTransverseAt 4 (discCoreMap4D D')
        (discCoreMap4D (swarmW13_part2C_Mdisc pre k side)) x.1 u.1) ∧
      (∀ k (side : Bool) (x u : ClosedD2),
        D'.core x = (swarmW13_part2C_Mdisc pre k side).core u → u.1 ∉ pre.M_bad k side) := by
    intro l
    have hR_pos : 0 < bS l := fb.B.S3.bandStart_pos l
    have hR_lt_half : bS l < 1 / 2 := fb.B.S3.bandStart_lt_half l
    have hR_le1 : bS l ≤ 1 := hR_lt_half.le.trans (by norm_num)
    let NearM : Set κ := {k : κ | (pre.closedEnvelope k ∩ Set.range (W₀ l).framing).Nonempty}
    have hNearM_fin : NearM.Finite :=
      pre.env_lf.finite_nonempty_inter_compact (isCompact_range (W₀ l).framing.continuous)
    let : Fintype NearM := hNearM_fin.fintype
    let mE : ℕ := Fintype.card (NearM × Bool)
    let eE : Fin mE ≃ NearM × Bool := (Fintype.equivFin (NearM × Bool)).symm
    have hThin := fun j : Fin mE =>
      swarmW13_part2C_thin_disc_bdy_avoid_closed (swarmW13_part2C_Mdisc pre (eE j).1.1 (eE j).2)
        (isCompact_range (W₀ l).core.continuous).isClosed fun u hu ⟨x, hx⟩ => by
          have hmc : ∀ s : Bool, (swarmW13_part2C_Mdisc pre (eE j).1.1 s).core u =
              (if s then (pre.MB_par (eE j).1.1).core else (pre.MA_par (eE j).1.1).core) u :=
            fun s => by cases s <;> rfl
          exact (pre.W_avoid_chart_rib_and_Mcollar (eE j).1.1 l x).2 (eE j).2 u (by linarith)
            (hx.trans (hmc (eE j).2))
    choose bE E hE_core hE_map hE_bdy using hThin
    let Z_avoid : Set M := ⋃ j : Fin mE,
      (swarmW13_part2C_Mdisc pre (eE j).1.1 (eE j).2).core ''
        {u : ClosedD2 | u.1 ∈ pre.M_bad (eE j).1.1 (eE j).2}
    have hZ_fin : Z_avoid.Finite := Set.finite_iUnion fun j =>
      ((pre.M_bad_fin (eE j).1.1 (eE j).2).preimage
        (fun a _ b _ h => Subtype.ext h)).image _
    let ClAll : Set M :=
      stage3WhitneyObstacle P fb.B.S3.S.F' ∪
      (⋃ m : {m : κ // m ≠ l}, Set.range (fb.B.S3.S.outerCollar m.1).collarMap) ∪
      (⋃ m : {m : κ // m ≠ l}, Corner4 m.1) ∪
      (⋃ m : κ, ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
      (⋃ k : κ, (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA) ∪
        ⋃ s : Bool, (swarmW13_part2C_Mdisc pre k s).core ''
          {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖})
    have hClAll_cl : IsClosed ClAll :=
      (((hObs_cl.union ((fb.B.S3.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
          fun m => (hCol_cpt m.1).isClosed)).union
        ((hCorner4_lf.comp_injective Subtype.val_injective).isClosed_iUnion
          fun m => (hCorner4_cpt m.1).isClosed)).union hOuterMer_cl).union hRibMCol_cl
    have hClAll_av : ∀ x : ClosedD2, (W₀ l).core x ∉ ClAll := fun x hm => by
      rcases hm with (((hO | hC) | hF) | hM) | hR
      · exact Set.disjoint_left.mp (W₀ l).disjoint_K ((W₀ l).range_core_subset ⟨x, rfl⟩) hO
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hC
        exact Set.disjoint_left.mp (fb.B.S3.foreign_core_clear l m.1 m.2.symm) ⟨x, rfl⟩ hm
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hF
        exact Set.disjoint_left.mp (fb.Q.hQNF_foreign m.1 l m.2) hm ⟨x, rfl⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hM; obtain ⟨b, p, _, hp⟩ := Set.mem_iUnion.mp hm
        cases b
        · exact Set.disjoint_left.mp (fb.B.hmerA_raw_disj_whitney m l) ⟨p, hp⟩ ⟨x, rfl⟩
        · exact Set.disjoint_left.mp (fb.B.hmerB_raw_disj_whitney m l) ⟨p, hp⟩ ⟨x, rfl⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hR
        rcases hk with hrib | hmc
        · exact (pre.W_avoid_chart_rib_and_Mcollar k l x).1 hrib
        · obtain ⟨s, u, hu, heq⟩ := Set.mem_iUnion.mp hmc
          exact (pre.W_avoid_chart_rib_and_Mcollar k l x).2 s u hu (by cases s <;> exact heq.symm)
    let ClInt : Set M := (fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf
    have hClInt_cl : IsClosed ClInt :=
      (isCompact_outerCollarClosedHalf.image
        (fb.B.S3.S.outerCollar l).isEmbedding.continuous).isClosed
    have hClInt_av : ∀ x : ClosedD2, ‖x.1‖ < bS l → (W₀ l).core x ∉ ClInt := fun x hx =>
      fb.B.S3.central_core_clear l x (hx.trans (hR_lt_half.trans (by norm_num)))
    have hBand_av : ∀ x : ClosedD2, ‖x.1‖ < bS l →
        (W₀ l).core x ∉ (W₀ l).framing '' {q : StandardHandle | bS l ≤ ‖(q.1 : Euc 2)‖} := by
      rintro x hx ⟨q, hqB, hqEq⟩
      by_cases hq2 : (q.2 : Euc 2) = 0
      · have hc : (W₀ l).framing q = (W₀ l).core q.1 := by
          change (W₀ l).framing (q.1, q.2) = (W₀ l).framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          congr 1; exact Prod.ext rfl (Subtype.ext hq2)
        have hne : q.1 ≠ x := fun h => by
          have : ‖(q.1 : Euc 2)‖ = ‖(x : Euc 2)‖ := congrArg (fun a : ClosedD2 => ‖(a : Euc 2)‖) h
          linarith [show bS l ≤ ‖(q.1 : Euc 2)‖ from hqB]
        have hlt : ‖(q.1 : Euc 2)‖ < bS l :=
          (fb.W_self_band_clear l q.1 x hne (hc.symm.trans hqEq)).1
        linarith [show bS l ≤ ‖(q.1 : Euc 2)‖ from hqB]
      · exact hq2 (congrArg (fun p : StandardHandle => (p.2 : Euc 2))
          (fb.B.S3.band_regular_injective l q (x, ⟨0, mem_closedBall_self zero_le_one⟩)
            (Or.inr hqB) (Or.inl rfl) (Or.inl hq2) hqEq))
    have hE_cent : ∀ j (x u : ClosedD2), (W₀ l).core x = (E j).core u →
        ‖x.1‖ < bS l ∧ ‖u.1‖ < 1 := fun j x u hEq => by
      rw [hE_core j] at hEq; constructor
      · by_contra hge; push Not at hge
        refine Set.disjoint_left.mp (pre.M_par_avoid_whitney_band (eE j).1.1 l) ?_
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩
        change (W₀ l).core x ∈ _; rw [hEq]
        cases (eE j).2
        · exact Or.inl ((pre.MA_par _).range_core_subset ⟨u, rfl⟩)
        · exact Or.inr ((pre.MB_par _).range_core_subset ⟨u, rfl⟩)
      · by_contra hge; push Not at hge
        have hmc : ∀ s : Bool, (swarmW13_part2C_Mdisc pre (eE j).1.1 s).core u =
            (if s then (pre.MB_par (eE j).1.1).core else (pre.MA_par (eE j).1.1).core) u :=
          fun s => by cases s <;> rfl
        exact (pre.W_avoid_chart_rib_and_Mcollar (eE j).1.1 l x).2 (eE j).2 u (by linarith)
          (hEq.trans (hmc (eE j).2))
    have hZ_sub_E : ∀ z ∈ Z_avoid, ∃ j u, (E j).core u = z := fun z hz => by
      obtain ⟨j, u, _, hu⟩ := Set.mem_iUnion.mp hz; exact ⟨j, u, by rw [hE_core j]; exact hu⟩
    let K_prot : Set (Euc 2) := (fun x : ClosedD2 => x.1) ''
      {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ bS l ∧ (W₀ l).core x ∈ Corner4 l}
    have hKprot_cpt : IsCompact K_prot :=
      (((isClosed_le continuous_subtype_val.norm continuous_const).inter
        ((hCorner4_cpt l).isClosed.preimage (W₀ l).core.continuous)).isCompact).image
        continuous_subtype_val
    obtain ⟨δ_inj, _, ε_inj, hε_inj_pos, hinj⟩ :=
      disc_uniform_local_inj (W₀ l) (fb.B.S3.S.whitney_bij_fderiv l)
    let BadSelf : Set (Euc 2) := (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
      {p : ClosedD2 × ClosedD2 | δ_inj ≤ ‖p.1.1 - p.2.1‖ ∧ (W₀ l).core p.1 = (W₀ l).core p.2}
    have hBadSelf_cl : IsClosed BadSelf :=
      (((isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm).inter
        (isClosed_eq ((W₀ l).core.continuous.comp continuous_fst)
          ((W₀ l).core.continuous.comp continuous_snd))).isCompact.image
        (continuous_subtype_val.comp continuous_fst)).isClosed
    let BadImg : Set M := (⋃ j : Fin mE, Set.range (E j).core) ∪ Z_avoid ∪ ClInt
    have hBadImg_cl : IsClosed BadImg :=
      ((isClosed_iUnion_of_finite fun j => (isCompact_range (E j).core.continuous).isClosed).union
        hZ_fin.isClosed).union hClInt_cl
    let U_cut : Set (Euc 2) :=
      (BadSelf ∪ (fun x : ClosedD2 => x.1) '' ((W₀ l).core ⁻¹' BadImg))ᶜ
    have hUcut_open : IsOpen U_cut := (hBadSelf_cl.union
      ((hBadImg_cl.preimage (W₀ l).core.continuous).isCompact.image continuous_subtype_val).isClosed).isOpen_compl
    have hKprot_av_E : ∀ j (x u : ClosedD2), x.1 ∈ K_prot → (W₀ l).core x ≠ (E j).core u := by
      rintro j x u ⟨a, ⟨_, haC⟩, hax⟩ hEq
      have hxa : x = a := Subtype.ext hax.symm; subst hxa
      rw [hE_core j] at hEq
      refine Set.disjoint_left.mp (pre.M_par_avoid_corner_W (eE j).1.1 l (eE j).2) ?_ haC
      refine ⟨?_, ⟨x, rfl⟩⟩; rw [hEq]
      cases (eE j).2
      · exact (pre.MA_par _).range_core_subset ⟨u, rfl⟩
      · exact (pre.MB_par _).range_core_subset ⟨u, rfl⟩
    have hKprot_sub : K_prot ⊆ U_cut := fun _ hu hbad => by
      rcases hbad with ⟨⟨x, y⟩, ⟨hsep, hEq⟩, rfl⟩ | ⟨x, hxB, rfl⟩
      · obtain ⟨a, ⟨_, z, hz4, hza⟩, hax⟩ := hu
        have hxa : x = a := Subtype.ext hax.symm; subst hxa
        have hne : x ≠ y := fun h => by rw [h, sub_self, norm_zero] at hsep; linarith
        exact hne (fb.hQNF_own_inj l x y z hz4 hza.symm (hEq.symm.trans hza.symm))
      · rcases hxB with (hE | hZ) | hI
        · obtain ⟨j, u, huE⟩ := Set.mem_iUnion.mp hE; exact hKprot_av_E j x u hu huE.symm
        · obtain ⟨j, u, huE⟩ := hZ_sub_E _ hZ; exact hKprot_av_E j x u hu huE.symm
        · obtain ⟨a, ⟨ha_le, _⟩, hax⟩ := hu
          have hxa : x = a := Subtype.ext hax.symm; subst hxa
          exact fb.B.S3.central_core_clear l x (ha_le.trans_lt (hR_lt_half.trans (by norm_num))) hI
    obtain ⟨U_fix, K_cut, χ, B_χ, hUfix_open, hKprot_Ufix, hKcut_cpt, _, hKcut_Ucut,
        hχ_cd, hχ_Icc, hχ_zero, hχ_one, hBχ_pos, hBχ_le⟩ :=
      swarmW13_exists_compact_cutoff hKprot_cpt hUcut_open hKprot_sub
    have hOut_cpt : IsCompact {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ bS l ∧ x.1 ∉ U_fix} :=
      ((isClosed_le continuous_subtype_val.norm continuous_const).inter
        (hUfix_open.isClosed_compl.preimage continuous_subtype_val)).isCompact
    obtain ⟨δ_out, hδout_pos, hδout⟩ : ∃ δ > 0, ∀ x : ClosedD2, ‖x.1‖ ≤ bS l → x.1 ∉ U_fix →
        ∀ y, dist y ((W₀ l).core x) < δ → y ∉ Corner4 l := by
      have hcov : ∀ x : {x : ClosedD2 | ‖(x : Euc 2)‖ ≤ bS l ∧ x.1 ∉ U_fix},
          ∃ (V : Set ClosedD2) (δ : ℝ), IsOpen V ∧ x.1 ∈ V ∧ 0 < δ ∧
            ∀ z ∈ V, ∀ y, dist y ((W₀ l).core z) < δ → y ∉ Corner4 l := fun x => by
        have hnc : (W₀ l).core x.1 ∉ Corner4 l := fun hc => x.2.2 (hKprot_Ufix ⟨x.1, ⟨x.2.1, hc⟩, rfl⟩)
        obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.mp (hCorner4_cpt l).isClosed.isOpen_compl _ hnc
        exact ⟨(W₀ l).core ⁻¹' Metric.ball ((W₀ l).core x.1) (ρ / 2), ρ / 2,
          Metric.isOpen_ball.preimage (W₀ l).core.continuous, Metric.mem_ball_self (half_pos hρ),
          half_pos hρ, fun z hz y hy => hB (Metric.mem_ball.mpr
            ((dist_triangle y ((W₀ l).core z) ((W₀ l).core x.1)).trans_lt
              (by linarith [Metric.mem_ball.mp hz])))⟩
      choose V δ hVo hxV hδ hsub using hcov
      obtain ⟨s, hs⟩ := hOut_cpt.elim_finite_subcover V hVo fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV ⟨x, hx⟩⟩
      have hfm := swarmW13_part2C_fold_min s (1 : ℝ) δ zero_lt_one hδ
      refine ⟨s.fold min 1 δ, hfm.1, fun x hxb hxu y hy => ?_⟩
      obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.mp (hs ⟨hxb, hxu⟩)
      exact hsub a x hxa y (hy.trans_le (hfm.2.2 a has))
    have hBR0 : BandRadialScaled (W₀ l) (W₀ l) (bS l) :=
      ⟨0, hR_pos, fun p _ => ⟨p.2, le_rfl, rfl⟩⟩
    obtain ⟨D', hD'_sub, hD'_col, hD'_BR, hD'_bAv, hD'_Ufix, hD'_dist, hD'_bij, hD'_selfC, _, _,
        hD'_Etr, hD'_Z, hD'_all, hD'_int, _⟩ :=
      swarmW13_cutoff_make_transverse_to_discs_and_avoid P.orient E hZ_fin (W₀ l) (W₀ l)
        hR_pos hR_le1 (fb.B.S3.S.whitney_bij_fderiv l) hBR0 (fun _ _ => rfl) hBand_av
        (fb.B.S3.band_regular_injective l) (fb.W_self_band_clear l) (fb.W_self_band_clear l)
        (fun x y hxy hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (fb.B.S3.whitney_transverse l l x y (fun h => hxy (congrArg Prod.snd h))))
        hE_cent hE_bdy
        (fun x hx => by obtain ⟨j, u, hu⟩ := hZ_sub_E _ hx; exact (hE_cent j x u hu.symm).1)
        hClAll_cl hClAll_av hClInt_cl hClInt_av
        hKcut_cpt hχ_cd hχ_Icc hχ_zero hχ_one hBχ_pos hBχ_le
        (fun x y hxK hxy hEq => by
          have hsep : δ_inj ≤ ‖x.1 - y.1‖ := by
            by_contra hlt; push Not at hlt
            exact hinj (fun _ => 0) contDiff_const (fun _ _ => by simp [hε_inj_pos])
              (fun _ _ => by rw [fderiv_const_apply]; simp [hε_inj_pos]) x y hlt hxy
              ((swarmW13_disc_extMap_core (W₀ l) x).trans (hEq.trans (swarmW13_disc_extMap_core (W₀ l) y).symm))
          exact hKcut_Ucut hxK (Or.inl ⟨(x, y), ⟨hsep, hEq⟩, rfl⟩))
        (fun j x u hxK hEq => hKcut_Ucut hxK (Or.inr ⟨x, Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, u, hEq.symm⟩)), rfl⟩))
        (fun x hxK hxZ => hKcut_Ucut hxK (Or.inr ⟨x, Or.inl (Or.inr hxZ), rfl⟩))
        (fun x hxK hxI => hKcut_Ucut hxK (Or.inr ⟨x, Or.inr hxI, rfl⟩))
        hδout_pos
    have hNear_of_hit : ∀ k side (x u : ClosedD2),
        D'.core x = (swarmW13_part2C_Mdisc pre k side).core u → k ∈ NearM := fun k side x u hEq =>
      ⟨D'.core x,
        by rw [hEq]; cases side
           · exact Or.inl (Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩))
           · exact Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩)),
        hD'_sub (D'.range_core_subset ⟨x, rfl⟩)⟩
    refine ⟨D', hD'_sub, hD'_col, hD'_BR, hD'_bAv, hD'_bij, hD'_selfC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hxC
      by_cases hb : bS l ≤ ‖(x : Euc 2)‖
      · exact hD'_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hb
      · have := hD'_Ufix x.1 (hKprot_Ufix ⟨x, ⟨(not_le.mp hb).le, hxC⟩, rfl⟩)
        rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at this
    · intro x hxC
      by_cases hb : bS l ≤ ‖(x : Euc 2)‖
      · exact hD'_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hb
      · have hxU : x.1 ∈ U_fix := by
          by_contra hnu; exact hδout x (not_le.mp hb).le hnu (D'.core x) (hD'_dist x) hxC
        have := hD'_Ufix x.1 hxU
        rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at this
    · intro x hxb hxC
      exact Filter.eventually_of_mem (hUfix_open.mem_nhds (hKprot_Ufix ⟨x, ⟨hxb, hxC⟩, rfl⟩)) hD'_Ufix
    · intro m hlm; rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hm
      exact hD'_all x (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hlm.symm⟩, hm⟩)))))
    · intro x hx1 hm
      by_cases hb : bS l ≤ ‖(x : Euc 2)‖
      · rw [show D'.core x = (W₀ l).core x from hD'_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hb] at hm
        exact fb.B.S3.central_core_clear l x hx1 hm
      · exact hD'_int x (not_le.mp hb) hm
    · intro k hkl; rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hm
      exact hD'_all x (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, hm⟩))))
    · intro k b; rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hm
      exact hD'_all x (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, hm⟩⟩)))
    · intro k x
      refine ⟨fun hr => hD'_all x (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inl hr⟩)),
        fun side u hu heq => hD'_all x (Or.inr (Set.mem_iUnion.mpr
          ⟨k, Or.inr (Set.mem_iUnion.mpr ⟨side, u, hu, heq.symm⟩)⟩))⟩
    · intro k side x u hEq
      have hcEq : D'.core x = (swarmW13_part2C_Mdisc pre k side).core u := by
        simpa only [discCoreMap4D_eq_core] using hEq
      let j := eE.symm (⟨k, hNear_of_hit k side x u hcEq⟩, side)
      have hj : eE j = (⟨k, hNear_of_hit k side x u hcEq⟩, side) := Equiv.apply_symm_apply _ _
      have hsgn := hD'_Etr j x u (by rw [hE_core j, hj]; exact hcEq)
      rw [hE_map j, hj] at hsgn
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp hsgn hEq
    · intro k side x u hEq hbad
      let j := eE.symm (⟨k, hNear_of_hit k side x u hEq⟩, side)
      have hj : eE j = (⟨k, hNear_of_hit k side x u hEq⟩, side) := Equiv.apply_symm_apply _ _
      refine Set.disjoint_left.mp hD'_Z ⟨x, rfl⟩ (Set.mem_iUnion.mpr ⟨j, ?_⟩)
      rw [hj]; exact ⟨u, hbad, hEq.symm⟩
  choose W_s0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 using hOne
  exact ⟨⟨W_s0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun k l h => h12 l k h, fun k l b => h13 l k b, fun k l x => h14 l k x, h15, h16⟩⟩

end Step0Transverse

end Poincare4DModern.Core
