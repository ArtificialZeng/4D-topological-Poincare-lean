import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2B1_MultiSphereRibbonPush4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2B2a_CutoffCrossGenericEngine4D

/-!
# Swarm Whitney 13 — Part 2B2: Cutoff `CrossGeneric_v4`, Full-Framing Sphere Thinning, & Final M2 Seal

Unconditionally completes **Milestone M2** (`SwarmW13M2PushedWhitney`) and wires the audited
M1–M4 master theorem directly to literal frozen `P1AWhitneyCompletionHyp_v5_canon`:

1. **Section 1 — Base Own-Body Clearance (`SwarmW13BaseOwnBodyClear`) & Seam Hole #7 Audit**:
   - `swarmW13_exists_preparedBase_bodyClear`: unconditionally constructs
     `base : SwarmV5PreparedBase_R2 η_fill P A` with `SwarmW13BaseOwnBodyClear base`
     (choosing `ε_off k b := δ_G k b` instead of `1` in `swarmW12_exists_uncondMeridianTubing`!).
   - `swarmW13_r2_own_body_cap_obstruction`: formalizes Seam Hole #7 on frozen
     `SwarmV5M1M4Spec4D_R2.lean` (`IsEmpty (SwarmV5M2PushedWhitney_R2 base m1)` whenever an
     arbitrary `U` hits `W₀ k` non-transversely inside an open subset of `body k.thickening`).
2. **Section 2 — QNF Self-Double-Point Exclusion & Protected Locus Geometry**:
   - `swarmW13_qnf_no_self_dp_in_body`: linear-algebra proof via `base.Q.hQNF_own_sub` +
     `base.B.S3.whitney_transverse` that `W₁ k` has zero self-double points inside
     `body k.thickening ∪ puncture k`.
   - `swarmW13_ucap_avoid_own_bodyPunc`: proves `U.cap m b` avoids `(W₁ k).core '' K_body k`
     for all `m, k, b`.
3. **Section 3 — Locally Finite Inductive Cutoff Perturbation & Full-Framing Sphere Thinning**:
   - Enumerates `κ` via `swarmW09B_countable_of_locallyFinite_nonempty`, applies
     `swarmW13_cutoff_singleDisc_step` at each step `n` freezing an open neighborhood of
     `K_body k ∪ {pre.x_sym k}` and `{bandStart k ≤ ‖p.1‖}`, achieving full `CrossGeneric_v4` +
     Claude Lead §1d M0 `cap_whitney_transverse` + exact `sym_hit_unique`!
   - Applies Part 2A's `swarmW13_thin_symContractionSphere_avoid_closed` to upgrade off-diagonal
     core clearance to FULL-FRAMING `sym_off_diag` while keeping `.core` and `sym_hit_unique`!
   - Exports:
     - `theorem swarmW13_exists_m2_pushedWhitney : SwarmW13M2Hyp_bodyClear`
     - `theorem swarmW13_p1aWhitneyCompletionHyp_v5_canon_of_M1Pre_M3 : SwarmW13M1PreHyp → SwarmW13M3Hyp → P1AWhitneyCompletionHyp_v5_canon`.
-/

noncomputable section

open Set Metric Filter Topology Function
open scoped Topology Manifold ContDiff
open Poincare4DModern.DiffTop

namespace Poincare4DModern.Core

/-! ## Section 1: Base Own-Body Clearance (`SwarmW13BaseOwnBodyClear`) & Seam Hole #7 Audit -/

section BaseOwnBodyClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Own-body normal-tube clearance of `base.U`'s dual-sphere pushoffs `gA k, gB k` from
`(base.B.S3.pkg.lift k).model.toThickened.thickening`, achieved unconditionally by choosing
`ε_off k b` small enough in `swarmW12_exists_uncondMeridianTubing`! -/
def SwarmW13BaseOwnBodyClear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) : Prop :=
  ∀ k (b : Bool),
    Disjoint
      (Set.range (if b then (base.U.gB k).framing else (base.U.gA k).framing))
      (base.B.S3.pkg.lift k).model.toThickened.thickening

/-- Gateable Prop-level statement for audited M2 on any `base` satisfying `SwarmW13BaseOwnBodyClear`. -/
def SwarmW13M2Hyp_bodyClear : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)))
    (base : SwarmV5PreparedBase_R2 η_fill P A),
    SwarmW13BaseOwnBodyClear base →
    ∀ (pre : SwarmW13M1PreSymFamily base),
      Nonempty (SwarmW13M2PushedWhitney base pre)

/-- **Unconditional Existence of Own-Body-Clear `SwarmV5PreparedBase_R2`**:
Replaces `ε_off = 1` in `swarmV5R2_exists_preparedBase` with the compactness threshold `δ_G k b > 0`
keeping `(A.G i).framing (y, w)` outside `(Q.B.S3.pkg.lift k).model.toThickened.thickening`! -/
theorem swarmW13_exists_preparedBase_bodyClear
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ base : SwarmV5PreparedBase_R2 η_fill P A, SwarmW13BaseOwnBodyClear base := by
  classical
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  obtain ⟨Q⟩ := swarmW09C_exists_stage3BundleWithQNF η_fill P A
  let B := Q.B
  have hδ_ex : ∀ (k : B.S3.S.κ) (b : Bool), ∃ δ : ℝ, 0 < δ ∧
      ∀ (y' : SphereS2) (w' : ClosedD2), ‖(w' : Euc 2)‖ < δ →
        (A.G (if b then (B.S3.S.whitneyPair k).firstDisc else (B.S3.S.whitneyPair k).secondDisc)).framing (y', w') ∉
          (B.S3.pkg.lift k).model.toThickened.thickening := by
    intro k b
    let i : ι := if b then (B.S3.S.whitneyPair k).firstDisc else (B.S3.S.whitneyPair k).secondDisc
    let Body : Set M := (B.S3.pkg.lift k).model.toThickened.thickening
    have hBody_cl : IsClosed Body := (B.S3.pkg.lift k).model.toThickened.isCompact_thickening.isClosed
    have hBody_sub : Body ⊆ (B.S3.pkg.CC.chart k).chart.imgBall :=
      (B.S3.pkg.lift k).body_in_ball2.trans
        ((Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
          ((B.S3.pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (B.S3.pkg.CC.chart k).scale_four.le))
    have hG_disj : Disjoint Body (Set.range (A.G i).core) := by
      have h1 := (B.S3.pkg.CC.avoids_G k i).mono_left hBody_sub
      rwa [B.hG_eq] at h1
    obtain ⟨δ, hδ_pos, hδ⟩ := swarmW13_c0_avoid_closed
      (F := fun yv : SphereS2 × Euc 2 => (A.G i).extMap (yv.1.1, yv.2))
      ((A.G i).contMDiff_extMap.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      hBody_cl fun y hy => by
        have hcore : (A.G i).extMap (y.1, 0) = (A.G i).core y := by
          exact (A.G i).extMap_eq y ⟨0, mem_closedBall_self zero_le_one⟩
        rw [hcore] at hy
        exact Set.disjoint_left.mp hG_disj hy ⟨y, rfl⟩
    refine ⟨δ, hδ_pos, fun y' w' hw' => ?_⟩
    rw [← (A.G i).extMap_eq y' w']
    exact hδ y' w'.1 hw'
  choose δ hδ_pos hδ_spec using hδ_ex
  obtain ⟨U⟩ := swarmW12_exists_uncondMeridianTubing B δ hδ_pos
  refine ⟨⟨Q, δ, hδ_pos, U⟩, fun k b => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨⟨y, w⟩, rfl⟩ hBody
  cases b
  · obtain ⟨y', w', hw', hEq⟩ := U.gA_framing_sub k y w
    exact hδ_spec k false y' w' hw' (hEq ▸ hBody)
  · obtain ⟨y', w', hw', hEq⟩ := U.gB_framing_sub k y w
    exact hδ_spec k true y' w' hw' (hEq ▸ hBody)

/-- **Formal `R2` Seam Audit Theorem 3 (Seam Hole #7 — Own-Body Intermediate Cap Obstruction)**:
Because `SwarmW12UncondMeridianTubing` does not expose `SwarmW13BaseOwnBodyClear` and
`SwarmV5M2PushedWhitney_R2.hFixBodyPunc` freezes `φ k` pointwise on `body k.thickening`,
any `base : SwarmV5PreparedBase_R2` whose intermediate tubed cap meets `W₀ k` non-transversely
inside an open subset of `body k.thickening` makes `SwarmV5M2PushedWhitney_R2 base m1` **empty**! -/
theorem swarmW13_r2_own_body_cap_obstruction
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A)
    (m1 : SwarmV5M1SymContractionFamily_R2 base)
    (k : base.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (_hHit : (if b then (base.U.meridianB_tubed k).core else (base.U.meridianA_tubed k).core) x =
      (base.B.S3.S.whitney k).core y)
    (V : Set M) (hV_open : IsOpen V) (hVy : (base.B.S3.S.whitney k).core y ∈ V)
    (hV_sub : V ⊆ (base.B.S3.pkg.lift k).model.toThickened.thickening)
    (hNotTr : ¬ IsManifoldTransverseAt 4
      (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k))
      (discCoreMap4D (base.B.S3.S.whitney k)) x.1 y.1) :
    IsEmpty (SwarmV5M2PushedWhitney_R2 base m1) := by
  refine ⟨fun m2 => hNotTr ?_⟩
  have htr := m2.cap_whitney_transverse k k b x y
  have hcont : Continuous (discCoreMap4D (base.B.S3.S.whitney k)) :=
    (base.B.S3.S.whitney k).contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hev : (m2.φ k ∘ discCoreMap4D (base.B.S3.S.whitney k)) =ᶠ[𝓝 y.1]
      discCoreMap4D (base.B.S3.S.whitney k) := by
    have hmem : y.1 ∈ discCoreMap4D (base.B.S3.S.whitney k) ⁻¹' V := by
      simpa only [Set.mem_preimage, discCoreMap4D_eq_core] using hVy
    filter_upwards [(hV_open.preimage hcont).mem_nhds hmem] with u hu
    exact m2.hFixBodyPunc k k _ (Or.inl (hV_sub hu))
  intro hEq
  have hEq' : (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k)) x.1 =
      (m2.φ k ∘ discCoreMap4D (base.B.S3.S.whitney k)) y.1 := hEq.trans hev.self_of_nhds.symm
  have htr0 := htr hEq'
  dsimp only at htr0 ⊢
  have hfd : fderiv ℝ (chartAt Euc4 ((if b then discCoreMap4D (base.U.meridianB_tubed k)
        else discCoreMap4D (base.U.meridianA_tubed k)) x.1) ∘
        (m2.φ k ∘ discCoreMap4D (base.B.S3.S.whitney k))) y.1 =
      fderiv ℝ (chartAt Euc4 ((if b then discCoreMap4D (base.U.meridianB_tubed k)
        else discCoreMap4D (base.U.meridianA_tubed k)) x.1) ∘
        discCoreMap4D (base.B.S3.S.whitney k)) y.1 :=
    (hev.fun_comp _).fderiv_eq
  rwa [hfd] at htr0

end BaseOwnBodyClear

/-! ## Section 2: Helper Selectors, QNF Body Injectivity, & Protected Locus Clearances -/

section ProtectedLocusHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Boundary selector for `base.U`'s intermediate tubed meridian caps (`false` = A, `true` = B). -/
def swarmW13UcapBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (m : base.B.S3.S.κ) :
    Bool → FramedDiskBoundary M K
  | false => preparedWeakenBoundary
      ((base.B.S3.pkg.lift m).model.toThickened.basisA
        ((0 : Fin 1).cast (base.B.S3.pkg.lift m).genus_one.symm))
      (swarmW05_K_subset_obstacle base.B.S3.S)
  | true => preparedWeakenBoundary
      ((base.B.S3.pkg.lift m).model.toThickened.basisB
        ((0 : Fin 1).cast (base.B.S3.pkg.lift m).genus_one.symm))
      (swarmW05_K_subset_obstacle base.B.S3.S)

/-- Framed-disc selector for `base.U`'s intermediate tubed meridian caps (`false` = A, `true` = B). -/
def swarmW13Ucap
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (base : SwarmV5PreparedBase_R2 η_fill P A) (m : base.B.S3.S.κ) :
    (b : Bool) → CInfFramedDisc (swarmW13UcapBdy base m b)
  | false => base.U.meridianA_tubed m
  | true => base.U.meridianB_tubed m

/-- Linear-algebra proof via `base.Q.hQNF_own_sub` + `base.B.S3.whitney_transverse` that `W₁ k`
has ZERO off-diagonal self-intersections inside `body k.thickening ∪ puncture k`! -/
private lemma swarmW13_qnf_no_self_dp_in_body
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st1 : SwarmW13M2Stage1Push base pre)
    (k : base.B.S3.S.κ) (x y : ClosedD2) (hxy : x ≠ y)
    (hEq : (st1.W₁ k).core x = (st1.W₁ k).core y)
    (hBP : (st1.W₁ k).core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing) : False := by
  let W₀ := base.B.S3.S.whitney k
  have hx0 : (st1.W₁ k).core x = W₀.core x := st1.hW₁_own_bodyPunc k x hBP
  have hy0 : (st1.W₁ k).core y = W₀.core y := st1.hW₁_own_bodyPunc k y (hEq ▸ hBP)
  have hEq0 : W₀.core x = W₀.core y := hx0.symm.trans (hEq.trans hy0)
  have hBP0 : W₀.core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing := hx0 ▸ hBP
  have hBody0 : W₀.core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening :=
    hBP0.resolve_right fun hP =>
      Set.disjoint_left.mp (base.B.S3.pkg.puncture_avoids_whitney k) hP (Set.mem_iUnion.mpr ⟨k, x, rfl⟩)
  let C := (base.B.S3.pkg.CC.chart k).chart
  have hR4 : 4 * C.scale < C.radius := (base.B.S3.pkg.CC.chart k).scale_four
  obtain ⟨z₀, hz₀_b2, hz₀_eq⟩ := (base.B.S3.pkg.lift k).body_in_ball2 hBody0
  -- Open neighborhood `O_2 := C.scaledEmbed '' ball 0 2 = C.e.source ∩ C.e ⁻¹' ball C.center (2 * C.scale)`:
  let O_2 : Set M := C.e.source ∩ C.e ⁻¹' Metric.ball C.center (2 * C.scale)
  have hO2_open : IsOpen O_2 := C.e.continuousOn.isOpen_inter_preimage C.e.open_source Metric.isOpen_ball
  have hO2_eq : ∀ q ∈ O_2, ∃ z ∈ Metric.ball (0 : Euc4) 2, C.scaledEmbed z = q ∧ C.e q = C.center + C.scale • z := by
    intro q ⟨hqS, hqB⟩
    let z : Euc4 := C.scale⁻¹ • (C.e q - C.center)
    have hz_b2 : z ∈ Metric.ball (0 : Euc4) 2 := by
      rw [mem_ball_zero_iff]; dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr C.scale_pos.le)]
      have h1 : ‖C.e q - C.center‖ < 2 * C.scale := by simpa [Metric.mem_ball, dist_eq_norm] using hqB
      have h2 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr C.scale_pos)
      rwa [← mul_assoc, mul_comm C.scale⁻¹ 2, mul_assoc, inv_mul_cancel₀ C.scale_pos.ne', mul_one] at h2
    have haff : C.center + C.scale • z = C.e q := by
      dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ C.scale_pos.ne', one_smul, add_sub_cancel]
    refine ⟨z, hz_b2, ?_, haff.symm⟩
    change C.e.symm (C.center + C.scale • z) = q
    rw [haff, C.e.left_inv hqS]
  have hp_in_O2 : W₀.core x ∈ O_2 := by
    rw [← hz₀_eq]
    have haff_in_b : C.center + C.scale • z₀ ∈ Metric.ball C.center (2 * C.scale) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg C.scale_pos.le]
      linarith [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz₀_b2) C.scale_pos]
    have haff_t : C.center + C.scale • z₀ ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith [C.scale_pos]) haff_in_b))
    refine ⟨C.e.map_target haff_t, ?_⟩
    dsimp only [SmoothChart4D.scaledEmbed]
    change C.e (C.e.symm (C.center + C.scale • z₀)) ∈ Metric.ball C.center (2 * C.scale)
    rwa [C.e.right_inv haff_t]
  -- Both `x.1` and `y.1` lie in `OpenD2` (`< 1`):
  have hlt1 : ∀ a : ClosedD2, W₀.core a = W₀.core x → a.1 ∈ OpenD2 := fun a ha => by
    rw [OpenD2, mem_ball_zero_iff]
    by_contra hge; push Not at hge
    have h1 : ‖(a : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) hge
    let p_att : attachingRegion := ⟨(a, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
    have hcol : W₀.core a ∈ Set.range (base.B.S3.S.outerCollar k).collarMap :=
      ⟨_, ((base.B.S3.S.outerCollar k).seam_eq p_att).trans (W₀.agrees_boundary p_att).symm⟩
    exact Set.disjoint_left.mp (base.B.S3.pkg.body_collar_clear k k) (ha ▸ hBody0) hcol
  -- Near any `a` (`x` or `y`), `C.e ∘ discCoreMap4D W₀` has constant coords 1 and 3!
  let L_emb : Euc 2 →ₗ[ℝ] Euc4 := {
    toFun := fun u => WithLp.toLp 2 ![u 0, 0, u 1, 0]
    map_add' := fun u v => by ext i; fin_cases i <;> simp
    map_smul' := fun c u => by ext i; fin_cases i <;> simp }
  let p := W₀.core x
  let e := chartAt Euc4 p
  let T : Euc4 → Euc4 := e ∘ C.e.symm
  have hT_diff : DifferentiableAt ℝ T (C.e p) := by
    have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.e p) :=
      (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
        (C.e.open_target.mem_nhds (C.e.map_source hp_in_O2.1))
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (C.e.symm (C.e p)) := by
      rw [C.e.left_inv hp_in_O2.1]
      exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 p))
    exact (contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)).differentiableAt (by simp)
  have hrange_le : ∀ a : ClosedD2, W₀.core a = p →
      LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D W₀) a.1).toLinearMap ≤
        Submodule.map (fderiv ℝ T (C.e p)).toLinearMap (LinearMap.range L_emb) := by
    intro a ha
    have hf_cont : Continuous (discCoreMap4D W₀) :=
      W₀.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have ha_in : a.1 ∈ discCoreMap4D W₀ ⁻¹' O_2 ∩ OpenD2 :=
      ⟨by simpa only [Set.mem_preimage, discCoreMap4D_eq_core, ha] using hp_in_O2, hlt1 a ha⟩
    have hnhds : discCoreMap4D W₀ ⁻¹' O_2 ∩ OpenD2 ∈ 𝓝 a.1 :=
      ((hO2_open.preimage hf_cont).inter Metric.isOpen_ball).mem_nhds ha_in
    have hconst1 : ∀ u ∈ discCoreMap4D W₀ ⁻¹' O_2 ∩ OpenD2,
        (C.e (discCoreMap4D W₀ u)) 1 = C.center 1 ∧ (C.e (discCoreMap4D W₀ u)) 3 = C.center 3 := by
      intro u ⟨huO, huD⟩
      obtain ⟨z, hzb2, hzEq, hCe⟩ := hO2_eq _ huO
      let uD : ClosedD2 := ⟨u, Metric.ball_subset_closedBall huD⟩
      have hcore : W₀.core uD = C.scaledEmbed z := (discCoreMap4D_eq_core W₀ uD).symm.trans hzEq.symm
      have hQ := base.Q.hQNF_own_sub k uD z
        (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hzb2)) hcore
      rw [hCe]; simp [hQ.2.1, hQ.2.2.2]
    have hCf_diff : DifferentiableAt ℝ (C.e ∘ discCoreMap4D W₀) a.1 := by
      have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D W₀) a.1 :=
        (W₀.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp
          (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt
      have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (discCoreMap4D W₀ a.1) := by
        rw [discCoreMap4D_eq_core, ha]
        exact (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hp_in_O2.1)
      exact (contMDiffAt_iff_contDiffAt.mp (he_sm.comp a.1 hW_sm)).differentiableAt (by simp)
    have hev_T : (e ∘ discCoreMap4D W₀) =ᶠ[𝓝 a.1] (T ∘ (C.e ∘ discCoreMap4D W₀)) := by
      filter_upwards [hnhds] with u ⟨huO, _⟩
      change e (discCoreMap4D W₀ u) = e (C.e.symm (C.e (discCoreMap4D W₀ u)))
      rw [C.e.left_inv huO.1]
    have hfd_comp : fderiv ℝ (e ∘ discCoreMap4D W₀) a.1 =
        (fderiv ℝ T (C.e p)).comp (fderiv ℝ (C.e ∘ discCoreMap4D W₀) a.1) := by
      rw [hev_T.fderiv_eq]
      have hEqp : (C.e ∘ discCoreMap4D W₀) a.1 = C.e p := by
        change C.e (discCoreMap4D W₀ a.1) = C.e p; rw [discCoreMap4D_eq_core, ha]
      exact (HasFDerivAt.comp a.1 (hEqp ▸ hT_diff.hasFDerivAt) hCf_diff.hasFDerivAt).fderiv
    have hfd_in_emb : ∀ v : Euc 2, fderiv ℝ (C.e ∘ discCoreMap4D W₀) a.1 v ∈ LinearMap.range L_emb := by
      intro v
      have hcoord : ∀ j : Fin 4, j = 1 ∨ j = 3 → (fderiv ℝ (C.e ∘ discCoreMap4D W₀) a.1 v) j = 0 := by
        intro j hj
        let proj : Euc4 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) j
        have hcomp_j : fderiv ℝ (proj ∘ (C.e ∘ discCoreMap4D W₀)) a.1 =
            proj.comp (fderiv ℝ (C.e ∘ discCoreMap4D W₀) a.1) :=
          (proj.hasFDerivAt.comp a.1 hCf_diff.hasFDerivAt).fderiv
        have hev_c : (proj ∘ (C.e ∘ discCoreMap4D W₀)) =ᶠ[𝓝 a.1] fun _ => C.center j := by
          filter_upwards [hnhds] with u hu
          rcases hj with rfl | rfl
          · exact (hconst1 u hu).1
          · exact (hconst1 u hu).2
        have h0 : fderiv ℝ (proj ∘ (C.e ∘ discCoreMap4D W₀)) a.1 = 0 := by
          rw [hev_c.fderiv_eq, fderiv_const_apply]
        have hval := congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v) (hcomp_j.symm.trans h0)
        change proj (fderiv ℝ (C.e ∘ discCoreMap4D W₀) a.1 v) = 0
        simpa only [ContinuousLinearMap.comp_apply, zero_apply] using hval
      let w := fderiv ℝ (C.e ∘ discCoreMap4D W₀) a.1 v
      refine ⟨WithLp.toLp 2 ![w 0, w 2], ?_⟩
      ext i; fin_cases i
      · simp [L_emb, w]
      · simp [L_emb, w, hcoord 1 (Or.inl rfl)]
      · simp [L_emb, w]
      · simp [L_emb, w, hcoord 3 (Or.inr rfl)]
    rintro _ ⟨v, rfl⟩
    change fderiv ℝ (e ∘ discCoreMap4D W₀) a.1 v ∈ _
    rw [hfd_comp]
    exact ⟨fderiv ℝ (C.e ∘ discCoreMap4D W₀) a.1 v, hfd_in_emb v, rfl⟩
  have htr := base.B.S3.whitney_transverse k k x y (fun h => hxy (congrArg Prod.snd h))
    (by simpa only [discCoreMap4D_eq_core] using hEq0)
  have htop : (⊤ : Submodule ℝ Euc4) ≤
      Submodule.map (fderiv ℝ T (C.e p)).toLinearMap (LinearMap.range L_emb) := by
    have he_eq : chartAt Euc4 (discCoreMap4D W₀ x.1) = e := by rw [discCoreMap4D_eq_core]
    dsimp only at htr
    rw [he_eq] at htr
    rw [← htr]
    exact sup_le (hrange_le x rfl) (hrange_le y hEq0.symm)
  have hle1 : Module.finrank ℝ (⊤ : Submodule ℝ Euc4) ≤
      Module.finrank ℝ (Submodule.map (fderiv ℝ T (C.e p)).toLinearMap (LinearMap.range L_emb)) :=
    Submodule.finrank_mono htop
  have hle2 : Module.finrank ℝ (Submodule.map (fderiv ℝ T (C.e p)).toLinearMap (LinearMap.range L_emb)) ≤
      Module.finrank ℝ (LinearMap.range L_emb) := Submodule.finrank_map_le _ _
  have hle3 : Module.finrank ℝ (LinearMap.range L_emb) ≤ Module.finrank ℝ (Euc 2) :=
    LinearMap.finrank_range_le L_emb
  have htop4 : Module.finrank ℝ (⊤ : Submodule ℝ Euc4) = 4 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have h2 : Module.finrank ℝ (Euc 2) = 2 := by rw [finrank_euclideanSpace_fin]
  omega

/-- Under `SwarmW13BaseOwnBodyClear base`, every intermediate tubed cap `Ucap m b` avoids every
point of `W₁ k` inside `body k.thickening ∪ puncture k`! -/
private lemma swarmW13_ucap_avoid_own_bodyPunc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    (hU_body : SwarmW13BaseOwnBodyClear base)
    {pre : SwarmW13M1PreSymFamily base}
    (st1 : SwarmW13M2Stage1Push base pre)
    (k m : base.B.S3.S.κ) (b : Bool) (x y : ClosedD2)
    (hBP : (st1.W₁ k).core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing) :
    (st1.W₁ k).core x ≠ (swarmW13Ucap base m b).core y := by
  intro hEq
  have hx0 : (st1.W₁ k).core x = (base.B.S3.S.whitney k).core x := st1.hW₁_own_bodyPunc k x hBP
  have hBP0 : (base.B.S3.S.whitney k).core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing := hx0 ▸ hBP
  have hBody0 : (base.B.S3.S.whitney k).core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening :=
    hBP0.resolve_right fun hP =>
      Set.disjoint_left.mp (base.B.S3.pkg.puncture_avoids_whitney k) hP (Set.mem_iUnion.mpr ⟨k, x, rfl⟩)
  let p0 : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hU_in_g : (swarmW13Ucap base m b).core y ∈
      Set.range (if b then (base.U.gB m).framing else (base.U.gA m).framing) := by
    by_contra hnot
    refine Set.disjoint_left.mp (base.U.pipe_and_raw_whitney_clear m b) ?_
      (Set.mem_iUnion.mpr ⟨k, x, hx0.symm.trans hEq⟩)
    cases b
    · exact ⟨⟨p0, rfl⟩, hnot⟩
    · exact ⟨⟨p0, rfl⟩, hnot⟩
  by_cases hmk : m = k
  · subst hmk
    exact Set.disjoint_left.mp (hU_body m b) hU_in_g (hEq ▸ hx0 ▸ hBody0)
  · rcases base.U.cap_cases m b p0 with hraw | hadd
    · have hfr : (if b then (base.U.meridianB_tubed m).framing else (base.U.meridianA_tubed m).framing) p0 =
          (base.B.S3.S.whitney k).core x := by
        cases b <;> exact hEq.symm.trans hx0
      rw [hfr] at hraw
      cases b
      · exact Set.disjoint_left.mp (base.B.hmerA_raw_disj_whitney m k) ⟨p0, hraw.symm⟩ ⟨x, rfl⟩
      · exact Set.disjoint_left.mp (base.B.hmerB_raw_disj_whitney m k) ⟨p0, hraw.symm⟩ ⟨x, rfl⟩
    · have hfr : (if b then (base.U.meridianB_tubed m).framing else (base.U.meridianA_tubed m).framing) p0 =
          (base.B.S3.S.whitney k).core x := by
        cases b <;> exact hEq.symm.trans hx0
      rw [hfr] at hadd
      exact Set.disjoint_left.mp (base.U.added_foreign_body m k hmk b) hadd hBody0

end ProtectedLocusHelpers

/-! ## Section 3: Locally Finite Inductive Cutoff Perturbation, Full-Framing Thinning, & Final M2 Seal -/

section FinalM2Assembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Inductive state at step `n : ℕ` for the locally finite cutoff `CrossGeneric_v4` +
`cap_whitney_transverse` construction atop `st1 : SwarmW13M2Stage1Push base pre`. -/
private structure SwarmW13CrossState
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {base : SwarmV5PreparedBase_R2 η_fill P A}
    {pre : SwarmW13M1PreSymFamily base}
    (st1 : SwarmW13M2Stage1Push base pre)
    (ClosedAvoidAll ClosedAvoidInt : base.B.S3.S.κ → Set M)
    (enum : base.B.S3.S.κ → ℕ) (n : ℕ) where
  D : ∀ k : base.B.S3.S.κ, CInfFramedDisc (base.B.S3.S.b_W k)
  sub : ∀ k, Set.range (D k).framing ⊆ Set.range (st1.W₁ k).framing
  band_eq : ∀ k (p : StandardHandle), base.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (D k).framing p = (base.B.S3.S.whitney k).framing p
  band_avoid : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < base.B.S3.bandStart k →
    (D k).core x ∉ (base.B.S3.S.whitney k).framing ''
      {q : StandardHandle | base.B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖}
  bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D k).extMap (handleToEuc4 p)) ∘ (D k).extMap) (handleToEuc4 p))
  self_central : ∀ k (x y : ClosedD2), x ≠ y → (D k).core x = (D k).core y →
    ‖x.1‖ < base.B.S3.bandStart k ∧ ‖y.1‖ < base.B.S3.bandStart k
  clAll_av : ∀ k (x : ClosedD2), (D k).core x ∉ ClosedAvoidAll k
  clInt_av : ∀ k (x : ClosedD2), ‖x.1‖ < base.B.S3.bandStart k → (D k).core x ∉ ClosedAvoidInt k
  own_bp : ∀ k (x : ClosedD2),
    (D k).core x ∈ (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing →
    (D k).core x = (base.B.S3.S.whitney k).core x
  q_ev : ∀ k, discCoreMap4D (D k) =ᶠ[𝓝 (st1.x_q k).1] discCoreMap4D (base.B.S3.S.whitney k)
  sym_hit : ∀ k, (D k).core (pre.x_sym k) = pre.sym_q k
  sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (D k))
    (swarmV5SphereCoreAt (st1.sym₀ k).sphere symHitPole) (pre.x_sym k).1 0
  sym_uniq_own : ∀ k (u : SphereS2) (x : ClosedD2),
    (st1.sym₀ k).sphere.core u = (D k).core x → u = symHitPole ∧ x = pre.x_sym k
  self_tr : ∀ k, enum k < n → ∀ x y : ClosedD2, x ≠ y → (D k).core x = (D k).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k)) (discCoreMap4D (D k)) x.1 y.1 ≠ 0
  pair_tr : ∀ k l, enum k < n → enum l < n → k ≠ l → ∀ x y : ClosedD2,
    (D k).core x = (D l).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k)) (discCoreMap4D (D l)) x.1 y.1 ≠ 0
  cap_tr : ∀ k, enum k < n → ∀ m (b : Bool) (x y : ClosedD2),
    (D k).core x = (swarmW13Ucap base m b).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k))
      (discCoreMap4D (swarmW13Ucap base m b)) x.1 y.1 ≠ 0
  no_triple : ∀ k l m, enum k < n → enum l < n → enum m < n → ∀ x y z : ClosedD2,
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (D k).core x = (D l).core y → (D k).core x ≠ (D m).core z
  init_ge : ∀ k, n ≤ enum k → D k = st1.W₁ k

set_option maxHeartbeats 2400000 in
/-- **Unconditional Audited Milestone M2 (`swarmW13_exists_m2_pushedWhitney`)**:
For every `base : SwarmV5PreparedBase_R2 η_fill P A` with `SwarmW13BaseOwnBodyClear base` and every
`pre : SwarmW13M1PreSymFamily base`, constructs `Nonempty (SwarmW13M2PushedWhitney base pre)`! -/
theorem swarmW13_exists_m2_pushedWhitney : SwarmW13M2Hyp_bodyClear := by
  classical
  intro η_fill M _ _ _ _ r K ι P A base hU_body pre
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hAtt_cpt : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  obtain ⟨st1⟩ := swarmW13_exists_m2_stage1Push base pre
  let κ := base.B.S3.S.κ
  let W₀ := base.B.S3.S.whitney
  let bS := base.B.S3.bandStart
  let BP : κ → Set M := fun k =>
    (base.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (base.B.S3.pkg.lift k).punctureCap.disc.framing
  -- 1. Countable enumeration of `κ` via `st1.hW₁_lf`:
  have hκ_cnt : Countable κ := swarmW09B_countable_of_locallyFinite_nonempty st1.hW₁_lf fun k =>
    ⟨(st1.W₁ k).core ⟨0, mem_closedBall_self zero_le_one⟩,
      ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩⟩
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat κ
  -- 2. Closed obstacle sets `ClosedAvoidAll k`, `ClosedAvoidInt k`, `ClosedAvoidOut k`:
  have hObs_cl : IsClosed (stage3WhitneyObstacle P base.B.S3.S.F') := by
    refine P.isClosed_K_union_bdy.union ?_
    exact (base.B.S3.S.FG'_lf.subset fun i =>
      (base.B.S3.S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (base.B.S3.S.F' i).core.continuous).isClosed
  have hCol_cpt : ∀ m : κ, IsCompact (Set.range (base.B.S3.S.outerCollar m).collarMap) := fun m => by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _))
    exact isCompact_range (base.B.S3.S.outerCollar m).isEmbedding.continuous
  have hBP_cpt : ∀ m : κ, IsCompact (BP m) := fun m =>
    (base.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
      (isCompact_range (base.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)
  have hBP_lf : LocallyFinite BP :=
    base.B.S3.pkg.CC.locally_finite.subset fun m => Set.union_subset
      ((base.B.S3.pkg.lift m).body_in_ball2.trans
        ((Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
          ((base.B.S3.pkg.CC.chart m).chart.scaledEmbed_subset_imgBall (base.B.S3.pkg.CC.chart m).scale_four.le)))
      ((base.B.S3.pkg.lift m).puncture_in_ball2.trans
        ((Set.image_mono (Metric.ball_subset_closedBall.trans
          (Metric.closedBall_subset_closedBall (by norm_num : (2 : ℝ) ≤ 4)))).trans
          ((base.B.S3.pkg.CC.chart m).chart.scaledEmbed_subset_imgBall (base.B.S3.pkg.CC.chart m).scale_four.le)))
  have hOuterMer_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      (isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _)
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool,
        base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
      base.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => by
        rintro _ ⟨p, hp, rfl⟩
        cases b
        · left; right; exact ⟨p, base.U.meridianA_tubed_outer_eq m p hp⟩
        · right; exact ⟨p, base.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun b => by
      cases b
      · exact (hdom.image (base.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
      · exact (hdom.image (base.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have hSym_lf : LocallyFinite (fun m : κ => Set.range (st1.sym₀ m).sphere.core) :=
    pre.env_lf.subset fun m => by
      rintro _ ⟨u, rfl⟩
      have hfr := (st1.sym₀ m).framing_subset ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      exact hfr.elim (fun h1 => Or.inl h1) (fun h2 => Or.inr (Set.image_mono Metric.ball_subset_closedBall h2))
  let ClosedAvoidAll : κ → Set M := fun k =>
    stage3WhitneyObstacle P base.B.S3.S.F' ∪
    (⋃ m ∈ {m : κ | m ≠ k}, Set.range (base.B.S3.S.outerCollar m).collarMap) ∪
    (⋃ m ∈ {m : κ | m ≠ k}, BP m) ∪
    (⋃ m : κ, ⋃ b : Bool, base.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (⋃ m ∈ {m : κ | m ≠ k}, Set.range (st1.sym₀ m).sphere.core)
  let ClosedAvoidInt : κ → Set M := fun k =>
    (base.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  let ClosedAvoidOut : κ → Set M := fun k =>
    BP k ∪ Set.range (st1.sym₀ k).sphere.core
  have hClAll_cl : ∀ k, IsClosed (ClosedAvoidAll k) := fun k => by
    have h1 : IsClosed (⋃ m ∈ {m : κ | m ≠ k}, Set.range (base.B.S3.S.outerCollar m).collarMap) := by
      have : (⋃ m ∈ {m : κ | m ≠ k}, Set.range (base.B.S3.S.outerCollar m).collarMap) =
          ⋃ m : {m : κ // m ≠ k}, Set.range (base.B.S3.S.outerCollar m.1).collarMap := by ext x; simp
      rw [this]
      exact (base.B.S3.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
        (hCol_cpt m.1).isClosed
    have h2 : IsClosed (⋃ m ∈ {m : κ | m ≠ k}, BP m) := by
      have : (⋃ m ∈ {m : κ | m ≠ k}, BP m) = ⋃ m : {m : κ // m ≠ k}, BP m.1 := by ext x; simp
      rw [this]
      exact (hBP_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m => (hBP_cpt m.1).isClosed
    have h3 : IsClosed (⋃ m ∈ {m : κ | m ≠ k}, Set.range (st1.sym₀ m).sphere.core) := by
      have : (⋃ m ∈ {m : κ | m ≠ k}, Set.range (st1.sym₀ m).sphere.core) =
          ⋃ m : {m : κ // m ≠ k}, Set.range (st1.sym₀ m.1).sphere.core := by ext x; simp
      rw [this]
      exact (hSym_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
        (isCompact_range (st1.sym₀ m.1).sphere.core.continuous).isClosed
    exact (((hObs_cl.union h1).union h2).union hOuterMer_cl).union h3
  have hClInt_cl : ∀ k, IsClosed (ClosedAvoidInt k) := fun k => by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _))
    have hcpt : IsCompact outerCollarClosedHalf :=
      (isCompact_univ : IsCompact (Set.univ : Set outerCollarAnnulus)).of_isClosed_subset
        (isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).norm)
        (Set.subset_univ _)
    exact (hcpt.image (base.B.S3.S.outerCollar k).isEmbedding.continuous).isClosed
  have hClOut_cl : ∀ k, IsClosed (ClosedAvoidOut k) := fun k =>
    (hBP_cpt k).isClosed.union (isCompact_range (st1.sym₀ k).sphere.core.continuous).isClosed
  have hW1_clAll : ∀ k (x : ClosedD2), (st1.W₁ k).core x ∉ ClosedAvoidAll k := fun k x hmem => by
    rcases hmem with (((hObs | hCol) | hBP) | hOM) | hSym
    · exact Set.disjoint_left.mp (st1.W₁ k).disjoint_K
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hObs
    · obtain ⟨m, hmk, hm⟩ := Set.mem_iUnion₂.mp hCol
      exact Set.disjoint_left.mp (st1.hW₁_foreign_collar k m (Ne.symm hmk)) ⟨x, rfl⟩ hm
    · obtain ⟨m, hmk, hm⟩ := Set.mem_iUnion₂.mp hBP
      exact Set.disjoint_left.mp (st1.hW₁_foreign_bodyPunc m k hmk) ⟨x, rfl⟩ hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hOM
      obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
      exact Set.disjoint_left.mp (st1.hW₁_outer_meridian_disj m k b) ⟨x, rfl⟩ hb
    · obtain ⟨m, hmk, u, hu⟩ := Set.mem_iUnion₂.mp hSym
      exact hmk (st1.hW₁_sym_clear k m x u hu).1.symm
  have hW1_q_ev : ∀ k, discCoreMap4D (st1.W₁ k) =ᶠ[𝓝 (st1.x_q k).1] discCoreMap4D (W₀ k) := fun k => by
    have hopen : IsOpen (Metric.ball (st1.x_q k).1 (st1.r_q k) ∩ OpenD2) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    have hmem : (st1.x_q k).1 ∈ Metric.ball (st1.x_q k).1 (st1.r_q k) ∩ OpenD2 :=
      ⟨Metric.mem_ball_self (st1.hr_q_pos k),
        mem_ball_zero_iff.mpr ((st1.hx_q_lt_band k).trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
    filter_upwards [hopen.mem_nhds hmem] with u ⟨huB, huO⟩
    let uD : ClosedD2 := ⟨u, Metric.ball_subset_closedBall huO⟩
    rw [show discCoreMap4D (st1.W₁ k) u = (st1.W₁ k).core uD from discCoreMap4D_eq_core (st1.W₁ k) uD,
      show discCoreMap4D (W₀ k) u = (W₀ k).core uD from discCoreMap4D_eq_core (W₀ k) uD]
    exact st1.hW₁_q_ball k (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
      (by simpa [Metric.mem_ball, dist_eq_norm] using huB)
  -- 3. Initial state `st0` at `n = 0`:
  let st0 : SwarmW13CrossState st1 ClosedAvoidAll ClosedAvoidInt enum 0 := {
    D := st1.W₁
    sub := fun _ => Set.Subset.rfl
    band_eq := st1.hW₁_band_eq
    band_avoid := st1.hW₁_band_self_avoid
    bij := st1.hW₁_bij
    self_central := st1.hW₁_self_central
    clAll_av := hW1_clAll
    clInt_av := fun k x hx => st1.hW₁_central_collar k x (hx.trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))
    own_bp := st1.hW₁_own_bodyPunc
    q_ev := hW1_q_ev
    sym_hit := st1.hW₁_sym_hit
    sym_tr := st1.hW₁_sym_tr
    sym_uniq_own := fun k u x hEq => ⟨(st1.hW₁_sym_clear k k x u hEq).2.2, (st1.hW₁_sym_clear k k x u hEq).2.1⟩
    self_tr := fun _ h => absurd h (Nat.not_lt_zero _)
    pair_tr := fun _ _ h => absurd h (Nat.not_lt_zero _)
    cap_tr := fun _ h => absurd h (Nat.not_lt_zero _)
    no_triple := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    init_ge := fun _ _ => rfl }
  -- 4. Single inductive step `n → n + 1` paired with its stabilization witness:
  have hstep_ex : ∀ (n : ℕ)
      (st : SwarmW13CrossState st1 ClosedAvoidAll ClosedAvoidInt enum n),
      ∃ st' : SwarmW13CrossState st1 ClosedAvoidAll ClosedAvoidInt enum (n + 1),
        ∀ l : κ, enum l < n → st'.D l = st.D l := by
    intro n st
    by_cases hex : ∃ k : κ, enum k = n
    · obtain ⟨k, hk_eq⟩ := hex
      have hDk_eq : st.D k = st1.W₁ k := st.init_ge k (le_of_eq hk_eq.symm)
      -- Finite sets of already-processed touching Whitney discs `NearW_lt` and touching `Ucap`s `NearU`:
      let NearW_lt : Set κ :=
        {l : κ | enum l < n ∧ (Set.range (st1.W₁ k).framing ∩ Set.range (st1.W₁ l).framing).Nonempty}
      have hNearW_fin : NearW_lt.Finite :=
        (swarmW13_locallyFinite_finite_inter_compact st1.hW₁_lf
          (isCompact_range (st1.W₁ k).framing.continuous)).subset fun _ h => h.2
      let NearU : Set (κ × Bool) :=
        {mb : κ × Bool | (Set.range (st1.W₁ k).framing ∩ Set.range (swarmW13Ucap base mb.1 mb.2).framing).Nonempty}
      have hNearU_fin : NearU.Finite := by
        have hM_fin : {m : κ | (Set.range (st1.W₁ k).framing ∩
            ((base.B.S3.pkg.lift m).model.toThickened.thickening ∪
              Set.range (base.U.meridianA_tubed m).framing ∪ Set.range (base.U.meridianB_tubed m).framing)).Nonempty}.Finite :=
          swarmW13_locallyFinite_finite_inter_compact base.U.transverse_lf
            (isCompact_range (st1.W₁ k).framing.continuous)
        refine (hM_fin.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset ?_
        rintro ⟨m, b⟩ ⟨y, hyW, hyU⟩
        refine ⟨⟨y, hyW, ?_⟩, Set.mem_univ _⟩
        cases b
        · exact Or.inl (Or.inr hyU)
        · exact Or.inr hyU
      -- Combine `NearW_lt ⊕ NearU` into a single `Fin mE` disc family `E`:
      have : Fintype NearW_lt := hNearW_fin.fintype
      have : Fintype NearU := hNearU_fin.fintype
      let Idx := NearW_lt ⊕ NearU
      let mE : ℕ := Fintype.card Idx
      let eE : Fin mE ≃ Idx := (Fintype.equivFin Idx).symm
      let KE_idx : Idx → Set M
        | Sum.inl _ => stage3WhitneyObstacle P base.B.S3.S.F'
        | Sum.inr _ => K
      let bE_idx : ∀ x : Idx, FramedDiskBoundary M (KE_idx x)
        | Sum.inl l => base.B.S3.S.b_W l.1
        | Sum.inr mb => swarmW13UcapBdy base mb.1.1 mb.1.2
      let E_idx : ∀ x : Idx, CInfFramedDisc (bE_idx x)
        | Sum.inl l => st.D l.1
        | Sum.inr mb => swarmW13Ucap base mb.1.1 mb.1.2
      let KE : Fin mE → Set M := fun j => KE_idx (eE j)
      let bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j) := fun j => bE_idx (eE j)
      let E : ∀ j : Fin mE, CInfFramedDisc (bE j) := fun j => E_idx (eE j)
      have hE_core_inl : ∀ (j : Fin mE) (l : NearW_lt), eE j = Sum.inl l →
          (E j).core = (st.D l.1).core ∧ discCoreMap4D (E j) = discCoreMap4D (st.D l.1) := by
        intro j l hj; dsimp only [E, bE, KE]; generalize eE j = x at hj ⊢; subst hj; exact ⟨rfl, rfl⟩
      have hE_core_inr : ∀ (j : Fin mE) (mb : NearU), eE j = Sum.inr mb →
          (E j).core = (swarmW13Ucap base mb.1.1 mb.1.2).core ∧
          discCoreMap4D (E j) = discCoreMap4D (swarmW13Ucap base mb.1.1 mb.1.2) := by
        intro j mb hj; dsimp only [E, bE, KE]; generalize eE j = x at hj ⊢; subst hj; exact ⟨rfl, rfl⟩
      have hE_bdy_inl : ∀ (j : Fin mE) (l : NearW_lt), eE j = Sum.inl l →
          Set.range (bE j).map = Set.range (base.B.S3.S.b_W l.1).map := by
        intro j l hj; dsimp only [bE, KE]; generalize eE j = x at hj ⊢; subst hj; rfl
      have hE_bdy_inr : ∀ (j : Fin mE) (mb : NearU), eE j = Sum.inr mb →
          Set.range (bE j).map = Set.range (swarmW13UcapBdy base mb.1.1 mb.1.2).map := by
        intro j mb hj; dsimp only [bE, KE]; generalize eE j = x at hj ⊢; subst hj; rfl
      -- Finite `Z_avoid`: all self-double points and pairwise double points among `NearW_lt`!
      let Z_self : Set M := ⋃ l : NearW_lt, (fun p : ClosedD2 × ClosedD2 => (st.D l.1).core p.1) ''
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (st.D l.1).core p.1 = (st.D l.1).core p.2}
      let Z_pair : Set M := ⋃ l₁ : NearW_lt, ⋃ l₂ : NearW_lt,
        if l₁.1 ≠ l₂.1 then (fun p : ClosedD2 × ClosedD2 => (st.D l₁.1).core p.1) ''
          {p : ClosedD2 × ClosedD2 | (st.D l₁.1).core p.1 = (st.D l₂.1).core p.2}
        else ∅
      let Z_avoid : Set M := Z_self ∪ Z_pair
      have hZ_fin : Z_avoid.Finite := by
        have h1 : Z_self.Finite := Set.finite_iUnion fun l =>
          ((disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant
            (st.D l.1) (st.bij l.1)
            (fun x y hne hEq => ⟨(st.self_central l.1 x y hne hEq).1.trans ((base.B.S3.bandStart_lt_half l.1).trans (by norm_num)),
              (st.self_central l.1 x y hne hEq).2.trans ((base.B.S3.bandStart_lt_half l.1).trans (by norm_num))⟩)
            (st.self_tr l.1 l.2.1)).1).image _
        have h2 : Z_pair.Finite := Set.finite_iUnion fun l₁ => Set.finite_iUnion fun l₂ => by
          split_ifs with hne
          · have hint : ∀ x y : ClosedD2, (st.D l₁.1).core x = (st.D l₂.1).core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
              intro x y hEq; constructor
              · by_contra hge; push Not at hge
                have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) hge
                let p_att : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
                have hcol : (st.D l₂.1).core y ∈ Set.range (base.B.S3.S.outerCollar l₁.1).collarMap :=
                  ⟨_, ((base.B.S3.S.outerCollar l₁.1).seam_eq p_att).trans
                    (((st.D l₁.1).agrees_boundary p_att).symm.trans hEq)⟩
                exact st.clAll_av l₂.1 y (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l₁.1, hne, hcol⟩)))))
              · by_contra hge; push Not at hge
                have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
                let p_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
                have hcol : (st.D l₁.1).core x ∈ Set.range (base.B.S3.S.outerCollar l₂.1).collarMap :=
                  ⟨_, ((base.B.S3.S.outerCollar l₂.1).seam_eq p_att).trans
                    (((st.D l₂.1).agrees_boundary p_att).symm.trans hEq.symm)⟩
                exact st.clAll_av l₁.1 x (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l₂.1, Ne.symm hne, hcol⟩)))))
            exact (swarmW13_finite_transverse_disc_hits P.orient (st.D l₁.1) (st.D l₂.1) (st.bij l₁.1) hint
              (fun x y hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
                (st.pair_tr l₁.1 l₂.1 l₁.2.1 l₂.2.1 hne x y
                  (by simpa only [discCoreMap4D_eq_core] using hEq)) hEq)).image _
          · exact Set.finite_empty
        exact h1.union h2
      -- Protected locus `K_prot`:
      let K_prot : Set (Euc 2) :=
        ((fun x : ClosedD2 => (x : Euc 2)) '' {x : ClosedD2 | (st1.W₁ k).core x ∈ BP k}) ∪ {(pre.x_sym k).1}
      have hKprot_cpt : IsCompact K_prot :=
        ((((hBP_cpt k).isClosed.preimage (st1.W₁ k).core.continuous).isCompact.image continuous_subtype_val).union
          isCompact_singleton)
      -- Verify all hypotheses of `swarmW13_cutoff_singleDisc_step`:
      have hBR_k : BandRadialScaled (W₀ k) (st1.W₁ k) (bS k) := by
        obtain ⟨R_in, hRin_lt, hRin⟩ := st1.hW₁_band_inner k
        exact ⟨R_in, hRin_lt, fun p hp => ⟨p.2, le_rfl, hRin p hp.le⟩⟩
      have hCore_bdyE : ∀ j : Fin mE, Disjoint (Set.range (st1.W₁ k).core) (Set.range (bE j).map) := by
        intro j
        cases hj : eE j with
        | inl l =>
          rw [hE_bdy_inl j l hj, Set.disjoint_left]
          rintro _ ⟨x, rfl⟩ ⟨p_att, hp⟩
          have hcol : (st1.W₁ k).core x ∈ Set.range (base.B.S3.S.outerCollar l.1).collarMap :=
            ⟨_, ((base.B.S3.S.outerCollar l.1).seam_eq p_att).trans hp⟩
          have hlk : l.1 ≠ k := fun h => by have hlt := l.2.1; rw [h, hk_eq] at hlt; exact lt_irrefl _ hlt
          exact Set.disjoint_left.mp (st1.hW₁_foreign_collar k l.1 (Ne.symm hlk)) ⟨x, rfl⟩ hcol
        | inr mb =>
          rw [hE_bdy_inr j mb hj, Set.disjoint_left]
          rintro _ ⟨x, rfl⟩ ⟨p_att, hp⟩
          have h12 : (1 / 2 : ℝ) ≤ ‖(p_att.1.1 : Euc 2)‖ := by
            have h1 : ‖(p_att.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p_att.2
            linarith
          have hraw : (st1.W₁ k).core x = base.B.S3.pkg.rawMeridianFraming mb.1.1 mb.1.2 p_att.1 := by
            have h1 : (swarmW13Ucap base mb.1.1 mb.1.2).framing p_att.1 = (st1.W₁ k).core x :=
              ((swarmW13Ucap base mb.1.1 mb.1.2).agrees_boundary p_att).trans hp
            rw [← h1]
            cases hb : mb.1.2
            · exact base.U.meridianA_tubed_outer_eq mb.1.1 p_att.1 h12
            · exact base.U.meridianB_tubed_outer_eq mb.1.1 p_att.1 h12
          exact Set.disjoint_left.mp (st1.hW₁_outer_meridian_disj mb.1.1 k mb.1.2) ⟨x, rfl⟩ ⟨p_att.1, h12, hraw.symm⟩
      have hEC_k : ∀ (j : Fin mE) (x y : ClosedD2), (st1.W₁ k).core x = (E j).core y →
          ‖x.1‖ < bS k ∧ ‖y.1‖ < 1 := by
        intro j x y hEq
        cases hj : eE j with
        | inl l =>
          rw [(hE_core_inl j l hj).1] at hEq
          have hlk : l.1 ≠ k := fun h => by have hlt := l.2.1; rw [h, hk_eq] at hlt; exact lt_irrefl _ hlt
          constructor
          · by_contra hge; push Not at hge
            exact Set.disjoint_left.mp (st1.hW₁_outer_clear k l.1 (Ne.symm hlk))
              ⟨x, hge, rfl⟩ (st.sub l.1 ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩)
          · by_contra hge; push Not at hge
            have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
            let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
            exact Set.disjoint_left.mp (hCore_bdyE j) ⟨x, rfl⟩
              ⟨q_att, by
                have h2 := (E j).agrees_boundary q_att
                change (E j).core y = (bE j).map q_att at h2
                rw [(hE_core_inl j l hj).1] at h2
                exact (hEq.trans h2).symm⟩
        | inr mb =>
          rw [(hE_core_inr j mb hj).1] at hEq
          constructor
          · by_contra hge; push Not at hge
            have h0 : (st1.W₁ k).core x = (W₀ k).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
              st1.hW₁_band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
            rcases mb with ⟨⟨m, b⟩, hmb⟩
            refine Set.disjoint_left.mp (pre.U_cap_avoid_whitney_band m k b) ?_
              ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, h0.symm⟩
            cases b <;> exact ⟨y, hEq.symm⟩
          · by_contra hge; push Not at hge
            have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) hge
            let q_att : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
            exact Set.disjoint_left.mp (hCore_bdyE j) ⟨x, rfl⟩
              ⟨q_att, by
                have h2 := (E j).agrees_boundary q_att
                change (E j).core y = (bE j).map q_att at h2
                rw [(hE_core_inr j mb hj).1] at h2
                exact (hEq.trans h2).symm⟩
      have hZ_sub_E : ∀ z ∈ Z_avoid, ∃ l : NearW_lt, z ∈ Set.range (st.D l.1).core := by
        intro z hz
        rcases hz with h1 | h2
        · obtain ⟨l, ⟨p, _, rfl⟩⟩ := Set.mem_iUnion.mp h1
          exact ⟨l, p.1, rfl⟩
        · obtain ⟨l₁, hl₁⟩ := Set.mem_iUnion.mp h2
          obtain ⟨l₂, hl₂⟩ := Set.mem_iUnion.mp hl₁
          split_ifs at hl₂ with hne
          · obtain ⟨p, _, rfl⟩ := hl₂; exact ⟨l₁, p.1, rfl⟩
          · exact absurd hl₂ (Set.notMem_empty _)
      have hZ_central : ∀ x : ClosedD2, (st1.W₁ k).core x ∈ Z_avoid → ‖x.1‖ < bS k := fun x hxZ => by
        obtain ⟨l, y, hyEq⟩ := hZ_sub_E _ hxZ
        exact (hEC_k (eE.symm (Sum.inl l)) x y (by
          rw [(hE_core_inl _ l (Equiv.apply_symm_apply _ _)).1]; exact hyEq.symm)).1
      have hKprot_cases : ∀ x : ClosedD2, x.1 ∈ K_prot → (st1.W₁ k).core x ∈ BP k ∨ x = pre.x_sym k := by
        intro x hx
        rcases hx with ⟨a, ha, haEq⟩ | hxEq
        · exact Or.inl (Subtype.ext haEq ▸ ha)
        · exact Or.inr (Subtype.ext hxEq)
      have hKprot_no_self : ∀ x y : ClosedD2, x.1 ∈ K_prot → x ≠ y → (st1.W₁ k).core x ≠ (st1.W₁ k).core y := by
        intro x y hxK hxy hEq
        rcases hKprot_cases x hxK with hBP | rfl
        · exact swarmW13_qnf_no_self_dp_in_body st1 k x y hxy hEq hBP
        · have hsym : (st1.sym₀ k).sphere.core symHitPole = (st1.W₁ k).core y := by
            have h0 : (st1.sym₀ k).sphere.core symHitPole = pre.sym_q k := by
              change (st1.sym₀ k).sphere.framing (symHitPole, ⟨0, mem_closedBall_self zero_le_one⟩) = _
              rw [(st1.sym₀ k).model_agree symHitPole ⟨0, mem_closedBall_self zero_le_one⟩
                symHitPole_mem_symPoleOpenNbhd.2.2.1 symHitPole_mem_symPoleOpenNbhd.2.2.2,
                symModel_zero, swarmW13_symCore_eq_zero_of_abs_le _
                  symHitPole_mem_symPoleOpenNbhd.1.le symHitPole_mem_symPoleOpenNbhd.2.1.le,
                symCore_at_hitPole]
            exact h0.trans ((st1.hW₁_sym_hit k).symm.trans hEq)
          exact hxy (st1.hW₁_sym_clear k k y symHitPole hsym).2.1.symm
      have hKprot_av_E : ∀ (j : Fin mE) (x y : ClosedD2), x.1 ∈ K_prot → (st1.W₁ k).core x ≠ (E j).core y := by
        intro j x y hxK hEq
        have hSym0_pole : (st1.sym₀ k).sphere.core symHitPole = pre.sym_q k := by
          change (st1.sym₀ k).sphere.framing (symHitPole, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [(st1.sym₀ k).model_agree symHitPole ⟨0, mem_closedBall_self zero_le_one⟩
            symHitPole_mem_symPoleOpenNbhd.2.2.1 symHitPole_mem_symPoleOpenNbhd.2.2.2,
            symModel_zero, swarmW13_symCore_eq_zero_of_abs_le _
              symHitPole_mem_symPoleOpenNbhd.1.le symHitPole_mem_symPoleOpenNbhd.2.1.le,
            symCore_at_hitPole]
        cases hj : eE j with
        | inl l =>
          rw [(hE_core_inl j l hj).1] at hEq
          have hlk : l.1 ≠ k := fun h => by have hlt := l.2.1; rw [h, hk_eq] at hlt; exact lt_irrefl _ hlt
          rcases hKprot_cases x hxK with hBP | rfl
          · exact st.clAll_av l.1 y (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, Ne.symm hlk, hEq ▸ hBP⟩))))
          · exact st.clAll_av l.1 y (Or.inr (Set.mem_iUnion₂.mpr ⟨k, Ne.symm hlk,
              symHitPole, hSym0_pole.trans ((st1.hW₁_sym_hit k).symm.trans hEq)⟩))
        | inr mb =>
          rw [(hE_core_inr j mb hj).1] at hEq
          rcases hKprot_cases x hxK with hBP | rfl
          · exact swarmW13_ucap_avoid_own_bodyPunc hU_body st1 k mb.1.1 mb.1.2 x y hBP hEq
          · have hcp_b2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.ball (0 : Euc4) 2 := by
              rw [mem_ball_zero_iff]
              have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
                simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
              nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
            rcases mb with ⟨⟨m, b⟩, hmb⟩
            have hsym_in : (swarmW13Ucap base m b).core y ∈
                (pre.C_par k).scaledEmbed '' Metric.ball (0 : Euc4) 2 :=
              ⟨DiffTop.cliffordParam 1 (0, 0), hcp_b2, (st1.hW₁_sym_hit k).symm.trans hEq⟩
            refine Set.disjoint_left.mp (pre.U_cap_avoid_chart m k b) ?_ hsym_in
            cases b <;> exact ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      have hKprot_av_Z : ∀ x : ClosedD2, x.1 ∈ K_prot → (st1.W₁ k).core x ∉ Z_avoid := fun x hxK hxZ => by
        obtain ⟨l, y, hyEq⟩ := hZ_sub_E _ hxZ
        exact hKprot_av_E (eE.symm (Sum.inl l)) x y hxK
          (by rw [(hE_core_inl _ l (Equiv.apply_symm_apply _ _)).1]; exact hyEq.symm)
      have hKprot_av_int : ∀ x : ClosedD2, x.1 ∈ K_prot → (st1.W₁ k).core x ∉ ClosedAvoidInt k := by
        intro x hxK hI
        have hcol : (st1.W₁ k).core x ∈ Set.range (base.B.S3.S.outerCollar k).collarMap :=
          Set.image_subset_range _ _ hI
        rcases hKprot_cases x hxK with hBP | rfl
        · rcases hBP with hB | hP
          · exact Set.disjoint_left.mp (base.B.S3.pkg.body_collar_clear k k) hB hcol
          · exact Set.disjoint_left.mp (base.B.S3.pkg.puncture_collar_clear k k) hP hcol
        · rw [st1.hW₁_sym_hit k] at hcol
          have hcp_cl2 : pre.sym_q k ∈ pre.closedEnvelope k := Or.inr ⟨DiffTop.cliffordParam 1 (0, 0),
            mem_closedBall_zero_iff.mpr (by
              have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
                rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
                simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
              nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]), rfl⟩
          exact Set.disjoint_left.mp (pre.env_avoid_collar k k) hcp_cl2 hcol
      have hClOut_prot : ∀ x : ClosedD2, (st1.W₁ k).core x ∈ ClosedAvoidOut k → x.1 ∈ K_prot := by
        intro x hx
        rcases hx with hBP | ⟨u, huEq⟩
        · exact Or.inl ⟨x, hBP, rfl⟩
        · exact Or.inr (congrArg Subtype.val (st1.hW₁_sym_clear k k x u huEq).2.1)
      -- 5. Invoke `swarmW13_cutoff_singleDisc_step` on `st1.W₁ k`!
      obtain ⟨U_fix, D_new, hUfix_open, hKprot_Ufix, hDnew_sub, hDnew_col, hDnew_bAv, hDnew_Ufix,
          hDnew_clOut, _, hDnew_bij, hDnew_selfC, _, hDnew_selfTr, hDnew_Etr, hDnew_Z,
          hDnew_all, hDnew_int, hDnew_nt1, hDnew_nt2⟩ :=
        swarmW13_cutoff_singleDisc_step P.orient E hZ_fin (W₀ k) (st1.W₁ k)
          (base.B.S3.bandStart_pos k) ((base.B.S3.bandStart_lt_half k).le.trans (by norm_num))
          (st1.hW₁_bij k) hBR_k (st1.hW₁_band_eq k) (st1.hW₁_band_self_avoid k)
          (base.B.S3.band_regular_injective k) (pre.W_self_band_clear k)
          (st1.hW₁_self_central k) hEC_k hCore_bdyE hZ_central
          (hClAll_cl k) (hW1_clAll k) (hClInt_cl k)
          (fun x hx => st1.hW₁_central_collar k x (hx.trans ((base.B.S3.bandStart_lt_half k).trans (by norm_num))))
          (hClOut_cl k) hKprot_cpt hClOut_prot hKprot_no_self hKprot_av_E hKprot_av_Z hKprot_av_int zero_lt_one
      -- 6. Update ONLY disc `k` and verify all `SwarmW13CrossState` invariants at `n + 1`!
      let D_next : ∀ l : κ, CInfFramedDisc (base.B.S3.S.b_W l) := fun l =>
        if h : l = k then h ▸ D_new else st.D l
      have hDnext_k : D_next k = D_new := by dsimp only [D_next]; simp only [↓reduceDIte]
      have hDnext_ne : ∀ {l : κ}, l ≠ k → D_next l = st.D l := fun {l} hlk => by
        dsimp only [D_next]; simp only [hlk, ↓reduceDIte]
      have hq_in_Ufix : (st1.x_q k).1 ∈ U_fix := by
        apply hKprot_Ufix; left
        refine ⟨st1.x_q k, ?_, rfl⟩
        have hq_eq : (st1.W₁ k).core (st1.x_q k) = base.B.S3.pkg.q k := by
          change (st1.W₁ k).framing (st1.x_q k, ⟨0, mem_closedBall_self zero_le_one⟩) = _
          rw [st1.hW₁_q_ball k _ (by simpa using st1.hr_q_pos k)]
          exact st1.hx_q_hit k
        change (st1.W₁ k).core (st1.x_q k) ∈ BP k
        rw [hq_eq]
        have h1 : base.B.S3.pkg.q k ∈ ({base.B.S3.pkg.q k} : Set M) := Set.mem_singleton _
        rw [← base.B.S3.pkg.body_hit k] at h1
        exact Or.inl ((base.B.S3.pkg.lift k).model.toThickened.coreSurface_subset h1.1)
      have hxsym_in_Ufix : (pre.x_sym k).1 ∈ U_fix := hKprot_Ufix (Or.inr rfl)
      have hDnew_q_ev : discCoreMap4D D_new =ᶠ[𝓝 (st1.x_q k).1] discCoreMap4D (W₀ k) :=
        (Filter.EventuallyEq.trans
          (by filter_upwards [hUfix_open.mem_nhds hq_in_Ufix] with u hu; exact hDnew_Ufix u hu)
          (hW1_q_ev k))
      have hDnew_sym_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_new)
          (swarmV5SphereCoreAt (st1.sym₀ k).sphere symHitPole) (pre.x_sym k).1 0 := by
        have hev : discCoreMap4D D_new =ᶠ[𝓝 (pre.x_sym k).1] discCoreMap4D (st1.W₁ k) := by
          filter_upwards [hUfix_open.mem_nhds hxsym_in_Ufix] with u hu; exact hDnew_Ufix u hu
        intro hEq
        have hEq0 : discCoreMap4D (st1.W₁ k) (pre.x_sym k).1 =
            swarmV5SphereCoreAt (st1.sym₀ k).sphere symHitPole 0 :=
          hev.self_of_nhds.symm.trans hEq
        have htr0 := st1.hW₁_sym_tr k hEq0
        dsimp only at htr0 ⊢
        have he_eq : chartAt Euc4 (discCoreMap4D D_new (pre.x_sym k).1) =
            chartAt Euc4 (discCoreMap4D (st1.W₁ k) (pre.x_sym k).1) := by rw [hev.self_of_nhds]
        have hfd : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_new (pre.x_sym k).1) ∘ discCoreMap4D D_new) (pre.x_sym k).1 =
            fderiv ℝ (chartAt Euc4 (discCoreMap4D (st1.W₁ k) (pre.x_sym k).1) ∘ discCoreMap4D (st1.W₁ k)) (pre.x_sym k).1 := by
          rw [he_eq]; exact (hev.fun_comp _).fderiv_eq
        rw [hfd, he_eq]; exact htr0
      have hDnew_pair_lt : ∀ l : κ, enum l < n → ∀ x y : ClosedD2,
          D_new.core x = (st.D l).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D_new) (discCoreMap4D (st.D l)) x.1 y.1 ≠ 0 := by
        intro l hln x y hEq
        have hlNear : l ∈ NearW_lt := ⟨hln, D_new.core x,
          hDnew_sub ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
          st.sub l ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩⟩
        let j : Fin mE := eE.symm (Sum.inl ⟨l, hlNear⟩)
        have hj := hE_core_inl j ⟨l, hlNear⟩ (Equiv.apply_symm_apply _ _)
        rw [← hj.2]
        exact hDnew_Etr j x y (hj.1 ▸ hEq)
      exact ⟨{
        D := D_next
        sub := fun l => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact hDnew_sub
          · rw [hDnext_ne h]; exact st.sub l
        band_eq := fun l p hp => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact (hDnew_col p hp).trans (st1.hW₁_band_eq l p hp)
          · rw [hDnext_ne h]; exact st.band_eq l p hp
        band_avoid := fun l x hx => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact hDnew_bAv x hx
          · rw [hDnext_ne h]; exact st.band_avoid l x hx
        bij := fun l p => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact hDnew_bij p
          · rw [hDnext_ne h]; exact st.bij l p
        self_central := fun l x y hxy hEq => by
          by_cases h : l = k
          · subst h; rw [hDnext_k] at hEq; exact hDnew_selfC x y hxy hEq
          · rw [hDnext_ne h] at hEq; exact st.self_central l x y hxy hEq
        clAll_av := fun l x => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact hDnew_all x
          · rw [hDnext_ne h]; exact st.clAll_av l x
        clInt_av := fun l x hx => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact hDnew_int x hx
          · rw [hDnext_ne h]; exact st.clInt_av l x hx
        own_bp := fun l x hx => by
          by_cases h : l = k
          · subst h; rw [hDnext_k] at hx ⊢
            exact (hDnew_clOut x (Or.inl hx)).2.trans (st1.hW₁_own_bodyPunc l x ((hDnew_clOut x (Or.inl hx)).2 ▸ hx))
          · rw [hDnext_ne h] at hx ⊢; exact st.own_bp l x hx
        q_ev := fun l => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact hDnew_q_ev
          · rw [hDnext_ne h]; exact st.q_ev l
        sym_hit := fun l => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]
            have h1 : D_new.core (pre.x_sym l) = (st1.W₁ l).core (pre.x_sym l) := by
              simpa only [discCoreMap4D_eq_core] using hDnew_Ufix (pre.x_sym l).1 hxsym_in_Ufix
            exact h1.trans (st1.hW₁_sym_hit l)
          · rw [hDnext_ne h]; exact st.sym_hit l
        sym_tr := fun l => by
          by_cases h : l = k
          · subst h; rw [hDnext_k]; exact hDnew_sym_tr
          · rw [hDnext_ne h]; exact st.sym_tr l
        sym_uniq_own := fun l u x hEq => by
          by_cases h : l = k
          · subst h; rw [hDnext_k] at hEq
            have h1 := (hDnew_clOut x (Or.inr ⟨u, hEq⟩)).2
            have h2 := st1.hW₁_sym_clear l l x u (hEq.trans h1)
            exact ⟨h2.2.2, h2.2.1⟩
          · rw [hDnext_ne h] at hEq; exact st.sym_uniq_own l u x hEq
        self_tr := fun l hl x y hxy hEq => by
          by_cases h : l = k
          · subst h; rw [hDnext_k] at hEq ⊢; exact hDnew_selfTr x y hxy hEq
          · have hln : enum l < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => h (henum_inj (he.trans hk_eq.symm))
            rw [hDnext_ne h] at hEq ⊢; exact st.self_tr l hln x y hxy hEq
        pair_tr := fun l₁ l₂ hl₁ hl₂ hne x y hEq => by
          by_cases h1 : l₁ = k
          · subst h1
            have h2 : l₂ ≠ l₁ := hne.symm
            have h2n : enum l₂ < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hl₂) fun he => h2 (henum_inj (he.trans hk_eq.symm))
            rw [hDnext_k, hDnext_ne h2] at hEq ⊢
            exact hDnew_pair_lt l₂ h2n x y hEq
          · have h1n : enum l₁ < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hl₁) fun he => h1 (henum_inj (he.trans hk_eq.symm))
            by_cases h2 : l₂ = k
            · subst h2
              rw [hDnext_ne h1, hDnext_k] at hEq ⊢
              rw [manifoldTransverseSign4D_ne_zero_iff_transverse P.orient (by simpa only [discCoreMap4D_eq_core] using hEq)]
              have hsym := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
                (by simpa only [discCoreMap4D_eq_core] using hEq.symm)).mp (hDnew_pair_lt l₁ h1n y x hEq.symm)
              intro hMap; have h0 := hsym hMap.symm
              dsimp only at h0 ⊢; rw [← hMap, sup_comm] at h0; exact h0
            · have h2n : enum l₂ < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hl₂) fun he => h2 (henum_inj (he.trans hk_eq.symm))
              rw [hDnext_ne h1, hDnext_ne h2] at hEq ⊢
              exact st.pair_tr l₁ l₂ h1n h2n hne x y hEq
        cap_tr := fun l hl m b x y hEq => by
          by_cases h : l = k
          · subst h; rw [hDnext_k] at hEq ⊢
            have hmb : (m, b) ∈ NearU := ⟨D_new.core x,
              hDnew_sub ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
              ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩⟩
            let j : Fin mE := eE.symm (Sum.inr ⟨(m, b), hmb⟩)
            have hj := hE_core_inr j ⟨(m, b), hmb⟩ (Equiv.apply_symm_apply _ _)
            rw [← hj.2]; exact hDnew_Etr j x y (hj.1 ▸ hEq)
          · have hln : enum l < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => h (henum_inj (he.trans hk_eq.symm))
            rw [hDnext_ne h] at hEq ⊢; exact st.cap_tr l hln m b x y hEq
        no_triple := fun l₁ l₂ l₃ hl₁ hl₂ hl₃ x y z h12 h13 h23 hEq12 hEq13 => by
          have hlt_of_ne : ∀ {a : κ}, enum a < n + 1 → a ≠ k → enum a < n := fun {a} ha hne =>
            lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun he => hne (henum_inj (he.trans hk_eq.symm))
          -- Case-split on how many of `l₁, l₂, l₃` equal `k`!
          by_cases h1 : l₁ = k
          · subst h1
            by_cases h2 : l₂ = l₁
            · subst h2
              have hxy : x ≠ y := fun h => h12 (by rw [h])
              by_cases h3 : l₃ = l₂
              · subst h3
                rw [hDnext_k] at hEq12 hEq13
                exact hDnew_nt1 x y z hxy (fun h => h13 (by rw [h])) (fun h => h23 (by rw [h])) hEq12 hEq13
              · rw [hDnext_k] at hEq12 hEq13; rw [hDnext_ne h3] at hEq13
                have h3n := hlt_of_ne hl₃ h3
                have h3Near : l₃ ∈ NearW_lt := ⟨h3n, D_new.core x,
                  hDnew_sub ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₃ ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), hEq13.symm⟩⟩
                let j : Fin mE := eE.symm (Sum.inl ⟨l₃, h3Near⟩)
                have hj := hE_core_inl j ⟨l₃, h3Near⟩ (Equiv.apply_symm_apply _ _)
                exact hDnew_nt2 j x y z hxy hEq12 (hj.1.symm ▸ hEq13)
            · by_cases h3 : l₃ = l₁
              · subst h3
                rw [hDnext_k] at hEq12 hEq13; rw [hDnext_ne h2] at hEq12
                have h2n := hlt_of_ne hl₂ h2
                have h2Near : l₂ ∈ NearW_lt := ⟨h2n, D_new.core x,
                  hDnew_sub ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₂ ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq12.symm⟩⟩
                let j : Fin mE := eE.symm (Sum.inl ⟨l₂, h2Near⟩)
                have hj := hE_core_inl j ⟨l₂, h2Near⟩ (Equiv.apply_symm_apply _ _)
                exact hDnew_nt2 j x z y (fun h => h13 (by rw [h])) hEq13 (hj.1.symm ▸ hEq12)
              · -- `l₁ = k`, `l₂ ≠ k`, `l₃ ≠ k`: `D_new.core x ∈ Z_avoid`!
                rw [hDnext_k] at hEq12 hEq13; rw [hDnext_ne h2] at hEq12; rw [hDnext_ne h3] at hEq13
                have h2n := hlt_of_ne hl₂ h2; have h3n := hlt_of_ne hl₃ h3
                have h2Near : l₂ ∈ NearW_lt := ⟨h2n, D_new.core x,
                  hDnew_sub ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₂ ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq12.symm⟩⟩
                have h3Near : l₃ ∈ NearW_lt := ⟨h3n, D_new.core x,
                  hDnew_sub ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₃ ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), hEq13.symm⟩⟩
                refine Set.disjoint_left.mp hDnew_Z ⟨x, rfl⟩ ?_
                by_cases h23l : l₂ = l₃
                · subst h23l
                  exact Or.inl (Set.mem_iUnion.mpr ⟨⟨l₂, h2Near⟩, (y, z),
                    ⟨fun h => h23 (Prod.ext rfl h), hEq12.symm.trans hEq13⟩, hEq12.symm⟩)
                · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨l₂, h2Near⟩, Set.mem_iUnion.mpr ⟨⟨l₃, h3Near⟩, by
                    split_ifs with hne
                    · exact ⟨(y, z), hEq12.symm.trans hEq13, hEq12.symm⟩
                    · exact absurd h23l hne⟩⟩)
          · have h1n := hlt_of_ne hl₁ h1
            by_cases h2 : l₂ = k
            · subst h2
              by_cases h3 : l₃ = l₂
              · subst h3
                rw [hDnext_ne h1, hDnext_k] at hEq12 hEq13
                have h1Near : l₁ ∈ NearW_lt := ⟨h1n, D_new.core y,
                  hDnew_sub ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₁ ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEq12⟩⟩
                let j : Fin mE := eE.symm (Sum.inl ⟨l₁, h1Near⟩)
                have hj := hE_core_inl j ⟨l₁, h1Near⟩ (Equiv.apply_symm_apply _ _)
                exact hDnew_nt2 j y z x (fun h => h23 (by rw [h])) (hEq12.symm.trans hEq13) (hj.1.symm ▸ hEq12.symm)
              · rw [hDnext_ne h1] at hEq12 hEq13; rw [hDnext_k] at hEq12; rw [hDnext_ne h3] at hEq13
                have h3n := hlt_of_ne hl₃ h3
                have h1Near : l₁ ∈ NearW_lt := ⟨h1n, D_new.core y,
                  hDnew_sub ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₁ ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEq12⟩⟩
                have h3Near : l₃ ∈ NearW_lt := ⟨h3n, D_new.core y,
                  hDnew_sub ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₃ ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), hEq13.symm.trans hEq12⟩⟩
                refine Set.disjoint_left.mp hDnew_Z ⟨y, rfl⟩ ?_
                by_cases h13l : l₁ = l₃
                · subst h13l
                  exact Or.inl (Set.mem_iUnion.mpr ⟨⟨l₁, h1Near⟩, (x, z),
                    ⟨fun h => h13 (Prod.ext rfl h), hEq13⟩, hEq12⟩)
                · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨l₁, h1Near⟩, Set.mem_iUnion.mpr ⟨⟨l₃, h3Near⟩, by
                    split_ifs with hne
                    · exact ⟨(x, z), hEq13, hEq12⟩
                    · exact absurd h13l hne⟩⟩)
            · have h2n := hlt_of_ne hl₂ h2
              by_cases h3 : l₃ = k
              · subst h3
                rw [hDnext_ne h1] at hEq12 hEq13; rw [hDnext_ne h2] at hEq12; rw [hDnext_k] at hEq13
                have h1Near : l₁ ∈ NearW_lt := ⟨h1n, D_new.core z,
                  hDnew_sub ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₁ ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hEq13⟩⟩
                have h2Near : l₂ ∈ NearW_lt := ⟨h2n, D_new.core z,
                  hDnew_sub ⟨(z, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
                  st.sub l₂ ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq12.symm.trans hEq13⟩⟩
                refine Set.disjoint_left.mp hDnew_Z ⟨z, rfl⟩ ?_
                by_cases h12l : l₁ = l₂
                · subst h12l
                  exact Or.inl (Set.mem_iUnion.mpr ⟨⟨l₁, h1Near⟩, (x, y),
                    ⟨fun h => h12 (Prod.ext rfl h), hEq12⟩, hEq13⟩)
                · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨l₁, h1Near⟩, Set.mem_iUnion.mpr ⟨⟨l₂, h2Near⟩, by
                    split_ifs with hne
                    · exact ⟨(x, y), hEq12, hEq13⟩
                    · exact absurd h12l hne⟩⟩)
              · have h3n := hlt_of_ne hl₃ h3
                rw [hDnext_ne h1] at hEq12 hEq13; rw [hDnext_ne h2] at hEq12; rw [hDnext_ne h3] at hEq13
                exact st.no_triple l₁ l₂ l₃ h1n h2n h3n x y z h12 h13 h23 hEq12 hEq13
        init_ge := fun l hl => by
          have hlk : l ≠ k := fun h => by rw [h, hk_eq] at hl; omega
          rw [hDnext_ne hlk]; exact st.init_ge l (Nat.le_of_succ_le hl) },
        fun l hl => hDnext_ne (fun h => by rw [h, hk_eq] at hl; exact lt_irrefl _ hl)⟩
    · -- No `k` with `enum k = n`: carry state unchanged!
      have hlt_prev : ∀ {l : κ}, enum l < n + 1 → enum l < n := fun {l} hl =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hex ⟨l, he⟩
      exact ⟨{
        D := st.D, sub := st.sub, band_eq := st.band_eq, band_avoid := st.band_avoid,
        bij := st.bij, self_central := st.self_central, clAll_av := st.clAll_av,
        clInt_av := st.clInt_av, own_bp := st.own_bp, q_ev := st.q_ev,
        sym_hit := st.sym_hit, sym_tr := st.sym_tr, sym_uniq_own := st.sym_uniq_own,
        self_tr := fun l hl => st.self_tr l (hlt_prev hl),
        pair_tr := fun l₁ l₂ h1 h2 => st.pair_tr l₁ l₂ (hlt_prev h1) (hlt_prev h2),
        cap_tr := fun l hl => st.cap_tr l (hlt_prev hl),
        no_triple := fun l₁ l₂ l₃ h1 h2 h3 => st.no_triple l₁ l₂ l₃ (hlt_prev h1) (hlt_prev h2) (hlt_prev h3),
        init_ge := fun l hl => st.init_ge l (Nat.le_of_succ_le hl) }, fun _ _ => rfl⟩
  -- 5. Iterate `hstep_ex` and take the stabilizing limit `W' k := (seq (enum k + 1)).D k`!
  let seq : ∀ n : ℕ, SwarmW13CrossState st1 ClosedAvoidAll ClosedAvoidInt enum n :=
    Nat.rec st0 (fun n st => Classical.choose (hstep_ex n st))
  have hstab_one : ∀ (n : ℕ) (k : κ), enum k < n → (seq (n + 1)).D k = (seq n).D k :=
    fun n k hkn => Classical.choose_spec (hstep_ex n (seq n)) k hkn
  have hstab : ∀ {m n : ℕ} (k : κ), enum k < m → m ≤ n → (seq n).D k = (seq m).D k := by
    intro m n k hkm hmn
    induction hmn with
    | refl => rfl
    | @step n' hmn' ih => exact (hstab_one n' k (lt_of_lt_of_le hkm hmn')).trans ih
  let W' : ∀ k : κ, CInfFramedDisc (base.B.S3.S.b_W k) := fun k => (seq (enum k + 1)).D k
  have hW'_at : ∀ {n : ℕ} (k : κ), enum k < n → (seq n).D k = W' k := fun {n} k hkn =>
    hstab k (Nat.lt_succ_self _) hkn
  have hW'_sub : ∀ k, Set.range (W' k).framing ⊆ Set.range (st1.W₁ k).framing := fun k => (seq _).sub k
  have hW'_lf : LocallyFinite fun k => Set.range (W' k).framing := st1.hW₁_lf.subset hW'_sub
  -- 6. Full-framing thinning of `st1.sym₀ k` against closed `⋃ l ≠ k, Set.range (W' l).core`!
  have hSym_thin_ex : ∀ k : κ, ∃ S : SwarmW13SymContractionSphere (pre.C_par k) (pre.MA_par k) (pre.MB_par k)
      (st1.ε_sym k) (pre.ηM_sym k),
      S.sphere.core = (st1.sym₀ k).sphere.core ∧
      ∀ l : κ, k ≠ l → Disjoint (Set.range S.sphere.framing) (Set.range (W' l).core) := by
    intro k
    let Z_off : Set M := ⋃ l : {l : κ // l ≠ k}, Set.range (W' l.1).core
    have hZoff_cl : IsClosed Z_off :=
      ((hW'_lf.subset fun l => (W' l).range_core_subset).comp_injective Subtype.val_injective).isClosed_iUnion
        fun l => (isCompact_range (W' l.1).core.continuous).isClosed
    have hZoff_disj : Disjoint (Set.range (st1.sym₀ k).sphere.core) Z_off := by
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hZ
      obtain ⟨⟨l, hlk⟩, x, hxEq⟩ := Set.mem_iUnion.mp hZ
      exact (seq (enum l + 1)).clAll_av l x (Or.inr (Set.mem_iUnion₂.mpr ⟨k, Ne.symm hlk, u, hxEq.symm⟩))
    obtain ⟨S, hScore, _, hSdisj⟩ := swarmW13_thin_symContractionSphere_avoid_closed (pre.hR_par k)
      (st1.hε_pos k) (st1.hε_le k) (pre.hηM_pos k) (pre.hMA_col k) (pre.hMB_col k)
      (st1.sym₀ k) hZoff_cl hZoff_disj
    refine ⟨S, hScore, fun l hkl => hSdisj.mono_right (Set.subset_iUnion_of_subset ⟨l, Ne.symm hkl⟩ Set.Subset.rfl)⟩
  choose sym hsym_core hsym_off using hSym_thin_ex
  -- 7. Assemble `SwarmW13M2PushedWhitney base pre`!
  exact ⟨{
    ε_sym := st1.ε_sym
    hε_pos := st1.hε_pos
    hε_le := st1.hε_le
    hε_le_ηM := st1.hε_le_ηM
    sym := sym
    W' := W'
    hW'_bij := fun k => (seq _).bij k
    hW'_band_eq := fun k => (seq _).band_eq k
    hW'_band_core_clear := fun k x q hx hq _ hEq =>
      (seq _).band_avoid k x hx ⟨q, hq, hEq.symm⟩
    hW'_dp_open := fun k x y hxy hEq =>
      ⟨mem_ball_zero_iff.mpr (((seq _).self_central k x y hxy hEq).1.trans
        ((base.B.S3.bandStart_lt_half k).trans (by norm_num))),
       mem_ball_zero_iff.mpr (((seq _).self_central k x y hxy hEq).2.trans
        ((base.B.S3.bandStart_lt_half k).trans (by norm_num)))⟩
    hW'_finite_dp := fun k =>
      (disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant
        (W' k) ((seq _).bij k)
        (fun x y hxy hEq => ⟨((seq _).self_central k x y hxy hEq).1.trans
          ((base.B.S3.bandStart_lt_half k).trans (by norm_num)),
          ((seq _).self_central k x y hxy hEq).2.trans
          ((base.B.S3.bandStart_lt_half k).trans (by norm_num))⟩)
        ((seq _).self_tr k (Nat.lt_succ_self _))).1
    hW'_small := fun k => (st1.hW₁_small k).mono (hW'_sub k)
    hW'_lf := hW'_lf
    hW'_central_collar := fun k x hx => by
      by_cases hb : ‖(x : Euc 2)‖ < bS k
      · exact (seq _).clInt_av k x hb
      · push Not at hb
        have h0 : (W' k).core x = (W₀ k).core x :=
          (seq _).band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hb
        rw [h0]; exact base.B.S3.central_core_clear k x hx
    hW'_foreign_collar := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hcol
      exact (seq _).clAll_av k x (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨l, Ne.symm hkl, hcol⟩)))))
    hW'_q_ev := fun k x hx => by
      have hxeq : x = st1.x_q k := congrArg Prod.snd (st1.hx_q_uniq k k x hx)
      subst hxeq; exact (seq _).q_ev k
    hW'_own_bodyPunc := fun k => (seq _).own_bp k
    hW'_foreign_bodyPunc := fun k l hkl => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hbp
      exact (seq _).clAll_av l x (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, hbp⟩))))
    hW'_transverse := fun k l x y hne => by
      by_cases hkl : k = l
      · subst hkl
        have hxy : x ≠ y := fun h => hne (by rw [h])
        by_cases hEq : (W' k).core x = (W' k).core y
        · exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
            (by simpa only [discCoreMap4D_eq_core] using hEq)).mp
            ((seq _).self_tr k (Nat.lt_succ_self _) x y hxy hEq)
        · intro hMap; exact absurd (by simpa only [discCoreMap4D_eq_core] using hMap) hEq
      · let N := max (enum k) (enum l) + 1
        have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
        have hlN : enum l < N := Nat.lt_succ_of_le (le_max_right _ _)
        by_cases hEq : (W' k).core x = (W' l).core y
        · have htr := (seq N).pair_tr k l hkN hlN hkl x y (by rwa [hW'_at k hkN, hW'_at l hlN])
          rw [hW'_at k hkN, hW'_at l hlN] at htr
          exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
            (by simpa only [discCoreMap4D_eq_core] using hEq)).mp htr
        · intro hMap; exact absurd (by simpa only [discCoreMap4D_eq_core] using hMap) hEq
    hW'_no_triple := fun k l m x y z h12 h13 h23 hEq12 hEq13 => by
      let N := max (max (enum k) (enum l)) (enum m) + 1
      have hkN : enum k < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
      have hlN : enum l < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
      have hmN : enum m < N := Nat.lt_succ_of_le (le_max_right _ _)
      have hnt := (seq N).no_triple k l m hkN hlN hmN x y z h12 h13 h23
      rw [hW'_at k hkN, hW'_at l hlN, hW'_at m hmN] at hnt
      exact hnt hEq12 hEq13
    hW'_outer_meridian_disj := fun k l b => by
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hmem
      exact (seq _).clAll_av l x (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, hmem⟩⟩)))
    sym_hit_unique := fun k => by
      refine ⟨pre.x_sym k, (seq _).sym_hit k, ?_, fun u y hEq => ?_⟩
      · rw [swarmW13_sphereCoreAt_eq_of_core_eq (hsym_core k) symHitPole]
        exact (seq _).sym_tr k
      · rw [hsym_core k] at hEq
        exact (seq _).sym_uniq_own k u y hEq
    sym_off_diag := hsym_off
    cap_whitney_transverse := fun k l b x y => by
      have hcap_eq : (if b then discCoreMap4D (base.U.meridianB_tubed k) else discCoreMap4D (base.U.meridianA_tubed k)) =
          discCoreMap4D (swarmW13Ucap base k b) := by cases b <;> rfl
      rw [hcap_eq]
      by_cases hEq : (swarmW13Ucap base k b).core x = (W' l).core y
      · have htr := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq.symm)).mp
          ((seq _).cap_tr l (Nat.lt_succ_self _) k b y x hEq.symm)
        intro hMap; have h0 := htr hMap.symm
        dsimp only at h0 ⊢; rw [← hMap, sup_comm] at h0; exact h0
      · intro hMap; exact absurd (by simpa only [discCoreMap4D_eq_core] using hMap) hEq }⟩

/-- **Final Audited Master Bridge (`swarmW13_p1aWhitneyCompletionHyp_v5_canon_of_M1Pre_M3`)**:
Unconditionally discharges **Milestone M2** (via `swarmW13_exists_m2_pushedWhitney` atop
`swarmW13_exists_preparedBase_bodyClear`) and **Milestone M4**, reducing the literal frozen
Frontier #2 target `P1AWhitneyCompletionHyp_v5_canon` cleanly to the two peer hypotheses
`SwarmW13M1PreHyp` (parallel-copy symmetric pre-spheres, `#61`) and `SwarmW13M3Hyp` (final tubed caps)! -/
theorem swarmW13_p1aWhitneyCompletionHyp_v5_canon_of_M1Pre_M3
    (hM1 : SwarmW13M1PreHyp) (hM3 : SwarmW13M3Hyp) :
    P1AWhitneyCompletionHyp_v5_canon := by
  apply swarmV5_p1aWhitneyCompletionHyp_v5_canon_of_caps
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨base, hU_body⟩ := swarmW13_exists_preparedBase_bodyClear η_fill P A
  obtain ⟨pre⟩ := hM1 η_fill P A base
  obtain ⟨m2⟩ := swarmW13_exists_m2_pushedWhitney η_fill P A base hU_body pre
  obtain ⟨caps⟩ := hM3 η_fill P A base pre m2
  refine ⟨m2.S3', base.B.hcoreF, fun i => by change (base.B.S3.S.G' i).core = _; rw [base.B.hG_eq], ⟨caps⟩⟩

end FinalM2Assembly

end Poincare4DModern.Core
