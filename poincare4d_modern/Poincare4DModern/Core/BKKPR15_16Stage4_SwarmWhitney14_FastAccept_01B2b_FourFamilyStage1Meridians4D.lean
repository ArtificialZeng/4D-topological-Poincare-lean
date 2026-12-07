import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_01B2a_FourFamilySetup4D

/-!
# SwarmWhitney14 FastAccept 01B2b: Unconditional Four-Family Stage-1 Meridian Tubing

Given ANY `B : SwarmW14FineStage3Bundle η_fill P A` whose Whitney discs avoid all double points of
`A.G` (`Disjoint (⋃ l, range W_l.core) (swarmW14GDoublePoints A)`, unconditionally supplied by
`01B1_CleanWOffGdp4D`), constructs the complete four-family Stage-1 meridian package
`SwarmW14Stage1Meridians B` on `S.κ × Bool × Bool` (`M_corA`, `M_corB`, `M_symA`, `M_symB`):

- Per-disc tolerances `(δ_pole i, δ_pt i, ε_d i)` combining `G–G` push-off stability, `CF`
  upgraded filling margins, avoidance of `outerCollar`, `slipChart.imgBall`, foreign `S.F'`,
  `W_l` outer bands `{7/16 ≤ ‖p.1‖}`, AND `Z_G_dp` separation from `⋃ l, range W_l.core`.
- Per-disc generic fiber push-offs via `swarmW14_exists_generic_sphere_pushoff` (`01A`),
  simultaneously pairwise distinct, nonzero, transverse to all `W_l`, and avoiding all `W_l`
  self-double-points and `W_l ∩ W_{l'}` cross-intersections.
- Global `ℕ`-induction over countable `S.κ × Bool × Bool` calling
  `swarmW12_tube_single_meridian_confined` with `E_base` avoiding `outerCollar`, `W_l.framing`,
  `body ∪ puncture`, outer corner meridians, `C_slip '' swarmW14SymModelOuterSet`,
  `(thickening δ_F (range (A.F i).core))ᶜ`, all other raw meridians, all other `g_push`, and all
  previous `imgBall`s.
- Exports full `p1aFineStage3Radius` control diameter, mutual & self transversality, ZERO triple
  points (`W_l ∩ M₁ ∩ M₂ = ∅`, `W_l ∩ W_{l'} ∩ M = ∅`, `W_l ∩ DP(M) = ∅`), exact `W_l ∩ M`
  regularity (`hW_hit_spec`), and full Clause-6 pairings & `η_fill`-small fillings!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ## Section 1: Single-Tube Record & `SwarmW14Stage1Meridians` Structure -/

section Stage1MeridiansStruct

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- Packaged output of one confined Stage-1 meridian tubing call for `idx : S.κ × Bool × Bool`. -/
structure SwarmW14SingleTubeOut (B : SwarmW14FineStage3Bundle η_fill P A)
    (idx : B.S3.S.κ × Bool × Bool) (v : ClosedD2) (g_push : CInfFramedSphere M K)
    (u_g : SphereS2) (ρ_cap' : ℝ) (E_base : Set M) where
  M_raw : CInfFramedDisc (swarmW14RawMerBdy B idx)
  M_tubed : CInfFramedDisc (swarmW14RawMerBdy B idx)
  g_clear : CInfFramedSphere M K
  ρ_s : ℝ
  imgBall : Set M
  flip_b : Bool
  hρ_pos : 0 < ρ_s
  hρ_lt : ρ_s < ρ_cap'
  hraw_core : M_raw.core = (swarmW14RawMerDisc B idx).core
  hgc_flip : ∀ y : SphereS2, g_clear.core y =
    (B.S3.S.G' (swarmW14TargetDisc B idx)).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b y)
  hgc_rc : Set.range g_clear.core =
    Set.range ((B.S3.S.G' (swarmW14TargetDisc B idx)).parallelPushoff v)
  hgc_rng : Set.range g_clear.framing ⊆ Set.range g_push.framing
  hprep : PreparedFramedPipeReplacement M_raw M_tubed g_clear
  hbij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))
  hout : ∀ p : StandardHandle, (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    M_tubed.framing p = (swarmW14RawMerDisc B idx).framing p
  hin : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 3 / 16 →
    M_tubed.framing p ∈
      (swarmW14RawMerDisc B idx).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
        imgBall ∪ Set.range g_clear.framing
  hclear : Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P B.S3.S.F')
  hrng_sub : Set.range M_tubed.framing ⊆
    Set.range (swarmW14RawMerDisc B idx).framing ∪ imgBall ∪ Set.range g_clear.framing
  himg_sub_F : imgBall ⊆ Set.range (B.S3.S.F' (swarmW14TargetDisc B idx)).framing
  himg_disj_base : Disjoint imgBall E_base
  hcore_out : ∀ x : ClosedD2, (3 / 8 : ℝ) * ρ_s ≤ ‖(x : Euc 2)‖ →
    M_tubed.core x = (swarmW14RawMerDisc B idx).core x
  hcore_tube_mem : ∀ x : ClosedD2, 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ →
    ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s → M_tubed.core x ∈ imgBall
  hcore_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s) →
    M_tubed.core x = (B.S3.S.G' (swarmW14TargetDisc B idx)).parallelPushoff v
      (swarmW12SphereFlipHomeo u_g flip_b
        (swarmW10StereoAtInv u_g ((16 / (3 * ρ_s ^ 2)) • (x : Euc 2))))
  htube_inj : Set.InjOn M_tubed.core
    {x : ClosedD2 | 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s}
  hD_tube_disj : ∀ x₁ x₂ : ClosedD2,
    1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    (3 / 8 : ℝ) * ρ_s ≤ ‖(x₂ : Euc 2)‖ → M_tubed.core x₁ ≠ M_tubed.core x₂
  hg_tube_disj : ∀ x₁ x₂ : ClosedD2,
    1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
    ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s) → M_tubed.core x₁ ≠ M_tubed.core x₂

/-- **Complete Four-Family Stage-1 Meridian Package (`SwarmW14Stage1Meridians`)**:
Supplies all four Stage-1 meridian families `(k, isSym, isB)` with full clearances, fine-scale
control diameter, mutual & self transversality, zero triple points with `W_l`, transverse `W_l ∩ M`
hits strictly inside the inner dual caps, and complete Clause-6 fillings avoiding `bodyObstacle_v4`. -/
structure SwarmW14Stage1Meridians (B : SwarmW14FineStage3Bundle η_fill P A) where
  off : B.S3.S.κ × Bool × Bool → ClosedD2
  u_g : B.S3.S.κ × Bool × Bool → SphereS2
  M_raw : ∀ idx : B.S3.S.κ × Bool × Bool, CInfFramedDisc (swarmW14RawMerBdy B idx)
  M_tubed : ∀ idx : B.S3.S.κ × Bool × Bool, CInfFramedDisc (swarmW14RawMerBdy B idx)
  g_clear : B.S3.S.κ × Bool × Bool → CInfFramedSphere M K
  ρ_s : B.S3.S.κ × Bool × Bool → ℝ
  imgBall : B.S3.S.κ × Bool × Bool → Set M
  flip_b : B.S3.S.κ × Bool × Bool → Bool
  hρ_pos : ∀ idx, 0 < ρ_s idx
  hρ_half : ∀ idx, ρ_s idx < 1 / 2
  hraw_core : ∀ idx, (M_raw idx).core = (swarmW14RawMerDisc B idx).core
  hprep : ∀ idx, PreparedFramedPipeReplacement (M_raw idx) (M_tubed idx) (g_clear idx)
  hbij : ∀ idx (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((M_tubed idx).extMap (handleToEuc4 p)) ∘ (M_tubed idx).extMap)
      (handleToEuc4 p))
  hout : ∀ idx (p : StandardHandle), (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (M_tubed idx).framing p = (swarmW14RawMerDisc B idx).framing p
  hin : ∀ idx (p : StandardHandle), ‖(p.1 : Euc 2)‖ < 3 / 16 →
    (M_tubed idx).framing p ∈
      (swarmW14RawMerDisc B idx).framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
        imgBall idx ∪ Set.range (g_clear idx).framing
  hclear : ∀ idx, Disjoint (Set.range (M_tubed idx).framing) (stage3WhitneyObstacle P B.S3.S.F')
  hrng_sub : ∀ idx, Set.range (M_tubed idx).framing ⊆
    Set.range (swarmW14RawMerDisc B idx).framing ∪ imgBall idx ∪ Set.range (g_clear idx).framing
  hcore_out : ∀ idx (x : ClosedD2), (3 / 8 : ℝ) * ρ_s idx ≤ ‖(x : Euc 2)‖ →
    (M_tubed idx).core x = (swarmW14RawMerDisc B idx).core x
  hcore_tube : ∀ idx (x : ClosedD2), 1 / 2 * ((3 / 8 : ℝ) * ρ_s idx) ≤ ‖(x : Euc 2)‖ →
    ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s idx → (M_tubed idx).core x ∈ imgBall idx
  hcore_in : ∀ idx (x : ClosedD2), ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s idx) →
    (M_tubed idx).core x = (A.G (swarmW14TargetDisc B idx)).parallelPushoff (off idx)
      (swarmW12SphereFlipHomeo (u_g idx) (flip_b idx)
        (swarmW10StereoAtInv (u_g idx) ((16 / (3 * ρ_s idx ^ 2)) • (x : Euc 2))))
  -- Fine-scale control diameter & local finiteness
  hM_fine_small : ∀ k : B.S3.S.κ,
    HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
      ((B.slipChart k).chart.imgBall ∪
        Set.range (M_tubed (k, false, false)).framing ∪
        Set.range (M_tubed (k, false, true)).framing ∪
        Set.range (M_tubed (k, true, false)).framing ∪
        Set.range (M_tubed (k, true, true)).framing)
  hM_lf : LocallyFinite (fun idx : B.S3.S.κ × Bool × Bool => Set.range (M_tubed idx).framing)
  -- Geometric clearances
  hM_disj_col : ∀ idx l,
    Disjoint (Set.range (M_tubed idx).framing) (Set.range (B.S3.S.outerCollar l).collarMap)
  hM_cor_int_disj_core : ∀ k (isB : Bool),
    Disjoint ((M_tubed (k, false, isB)).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (B.S3.pkg.lift k).model.toThickened.coreSurface
  hM_added_disj_body_punc : ∀ idx l,
    Disjoint (imgBall idx ∪ Set.range (g_clear idx).framing)
      ((B.S3.pkg.lift l).model.toThickened.thickening ∪ Set.range (B.S3.pkg.lift l).punctureCap.disc.framing)
  hM_added_disj_outMer : ∀ idx l (b : Bool),
    Disjoint (imgBall idx ∪ Set.range (g_clear idx).framing)
      (B.S3.pkg.rawMeridianFraming l b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hM_added_disj_symOuter : ∀ idx l,
    Disjoint (imgBall idx ∪ Set.range (g_clear idx).framing)
      ((B.slipChart l).chart.scaledEmbed '' swarmW14SymModelOuterSet)
  hM_cor_disj_symOuter : ∀ k (isB : Bool) l,
    Disjoint (Set.range (M_tubed (k, false, isB)).framing)
      ((B.slipChart l).chart.scaledEmbed '' swarmW14SymModelOuterSet)
  hGclear_disj_slipImg : ∀ idx l,
    Disjoint (Set.range (g_clear idx).framing) ((B.slipChart l).chart.imgBall)
  hImg_disj_W : ∀ idx l,
    Disjoint (imgBall idx) (Set.range (B.S3.S.whitney l).framing)
  hM_disj_W_core_band : ∀ idx l,
    Disjoint (Set.range (M_tubed idx).framing)
      ((B.S3.S.whitney l).core '' {x : ClosedD2 | (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖})
  -- Intersection confinement, zero triple points, Whitney hit regularity, & Clause 6
  hOnly_in_ne : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → ∀ x y : ClosedD2,
    (M_tubed idx₁).core x = (M_tubed idx₂).core y →
    ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s idx₁) ∧
    ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s idx₂)
  hOnly_in_self : ∀ idx (x y : ClosedD2), x ≠ y →
    (M_tubed idx).core x = (M_tubed idx).core y →
    ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s idx) ∧
    ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s idx)
  hM_inter_disj_W_ne : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → ∀ x y : ClosedD2,
    (M_tubed idx₁).core x = (M_tubed idx₂).core y →
    (M_tubed idx₁).core x ∉ ⋃ l, Set.range (B.S3.S.whitney l).core
  hM_inter_disj_W_self : ∀ idx (x y : ClosedD2), x ≠ y →
    (M_tubed idx).core x = (M_tubed idx).core y →
    (M_tubed idx).core x ∉ ⋃ l, Set.range (B.S3.S.whitney l).core
  hW_hit_spec : ∀ l idx (x u : ClosedD2),
    (B.S3.S.whitney l).core x = (M_tubed idx).core u →
    ‖(x : Euc 2)‖ < 7 / 16 ∧
    ‖(u : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s idx) ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (B.S3.S.whitney l)) (discCoreMap4D (M_tubed idx)) x.1 u.1 ∧
    (∀ l' y, (l', y) ≠ (l, x) → (B.S3.S.whitney l').core y ≠ (B.S3.S.whitney l).core x) ∧
    (∀ idx' v, (idx', v) ≠ (idx, u) → (M_tubed idx').core v ≠ (M_tubed idx).core u) ∧
    (∀ m, (B.S3.S.whitney l).core x ∉ (B.slipChart m).chart.imgBall)
  hM_transverse_ne : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → ∀ x y : ClosedD2,
    IsManifoldTransverseAt 4 (discCoreMap4D (M_tubed idx₁)) (discCoreMap4D (M_tubed idx₂)) x.1 y.1
  hM_transverse_self : ∀ idx (x y : ClosedD2), x ≠ y →
    IsManifoldTransverseAt 4 (discCoreMap4D (M_tubed idx)) (discCoreMap4D (M_tubed idx)) x.1 y.1
  hM_clause6_ne : ∀ idx₁ idx₂, idx₁ ≠ idx₂ →
    ∃ inv : {p : ClosedD2 × ClosedD2 | (M_tubed idx₁).core p.1 = (M_tubed idx₂).core p.2} →
        {p : ClosedD2 × ClosedD2 | (M_tubed idx₁).core p.1 = (M_tubed idx₂).core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (M_tubed idx₁)) (discCoreMap4D (M_tubed idx₂))
          (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (M_tubed idx₁)) (discCoreMap4D (M_tubed idx₂))
          p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | (M_tubed idx₁).core p.1 = (M_tubed idx₂).core p.2},
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (M_tubed idx₁).core (M_tubed idx₂).core
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))
  hM_clause6_self : ∀ idx,
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (M_tubed idx).core p.1 = (M_tubed idx).core p.2} →
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (M_tubed idx).core p.1 = (M_tubed idx).core p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (M_tubed idx)) (discCoreMap4D (M_tubed idx))
          (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (M_tubed idx)) (discCoreMap4D (M_tubed idx))
          p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (M_tubed idx).core p.1 = (M_tubed idx).core p.2},
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (M_tubed idx).core (M_tubed idx).core
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) B.S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))

end Stage1MeridiansStruct

/-! ## Section 2: Unconditional Construction `swarmW14_exists_stage1Meridians` -/

section Stage1MeridiansBuild

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW14_cast_col_bwd_fwd' {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂)
    (k : D₁.κ) : (hD ▸ (hD ▸ k : D₂.κ) : D₁.κ) = k := by
  cases hD; rfl

private lemma swarmW14_cast_col_pairArc {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂)
    (k : D₁.κ) (side : Bool) :
    pairArcIndex A D₂.pair (hD ▸ k, side) = pairArcIndex A D₁.pair (k, side) := by
  cases hD; rfl

private lemma swarmW14_type_cast_inj' {α β : Type} (h : α = β) :
    Function.Injective (fun k : α => (h ▸ k : β)) := by
  cases h; exact Function.injective_id

omit [SecondCountableTopology M] in
/-- Finite sequential choice of pairwise-distinct generic sphere push-offs in a finite fiber. -/
private lemma swarmW14_exists_fin_distinct_generic_pushoffs
    (G : CInfFramedSphere M K)
    (hG_bij : ∀ (x : SphereS2) (v : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (x, v)) ∘ sphereLocalFramedMap4D G x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1))))
    {m : ℕ} {V : Fin m → Set (Euc 2)} {surf : Fin m → Euc 2 → M}
    (hV_open : ∀ j, IsOpen (V j))
    (hsurf_sm : ∀ j, ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (surf j) (V j))
    {Z : Set M} (hZ_fin : Z.Finite) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ c : Fin n → ClosedD2,
      Function.Injective c ∧
      (∀ t, (c t).1 ≠ 0 ∧ ‖(c t).1‖ < η) ∧
      (∀ t (j : Fin m) (y : SphereS2) (x : Euc 2), x ∈ V j →
        IsManifoldTransverseAt 4
          (fun u => G.extMap (sphereLocalParam4D y u, (c t).1)) (surf j)
          (sphereLocalCoord4D y) x) ∧
      (∀ t (y : SphereS2), G.parallelPushoff (c t) y ∉ Z) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ k ih =>
    obtain ⟨c, hc_inj, hc_bd, hc_tr, hc_av⟩ := ih
    let S_forb : Set (Euc 2) := Set.range (fun t : Fin k => (c t).1)
    have hSf_fin : S_forb.Finite := Set.finite_range _
    obtain ⟨c_new, hne0, hlt, hnotF, htr_new, hav_new⟩ :=
      swarmW14_exists_generic_sphere_pushoff G hG_bij hV_open hsurf_sm hZ_fin hSf_fin hη
    let c' : Fin (k + 1) → ClosedD2 := Fin.snoc c c_new
    refine ⟨c', ?_, ?_, ?_, ?_⟩
    · intro a b hab
      revert hab
      refine Fin.lastCases ?_ (fun a₀ => ?_) a <;> refine Fin.lastCases ?_ (fun b₀ => ?_) b
      · intro _; rfl
      · intro hab; exfalso; simp only [c', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact hnotF ⟨b₀, congrArg Subtype.val hab.symm⟩
      · intro hab; exfalso; simp only [c', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact hnotF ⟨a₀, congrArg Subtype.val hab⟩
      · intro hab; simp only [c', Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (hc_inj hab)
    · intro t; refine Fin.lastCases ?_ (fun t₀ => ?_) t
      · simp only [c', Fin.snoc_last]; exact ⟨hne0, hlt⟩
      · simp only [c', Fin.snoc_castSucc]; exact hc_bd t₀
    · intro t; refine Fin.lastCases ?_ (fun t₀ => ?_) t
      · simp only [c', Fin.snoc_last]; exact htr_new
      · simp only [c', Fin.snoc_castSucc]; exact hc_tr t₀
    · intro t; refine Fin.lastCases ?_ (fun t₀ => ?_) t
      · simp only [c', Fin.snoc_last]; exact hav_new
      · simp only [c', Fin.snoc_castSucc]; exact hc_av t₀

set_option maxHeartbeats 1200000 in
/-- **Unconditional Four-Family Stage-1 Meridian Tubing**:
Given ANY `B : SwarmW14FineStage3Bundle η_fill P A` whose Whitney discs avoid `swarmW14GDoublePoints A`,
unconditionally produces `SwarmW14Stage1Meridians B`. -/
theorem swarmW14_exists_stage1Meridians
    (B : SwarmW14FineStage3Bundle η_fill P A)
    (hW_avoid_Gdp : Disjoint (⋃ l : B.S3.S.κ, Set.range (B.S3.S.whitney l).core) (swarmW14GDoublePoints A)) :
    Nonempty (SwarmW14Stage1Meridians B) := by
  classical
  let S := B.S3.S
  let pkg := B.S3.pkg
  let CF := B.B0.B11.CF
  let Obs : Set M := pkg.bodyObstacle_v4
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  -- Step 1: Closedness & local finiteness of static obstacle families
  have hCol_lf : LocallyFinite (fun k : S.κ => Set.range (S.outerCollar k).collarMap) :=
    ((B.B0.col.outerCollar_lf).comp_injective (swarmW14_type_cast_inj' B.hκ_eq)).subset fun k => by
      rw [B.hcol_eq k]; exact subset_rfl
  have hCol_cl : IsClosed (⋃ k : S.κ, Set.range (S.outerCollar k).collarMap) :=
    hCol_lf.isClosed_iUnion fun k => by
      have : CompactSpace outerCollarAnnulus :=
        isCompact_iff_compactSpace.mp
          ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact)
      exact (isCompact_range (S.outerCollar k).isEmbedding.continuous).isClosed
  have hColHalf_cl : IsClosed (⋃ k : S.κ, (S.outerCollar k).collarMap '' outerCollarClosedHalf) :=
    (hCol_lf.subset fun k => Set.image_subset_range _ _).isClosed_iUnion fun k => by
      have : CompactSpace outerCollarAnnulus :=
        isCompact_iff_compactSpace.mp
          ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact)
      have hcpt : IsCompact outerCollarClosedHalf :=
        (isClosed_le continuous_const (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).norm).isCompact
      exact (hcpt.image (S.outerCollar k).isEmbedding.continuous).isClosed
  have hSlip_cl : IsClosed (⋃ k : S.κ, (B.slipChart k).chart.imgBall) :=
    B.hslip_lf.isClosed_iUnion fun k =>
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((B.slipChart k).chart.e.continuousOn_symm.mono (B.slipChart k).chart.closedBall_subset_target)).isClosed
  have hSymOut_cl : IsClosed (⋃ k : S.κ, (B.slipChart k).chart.scaledEmbed '' swarmW14SymModelOuterSet) :=
    (B.hslip_lf.subset fun k =>
      (Set.image_mono fun z hz => Metric.closedBall_subset_closedBall (by norm_num) hz.1.1).trans
        ((B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le)).isClosed_iUnion fun k =>
      (swarmW14_isCompact_symModelOuterSet.image_of_continuousOn
        ((B.slipChart k).chart.scaledEmbed_continuousOn (B.slipChart k).scale_four.le |>.mono
          (fun z hz => Metric.closedBall_subset_closedBall (by norm_num) hz.1.1))).isClosed
  have hBP_cl : IsClosed (⋃ k : S.κ,
      (pkg.lift k).model.toThickened.thickening ∪ Set.range (pkg.lift k).punctureCap.disc.framing) :=
    (pkg.CC.locally_finite.subset fun k => pkg.body_and_puncture_subset_imgBall k).isClosed_iUnion fun k =>
      ((pkg.lift k).model.toThickened.isCompact_thickening.union
        (isCompact_range (pkg.lift k).punctureCap.disc.framing.continuous)).isClosed
  have hOutMer_cl : IsClosed (⋃ kb : S.κ × Bool,
      pkg.rawMeridianFraming kb.1 kb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun kb : S.κ × Bool =>
        pkg.rawMeridianFraming kb.1 kb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
      (swarmW14_locallyFinite_reindex pkg.CC.locally_finite (f := Prod.fst) fun k =>
        ((Set.finite_singleton (k, false)).union (Set.finite_singleton (k, true))).subset
          fun ⟨l, b⟩ hl => by subst hl; cases b <;> simp).subset fun ⟨l, b⟩ =>
        (Set.image_subset_range _ _).trans (pkg.rawMeridianFraming_subset_imgBall l b)
    exact hlf.isClosed_iUnion fun ⟨l, b⟩ => by
      have hcpt : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
      cases b
      · exact (hcpt.image (pkg.lift l).meridianA.framing.continuous).isClosed
      · exact (hcpt.image (pkg.lift l).meridianB.framing.continuous).isClosed
  have hW_fr_cl : IsClosed (⋃ l : S.κ, Set.range (S.whitney l).framing) :=
    S.whitney_lf.isClosed_iUnion fun l => (isCompact_range (S.whitney l).framing.continuous).isClosed
  have hW_core_cl : IsClosed (⋃ l : S.κ, Set.range (S.whitney l).core) :=
    (S.whitney_lf.subset fun l => (S.whitney l).range_core_subset).isClosed_iUnion fun l =>
      (isCompact_range (S.whitney l).core.continuous).isClosed
  have hW_band_cl : IsClosed (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) :=
    (S.whitney_lf.subset fun l => Set.image_subset_range _ _).isClosed_iUnion fun l =>
      (((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        (S.whitney l).framing.continuous).isClosed
  have hObs_cl : IsClosed Obs := by
    unfold Obs SwarmW07CliffordPackage.bodyObstacle_v4
    refine ((P.isClosed_K_union_bdy.union
      ((S.FG'_lf.subset fun i => (S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (S.F' i).core.continuous).isClosed)).union hColHalf_cl).union hBP_cl
  -- Step 2: Finite target-disc fibers, strip ellipses, fine `A.F i` thickenings, & raw meridian hits
  have hFib_fin : ∀ i : ι, {idx : S.κ × Bool × Bool | swarmW14TargetDisc B idx = i}.Finite := fun i => by
    have hA_fin : ({a : B.B0.col.D.κ × Bool | pairArcIndex A B.B0.col.D.pair a = i} ×ˢ (Set.univ : Set Bool)).Finite :=
      (swarmW04H_finite_arcs_on_disc B.B0.col i).prod Set.finite_univ
    let f : S.κ × Bool × Bool → (B.B0.col.D.κ × Bool) × Bool := fun idx => ((B.hκ_eq ▸ idx.1, idx.2.2), idx.2.1)
    have hf_inj : Function.Injective f := by
      rintro ⟨k₁, s₁, b₁⟩ ⟨k₂, s₂, b₂⟩ h
      have h1 := Prod.mk.inj h
      have h2 := Prod.mk.inj h1.1
      exact Prod.ext (swarmW14_type_cast_inj' B.hκ_eq h2.1) (Prod.ext h1.2 h2.2)
    refine (hA_fin.preimage hf_inj.injOn).subset fun ⟨k, isSym, isB⟩ hidx => ?_
    refine ⟨?_, trivial⟩
    have h1 := (swarmW14_cast_col_pairArc B.B0.hcol_D (B.hκ_eq ▸ k) isB).symm
    change pairArcIndex A B.B0.col.D.pair (B.hκ_eq ▸ k, isB) = i
    rw [h1]
    cases isB
    · exact (B.hpair_snd k).symm.trans hidx
    · exact (B.hpair_fst k).symm.trans hidx
  have hE_ex : ∀ i : ι, ∃ (N : ℕ) (E : Fin N → EmbeddedDisc2D),
      (∀ r_idx, (E r_idx).disc ⊆ OpenD2) ∧
      (Pairwise fun r₁ r₂ => Disjoint (E r₁).disc (E r₂).disc) ∧
      (∀ r_idx, ∃ k' side, pairArcIndex A B.B0.col.D.pair (k', side) = i ∧
        (E r_idx).disc ⊆ swarmW04HStripDiffeo B.B0.col k' side ''
          {w : Euc 2 | |w 0| ≤ 1 / 4 + B.B0.δ_s k' side ∧ |w 1| ≤ B.B0.δ_s k' side}) ∧
      (∀ u : ClosedD2, (S.F' i).core u ∈ (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) →
        ∃ r_idx, u.1 ∈ (E r_idx).disc) := fun i => by
    obtain ⟨N, E, hsub, hpw, hrect, hcov⟩ :=
      swarmW10_stripEllipses_of_collarData B.B0.col B.B0.δ_s
        B.B0.hδ_s_pos B.B0.hδ_s_lt B.B0.hδ_s_r1 B.B0.hδ_s_r2 i
    refine ⟨N, E, hsub, hpw, hrect, fun u hu => hcov u ?_⟩
    rw [← B.hF'_core_eq i]
    obtain ⟨l, hl⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨B.hκ_eq ▸ l, by rwa [← B.hcol_eq l]⟩
  choose N_disc E_disc hE_sub hE_pw hE_rect hE_cov using hE_ex
  have hδF_ex : ∀ i : ι, ∃ δ > 0,
      HasControlDiameter r (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))
        (Metric.thickening δ (Set.range (A.F i).core)) := fun i =>
    swarmW10_hasControlDiameter_thickening_of_compact P.continuous_r
      (isCompact_range (A.F i).core.continuous) ((A.F_small i).mono (A.F i).range_core_subset)
  choose δ_F hδF_pos hδF_sm using hδF_ex
  choose y_hit hy_eq hy_tr hy_open hy_notDP hy_notStrip hy_off0 hy_uniq hy_inj hy_bij using
    fun idx => swarmW14_rawMer_hit_spec B idx
  have hy_notE : ∀ idx (r_idx : Fin (N_disc (swarmW14TargetDisc B idx))),
      (y_hit idx).1 ∉ (E_disc (swarmW14TargetDisc B idx) r_idx).disc := fun idx r_idx hmem => by
    obtain ⟨k', side, hidx, hrect⟩ := hE_rect (swarmW14TargetDisc B idx) r_idx
    exact hy_notStrip idx k' side hidx (hrect hmem)
  -- Step 3: `A.G i` clearances, `CF` upgrade margins, & `Z_G_dp` separation from `W_l.core`
  have hG_disj_col : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l; rw [B.hcol_eq l, Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨p, hp⟩
    have hm_N : (A.G i).core u ∈ B.B0.B11.F.N (B.B0.hcol_D ▸ (B.hκ_eq ▸ l)) := by
      rw [← hp, ← B.B0.hcol_N, swarmW14_cast_col_bwd_fwd' B.B0.hcol_D (B.hκ_eq ▸ l)]
      exact B.B0.col.outerCollar_sub_N _ ⟨p, rfl⟩
    exact Set.disjoint_left.mp (B.B0.B11.F.N_avoid _) hm_N (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hG_disj_band : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := fun i => by
    rw [Set.disjoint_iUnion_right]; intro l; rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨p, hp, hpEq⟩
    rw [B.hW_band_eq l p hp, B.B0.D₀_band_eq_collarExt _ p hp] at hpEq
    have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := by
      have hp' : (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_le_one_of_closedD2 p.1]
      · linarith [norm_le_one_of_closedD2 p.2]
    have hm_N : (A.G i).core u ∈ B.B0.B11.F.N (B.B0.hcol_D ▸ (B.hκ_eq ▸ l)) := by
      rw [← hpEq, ← B.B0.hcol_N]
      exact interior_subset (B.B0.col.collarExt_sub_N _ ⟨_, hdom, rfl⟩)
    exact Set.disjoint_left.mp (B.B0.B11.F.N_avoid _) hm_N (Or.inr (mem_iUnion.mpr ⟨i, u, rfl⟩))
  have hG_disj_slip : ∀ i : ι, Disjoint (Set.range (A.G i).core)
      (⋃ l : S.κ, (B.slipChart l).chart.imgBall) := fun i =>
    Set.disjoint_iUnion_right.mpr fun l => (B.hslip_avoids_G l i).symm.mono_left (by rw [B.hG'_eq i])
  have hG_av_Obs : ∀ (i : ι) (y : SphereS2), y ≠ CF.u₀ i → (A.G i).core y ∉ Obs := fun i y hy hobs => by
    rcases hobs with (hSt | hCol) | hBP
    · rcases hSt with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ((A.G i).range_core_subset ⟨y, rfl⟩) hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ((A.G i).range_core_subset ⟨y, rfl⟩) hj
      · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs
        rw [B.hF'_core_eq j] at hx
        by_cases hji : j = i
        · subst hji; exact hy (A.diag_unique j x (CF.x₀ j) y (CF.u₀ j) hx (CF.diag_eq j)).2
        · exact Set.disjoint_left.mp (A.off_diag j i hji) ⟨x, hx⟩ ⟨y, rfl⟩
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩ (mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hl⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      have hslip := swarmW14_corBall2_subset_slipImg B l
        (Set.image_mono Metric.ball_subset_closedBall
          (hl.elim (fun h => (pkg.lift l).body_in_ball2 h) (fun h => (pkg.lift l).puncture_in_ball2 h)))
      exact Set.disjoint_left.mp (hG_disj_slip i) ⟨y, rfl⟩ (mem_iUnion.mpr ⟨l, hslip⟩)
  have hG_ne_tr : ∀ (i j : ι), i ≠ j → ∀ (y₁ y₂ : SphereS2), (A.G i).core y₁ = (A.G j).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G j) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i j hij y₁ y₂ hEq => by rcases (A.GG_ne_balanced i j hij).2.1 (y₁, y₂) hEq with h | h <;> simp [h]
  have hG_self_tr : ∀ (i : ι) (y₁ y₂ : SphereS2), y₁ ≠ y₂ → (A.G i).core y₁ = (A.G i).core y₂ →
      manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) y₁)
        (sphereLocalCoreMap4D (A.G i) y₂) (sphereLocalCoord4D y₁) (sphereLocalCoord4D y₂) ≠ 0 :=
    fun i y₁ y₂ hne hEq => by rcases (A.GG_self_balanced i).2.1 (y₁, y₂) ⟨hne, hEq⟩ with h | h <;> simp [h]
  have hG_sm_fine : ∀ i : ι, HasControlDiameter r (swarmW12FineFillRadius η_fill)
      (Set.range (A.G i).framing) := fun i =>
    hasControlDiameter_mono_radius (swarmW12_casson_le_fine η_fill) (A.G_small i)
  have hUp_ne := fun (i j : ι) (hij : i ≠ j)
      (p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G j)
      (hG_sm_fine i) (hG_sm_fine j) (CF.u₀ i) (CF.u₀ j)
      p.1.1 (CF.inv_ne i j hij p).1.1 p.1.2 (CF.inv_ne i j hij p).1.2
      p.2 (CF.inv_ne i j hij p).2
      (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).1
      (CF.ne_u₀_of_G_inter i j (CF.inv_ne i j hij p).1.1 (CF.inv_ne i j hij p).1.2 (by simp [hij]) (CF.inv_ne i j hij p).2).1
      (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).2
      (CF.ne_u₀_of_G_inter i j (CF.inv_ne i j hij p).1.1 (CF.inv_ne i j hij p).1.2 (by simp [hij]) (CF.inv_ne i j hij p).2).2
      (hG_av_Obs i) (hG_av_Obs j)
      (CF.fill_ne i j hij p) (swarmW14_CF_fill_ne_bdy_eq_sphereSegLoop CF i j hij p)
      (B.hZfill_disj_bodyObs.mono_left (CF.fill_ne_sub_Z_fill i j hij p))
      (CF.fill_ne_small i j hij p)
  choose δpt_ne δv_ne hδpt_ne_pos hδv_ne_pos hUp_ne_spec using hUp_ne
  have hUp_self := fun (i : ι)
      (p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}) =>
    swarmW12_upgrade_core_filling_via_reparam η_fill P.continuous_r hObs_cl (A.G i) (A.G i)
      (hG_sm_fine i) (hG_sm_fine i) (CF.u₀ i) (CF.u₀ i)
      p.1.1 (CF.inv_self i p).1.1 p.1.2 (CF.inv_self i p).1.2
      p.2.2 (CF.inv_self i p).2.2
      (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).1
      (CF.ne_u₀_of_G_inter i i (CF.inv_self i p).1.1 (CF.inv_self i p).1.2 (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).1
      (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).2
      (CF.ne_u₀_of_G_inter i i (CF.inv_self i p).1.1 (CF.inv_self i p).1.2 (by simp [(CF.inv_self i p).2.1]) (CF.inv_self i p).2.2).2
      (hG_av_Obs i) (hG_av_Obs i)
      (CF.fill_self i p) (swarmW14_CF_fill_self_bdy_eq_sphereSegLoop CF i p)
      (B.hZfill_disj_bodyObs.mono_left (CF.fill_self_sub_Z_fill i p))
      (CF.fill_self_small i p)
  choose δpt_self δv_self hδpt_self_pos hδv_self_pos hUp_self_spec using hUp_self
  -- Continuous-open separation of every `G`-double-point from `⋃ l, Set.range (S.whitney l).core`!
  have hGdp_sep_W : ∀ (i : ι) (y₀ : SphereS2), (A.G i).core y₀ ∈ swarmW14GDoublePoints A →
      ∃ δw > 0, ∀ (y : SphereS2) (v : ClosedD2), dist y y₀ < δw → ‖v.1‖ < δw →
        (A.G i).parallelPushoff v y ∉ ⋃ l : S.κ, Set.range (S.whitney l).core := fun i y₀ hmem => by
    have hnotW : (A.G i).framing (y₀, ⟨0, mem_closedBall_self zero_le_one⟩) ∉
        ⋃ l : S.κ, Set.range (S.whitney l).core := fun h =>
      Set.disjoint_left.mp hW_avoid_Gdp h hmem
    have hcont : ContinuousAt (A.G i).framing (y₀, ⟨0, mem_closedBall_self zero_le_one⟩) :=
      (A.G i).framing.continuous.continuousAt
    obtain ⟨δw, hδw_pos, hδw_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (hW_core_cl.isOpen_compl.mem_nhds hnotW))
    refine ⟨δw, hδw_pos, fun y v hy hv => hδw_sub ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨hy, by simpa [Subtype.dist_eq, dist_zero_right] using hv⟩
  have hSne_fin : ∀ (i j : ι), i ≠ j →
      {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2}.Finite := fun i j hij =>
    (swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij) zero_lt_one).1
  have hSself_fin : ∀ i : ι,
      {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2}.Finite := fun i =>
    (swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) zero_lt_one).1
  have hPair_ne_ex : ∀ (i j : ι) (hij : i ≠ j),
      ∃ (δ_pt ε_s δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < ε_s ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2},
          δ_pt ≤ δpt_ne i j hij p ∧ δ_v ≤ δv_ne i j hij p ∧
          δ_p ≤ dist p.1.1 (CF.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (CF.u₀ j) / 2 ∧
          (∀ (y : SphereS2) (v : ClosedD2), dist y p.1.1 < δ_pt → ‖v.1‖ < δ_v →
            (A.G i).parallelPushoff v y ∉ ⋃ l : S.κ, Set.range (S.whitney l).core)) ∧
        δ_pt ≤ δ_p / 2 ∧
        ∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε_s → ‖v₂.1‖ < ε_s →
          ∃ e : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} ≃
              {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G j).parallelPushoff v₂ q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
                (fun u => (A.G j).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G j) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2)) := by
    intro i j hij
    let _ : Fintype {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} := (hSne_fin i j hij).fintype
    choose δw hδw_pos hδw_spec using fun p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} =>
      hGdp_sep_W i p.1.1 ⟨(i, p.1.1), (j, p.1.2), fun h => hij (Prod.mk.inj h).1, p.2, rfl⟩
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := swarmW14_finset_fold_min_pos 1
      (fun p : {p : SphereS2 × SphereS2 | (A.G i).core p.1 = (A.G j).core p.2} =>
        min (dist p.1.1 (CF.u₀ i) / 2) (dist p.1.2 (CF.u₀ j) / 2)) zero_lt_one
      (fun p => lt_min
        (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).1))
        (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i j p.1.1 p.1.2 (by simp [hij]) p.2).2)))
    obtain ⟨δ_pt, hδpt_pos, hδpt_p, hδpt_le⟩ := swarmW14_finset_fold_min_pos (δ_p / 2)
      (fun p => min (δpt_ne i j hij p) (δw p)) (half_pos hδp_pos)
      (fun p => lt_min (hδpt_ne_pos i j hij p) (hδw_pos p))
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := swarmW14_finset_fold_min_pos 1
      (fun p => min (δv_ne i j hij p) (δw p)) zero_lt_one
      (fun p => lt_min (hδv_ne_pos i j hij p) (hδw_pos p))
    obtain ⟨_, ε_s, hεs_pos, _, hstab⟩ :=
      swarmW10_twoSphere_constPushoff_stability_ne P.orient (A.G i) (A.G j) (hG_ne_tr i j hij) hδpt_pos
    exact ⟨δ_pt, ε_s, δ_v, δ_p, hδpt_pos, hεs_pos, hδv_pos, hδp_pos,
      fun p => ⟨(hδpt_le p).trans (min_le_left _ _), (hδv_le p).trans (min_le_left _ _),
        (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _),
        fun y v hy hv => hδw_spec p y v (hy.trans_le ((hδpt_le p).trans (min_le_right _ _)))
          (hv.trans_le ((hδv_le p).trans (min_le_right _ _)))⟩,
      hδpt_p, hstab⟩
  choose δpt_ij εs_ij δv_ij δp_ij hδpt_ij hεs_ij hδv_ij hδp_ij hbd_ij hpt_p_ij hstab_ij using hPair_ne_ex
  have hPair_self_ex : ∀ i : ι,
      ∃ (δ_pt ε_s δ_v δ_p : ℝ), 0 < δ_pt ∧ 0 < ε_s ∧ 0 < δ_v ∧ 0 < δ_p ∧
        (∀ p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2},
          δ_pt ≤ δpt_self i p ∧ δ_v ≤ δv_self i p ∧
          δ_p ≤ dist p.1.1 (CF.u₀ i) / 2 ∧ δ_p ≤ dist p.1.2 (CF.u₀ i) / 2 ∧
          (∀ (y : SphereS2) (v : ClosedD2), dist y p.1.1 < δ_pt → ‖v.1‖ < δ_v →
            (A.G i).parallelPushoff v y ∉ ⋃ l : S.κ, Set.range (S.whitney l).core)) ∧
        δ_pt ≤ δ_p / 2 ∧
        (∀ v₁ v₂ : ClosedD2, ‖v₁.1‖ < ε_s → ‖v₂.1‖ < ε_s → v₁ ≠ v₂ →
          ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
              {q : SphereS2 × SphereS2 | (A.G i).parallelPushoff v₁ q.1 = (A.G i).parallelPushoff v₂ q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v₁.1))
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v₂.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G i) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) ∧
        (∀ v : ClosedD2, ‖v.1‖ < ε_s →
          ∃ e : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} ≃
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (A.G i).parallelPushoff v q.1 = (A.G i).parallelPushoff v q.2},
            (∀ p, dist (e p).1.1 p.1.1 < δ_pt ∧ dist (e p).1.2 p.1.2 < δ_pt) ∧
            (∀ p,
              manifoldTransverseSign4D P.orient
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.1 u, v.1))
                (fun u => (A.G i).extMap (sphereLocalParam4D (e p).1.2 u, v.1))
                (sphereLocalCoord4D (e p).1.1) (sphereLocalCoord4D (e p).1.2) =
              manifoldTransverseSign4D P.orient (sphereLocalCoreMap4D (A.G i) p.1.1)
                (sphereLocalCoreMap4D (A.G i) p.1.2)
                (sphereLocalCoord4D p.1.1) (sphereLocalCoord4D p.1.2))) := by
    intro i
    let _ : Fintype {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} := (hSself_fin i).fintype
    choose δw hδw_pos hδw_spec using fun p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} =>
      hGdp_sep_W i p.1.1 ⟨(i, p.1.1), (i, p.1.2), fun h => p.2.1 (Prod.mk.inj h).2, p.2.2, rfl⟩
    obtain ⟨δ_p, hδp_pos, _, hδp_le⟩ := swarmW14_finset_fold_min_pos 1
      (fun p : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ (A.G i).core p.1 = (A.G i).core p.2} =>
        min (dist p.1.1 (CF.u₀ i) / 2) (dist p.1.2 (CF.u₀ i) / 2)) zero_lt_one
      (fun p => lt_min
        (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).1))
        (half_pos (dist_pos.mpr (CF.ne_u₀_of_G_inter i i p.1.1 p.1.2 (by simp [p.2.1]) p.2.2).2)))
    obtain ⟨δ_pt, hδpt_pos, hδpt_p, hδpt_le⟩ := swarmW14_finset_fold_min_pos (δ_p / 2)
      (fun p => min (δpt_self i p) (δw p)) (half_pos hδp_pos)
      (fun p => lt_min (hδpt_self_pos i p) (hδw_pos p))
    obtain ⟨δ_v, hδv_pos, _, hδv_le⟩ := swarmW14_finset_fold_min_pos 1
      (fun p => min (δv_self i p) (δw p)) zero_lt_one
      (fun p => lt_min (hδv_self_pos i p) (hδw_pos p))
    obtain ⟨_, ε_s, hεs_pos, _, hstab_diff, hstab_same⟩ :=
      swarmW10_twoSphere_constPushoff_stability_same P.orient (A.G i) (hG_self_tr i) hδpt_pos
    exact ⟨δ_pt, ε_s, δ_v, δ_p, hδpt_pos, hεs_pos, hδv_pos, hδp_pos,
      fun p => ⟨(hδpt_le p).trans (min_le_left _ _), (hδv_le p).trans (min_le_left _ _),
        (hδp_le p).trans (min_le_left _ _), (hδp_le p).trans (min_le_right _ _),
        fun y v hy hv => hδw_spec p y v (hy.trans_le ((hδpt_le p).trans (min_le_right _ _)))
          (hv.trans_le ((hδv_le p).trans (min_le_right _ _)))⟩,
      hδpt_p, hstab_diff, hstab_same⟩
  choose δpt_ii εs_ii δv_ii δp_ii hδpt_ii hεs_ii hδv_ii hδp_ii hbd_ii hpt_p_ii
    hstab_ii_diff hstab_ii_same using hPair_self_ex
  -- Step 4: Per-disc uniform tolerance `(δ_pole i, δ_pt i, ε_d i)`
  let J_G : ι → Set ι := fun i =>
    {j : ι | j ≠ i ∧ (Set.range (A.G i).framing ∩ Set.range (A.G j).framing).Nonempty}
  have hJG_fin : ∀ i, (J_G i).Finite := fun i =>
    ((A.FG_lf.subset fun j => Set.subset_union_right).finite_nonempty_inter_compact
      (isCompact_range (A.G i).framing.continuous)).subset fun j hj => by
        change (Set.range (A.G j).framing ∩ Set.range (A.G i).framing).Nonempty
        rw [Set.inter_comm]; exact hj.2
  have hDisc_tol : ∀ i : ι, ∃ (δ_pole δ_pt ε_d : ℝ),
      0 < δ_pole ∧ 0 < δ_pt ∧ 0 < ε_d ∧ ε_d ≤ 1 / 4 ∧
      δ_pole ≤ δp_ii i ∧ δ_pt ≤ δpt_ii i ∧ δ_pt ≤ δ_pole / 2 ∧
      ε_d ≤ εs_ii i ∧ ε_d ≤ δv_ii i ∧
      (∀ (j : ι) (hj : j ∈ J_G i),
        δ_pole ≤ min (δp_ij i j hj.1.symm) (δp_ij j i hj.1) ∧
        δ_pt ≤ min (δpt_ij i j hj.1.symm) (δpt_ij j i hj.1) ∧
        ε_d ≤ min (min (εs_ij i j hj.1.symm) (εs_ij j i hj.1))
          (min (δv_ij i j hj.1.symm) (δv_ij j i hj.1))) ∧
      (∀ (y : SphereS2) (w : ClosedD2), ‖w.1‖ ≤ ε_d →
        (A.G i).framing (y, w) ∉
          (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
          (⋃ l : S.κ, (B.slipChart l).chart.imgBall) ∪
          (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
          (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core)) ∧
      (∀ v : ClosedD2, ‖v.1‖ < ε_d →
        ∃ (x_v : ClosedD2) (u_v : SphereS2),
          (S.F' i).core x_v = (A.G i).parallelPushoff v u_v ∧
          dist x_v (CF.x₀ i) < δ_pt ∧ dist u_v (CF.u₀ i) < δ_pt ∧
          x_v.1 ∈ OpenD2 ∧ x_v.1 ∉ swarmW07SheetDP S i ∧
          (∀ r_idx : Fin (N_disc i), x_v.1 ∉ (E_disc i r_idx).disc) ∧
          (∀ idx : S.κ × Bool × Bool, swarmW14TargetDisc B idx = i → x_v.1 ≠ (y_hit idx).1) ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
            (fun u => (A.G i).extMap (sphereLocalParam4D u_v u, v.1))
            x_v.1 (sphereLocalCoord4D u_v) ≠ 0 ∧
          (∀ x u, (S.F' i).core x = (A.G i).parallelPushoff v u → x = x_v ∧ u = u_v)) ∧
      (∀ v₁ v₂ : ClosedD2, ∀ u₁ u₂ : SphereS2, ‖v₁.1‖ < ε_d → ‖v₂.1‖ < ε_d →
        dist u₁ (CF.u₀ i) < δ_pt → dist u₂ (CF.u₀ i) < δ_pt → v₁ ≠ v₂ →
        (A.G i).parallelPushoff v₁ u₁ ≠ (A.G i).parallelPushoff v₂ u₂) := by
    intro i
    let _ : Fintype (J_G i) := (hJG_fin i).fintype
    obtain ⟨δ_inj, ε_inj, hδinj_pos, hεinj_pos, _, hinj_G⟩ := sphere_framing_uniform_local_inj (A.G i)
    obtain ⟨δ_pole, hδp_pos, hδp_ii, hδp_J⟩ := swarmW14_finset_fold_min_pos (δp_ii i)
      (fun j : J_G i => min (δp_ij i j.1 j.2.1.symm) (δp_ij j.1 i j.2.1))
      (hδp_ii i) (fun j => lt_min (hδp_ij i j.1 j.2.1.symm) (hδp_ij j.1 i j.2.1))
    have hx0_open : (CF.x₀ i).1 ∈ OpenD2 := by
      by_contra hnot
      exact Set.disjoint_left.mp (A.G_disj_bdy i i)
        ((A.G i).range_core_subset ⟨CF.u₀ i, (CF.diag_eq i).symm⟩)
        (swarmW03_core_mem_boundary_of_not_open (A.F i) (CF.x₀ i) hnot)
    have hx0_notDP : (CF.x₀ i).1 ∉ swarmW07SheetDP S i := by
      rintro ⟨hx_cl, l, y, hne, hEq⟩
      rw [B.hF'_core_eq i, B.hF'_core_eq l] at hEq
      have hsub : (⟨(CF.x₀ i).1, hx_cl⟩ : ClosedD2) = CF.x₀ i := rfl
      rw [hsub] at hEq
      exact A.no_triple (Sum.inl (i, CF.x₀ i)) (Sum.inl (l, y)) (Sum.inr (i, CF.u₀ i))
        (fun h => hne (Sum.inl_injective h).symm) (by intro h; cases h) (by intro h; cases h) hEq (CF.diag_eq i)
    have hx0_notE : ∀ r_idx : Fin (N_disc i), (CF.x₀ i).1 ∉ (E_disc i r_idx).disc := by
      intro r_idx hmem
      obtain ⟨k', side, hidx, hrect⟩ := hE_rect i r_idx
      have hraw := B.B0.hδ_s_avoid_dual k' side
      rw [hidx] at hraw; exact hraw (hrect hmem)
    have hx0_notY : ∀ idx : S.κ × Bool × Bool, swarmW14TargetDisc B idx = i →
        (CF.x₀ i).1 ≠ (y_hit idx).1 := fun idx hidx hEq => by
      have hm : (A.G i).core (CF.u₀ i) ∈ (B.slipChart idx.1).chart.imgBall := by
        rw [← CF.diag_eq i, ← B.hF'_core_eq i, show CF.x₀ i = y_hit idx from Subtype.ext hEq,
          ← hidx, ← hy_eq idx]
        exact swarmW14RawMerDisc_range_subset_slipImg B idx
          ((swarmW14RawMerDisc B idx).range_core_subset ⟨_, rfl⟩)
      exact Set.disjoint_left.mp (hG_disj_slip i) ⟨CF.u₀ i, rfl⟩ (mem_iUnion.mpr ⟨idx.1, hm⟩)
    let badX : Set (Euc 2) :=
      swarmW07SheetDP S i ∪ (⋃ r_idx : Fin (N_disc i), (E_disc i r_idx).disc) ∪
        ((fun idx => (y_hit idx).1) '' {idx : S.κ × Bool × Bool | swarmW14TargetDisc B idx = i})
    have hbadX_cl : IsClosed badX :=
      ((swarmW07_F'_doublePoints_finite S i).isClosed.union
        (isClosed_iUnion_of_finite fun r_idx =>
          ((isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn
            ((E_disc i r_idx).cd_φ.continuousOn.mono
              (Metric.closedBall_subset_ball (by norm_num)))).isClosed)).union
        ((hFib_fin i).image _).isClosed
    have hx0_safe : (CF.x₀ i).1 ∈ OpenD2 ∩ badXᶜ :=
      ⟨hx0_open, fun h => by
        rcases h with (h | h) | ⟨idx, hidx, hEq⟩
        · exact hx0_notDP h
        · obtain ⟨r_idx, hr⟩ := mem_iUnion.mp h; exact hx0_notE r_idx hr
        · exact hx0_notY idx hidx hEq.symm⟩
    obtain ⟨δ_x, hδx_pos, hδx_sub⟩ :=
      Metric.isOpen_iff.mp (Metric.isOpen_ball.inter hbadX_cl.isOpen_compl) _ hx0_safe
    let δpt_base : ℝ := min (min (δpt_ii i) (δ_pole / 2)) (min (δ_inj / 2) δ_x)
    have hδpt_b : 0 < δpt_base :=
      lt_min (lt_min (hδpt_ii i) (half_pos hδp_pos)) (lt_min (half_pos hδinj_pos) hδx_pos)
    obtain ⟨δ_pt, hδpt_pos, hδpt_base, hδpt_J⟩ := swarmW14_finset_fold_min_pos δpt_base
      (fun j : J_G i => min (δpt_ij i j.1 j.2.1.symm) (δpt_ij j.1 i j.2.1))
      hδpt_b (fun j => lt_min (hδpt_ij i j.1 j.2.1.symm) (hδpt_ij j.1 i j.2.1))
    have hhit_Fi : (S.F' i).core (CF.x₀ i) = (A.G i).core (CF.u₀ i) := by rw [B.hF'_core_eq i]; exact CF.diag_eq i
    have huniq_Fi : ∀ x u, (S.F' i).core x = (A.G i).core u → x = CF.x₀ i ∧ u = CF.u₀ i :=
      fun x u h => A.diag_unique i x (CF.x₀ i) u (CF.u₀ i) (B.hF'_core_eq i ▸ h) (CF.diag_eq i)
    have htr_Fi : manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
        (sphereLocalCoreMap4D (A.G i) (CF.u₀ i)) (CF.x₀ i).1 (sphereLocalCoord4D (CF.u₀ i)) ≠ 0 := by
      rw [B.hF'_coreMap_eq i]; exact A.FG_transv i i (CF.x₀ i) (CF.u₀ i) (CF.diag_eq i)
    obtain ⟨ε_u, hεu_pos, _, hεu_spec⟩ :=
      swarmW12_disc_sphere_constPushoff_unique_near P.orient (S.F' i) (A.G i) (A.G_bij i)
        (A.G_disj_bdy i i) hhit_Fi huniq_Fi htr_Fi hδpt_pos
    let Z_av : Set M :=
      (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
      (⋃ l : S.κ, (B.slipChart l).chart.imgBall) ∪
      (⋃ l : S.κ, (S.whitney l).framing '' {p : StandardHandle | (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
      (⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core)
    have hZav_cl : IsClosed Z_av :=
      ((hCol_cl.union hSlip_cl).union hW_band_cl).union
        (((S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
          Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (S.F' l.1).core.continuous).isClosed)
    have hZav_disj : ∀ y : SphereS2, y ∈ (Set.univ : Set SphereS2) → (A.G i).core y ∉ Z_av := fun y _ h => by
      rcases h with ((h | h) | h) | h
      · exact Set.disjoint_left.mp (hG_disj_col i) ⟨y, rfl⟩ h
      · exact Set.disjoint_left.mp (hG_disj_slip i) ⟨y, rfl⟩ h
      · exact Set.disjoint_left.mp (hG_disj_band i) ⟨y, rfl⟩ h
      · obtain ⟨⟨l, hli⟩, x, hx⟩ := mem_iUnion.mp h
        exact Set.disjoint_left.mp (A.off_diag l i hli) ⟨x, B.hF'_core_eq l ▸ hx⟩ ⟨y, rfl⟩
    obtain ⟨ε_cl, hεcl_pos, _, hεcl_spec⟩ :=
      swarmW10_sphere_exists_thin_avoid (A.G i) isCompact_univ hZav_cl hZav_disj
    let ε_base : ℝ := min (min (1 / 4) (min ε_u ε_inj)) (min ε_cl (min (εs_ii i) (δv_ii i)))
    have hεb_pos : 0 < ε_base :=
      lt_min (lt_min (by norm_num) (lt_min hεu_pos hεinj_pos))
        (lt_min hεcl_pos (lt_min (hεs_ii i) (hδv_ii i)))
    obtain ⟨ε_d, hεd_pos, hεd_b, hεd_J⟩ := swarmW14_finset_fold_min_pos ε_base
      (fun j : J_G i => min (min (εs_ij i j.1 j.2.1.symm) (εs_ij j.1 i j.2.1))
        (min (δv_ij i j.1 j.2.1.symm) (δv_ij j.1 i j.2.1)))
      hεb_pos (fun j => lt_min (lt_min (hεs_ij i j.1 j.2.1.symm) (hεs_ij j.1 i j.2.1))
        (lt_min (hδv_ij i j.1 j.2.1.symm) (hδv_ij j.1 i j.2.1)))
    refine ⟨δ_pole, δ_pt, ε_d, hδp_pos, hδpt_pos, hεd_pos,
      hεd_b.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδp_ii, hδpt_base.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hδpt_base.trans ((min_le_left _ _).trans (min_le_right _ _)),
      hεd_b.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hεd_b.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      fun j hj => ⟨hδp_J ⟨j, hj⟩, hδpt_J ⟨j, hj⟩, hεd_J ⟨j, hj⟩⟩,
      fun y w hw => hεcl_spec y trivial w (hw.trans (hεd_b.trans ((min_le_right _ _).trans (min_le_left _ _)))),
      fun v hv => ?_, fun v₁ v₂ u₁ u₂ hv₁ hv₂ hu₁ hu₂ hne hEq => ?_⟩
    · obtain ⟨x_v, u_v, hhit, hdx, hdu, htr, huniq⟩ :=
        hεu_spec v (lt_of_lt_of_le hv (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      have hxs : x_v.1 ∈ OpenD2 ∩ badXᶜ := hδx_sub (Metric.mem_ball.mpr <|
        lt_of_lt_of_le (show dist x_v.1 (CF.x₀ i).1 < δ_pt from hdx)
          (hδpt_base.trans ((min_le_right _ _).trans (min_le_right _ _))))
      exact ⟨x_v, u_v, hhit, hdx, hdu, hxs.1, fun h => hxs.2 (Or.inl (Or.inl h)),
        fun r_idx h => hxs.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))),
        fun idx hidx h => hxs.2 (Or.inr ⟨idx, hidx, h.symm⟩), htr, huniq⟩
    · have hu_lt : ‖u₁.1 - u₂.1‖ < δ_inj := by
        rw [← dist_eq_norm]; change dist u₁ u₂ < δ_inj
        have ht := dist_triangle u₁ (CF.u₀ i) u₂; rw [dist_comm (CF.u₀ i) u₂] at ht
        have hle : δ_pt ≤ δ_inj / 2 := hδpt_base.trans ((min_le_right _ _).trans (min_le_left _ _))
        linarith
      exact hinj_G u₁ u₂ v₁.1 v₂.1 hu_lt
        (lt_of_lt_of_le hv₁ (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (lt_of_lt_of_le hv₂ (hεd_b.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
        (Or.inr (fun h => hne (Subtype.ext h)))
        (by rw [(A.G i).extMap_eq u₁ v₁, (A.G i).extMap_eq u₂ v₂]; exact hEq)
  choose δ_pole δ_pt ε_d hδpole_pos hδpt_pos hεd_pos hεd_14
    hδp_le_ii hδpt_le_ii hδpt_le_p2 hεd_le_εii hεd_le_vii
    hJ_bounds hεd_avoid hεd_uniq hεd_loc_inj using hDisc_tol
  -- Step 5: Generic per-disc fiber push-offs via `swarmW14_exists_generic_sphere_pushoff`!
  let L_W : ι → Set S.κ := fun i =>
    {l : S.κ | (Set.range (S.whitney l).framing ∩ Set.range (A.G i).framing).Nonempty}
  have hLW_fin : ∀ i, (L_W i).Finite := fun i =>
    S.whitney_lf.finite_nonempty_inter_compact (isCompact_range (A.G i).framing.continuous)
  have hWW_ne_fin : ∀ (l₁ l₂ : S.κ), l₁ ≠ l₂ →
      {p : ClosedD2 × ClosedD2 | (S.whitney l₁).core p.1 = (S.whitney l₂).core p.2}.Finite := fun l₁ l₂ hne => by
    have hFin : {pq : Euc 2 × Euc 2 | pq.1 ∈ ClosedD2 ∧ pq.2 ∈ ClosedD2 ∧
        discCoreMap4D (S.whitney l₁) pq.1 = discCoreMap4D (S.whitney l₂) pq.2}.Finite :=
      finite_manifold_transverse_intersections (by norm_num : 2 + 2 = 4)
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _)
        (swarmW03_contMDiff_discCoreMap4D (S.whitney l₁)).contMDiffOn
        (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (Set.subset_univ _)
        (swarmW03_contMDiff_discCoreMap4D (S.whitney l₂)).contMDiffOn
        (fun x hx y hy => B.S3.whitney_transverse l₁ l₂ ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hne (Prod.mk.inj h).1))
    have hinj : Function.Injective (fun p : ClosedD2 × ClosedD2 => (p.1.1, p.2.1)) :=
      fun a b h => Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Subtype.ext (Prod.mk.inj h).2)
    refine (hFin.preimage hinj.injOn).subset ?_
    intro p hp; exact ⟨p.1.2, p.2.2, by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hp⟩
  let Z_W_dp : ι → Set M := fun i =>
    (⋃ l : L_W i, (fun p : ClosedD2 × ClosedD2 => (S.whitney l.1).core p.1) ''
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (S.whitney l.1).core p.1 = (S.whitney l.1).core p.2}) ∪
    (⋃ p : {q : L_W i × L_W i // q.1 ≠ q.2},
      (fun xy : ClosedD2 × ClosedD2 => (S.whitney p.1.1.1).core xy.1) ''
        {xy : ClosedD2 × ClosedD2 | (S.whitney p.1.1.1).core xy.1 = (S.whitney p.1.2.1).core xy.2})
  have hZWdp_fin : ∀ i, (Z_W_dp i).Finite := fun i => by
    let _ : Fintype (L_W i) := (hLW_fin i).fintype
    refine (Set.finite_iUnion fun l : L_W i => (S.whitney_finite_dp l.1).image _).union
      (Set.finite_iUnion fun p : {q : L_W i × L_W i // q.1 ≠ q.2} =>
        (hWW_ne_fin p.1.1.1 p.1.2.1 (fun h => p.2 (Subtype.ext h))).image _)
  have hFib_off_ex : ∀ i : ι,
      ∃ f : {idx : S.κ × Bool × Bool | swarmW14TargetDisc B idx = i} → ClosedD2,
        Function.Injective f ∧
        (∀ a, (f a).1 ≠ 0 ∧ ‖(f a).1‖ < ε_d i / 2) ∧
        (∀ a (l : S.κ) (y : SphereS2) (x : ClosedD2),
          l ∈ L_W i → ‖x.1‖ < 7 / 16 →
          IsManifoldTransverseAt 4
            (fun u => (A.G i).extMap (sphereLocalParam4D y u, (f a).1))
            (discCoreMap4D (S.whitney l)) (sphereLocalCoord4D y) x.1) ∧
        (∀ a (y : SphereS2), (A.G i).parallelPushoff (f a) y ∉ Z_W_dp i) := by
    intro i
    let _ : Fintype (L_W i) := (hLW_fin i).fintype
    let _ : Fintype {idx : S.κ × Bool × Bool | swarmW14TargetDisc B idx = i} := (hFib_fin i).fintype
    let eqW : Fin (Fintype.card (L_W i)) ≃ L_W i := (Fintype.equivFin (L_W i)).symm
    let eqF : {idx : S.κ × Bool × Bool | swarmW14TargetDisc B idx = i} ≃
        Fin (Fintype.card {idx : S.κ × Bool × Bool | swarmW14TargetDisc B idx = i}) := Fintype.equivFin _
    obtain ⟨c, hc_inj, hc_bd, hc_tr, hc_av⟩ :=
      swarmW14_exists_fin_distinct_generic_pushoffs (A.G i) (A.G_bij i)
        (V := fun _ : Fin (Fintype.card (L_W i)) => Metric.ball (0 : Euc 2) (7 / 16))
        (surf := fun j => discCoreMap4D (S.whitney (eqW j).1))
        (fun _ => Metric.isOpen_ball)
        (fun j => (swarmW03_contMDiff_discCoreMap4D (S.whitney (eqW j).1)).contMDiffOn)
        (hZWdp_fin i) (half_pos (hεd_pos i)) _
    refine ⟨fun a => c (eqF a), hc_inj.comp eqF.injective, fun a => hc_bd (eqF a),
      fun a l y x hl hx => ?_, fun a y => hc_av (eqF a) y⟩
    have h := hc_tr (eqF a) (eqW.symm ⟨l, hl⟩) y x.1 (mem_ball_zero_iff.mpr hx)
    have heq : (eqW (eqW.symm ⟨l, hl⟩)).1 = l := congrArg Subtype.val (eqW.apply_symm_apply ⟨l, hl⟩)
    rwa [heq] at h
  choose fibOff hfib_inj hfib_bd hfib_tr hfib_av using hFib_off_ex
  let off_idx : S.κ × Bool × Bool → ClosedD2 := fun idx => fibOff (swarmW14TargetDisc B idx) ⟨idx, rfl⟩
  have hoff_ne0 : ∀ idx, (off_idx idx).1 ≠ 0 := fun idx => (hfib_bd _ ⟨idx, rfl⟩).1
  have hoff_lt_half : ∀ idx, ‖(off_idx idx).1‖ < ε_d (swarmW14TargetDisc B idx) / 2 :=
    fun idx => (hfib_bd _ ⟨idx, rfl⟩).2
  have hoff_lt_ε : ∀ idx, ‖(off_idx idx).1‖ < ε_d (swarmW14TargetDisc B idx) := fun idx => by
    linarith [hoff_lt_half idx, hεd_pos (swarmW14TargetDisc B idx)]
  have hoff_inj : ∀ idx₁ idx₂, swarmW14TargetDisc B idx₁ = swarmW14TargetDisc B idx₂ →
      idx₁ ≠ idx₂ → off_idx idx₁ ≠ off_idx idx₂ := fun idx₁ idx₂ hi hne hEq => by
    have hcast : fibOff (swarmW14TargetDisc B idx₁) ⟨idx₁, rfl⟩ =
        fibOff (swarmW14TargetDisc B idx₁) ⟨idx₂, hi.symm⟩ := by
      dsimp only [off_idx] at hEq
      have hsub : ∀ (a b : ι) (hab : a = b) (x : S.κ × Bool × Bool) (hx : swarmW14TargetDisc B x = b),
          fibOff b ⟨x, hx⟩ = fibOff a ⟨x, hx.trans hab.symm⟩ := fun a b hab x hx => by subst hab; rfl
      exact hEq.trans (hsub _ _ hi idx₂ rfl)
    exact hne (congrArg Subtype.val (hfib_inj (swarmW14TargetDisc B idx₁) hcast))
  have hρ_sum : ∀ idx, ‖(off_idx idx).1‖ + ε_d (swarmW14TargetDisc B idx) / 4 ≤ 1 := fun idx => by
    linarith [hoff_lt_half idx, hεd_14 (swarmW14TargetDisc B idx)]
  have hρ_sum_lt : ∀ idx, ‖(off_idx idx).1‖ + ε_d (swarmW14TargetDisc B idx) / 4 <
      ε_d (swarmW14TargetDisc B idx) := fun idx => by
    linarith [hoff_lt_half idx, hεd_pos (swarmW14TargetDisc B idx)]
  let g_push : S.κ × Bool × Bool → CInfFramedSphere M K := fun idx =>
    swarmW12ConstPushoffSphere (A.G (swarmW14TargetDisc B idx)) (off_idx idx)
      (by linarith [hεd_pos (swarmW14TargetDisc B idx)]) (hρ_sum idx)
  have hgp_sub_ε : ∀ idx (y : SphereS2) (w : ClosedD2),
      ∃ w' : ClosedD2, ‖w'.1‖ < ε_d (swarmW14TargetDisc B idx) ∧
        (g_push idx).framing (y, w) = (A.G (swarmW14TargetDisc B idx)).framing (y, w') := fun idx y w => by
    obtain ⟨w', hle, heq⟩ := swarmW12ConstPushoffSphere_framing_mem
      (A.G (swarmW14TargetDisc B idx)) (off_idx idx)
      (by linarith [hεd_pos (swarmW14TargetDisc B idx)]) (hρ_sum idx) y w
    exact ⟨w', lt_of_le_of_lt hle (hρ_sum_lt idx), heq⟩
  choose x_end u_g hxend_hit hxend_dx hxend_du hxend_open hxend_notDP hxend_notE hxend_notY
    hxend_tr hxend_uniq using fun idx => hεd_uniq (swarmW14TargetDisc B idx) (off_idx idx) (hoff_lt_ε idx)
  have hxend_pw : ∀ idx₁ idx₂, swarmW14TargetDisc B idx₁ = swarmW14TargetDisc B idx₂ →
      idx₁ ≠ idx₂ → (x_end idx₁).1 ≠ (x_end idx₂).1 := fun idx₁ idx₂ hi hne hEq => by
    have hsub : x_end idx₁ = x_end idx₂ := Subtype.ext hEq
    have h1 := hxend_hit idx₁; have h2 := hxend_hit idx₂
    rw [← hi] at h2; rw [hsub] at h1
    exact hεd_loc_inj (swarmW14TargetDisc B idx₁) (off_idx idx₁) (off_idx idx₂) (u_g idx₁) (u_g idx₂)
      (hoff_lt_ε idx₁) (hi ▸ hoff_lt_ε idx₂) (hxend_du idx₁) (hi ▸ hxend_du idx₂)
      (hoff_inj idx₁ idx₂ hi hne) (h1.symm.trans h2)
  have hy_pw : ∀ idx₁ idx₂, swarmW14TargetDisc B idx₁ = swarmW14TargetDisc B idx₂ →
      idx₁ ≠ idx₂ → (y_hit idx₁).1 ≠ (y_hit idx₂).1 := fun idx₁ idx₂ hi hne hEq => by
    have h1 : (swarmW14RawMerDisc B idx₁).core ⟨0, mem_closedBall_self zero_le_one⟩ =
        (swarmW14RawMerDisc B idx₂).core ⟨0, mem_closedBall_self zero_le_one⟩ := by
      rw [hy_eq idx₁, hy_eq idx₂, ← hi, Subtype.ext hEq]
    exact swarmW14RawMerDisc_disj_all B idx₁ idx₂ _ _ (fun h => hne (Prod.mk.inj h).1) h1
  -- Step 6: Base static obstacle `E_base idx` + single-step confined tubing
  have hRaw_lf : LocallyFinite (fun lb : S.κ × Bool × Bool => Set.range (swarmW14RawMerDisc B lb).core) :=
    (swarmW14_locallyFinite_reindex B.hslip_lf (f := Prod.fst) fun k => by
      have hfin : (({k} : Set S.κ) ×ˢ (Set.univ : Set (Bool × Bool))).Finite :=
        (Set.finite_singleton k).prod Set.finite_univ
      exact hfin.subset fun ⟨l, sb⟩ hl => ⟨hl, trivial⟩).subset fun lb =>
        (swarmW14RawMerDisc B lb).range_core_subset.trans (swarmW14RawMerDisc_range_subset_slipImg B lb)
  have hGP_lf : LocallyFinite (fun lb : S.κ × Bool × Bool => Set.range (g_push lb).core) :=
    (swarmW14_locallyFinite_reindex (A.FG_lf.subset fun _ => Set.subset_union_right) hFib_fin).subset
      fun lb => (g_push lb).range_core_subset.trans (swarmW12ConstPushoffSphere_range_subset _ _ _ _)
  let E_base : S.κ × Bool × Bool → Set M := fun idx =>
    (⋃ l : S.κ, Set.range (S.outerCollar l).collarMap) ∪
    (⋃ l : S.κ, Set.range (S.whitney l).framing) ∪
    (⋃ l : S.κ, (pkg.lift l).model.toThickened.thickening ∪ Set.range (pkg.lift l).punctureCap.disc.framing) ∪
    (⋃ kb : S.κ × Bool, pkg.rawMeridianFraming kb.1 kb.2 '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (⋃ l : S.κ, (B.slipChart l).chart.scaledEmbed '' swarmW14SymModelOuterSet) ∪
    (Metric.thickening (δ_F (swarmW14TargetDisc B idx)) (Set.range (A.F (swarmW14TargetDisc B idx)).core))ᶜ ∪
    (⋃ lb : {lb : S.κ × Bool × Bool // lb ≠ idx}, Set.range (swarmW14RawMerDisc B lb.1).core) ∪
    (⋃ lb : {lb : S.κ × Bool × Bool // lb ≠ idx}, Set.range (g_push lb.1).core)
  let ρ_cap' : S.κ × Bool × Bool → ℝ := fun idx => min (1 / 2) (δ_pole (swarmW14TargetDisc B idx) / 4)
  have hρcap_pos : ∀ idx, 0 < ρ_cap' idx := fun idx =>
    lt_min (by norm_num) (by linarith [hδpole_pos (swarmW14TargetDisc B idx)])
  have hρcap_half : ∀ idx, ρ_cap' idx ≤ 1 / 2 := fun idx => min_le_left _ _
  have hStep : ∀ (idx : S.κ × Bool × Bool) (K_prev : Set M),
      IsCompact K_prev → Disjoint K_prev (stage3WhitneyObstacle P S.F') →
      ∃ o : SwarmW14SingleTubeOut B idx (off_idx idx) (g_push idx) (u_g idx) (ρ_cap' idx) (E_base idx),
        Disjoint o.imgBall K_prev := by
    intro idx K_prev hKp_cpt hKp_disj
    set i := swarmW14TargetDisc B idx
    have hEb_cl : IsClosed (E_base idx) :=
      ((((((hCol_cl.union hW_fr_cl).union hBP_cl).union hOutMer_cl).union hSymOut_cl).union
        Metric.isOpen_thickening.isClosed_compl).union
        ((hRaw_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun lb =>
          (isCompact_range (swarmW14RawMerDisc B lb.1).core.continuous).isClosed)).union
        ((hGP_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun lb =>
          (isCompact_range (g_push lb.1).core.continuous).isClosed)
    let Q_other : Set (Euc 2) :=
      ((fun lb => (y_hit lb).1) '' {lb : S.κ × Bool × Bool | swarmW14TargetDisc B lb = i ∧ lb ≠ idx}) ∪
      ((fun lb => (x_end lb).1) '' {lb : S.κ × Bool × Bool | swarmW14TargetDisc B lb = i ∧ lb ≠ idx})
    have hQ_fin : Q_other.Finite :=
      (((hFib_fin i).subset fun _ h => h.1).image _).union
        (((hFib_fin i).subset fun _ h => h.1).image _)
    obtain ⟨M_q, D_obs, hDo_sub, hDo_pw, hDo_ends, hDo_ext, hDo_cov⟩ :=
      swarmW14_append_point_discs (E_disc i) (hE_sub i) (hE_pw i)
        (hy_notE idx) (hxend_notE idx) hQ_fin
        (by rintro _ (⟨lb, _, rfl⟩ | ⟨lb, _, rfl⟩) <;> [exact hy_open lb; exact hxend_open lb])
        (by rintro _ (⟨lb, ⟨hlb, _⟩, rfl⟩ | ⟨lb, ⟨hlb, _⟩, rfl⟩) r_idx
            · revert r_idx; rw [← hlb]; exact hy_notE lb
            · revert r_idx; rw [← hlb]; exact hxend_notE lb)
        (by rintro (⟨lb, ⟨hlb, hne⟩, heq⟩ | ⟨lb, ⟨hlb, _⟩, heq⟩)
            · exact hy_pw lb idx hlb hne heq
            · exact hxend_notY lb idx hlb.symm heq)
        (by rintro (⟨lb, ⟨hlb, _⟩, heq⟩ | ⟨lb, ⟨hlb, hne⟩, heq⟩)
            · exact hxend_notY idx lb hlb heq.symm
            · exact hxend_pw lb idx hlb hne heq)
    have hE_disj_F : Disjoint
        (discCoreMap4D (S.F' i) '' (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx, (D_obs r_idx).disc)))
        (E_base idx ∪ K_prev) := by
      rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨hx_open, hx_notU⟩, rfl⟩ hmem
      have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall hx_open
      have hxc : discCoreMap4D (S.F' i) x = (S.F' i).core ⟨x, hx_cl⟩ :=
        discCoreMap4D_eq_core (S.F' i) ⟨x, hx_cl⟩
      rw [hxc] at hmem
      have hnotD : ∀ r_idx, x ∉ (D_obs r_idx).disc := fun r_idx h => hx_notU (Or.inr (mem_iUnion.mpr ⟨r_idx, h⟩))
      rcases hmem with (((((((hcol | hw) | hbp) | hom) | hso) | hth) | hrm) | hgp) | hkp
      · obtain ⟨r0, hr0⟩ := hE_cov i ⟨x, hx_cl⟩ hcol
        exact hnotD (Fin.castAdd M_q r0) (hDo_ext r0 hr0)
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hw
        exact Set.disjoint_left.mp (S.whitney l).disjoint_K hl (Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hbp
        have hobs : (S.F' i).core ⟨x, hx_cl⟩ ∈ stage3WhitneyObstacle P S.F' :=
          Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩)
        rcases hl with hb | hp
        · rw [pkg.lift_eq_canonical l] at hb; exact Set.disjoint_left.mp (pkg.CC.body_clear l) hb hobs
        · exact Set.disjoint_left.mp (pkg.lift l).punctureCap.disc.disjoint_K hp hobs
      · obtain ⟨kb, p, hp, hpeq⟩ := mem_iUnion.mp hom
        have hp' : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := hp
        have hp_ne : (p.1 : Euc 2) ≠ 0 := norm_pos_iff.mp (by linarith)
        have hfr : (swarmW14RawMerDisc B (kb.1, false, kb.2)).framing p = (S.F' i).core ⟨x, hx_cl⟩ := by
          rcases kb with ⟨l, _ | _⟩ <;> exact hpeq
        exact hy_off0 (kb.1, false, kb.2) p hp_ne (hfr ▸ Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
      · obtain ⟨l, z, hz, hzEq⟩ := mem_iUnion.mp hso
        have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.closedBall_subset_closedBall (by norm_num) hz.1.1
        have hpl := B.hslip_clean l z hz4 (hzEq ▸ Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
        exact Set.disjoint_left.mp swarmW14_symModelOuterSet_disj_planes hz hpl
      · exact hth (Metric.self_subset_thickening (hδF_pos i) _
          ⟨⟨x, hx_cl⟩, (congrArg (fun f : C(ClosedD2, M) => f ⟨x, hx_cl⟩) (B.hF'_core_eq i)).symm⟩)
      · obtain ⟨⟨lb, hne⟩, y, hy⟩ := mem_iUnion.mp hrm
        obtain ⟨hi_eq, _, hy_eq'⟩ := hy_uniq lb i y ⟨x, hx_cl⟩ hy
        obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inl ⟨lb, ⟨hi_eq.symm, hne⟩, congrArg Subtype.val hy_eq'.symm⟩)
        exact hnotD r_idx hr_idx
      · obtain ⟨⟨lb, hne⟩, u, hu⟩ := mem_iUnion.mp hgp
        rw [swarmW12ConstPushoffSphere_core] at hu
        by_cases hli : swarmW14TargetDisc B lb = i
        · have hF_eq : ∀ (a b : ι), a = b → (S.F' a).core ⟨x, hx_cl⟩ = (S.F' b).core ⟨x, hx_cl⟩ :=
            fun a b h => by subst h; rfl
          have hu' : (S.F' (swarmW14TargetDisc B lb)).core ⟨x, hx_cl⟩ =
              (A.G (swarmW14TargetDisc B lb)).parallelPushoff (off_idx lb) u :=
            (hF_eq _ _ hli).trans hu.symm
          obtain ⟨hxe, _⟩ := hxend_uniq lb ⟨x, hx_cl⟩ u hu'
          obtain ⟨r_idx, hr_idx⟩ := hDo_cov x (Or.inr ⟨lb, ⟨hli, hne⟩, congrArg Subtype.val hxe.symm⟩)
          exact hnotD r_idx hr_idx
        · obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε lb u ⟨0, mem_closedBall_self zero_le_one⟩
          have hmem_F : (A.G (swarmW14TargetDisc B lb)).framing (u, w') ∈
              ⋃ l : {l : ι // l ≠ swarmW14TargetDisc B lb}, Set.range (S.F' l.1).core :=
            mem_iUnion.mpr ⟨⟨i, Ne.symm hli⟩, ⟨x, hx_cl⟩, by
              rw [← hw_eq]; change _ = (g_push lb).core u
              rw [swarmW12ConstPushoffSphere_core]; exact hu.symm⟩
          exact hεd_avoid (swarmW14TargetDisc B lb) u w' hw'.le (Or.inr hmem_F)
      · exact Set.disjoint_left.mp hKp_disj hkp (Or.inr (mem_iUnion.mpr ⟨i, ⟨x, hx_cl⟩, rfl⟩))
    obtain ⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b,
        hρ0, hρlt, hraw_c, hgc_fl, hgc_rc, hgc_rng, hprep, hbij, hout, hin, hclear, hrng,
        himgF, himgD, hco, hct, hci, ht_inj, hDt, hgt⟩ :=
      swarmW12_tube_single_meridian_confined S i (swarmW14RawMerDisc B idx) (hy_inj idx) (hy_bij idx)
        (hy_eq idx) (hy_tr idx) (hy_open idx) (hy_notDP idx) (hy_off0 idx)
        Set.finite_empty (notMem_empty _) D_obs hDo_sub hDo_pw (fun r_idx => (hDo_ends r_idx).1)
        (off_idx idx) (g_push idx)
        (fun y => by rw [B.hG'_eq]; exact swarmW12ConstPushoffSphere_core _ _ _ _ y)
        (by rw [B.hG'_eq]; exact swarmW12ConstPushoffSphere_range_subset _ _ _ _)
        (swarmW12ConstPushoffSphere_bij (A.G i) (A.G_bij i) _ _ _)
        (hxend_open idx) (fun h => hxend_notY idx idx rfl h.symm) (hxend_notDP idx) (notMem_empty _)
        (fun r_idx => (hDo_ends r_idx).2)
        ((hxend_hit idx).trans (swarmW12ConstPushoffSphere_core _ _ _ _ _).symm)
        (by rw [swarmW12ConstPushoffSphere_localCoreMap]; exact hxend_tr idx)
        (fun x u h => hxend_uniq idx x u (h.trans (swarmW12ConstPushoffSphere_core _ _ _ _ u)))
        (fun l hli => Set.disjoint_left.mpr <| by
          rintro _ ⟨u, rfl⟩ ⟨x, hx⟩
          obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε idx u ⟨0, mem_closedBall_self zero_le_one⟩
          exact hεd_avoid i u w' hw'.le (Or.inr (mem_iUnion.mpr ⟨⟨l, hli⟩, x, by rw [← hw_eq]; exact hx⟩)))
        (hρcap_pos idx) (hρcap_half idx) (hEb_cl.union hKp_cpt.isClosed) hE_disj_F
    exact ⟨⟨M_raw, M_tubed, g_clear, ρ_s, imgBall, flip_b, hρ0, hρlt, hraw_c, hgc_fl, hgc_rc,
      hgc_rng, hprep, hbij, hout, hin, hclear, hrng, himgF, himgD.mono_right Set.subset_union_left,
      hco, hct, hci, ht_inj, hDt, hgt⟩, himgD.mono_right Set.subset_union_right⟩
  -- Step 7: Global `ℕ`-induction over countable `S.κ × Bool × Bool`
  have : Countable S.κ := swarmW14_countable_of_pairwise_disjoint_charts
    (fun k => (B.slipChart k).chart) B.hslip_pw
  obtain ⟨enum, henum_inj⟩ := Countable.exists_injective_nat (S.κ × Bool × Bool)
  let OptOut (n : ℕ) : Type :=
    ∀ idx : S.κ × Bool × Bool, enum idx = n →
      SwarmW14SingleTubeOut B idx (off_idx idx) (g_push idx) (u_g idx) (ρ_cap' idx) (E_base idx)
  let optRange (n : ℕ) (f : OptOut n) : Set M :=
    ⋃ (idx : S.κ × Bool × Bool) (h : enum idx = n), Set.range (f idx h).M_tubed.framing
  have hopt_cpt : ∀ n f, IsCompact (optRange n f) := fun n f => by
    by_cases h : ∃ idx, enum idx = n
    · obtain ⟨idx, hidx⟩ := h
      have heq : optRange n f = Set.range (f idx hidx).M_tubed.framing := by
        ext m; constructor
        · intro hm; simp only [optRange, mem_iUnion] at hm
          obtain ⟨idx', h', hm'⟩ := hm
          have : idx' = idx := henum_inj (h'.trans hidx.symm); subst this; exact hm'
        · intro hm; exact Set.mem_iUnion.mpr ⟨idx, Set.mem_iUnion.mpr ⟨hidx, hm⟩⟩
      rw [heq]; exact isCompact_range (f idx hidx).M_tubed.framing.continuous
    · have heq : optRange n f = ∅ := by
        ext m; simp only [optRange, mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
        exact fun idx hidx _ => h ⟨idx, hidx⟩
      rw [heq]; exact isCompact_empty
  have hopt_disj : ∀ n f, Disjoint (optRange n f) (stage3WhitneyObstacle P S.F') := fun n f => by
    rw [Set.disjoint_left]; intro m hm; simp only [optRange, mem_iUnion] at hm
    obtain ⟨idx, hidx, hm'⟩ := hm; exact Set.disjoint_left.mp (f idx hidx).hclear hm'
  let pref : ∀ n : ℕ, {seq : ∀ m < n, OptOut m //
      ∀ m₁ m₂ (h₁ : m₁ < n) (h₂ : m₂ < n), m₁ < m₂ →
        ∀ (idx₂ : S.κ × Bool × Bool) (hk₂ : enum idx₂ = m₂),
          Disjoint (seq m₂ h₂ idx₂ hk₂).imgBall (optRange m₁ (seq m₁ h₁))} :=
    Nat.rec ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      fun n ih =>
        let K_prev : Set M := ⋃ m : Fin n, optRange m.1 (ih.1 m.1 m.2)
        have hKp_cpt : IsCompact K_prev := isCompact_iUnion fun m => hopt_cpt m.1 _
        have hKp_disj : Disjoint K_prev (stage3WhitneyObstacle P S.F') :=
          Set.disjoint_iUnion_left.mpr fun m => hopt_disj m.1 _
        let fn : OptOut n := fun idx _ => Classical.choose (hStep idx K_prev hKp_cpt hKp_disj)
        have hfn_disj : ∀ idx hidx, Disjoint (fn idx hidx).imgBall K_prev :=
          fun idx _ => Classical.choose_spec (hStep idx K_prev hKp_cpt hKp_disj)
        ⟨fun m hm => if hmn : m < n then ih.1 m hmn else (show m = n by omega) ▸ fn,
         fun m₁ m₂ h₁ h₂ h12 idx₂ hk₂ => by
           have hm1 : m₁ < n := by omega
           by_cases hm2 : m₂ < n
           · simp only [hm1, hm2, ↓reduceDIte]; exact ih.2 m₁ m₂ hm1 hm2 h12 idx₂ hk₂
           · obtain rfl : m₂ = n := by omega
             simp only [hm1, hm2, ↓reduceDIte]
             exact (hfn_disj idx₂ hk₂).mono_right
               (Set.subset_iUnion (fun m : Fin m₂ => optRange m.1 (ih.1 m.1 m.2)) ⟨m₁, hm1⟩)⟩
  let out : ∀ idx : S.κ × Bool × Bool,
      SwarmW14SingleTubeOut B idx (off_idx idx) (g_push idx) (u_g idx) (ρ_cap' idx) (E_base idx) :=
    fun idx => (pref (enum idx + 1)).1 (enum idx) (Nat.lt_succ_self _) idx rfl
  have hpref_agree : ∀ n₁ n₂ (h : n₁ ≤ n₂) m (hm₁ : m < n₁),
      (pref n₂).1 m (lt_of_lt_of_le hm₁ h) = (pref n₁).1 m hm₁ := by
    intro n₁ n₂ h; induction h with
    | refl => intro _ _; rfl
    | @step k hk ih =>
      intro m hm₁; have hmk : m < k := lt_of_lt_of_le hm₁ hk
      change (if h : m < k then (pref k).1 m h else _) = _
      simp only [hmk, ↓reduceDIte]; exact ih m hm₁
  have hTube_disj_prev : ∀ idx₁ idx₂, enum idx₁ < enum idx₂ →
      Disjoint (out idx₂).imgBall (Set.range (out idx₁).M_tubed.framing) := by
    intro idx₁ idx₂ hlt
    have h1 := (pref (enum idx₂ + 1)).2 (enum idx₁) (enum idx₂) (by omega) (Nat.lt_succ_self _) hlt idx₂ rfl
    have hag := hpref_agree (enum idx₁ + 1) (enum idx₂ + 1) (by omega) (enum idx₁) (Nat.lt_succ_self _)
    refine h1.mono_right ?_
    rintro m hm; refine Set.mem_iUnion.mpr ⟨idx₁, Set.mem_iUnion.mpr ⟨rfl, ?_⟩⟩
    rw [hag]; exact hm
  -- Step 8: Clearances, inner-cap confinement, zero triple points, & Whitney hit regularity
  have hGclear_disj_slip : ∀ idx l, Disjoint (Set.range (out idx).g_clear.framing) ((B.slipChart l).chart.imgBall) := by
    intro idx l; rw [Set.disjoint_left]; intro m hm1 hm2
    obtain ⟨⟨y, w⟩, hyw⟩ := (out idx).hgc_rng hm1
    obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε idx y w
    exact hεd_avoid (swarmW14TargetDisc B idx) y w' hw'.le
      (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, by rw [← hw_eq, hyw]; exact hm2⟩))))
  have hGP_disj_raw : ∀ idx₁ idx₂,
      Disjoint (Set.range (out idx₁).g_clear.framing) (Set.range (swarmW14RawMerDisc B idx₂).framing) :=
    fun idx₁ idx₂ => (hGclear_disj_slip idx₁ idx₂.1).mono_right (swarmW14RawMerDisc_range_subset_slipImg B idx₂)
  have hOnly_in_ne : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → ∀ x y : ClosedD2,
      (out idx₁).M_tubed.core x = (out idx₂).M_tubed.core y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx₁).ρ_s) ∧
      ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx₂).ρ_s) := by
    have haux : ∀ idx₁ idx₂, enum idx₁ < enum idx₂ → ∀ x y : ClosedD2,
        (out idx₁).M_tubed.core x = (out idx₂).M_tubed.core y →
        ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx₁).ρ_s) ∧
        ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx₂).ρ_s) := by
      intro idx₁ idx₂ hlt x y hEq
      have hne : idx₁ ≠ idx₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      by_cases hy_t : 1 / 2 * ((3 / 8 : ℝ) * (out idx₂).ρ_s) ≤ ‖(y : Euc 2)‖ ∧
          ‖(y : Euc 2)‖ < (3 / 8 : ℝ) * (out idx₂).ρ_s
      · exact False.elim (Set.disjoint_left.mp (hTube_disj_prev idx₁ idx₂ hlt)
          ((out idx₂).hcore_tube_mem y hy_t.1 hy_t.2) ((out idx₁).M_tubed.range_core_subset ⟨x, hEq⟩))
      · by_cases hx_t : 1 / 2 * ((3 / 8 : ℝ) * (out idx₁).ρ_s) ≤ ‖(x : Euc 2)‖ ∧
            ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * (out idx₁).ρ_s
        · have hx_img := (out idx₁).hcore_tube_mem x hx_t.1 hx_t.2
          by_cases hy_o : (3 / 8 : ℝ) * (out idx₂).ρ_s ≤ ‖(y : Euc 2)‖
          · exact False.elim (Set.disjoint_left.mp (out idx₁).himg_disj_base hx_img
              (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨idx₂, hne.symm⟩, y, ((out idx₂).hcore_out y hy_o).symm.trans hEq.symm⟩))))
          · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx₂).ρ_s) := by
              by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
            have hy_gp : (out idx₂).M_tubed.core y ∈ Set.range (g_push idx₂).core := by
              rw [(out idx₂).hcore_in y hy_i]
              exact ⟨_, by rw [swarmW12ConstPushoffSphere_core, B.hG'_eq]⟩
            exact False.elim (Set.disjoint_left.mp (out idx₁).himg_disj_base hx_img
              (Or.inr (mem_iUnion.mpr ⟨⟨idx₂, hne.symm⟩, hEq ▸ hy_gp⟩)))
        · by_cases hx_o : (3 / 8 : ℝ) * (out idx₁).ρ_s ≤ ‖(x : Euc 2)‖
          · by_cases hy_o : (3 / 8 : ℝ) * (out idx₂).ρ_s ≤ ‖(y : Euc 2)‖
            · rw [(out idx₁).hcore_out x hx_o, (out idx₂).hcore_out y hy_o] at hEq
              exact False.elim (swarmW14RawMerDisc_disj_all B idx₁ idx₂ _ _ (fun h => hne (Prod.mk.inj h).1) hEq)
            · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx₂).ρ_s) := by
                by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
              have hy_gc : (out idx₂).M_tubed.core y ∈ Set.range (out idx₂).g_clear.framing := by
                rw [(out idx₂).hcore_in y hy_i]; exact (out idx₂).g_clear.range_core_subset ⟨_, (out idx₂).hgc_flip _⟩
              exact False.elim (Set.disjoint_left.mp (hGP_disj_raw idx₂ idx₁) hy_gc
                ((swarmW14RawMerDisc B idx₁).range_core_subset ⟨x, ((out idx₁).hcore_out x hx_o).symm.trans hEq⟩))
          · have hx_i : ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx₁).ρ_s) := by
              by_contra h; exact hx_t ⟨le_of_not_ge h, lt_of_not_ge hx_o⟩
            by_cases hy_o : (3 / 8 : ℝ) * (out idx₂).ρ_s ≤ ‖(y : Euc 2)‖
            · have hx_gc : (out idx₁).M_tubed.core x ∈ Set.range (out idx₁).g_clear.framing := by
                rw [(out idx₁).hcore_in x hx_i]; exact (out idx₁).g_clear.range_core_subset ⟨_, (out idx₁).hgc_flip _⟩
              exact False.elim (Set.disjoint_left.mp (hGP_disj_raw idx₁ idx₂) hx_gc
                ((swarmW14RawMerDisc B idx₂).range_core_subset ⟨y, ((out idx₂).hcore_out y hy_o).symm.trans hEq.symm⟩))
            · exact ⟨hx_i, by by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩⟩
    intro idx₁ idx₂ hne x y hEq
    rcases lt_or_gt_of_ne (fun h => hne (henum_inj h)) with hlt | hgt
    · exact haux idx₁ idx₂ hlt x y hEq
    · exact (haux idx₂ idx₁ hgt y x hEq.symm).symm
  have hOnly_in_self : ∀ idx (x y : ClosedD2), x ≠ y →
      (out idx).M_tubed.core x = (out idx).M_tubed.core y →
      ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) ∧
      ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) := by
    intro idx x y hne hEq
    by_cases hx_t : 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) ≤ ‖(x : Euc 2)‖ ∧
        ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * (out idx).ρ_s
    · by_cases hy_o : (3 / 8 : ℝ) * (out idx).ρ_s ≤ ‖(y : Euc 2)‖
      · exact False.elim ((out idx).hD_tube_disj x y hx_t.1 hx_t.2 hy_o hEq)
      · by_cases hy_i : ‖(y : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s)
        · exact False.elim ((out idx).hg_tube_disj x y hx_t.1 hx_t.2 hy_i hEq)
        · exact False.elim (hne ((out idx).htube_inj hx_t ⟨le_of_not_gt hy_i, lt_of_not_ge hy_o⟩ hEq))
    · by_cases hy_t : 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) ≤ ‖(y : Euc 2)‖ ∧
          ‖(y : Euc 2)‖ < (3 / 8 : ℝ) * (out idx).ρ_s
      · by_cases hx_o : (3 / 8 : ℝ) * (out idx).ρ_s ≤ ‖(x : Euc 2)‖
        · exact False.elim ((out idx).hD_tube_disj y x hy_t.1 hy_t.2 hx_o hEq.symm)
        · have hx_i : ‖(x : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) := by
            by_contra h; exact hx_t ⟨le_of_not_gt h, lt_of_not_ge hx_o⟩
          exact False.elim ((out idx).hg_tube_disj y x hy_t.1 hy_t.2 hx_i hEq.symm)
      · by_cases hx_o : (3 / 8 : ℝ) * (out idx).ρ_s ≤ ‖(x : Euc 2)‖
        · by_cases hy_o : (3 / 8 : ℝ) * (out idx).ρ_s ≤ ‖(y : Euc 2)‖
          · rw [(out idx).hcore_out x hx_o, (out idx).hcore_out y hy_o] at hEq
            exact False.elim (hne (congrArg Prod.fst (hy_inj idx hEq)))
          · have hy_i : ‖(y : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) := by
              by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩
            have hy_gc : (out idx).M_tubed.core y ∈ Set.range (out idx).g_clear.framing := by
              rw [(out idx).hcore_in y hy_i]; exact (out idx).g_clear.range_core_subset ⟨_, (out idx).hgc_flip _⟩
            exact False.elim (Set.disjoint_left.mp (hGP_disj_raw idx idx) hy_gc
              ((swarmW14RawMerDisc B idx).range_core_subset ⟨x, ((out idx).hcore_out x hx_o).symm.trans hEq⟩))
        · have hx_i : ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) := by
            by_contra h; exact hx_t ⟨le_of_not_ge h, lt_of_not_ge hx_o⟩
          by_cases hy_o : (3 / 8 : ℝ) * (out idx).ρ_s ≤ ‖(y : Euc 2)‖
          · have hx_gc : (out idx).M_tubed.core x ∈ Set.range (out idx).g_clear.framing := by
              rw [(out idx).hcore_in x hx_i]; exact (out idx).g_clear.range_core_subset ⟨_, (out idx).hgc_flip _⟩
            exact False.elim (Set.disjoint_left.mp (hGP_disj_raw idx idx) hx_gc
              ((swarmW14RawMerDisc B idx).range_core_subset ⟨y, ((out idx).hcore_out y hy_o).symm.trans hEq.symm⟩))
          · exact ⟨hx_i, by by_contra h; exact hy_t ⟨le_of_not_ge h, lt_of_not_ge hy_o⟩⟩
  -- Zero triple points `M₁ ∩ M₂ ∩ W = ∅` and `DP(M) ∩ W = ∅`!
  have hM_inter_disj_W_ne : ∀ idx₁ idx₂, idx₁ ≠ idx₂ → ∀ x y : ClosedD2,
      (out idx₁).M_tubed.core x = (out idx₂).M_tubed.core y →
      (out idx₁).M_tubed.core x ∉ ⋃ l : S.κ, Set.range (S.whitney l).core := by
    intro idx₁ idx₂ hne x y hEq
    have hin := hOnly_in_ne idx₁ idx₂ hne x y hEq
    set i := swarmW14TargetDisc B idx₁; set j := swarmW14TargetDisc B idx₂
    let q₁ : SphereS2 := swarmW12SphereFlipHomeo (u_g idx₁) (out idx₁).flip_b
      (swarmW10StereoAtInv (u_g idx₁) ((16 / (3 * (out idx₁).ρ_s ^ 2)) • x.1))
    let q₂ : SphereS2 := swarmW12SphereFlipHomeo (u_g idx₂) (out idx₂).flip_b
      (swarmW10StereoAtInv (u_g idx₂) ((16 / (3 * (out idx₂).ρ_s ^ 2)) • y.1))
    have h1 : (out idx₁).M_tubed.core x = (A.G i).parallelPushoff (off_idx idx₁) q₁ := by
      rw [(out idx₁).hcore_in x hin.1, B.hG'_eq]
    have h2 : (out idx₂).M_tubed.core y = (A.G j).parallelPushoff (off_idx idx₂) q₂ := by
      rw [(out idx₂).hcore_in y hin.2, B.hG'_eq]
    rw [h1]
    by_cases hij : i = j
    · have hv₁ : ‖(off_idx idx₁).1‖ < εs_ii i := (hoff_lt_ε idx₁).trans_le (hεd_le_εii i)
      have hv₂ : ‖(off_idx idx₂).1‖ < εs_ii i :=
        (show ‖(off_idx idx₂).1‖ < ε_d i by rw [hij]; exact hoff_lt_ε idx₂).trans_le (hεd_le_εii i)
      obtain ⟨e_st, he_dist, _⟩ := hstab_ii_diff i (off_idx idx₁) (off_idx idx₂) hv₁ hv₂ (hoff_inj idx₁ idx₂ hij hne)
      have hq : (A.G i).parallelPushoff (off_idx idx₁) q₁ = (A.G i).parallelPushoff (off_idx idx₂) q₂ := by
        rw [← h1, hEq, h2, ← hij]
      let p := e_st.symm ⟨(q₁, q₂), hq⟩
      have hp1 : dist q₁ p.1.1 < δpt_ii i := by
        have := (he_dist p).1; rwa [Equiv.apply_symm_apply] at this
      exact (hbd_ii i p).2.2.2.2 q₁ (off_idx idx₁) hp1 ((hoff_lt_ε idx₁).trans_le (hεd_le_vii i))
    · have hJ : j ∈ J_G i := ⟨Ne.symm hij, ⟨_, ⟨(q₁, off_idx idx₁), rfl⟩,
        ⟨(q₂, off_idx idx₂), (h1.symm.trans (hEq.trans h2)).symm⟩⟩⟩
      have hJi : i ∈ J_G j := ⟨hij, Set.inter_comm _ _ ▸ hJ.2⟩
      have hv₁ : ‖(off_idx idx₁).1‖ < εs_ij i j hij :=
        (hoff_lt_ε idx₁).trans_le ((hJ_bounds i j hJ).2.2.trans ((min_le_left _ _).trans (min_le_left _ _)))
      have hv₂ : ‖(off_idx idx₂).1‖ < εs_ij i j hij :=
        (hoff_lt_ε idx₂).trans_le ((hJ_bounds j i hJi).2.2.trans ((min_le_left _ _).trans (min_le_right _ _)))
      obtain ⟨e_st, he_dist, _⟩ := hstab_ij i j hij (off_idx idx₁) (off_idx idx₂) hv₁ hv₂
      let p := e_st.symm ⟨(q₁, q₂), h1.symm.trans (hEq.trans h2)⟩
      have hp1 : dist q₁ p.1.1 < δpt_ij i j hij := by
        have := (he_dist p).1; rwa [Equiv.apply_symm_apply] at this
      exact (hbd_ij i j hij p).2.2.2.2 q₁ (off_idx idx₁) hp1
        ((hoff_lt_ε idx₁).trans_le ((hJ_bounds i j hJ).2.2.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hM_inter_disj_W_self : ∀ idx (x y : ClosedD2), x ≠ y →
      (out idx).M_tubed.core x = (out idx).M_tubed.core y →
      (out idx).M_tubed.core x ∉ ⋃ l : S.κ, Set.range (S.whitney l).core := by
    intro idx x y hne hEq
    have hin := hOnly_in_self idx x y hne hEq
    set i := swarmW14TargetDisc B idx
    let c : ℝ := 16 / (3 * (out idx).ρ_s ^ 2)
    let q₁ : SphereS2 := swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b (swarmW10StereoAtInv (u_g idx) (c • x.1))
    let q₂ : SphereS2 := swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b (swarmW10StereoAtInv (u_g idx) (c • y.1))
    have hq_ne : q₁ ≠ q₂ := fun h => by
      have h1 := (swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b).injective h
      have h2 := congrArg (swarmW10StereoAt (u_g idx)) h1
      rw [swarmW10_stereoAt_left_inv, swarmW10_stereoAt_left_inv] at h2
      have hc0 : c ≠ 0 := by dsimp only [c]; positivity [(out idx).hρ_pos]
      exact hne (Subtype.ext (smul_right_injective (Euc 2) hc0 h2))
    have h1 : (out idx).M_tubed.core x = (A.G i).parallelPushoff (off_idx idx) q₁ := by
      rw [(out idx).hcore_in x hin.1, B.hG'_eq]
    have h2 : (out idx).M_tubed.core y = (A.G i).parallelPushoff (off_idx idx) q₂ := by
      rw [(out idx).hcore_in y hin.2, B.hG'_eq]
    obtain ⟨e_st, he_dist, _⟩ := hstab_ii_same i (off_idx idx) ((hoff_lt_ε idx).trans_le (hεd_le_εii i))
    let p := e_st.symm ⟨(q₁, q₂), hq_ne, h1.symm.trans (hEq.trans h2)⟩
    have hp1 : dist q₁ p.1.1 < δpt_ii i := by
      have := (he_dist p).1; rwa [Equiv.apply_symm_apply] at this
    rw [h1]
    exact (hbd_ii i p).2.2.2.2 q₁ (off_idx idx) hp1 ((hoff_lt_ε idx).trans_le (hεd_le_vii i))
  -- Whitney hit regularity `hW_hit_spec`
  have hW_hit_spec : ∀ l idx (x u : ClosedD2),
      (S.whitney l).core x = (out idx).M_tubed.core u →
      ‖(x : Euc 2)‖ < 7 / 16 ∧
      ‖(u : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney l)) (discCoreMap4D (out idx).M_tubed) x.1 u.1 ∧
      (∀ l' y, (l', y) ≠ (l, x) → (S.whitney l').core y ≠ (S.whitney l).core x) ∧
      (∀ idx' v, (idx', v) ≠ (idx, u) → (out idx').M_tubed.core v ≠ (out idx).M_tubed.core u) ∧
      (∀ m, (S.whitney l).core x ∉ (B.slipChart m).chart.imgBall) := by
    intro l idx x u hEq
    set i := swarmW14TargetDisc B idx
    have hu_lt : ‖(u : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) := by
      by_contra hge; push Not at hge
      by_cases ho : (3 / 8 : ℝ) * (out idx).ρ_s ≤ ‖(u : Euc 2)‖
      · rw [(out idx).hcore_out u ho] at hEq
        exact Set.disjoint_left.mp (swarmW14RawMerDisc_disj_W B idx l)
          ((swarmW14RawMerDisc B idx).range_core_subset ⟨u, hEq.symm⟩) ⟨x, rfl⟩
      · have hmem := (out idx).hcore_tube_mem u hge (lt_of_not_ge ho)
        exact Set.disjoint_left.mp (out idx).himg_disj_base hmem
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (mem_iUnion.mpr ⟨l, (S.whitney l).range_core_subset ⟨x, hEq⟩⟩))))))))
    let c : ℝ := 16 / (3 * (out idx).ρ_s ^ 2)
    have hc_pos : 0 < c := by dsimp only [c]; positivity [(out idx).hρ_pos]
    let y_s : SphereS2 := swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b (swarmW10StereoAtInv (u_g idx) (c • u.1))
    have hMu : (out idx).M_tubed.core u = (A.G i).parallelPushoff (off_idx idx) y_s := by
      rw [(out idx).hcore_in u hu_lt.le, B.hG'_eq]
    have hx_lt : ‖(x : Euc 2)‖ < 7 / 16 := by
      by_contra hge; push Not at hge
      exact hεd_avoid i y_s (off_idx idx) (hoff_lt_ε idx).le
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, (x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hEq.trans hMu⟩)))
    have hl_in : l ∈ L_W i :=
      ⟨(S.whitney l).core x, (S.whitney l).range_core_subset ⟨x, rfl⟩, ⟨(y_s, off_idx idx), (hEq.trans hMu).symm⟩⟩
    have htr_WM : IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney l)) (discCoreMap4D (out idx).M_tubed) x.1 u.1 := by
      have hEq_map : discCoreMap4D (out idx).M_tubed u.1 = discCoreMap4D (S.whitney l) x.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm
      have htr_g := hfib_tr i ⟨idx, rfl⟩ l y_s x hl_in hx_lt
      have hEq_g : (fun w => (A.G i).extMap (sphereLocalParam4D y_s w, (off_idx idx).1)) (sphereLocalCoord4D y_s) =
          discCoreMap4D (S.whitney l) x.1 := by
        dsimp only; rw [swarmW12_sphereLocalParam4D_coord y_s, (A.G i).extMap_eq y_s (off_idx idx),
          discCoreMap4D_eq_core]; exact (hEq.trans hMu).symm
      have hsgn_g : manifoldTransverseSign4D P.orient
          (fun w => (A.G i).extMap (sphereLocalParam4D y_s w, (off_idx idx).1))
          (discCoreMap4D (S.whitney l)) (sphereLocalCoord4D y_s) x.1 ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_g).mpr htr_g
      obtain ⟨σ, hσpm, hσ⟩ := swarmW12_inner_cap_transverseSign_factor (K := K) P.orient (u_g idx) (out idx).flip_b
      have hσ_ne : σ ≠ 0 := by rcases hσpm with rfl | rfl <;> decide
      have hev : ∀ᶠ z in 𝓝 u.1, discCoreMap4D (out idx).M_tubed z =
          (A.G i).extMap ((swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b
            (swarmW10StereoAtInv (u_g idx) (c • z))).1, (off_idx idx).1) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu_lt)] with z hz
        have hzn : ‖z‖ < 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) := mem_ball_zero_iff.mp hz
        have hz1 : ‖z‖ ≤ 1 := by linarith [(out idx).hρ_lt, hρcap_half idx]
        let zc : ClosedD2 := ⟨z, mem_closedBall_zero_iff.mpr hz1⟩
        rw [discCoreMap4D_eq_core _ zc, (out idx).hcore_in zc hzn.le, B.hG'_eq, (A.G i).extMap_eq _ (off_idx idx)]
        rfl
      have hsgn_m : manifoldTransverseSign4D P.orient
          (discCoreMap4D (out idx).M_tubed) (discCoreMap4D (S.whitney l)) u.1 x.1 ≠ 0 := by
        rw [hσ (A.G i) (off_idx idx).1 hc_pos _ _ u.1 x.1 hev]
        exact mul_ne_zero hσ_ne hsgn_g
      have hsgn_sw : manifoldTransverseSign4D P.orient
          (discCoreMap4D (S.whitney l)) (discCoreMap4D (out idx).M_tubed) x.1 u.1 ≠ 0 := by
        rwa [← manifoldTransverseSign4D_swap P.orient hEq_map.symm]
      exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map.symm).mp hsgn_sw
    refine ⟨hx_lt, hu_lt, htr_WM, ?_, ?_, ?_⟩
    · intro l' y hne hW_eq
      have hl'_in : l' ∈ L_W i :=
        ⟨(S.whitney l).core x, (S.whitney l').range_core_subset ⟨y, hW_eq⟩,
          ⟨(y_s, off_idx idx), (hEq.trans hMu).symm⟩⟩
      apply hfib_av i ⟨idx, rfl⟩ y_s
      rw [← hMu, ← hEq]
      by_cases hll' : l' = l
      · subst hll'
        refine Or.inl (mem_iUnion.mpr ⟨⟨l', hl_in⟩, (x, y), ⟨fun h => hne (Prod.ext rfl h.symm), hW_eq.symm⟩, rfl⟩)
      · refine Or.inr (mem_iUnion.mpr ⟨⟨(⟨l, hl_in⟩, ⟨l', hl'_in⟩), fun h => hll' (congrArg Subtype.val h).symm⟩,
          (x, y), hW_eq.symm, rfl⟩)
    · intro idx' v hne hM_eq
      by_cases hidx' : idx' = idx
      · subst hidx'
        exact hM_inter_disj_W_self idx' v u (fun h => hne (Prod.ext rfl h)) hM_eq
          (mem_iUnion.mpr ⟨l, x, hEq.trans hM_eq.symm⟩)
      · exact hM_inter_disj_W_ne idx' idx hidx' v u hM_eq
          (mem_iUnion.mpr ⟨l, x, hEq.trans hM_eq.symm⟩)
    · intro m hm
      exact hεd_avoid i y_s (off_idx idx) (hoff_lt_ε idx).le
        (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, (hEq.trans hMu) ▸ hm⟩))))
  -- Step 9: Clause-6 pairings & mutual/self transversality across ALL 4 families!
  have hPush_av_Obs : ∀ idx (y : SphereS2), y ≠ u_g idx →
      (A.G (swarmW14TargetDisc B idx)).parallelPushoff (off_idx idx) y ∉ Obs := fun idx y hy hobs => by
    set i := swarmW14TargetDisc B idx
    rcases hobs with (hSt | hCol) | hBP
    · rcases hSt with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (A.G i).disjoint_K ⟨(y, off_idx idx), rfl⟩ hK
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (A.G_disj_bdy i j) ⟨(y, off_idx idx), rfl⟩ hj
      · obtain ⟨j, x, hx⟩ := mem_iUnion.mp hFs
        by_cases hji : j = i
        · subst hji; exact hy (hxend_uniq idx x y hx).2
        · exact hεd_avoid i y (off_idx idx) (hoff_lt_ε idx).le (Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, x, hx⟩))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hCol
      exact hεd_avoid i y (off_idx idx) (hoff_lt_ε idx).le
        (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, Set.image_subset_range _ _ hl⟩))))
    · obtain ⟨l, hl⟩ := mem_iUnion.mp hBP
      have hslip := swarmW14_corBall2_subset_slipImg B l
        (Set.image_mono Metric.ball_subset_closedBall
          (hl.elim (fun h => (pkg.lift l).body_in_ball2 h) (fun h => (pkg.lift l).puncture_in_ball2 h)))
      exact hεd_avoid i y (off_idx idx) (hoff_lt_ε idx).le
        (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hslip⟩))))
  have hseg_eval : ∀ idx (x₁ x₂ : ClosedD2),
      ‖(x₁ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) →
      ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) →
      ∀ t : Set.Icc (0 : ℝ) 1,
        (out idx).M_tubed.core (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2) =
          (A.G (swarmW14TargetDisc B idx)).parallelPushoff (off_idx idx)
            (swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b
              (swarmW10StereoAtInv (u_g idx)
                ((1 - t.1) • ((16 / (3 * (out idx).ρ_s ^ 2)) • (x₁ : Euc 2)) +
                  t.1 • ((16 / (3 * (out idx).ρ_s ^ 2)) • (x₂ : Euc 2))))) := by
    intro idx x₁ x₂ hx₁ hx₂ t
    have hnorm : ‖(closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2 : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * (out idx).ρ_s) := by
      change ‖(1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1]
      nlinarith [t.2.1, t.2.2]
    rw [(out idx).hcore_in _ hnorm, B.hG'_eq]
    congr 3; change (16 / (3 * (out idx).ρ_s ^ 2)) • ((1 - t.1) • (x₁ : Euc 2) + t.1 • (x₂ : Euc 2)) = _; module
  have hPair_ne : ∀ idx₁ idx₂, idx₁ ≠ idx₂ →
      (∀ x y : ClosedD2, IsManifoldTransverseAt 4
        (discCoreMap4D (out idx₁).M_tubed) (discCoreMap4D (out idx₂).M_tubed) x.1 y.1) ∧
      ∃ inv : {p : ClosedD2 × ClosedD2 | (out idx₁).M_tubed.core p.1 = (out idx₂).M_tubed.core p.2} →
          {p : ClosedD2 × ClosedD2 | (out idx₁).M_tubed.core p.1 = (out idx₂).M_tubed.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out idx₁).M_tubed) (discCoreMap4D (out idx₂).M_tubed)
            (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out idx₁).M_tubed) (discCoreMap4D (out idx₂).M_tubed)
            p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | (out idx₁).M_tubed.core p.1 = (out idx₂).M_tubed.core p.2},
          ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
              whitneySegLoop (out idx₁).M_tubed.core (out idx₂).M_tubed.core
                p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
            Disjoint (Set.range D) Obs ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro idx₁ idx₂ hne
    set i := swarmW14TargetDisc B idx₁; set j := swarmW14TargetDisc B idx₂
    have hρ₁_half : (out idx₁).ρ_s < 1 / 2 := (out idx₁).hρ_lt.trans_le (hρcap_half idx₁)
    have hρ₂_half : (out idx₂).ρ_s < 1 / 2 := (out idx₂).hρ_lt.trans_le (hρcap_half idx₂)
    have hρ₁_sm : (out idx₁).ρ_s < δ_pole i / 2 :=
      lt_of_lt_of_le (out idx₁).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos i]))
    have hρ₂_sm : (out idx₂).ρ_s < δ_pole j / 2 :=
      lt_of_lt_of_le (out idx₂).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos j]))
    by_cases hij : i = j
    · have h2_eq : swarmW14TargetDisc B idx₂ = i := hij.symm
      have hoff2 : ‖(off_idx idx₂).1‖ < ε_d i := by rw [← h2_eq]; exact hoff_lt_ε idx₂
      have hdu2 : dist (u_g idx₂) (CF.u₀ i) < δ_pt i := by rw [← h2_eq]; exact hxend_du idx₂
      obtain ⟨e_st, he_dist, he_sgn⟩ := hstab_ii_diff i (off_idx idx₁) (off_idx idx₂)
        ((hoff_lt_ε idx₁).trans_le (hεd_le_εii i)) (hoff2.trans_le (hεd_le_εii i)) (hoff_inj idx₁ idx₂ hij hne)
      refine swarmW14_clause6_distinct P.orient η_fill Obs (A.G i) (A.G i)
        (off_idx idx₁) (off_idx idx₂) (u_g idx₁) (u_g idx₂) (out idx₁).flip_b (out idx₂).flip_b
        (out idx₁).hρ_pos hρ₁_half (out idx₂).hρ_pos hρ₂_half
        (hδpole_pos i) (hδpole_pos i) hρ₁_sm (hij ▸ hρ₂_sm)
        (out idx₁).M_tubed.core (out idx₂).M_tubed.core
        (discCoreMap4D (out idx₁).M_tubed) (discCoreMap4D (out idx₂).M_tubed)
        (fun x hx => by rw [(out idx₁).hcore_in x hx, B.hG'_eq])
        (fun y hy => by rw [(out idx₂).hcore_in y hy, B.hG'_eq, h2_eq])
        (discCoreMap4D_eq_core _) (discCoreMap4D_eq_core _) (hOnly_in_ne idx₁ idx₂ hne)
        _ (CF.inv_self i) (CF.inv_self_invol i) (CF.inv_self_nofix i) (CF.inv_self_opp i)
        (fun p => hG_self_tr i p.1.1 p.1.2 p.2.1 p.2.2) e_st ?_ he_sgn ?_
      · intro p
        have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g idx₁); rw [dist_comm p.1.1 (e_st p).1.1] at h1
        have h2 := dist_triangle p.1.1 (u_g idx₁) (CF.u₀ i)
        have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g idx₂); rw [dist_comm p.1.2 (e_st p).1.2] at h3
        have h4 := dist_triangle p.1.2 (u_g idx₂) (CF.u₀ i)
        have hd1 : dist (e_st p).1.1 p.1.1 < δp_ii i / 2 := (he_dist p).1.trans_le (hpt_p_ii i)
        have hd2 : dist (e_st p).1.2 p.1.2 < δp_ii i / 2 := (he_dist p).2.trans_le (hpt_p_ii i)
        have hp1' : 2 * δp_ii i ≤ dist p.1.1 (CF.u₀ i) := by linarith [(hbd_ii i p).2.2.1]
        have hp2' : 2 * δp_ii i ≤ dist p.1.2 (CF.u₀ i) := by linarith [(hbd_ii i p).2.2.2.1]
        have hu1 : dist (u_g idx₁) (CF.u₀ i) < δp_ii i / 2 := (hxend_du idx₁).trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
        have hu2 : dist (u_g idx₂) (CF.u₀ i) < δp_ii i / 2 := hdu2.trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
        exact ⟨by linarith [hδp_le_ii i], by linarith [hδp_le_ii i]⟩
      · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
        exact hUp_self_spec i p (off_idx idx₁) (off_idx idx₂) (u_g idx₁) (u_g idx₂)
          (swarmW12SphereFlipHomeo (u_g idx₁) (out idx₁).flip_b)
          (swarmW12SphereFlipHomeo (u_g idx₂) (out idx₂).flip_b)
          (out idx₁).M_tubed.core (out idx₂).M_tubed.core x₁ x₂ y₁ y₂
          ((16 / (3 * (out idx₁).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out idx₁).ρ_s ^ 2)) • x₂.1)
          ((16 / (3 * (out idx₂).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out idx₂).ρ_s ^ 2)) • y₂.1)
          hf₁ hf₂
          ((hoff_lt_ε idx₁).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
          (hoff2.trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
          ((hxend_du idx₁).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
          (hdu2.trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
          (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
          (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ii i p).1)
          (hpx₂.symm ▸ (he_dist (CF.inv_self i p)).1.trans_le (hbd_ii i p).1)
          (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ii i p).1)
          (hpy₂.symm ▸ (he_dist (CF.inv_self i p)).2.trans_le (hbd_ii i p).1)
          (hPush_av_Obs idx₁) (by rw [← h2_eq]; exact hPush_av_Obs idx₂)
          (hseg_eval idx₁ x₁ x₂ hx₁ hx₂) (by rw [← h2_eq]; exact hseg_eval idx₂ y₁ y₂ hy₁ hy₂)
    · by_cases hJ : j ∈ J_G i
      · have hJi : i ∈ J_G j := ⟨hij, Set.inter_comm _ _ ▸ hJ.2⟩
        obtain ⟨e_st, he_dist, he_sgn⟩ := hstab_ij i j hij (off_idx idx₁) (off_idx idx₂)
          ((hoff_lt_ε idx₁).trans_le ((hJ_bounds i j hJ).2.2.trans ((min_le_left _ _).trans (min_le_left _ _))))
          ((hoff_lt_ε idx₂).trans_le ((hJ_bounds j i hJi).2.2.trans ((min_le_left _ _).trans (min_le_right _ _))))
        refine swarmW14_clause6_distinct P.orient η_fill Obs (A.G i) (A.G j)
          (off_idx idx₁) (off_idx idx₂) (u_g idx₁) (u_g idx₂) (out idx₁).flip_b (out idx₂).flip_b
          (out idx₁).hρ_pos hρ₁_half (out idx₂).hρ_pos hρ₂_half
          (hδpole_pos i) (hδpole_pos j) hρ₁_sm hρ₂_sm
          (out idx₁).M_tubed.core (out idx₂).M_tubed.core
          (discCoreMap4D (out idx₁).M_tubed) (discCoreMap4D (out idx₂).M_tubed)
          (fun x hx => by rw [(out idx₁).hcore_in x hx, B.hG'_eq])
          (fun y hy => by rw [(out idx₂).hcore_in y hy, B.hG'_eq])
          (discCoreMap4D_eq_core _) (discCoreMap4D_eq_core _) (hOnly_in_ne idx₁ idx₂ hne)
          _ (CF.inv_ne i j hij) (CF.inv_ne_invol i j hij) (CF.inv_ne_nofix i j hij) (CF.inv_ne_opp i j hij)
          (fun p => hG_ne_tr i j hij p.1.1 p.1.2 p.2) e_st ?_ he_sgn ?_
        · intro p
          have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g idx₁); rw [dist_comm p.1.1 (e_st p).1.1] at h1
          have h2 := dist_triangle p.1.1 (u_g idx₁) (CF.u₀ i)
          have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g idx₂); rw [dist_comm p.1.2 (e_st p).1.2] at h3
          have h4 := dist_triangle p.1.2 (u_g idx₂) (CF.u₀ j)
          have hp1' : 2 * δp_ij i j hij ≤ dist p.1.1 (CF.u₀ i) := by linarith [(hbd_ij i j hij p).2.2.1]
          have hp2' : 2 * δp_ij i j hij ≤ dist p.1.2 (CF.u₀ j) := by linarith [(hbd_ij i j hij p).2.2.2.1]
          have hd1 : dist (e_st p).1.1 p.1.1 < δp_ij i j hij / 2 := (he_dist p).1.trans_le (hpt_p_ij i j hij)
          have hd2 : dist (e_st p).1.2 p.1.2 < δp_ij i j hij / 2 := (he_dist p).2.trans_le (hpt_p_ij i j hij)
          have hu1 : dist (u_g idx₁) (CF.u₀ i) < δp_ij i j hij / 2 :=
            (hxend_du idx₁).trans_le (((hJ_bounds i j hJ).2.1.trans (min_le_left _ _)).trans (hpt_p_ij i j hij))
          have hu2 : dist (u_g idx₂) (CF.u₀ j) < δp_ij i j hij / 2 :=
            (hxend_du idx₂).trans_le (((hJ_bounds j i hJi).2.1.trans (min_le_right _ _)).trans (hpt_p_ij i j hij))
          exact ⟨by linarith [(hJ_bounds i j hJ).1.trans (min_le_left _ _)],
                 by linarith [(hJ_bounds j i hJi).1.trans (min_le_right _ _)]⟩
        · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
          exact hUp_ne_spec i j hij p (off_idx idx₁) (off_idx idx₂) (u_g idx₁) (u_g idx₂)
            (swarmW12SphereFlipHomeo (u_g idx₁) (out idx₁).flip_b)
            (swarmW12SphereFlipHomeo (u_g idx₂) (out idx₂).flip_b)
            (out idx₁).M_tubed.core (out idx₂).M_tubed.core x₁ x₂ y₁ y₂
            ((16 / (3 * (out idx₁).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out idx₁).ρ_s ^ 2)) • x₂.1)
            ((16 / (3 * (out idx₂).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out idx₂).ρ_s ^ 2)) • y₂.1)
            hf₁ hf₂
            ((hoff_lt_ε idx₁).trans_le (((hJ_bounds i j hJ).2.2.trans ((min_le_right _ _).trans (min_le_left _ _))).trans (hbd_ij i j hij p).2.1))
            ((hoff_lt_ε idx₂).trans_le (((hJ_bounds j i hJi).2.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (hbd_ij i j hij p).2.1))
            ((hxend_du idx₁).trans_le (((hJ_bounds i j hJ).2.1.trans (min_le_left _ _)).trans (hbd_ij i j hij p).1))
            ((hxend_du idx₂).trans_le (((hJ_bounds j i hJi).2.1.trans (min_le_right _ _)).trans (hbd_ij i j hij p).1))
            (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
            (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ij i j hij p).1)
            (hpx₂.symm ▸ (he_dist (CF.inv_ne i j hij p)).1.trans_le (hbd_ij i j hij p).1)
            (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ij i j hij p).1)
            (hpy₂.symm ▸ (he_dist (CF.inv_ne i j hij p)).2.trans_le (hbd_ij i j hij p).1)
            (hPush_av_Obs idx₁) (hPush_av_Obs idx₂)
            (hseg_eval idx₁ x₁ x₂ hx₁ hx₂) (hseg_eval idx₂ y₁ y₂ hy₁ hy₂)
      · have hdisj_c : ∀ x y : ClosedD2, (out idx₁).M_tubed.core x ≠ (out idx₂).M_tubed.core y := fun x y hEq => by
          have hin := hOnly_in_ne idx₁ idx₂ hne x y hEq
          rw [(out idx₁).hcore_in x hin.1, (out idx₂).hcore_in y hin.2, B.hG'_eq, B.hG'_eq] at hEq
          exact hJ ⟨Ne.symm hij, ⟨_, ⟨(_, off_idx idx₁), rfl⟩, ⟨(_, off_idx idx₂), hEq.symm⟩⟩⟩
        exact ⟨fun x y h => False.elim (hdisj_c x y (by rwa [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h)),
          id, fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2),
          fun p => False.elim (hdisj_c p.1.1 p.1.2 p.2)⟩
  have hPair_self : ∀ idx : S.κ × Bool × Bool,
      (∀ x y : ClosedD2, x ≠ y → IsManifoldTransverseAt 4
        (discCoreMap4D (out idx).M_tubed) (discCoreMap4D (out idx).M_tubed) x.1 y.1) ∧
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (out idx).M_tubed.core p.1 = (out idx).M_tubed.core p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (out idx).M_tubed.core p.1 = (out idx).M_tubed.core p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out idx).M_tubed) (discCoreMap4D (out idx).M_tubed)
            (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (out idx).M_tubed) (discCoreMap4D (out idx).M_tubed)
            p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (out idx).M_tubed.core p.1 = (out idx).M_tubed.core p.2},
          ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
              whitneySegLoop (out idx).M_tubed.core (out idx).M_tubed.core
                p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
            Disjoint (Set.range D) Obs ∧ HasControlDiameter r η_fill (Set.range D)) := by
    intro idx
    set i := swarmW14TargetDisc B idx
    have hρ_half : (out idx).ρ_s < 1 / 2 := (out idx).hρ_lt.trans_le (hρcap_half idx)
    have hρ_sm : (out idx).ρ_s < δ_pole i / 2 :=
      lt_of_lt_of_le (out idx).hρ_lt ((min_le_right _ _).trans (by linarith [hδpole_pos i]))
    obtain ⟨e_st, he_dist, he_sgn⟩ := hstab_ii_same i (off_idx idx) ((hoff_lt_ε idx).trans_le (hεd_le_εii i))
    refine swarmW14_clause6_self P.orient η_fill Obs (A.G i) (off_idx idx) (u_g idx) (out idx).flip_b
      (out idx).hρ_pos hρ_half (hδpole_pos i) hρ_sm
      (out idx).M_tubed.core (discCoreMap4D (out idx).M_tubed)
      (fun x hx => by rw [(out idx).hcore_in x hx, B.hG'_eq])
      (discCoreMap4D_eq_core _) (hOnly_in_self idx)
      _ (CF.inv_self i) (CF.inv_self_invol i) (CF.inv_self_nofix i) (CF.inv_self_opp i)
      (fun p => hG_self_tr i p.1.1 p.1.2 p.2.1 p.2.2) e_st ?_ he_sgn ?_
    · intro p
      have h1 := dist_triangle p.1.1 (e_st p).1.1 (u_g idx); rw [dist_comm p.1.1 (e_st p).1.1] at h1
      have h2 := dist_triangle p.1.1 (u_g idx) (CF.u₀ i)
      have h3 := dist_triangle p.1.2 (e_st p).1.2 (u_g idx); rw [dist_comm p.1.2 (e_st p).1.2] at h3
      have h4 := dist_triangle p.1.2 (u_g idx) (CF.u₀ i)
      have hd1 : dist (e_st p).1.1 p.1.1 < δp_ii i / 2 := (he_dist p).1.trans_le (hpt_p_ii i)
      have hd2 : dist (e_st p).1.2 p.1.2 < δp_ii i / 2 := (he_dist p).2.trans_le (hpt_p_ii i)
      have hp1' : 2 * δp_ii i ≤ dist p.1.1 (CF.u₀ i) := by linarith [(hbd_ii i p).2.2.1]
      have hp2' : 2 * δp_ii i ≤ dist p.1.2 (CF.u₀ i) := by linarith [(hbd_ii i p).2.2.2.1]
      have hu : dist (u_g idx) (CF.u₀ i) < δp_ii i / 2 := (hxend_du idx).trans_le ((hδpt_le_ii i).trans (hpt_p_ii i))
      exact ⟨by linarith [hδp_le_ii i], by linarith [hδp_le_ii i]⟩
    · intro p x₁ x₂ y₁ y₂ hf₁ hf₂ hx₁ hx₂ hy₁ hy₂ hpx₁ hpx₂ hpy₁ hpy₂
      exact hUp_self_spec i p (off_idx idx) (off_idx idx) (u_g idx) (u_g idx)
        (swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b)
        (swarmW12SphereFlipHomeo (u_g idx) (out idx).flip_b)
        (out idx).M_tubed.core (out idx).M_tubed.core x₁ x₂ y₁ y₂
        ((16 / (3 * (out idx).ρ_s ^ 2)) • x₁.1) ((16 / (3 * (out idx).ρ_s ^ 2)) • x₂.1)
        ((16 / (3 * (out idx).ρ_s ^ 2)) • y₁.1) ((16 / (3 * (out idx).ρ_s ^ 2)) • y₂.1)
        hf₁ hf₂
        ((hoff_lt_ε idx).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
        ((hoff_lt_ε idx).trans_le ((hεd_le_vii i).trans (hbd_ii i p).2.1))
        ((hxend_du idx).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
        ((hxend_du idx).trans_le ((hδpt_le_ii i).trans (hbd_ii i p).1))
        (swarmW12SphereFlipHomeo_fix_pole _ _) (swarmW12SphereFlipHomeo_fix_pole _ _)
        (hpx₁.symm ▸ (he_dist p).1.trans_le (hbd_ii i p).1)
        (hpx₂.symm ▸ (he_dist (CF.inv_self i p)).1.trans_le (hbd_ii i p).1)
        (hpy₁.symm ▸ (he_dist p).2.trans_le (hbd_ii i p).1)
        (hpy₂.symm ▸ (he_dist (CF.inv_self i p)).2.trans_le (hbd_ii i p).1)
        (hPush_av_Obs idx) (hPush_av_Obs idx)
        (hseg_eval idx x₁ x₂ hx₁ hx₂) (hseg_eval idx y₁ y₂ hy₁ hy₂)
  -- Step 10: Fine-scale control diameter (`p1aFineStage3Radius`) & local finiteness
  have hM_fine_small : ∀ k : S.κ,
      HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
        ((B.slipChart k).chart.imgBall ∪
          Set.range (out (k, false, false)).M_tubed.framing ∪
          Set.range (out (k, false, true)).M_tubed.framing ∪
          Set.range (out (k, true, false)).M_tubed.framing ∪
          Set.range (out (k, true, true)).M_tubed.framing) := by
    intro k
    let δ := stage4PieceRadius_A3 η_fill
    have hTG_sm : ∀ i : ι, HasControlDiameter r (p1aPreparedDiscWhitneyRadius δ)
        (Metric.thickening (δ_F i) (Set.range (A.F i).core) ∪ Set.range (A.G i).framing) := fun i => by
      have hA := hasControlDiameter_mono_radius (swarmW14_casson_le_discW_chain2 δ) (hδF_sm i)
      have hB := hasControlDiameter_mono_radius (swarmW14_casson_le_discW_chain2 δ) (A.G_small i)
      have hmA : (A.G i).core (CF.u₀ i) ∈ Metric.thickening (δ_F i) (Set.range (A.F i).core) :=
        Metric.self_subset_thickening (hδF_pos i) _ ⟨CF.x₀ i, CF.diag_eq i⟩
      have hmB : (A.G i).core (CF.u₀ i) ∈ Set.range (A.G i).framing :=
        (A.G i).range_core_subset ⟨CF.u₀ i, rfl⟩
      refine hasControlDiameter_of_chain (by omega : 1 ≤ 2) fun x hx y hy =>
        ⟨![x, (A.G i).core (CF.u₀ i), y], rfl, rfl, fun j => by
          fin_cases j
          · rcases hx with h | h <;> [exact hA x h _ hmA; exact hB x h _ hmB]
          · rcases hy with h | h <;> [exact hA _ hmA y h; exact hB _ hmB y h]⟩
    let pet : Bool → Set M := fun b =>
      let i := swarmW14TargetDisc B (k, false, b)
      Metric.thickening (δ_F i) (Set.range (A.F i).core) ∪ Set.range (A.G i).framing
    have hmeet : ∀ b : Bool, ((B.slipChart k).chart.imgBall ∩ pet b).Nonempty := fun b => by
      refine ⟨(swarmW14RawMerDisc B (k, false, b)).core ⟨0, mem_closedBall_self zero_le_one⟩,
        swarmW14RawMerDisc_range_subset_slipImg B (k, false, b)
          ((swarmW14RawMerDisc B (k, false, b)).range_core_subset ⟨_, rfl⟩),
        Or.inl (Metric.self_subset_thickening (hδF_pos _) _ ⟨y_hit (k, false, b), by
          rw [← B.hF'_core_eq]; exact (hy_eq (k, false, b)).symm⟩)⟩
    have hstar : HasControlDiameter r (p1aFineStage3Radius δ)
        ((B.slipChart k).chart.imgBall ∪ ⋃ b : Bool, pet b) :=
      hasControlDiameter_star_union (B.hslip_small k) (fun b => hTG_sm _) hmeet
    have hsub_one : ∀ (isSym isB : Bool), Set.range (out (k, isSym, isB)).M_tubed.framing ⊆
        (B.slipChart k).chart.imgBall ∪ ⋃ b : Bool, pet b := fun isSym isB m hm => by
      rcases (out (k, isSym, isB)).hrng_sub hm with (hraw | himg) | hgc
      · exact Or.inl (swarmW14RawMerDisc_range_subset_slipImg B (k, isSym, isB) hraw)
      · refine Or.inr (mem_iUnion.mpr ⟨isB, Or.inl ?_⟩)
        by_contra hnot
        exact Set.disjoint_left.mp (out (k, isSym, isB)).himg_disj_base himg
          (Or.inl (Or.inl (Or.inr hnot)))
      · refine Or.inr (mem_iUnion.mpr ⟨isB, Or.inr ?_⟩)
        exact swarmW12ConstPushoffSphere_range_subset _ _ _ _ ((out (k, isSym, isB)).hgc_rng hgc)
    refine hstar.mono ?_
    rintro m ((((h0 | h1) | h2) | h3) | h4)
    · exact Or.inl h0
    · exact hsub_one false false h1
    · exact hsub_one false true h2
    · exact hsub_one true false h3
    · exact hsub_one true true h4
  have hM_lf : LocallyFinite (fun idx : S.κ × Bool × Bool => Set.range (out idx).M_tubed.framing) := by
    have hlf_k : LocallyFinite (fun k : S.κ =>
        (B.slipChart k).chart.imgBall ∪
          Set.range (out (k, false, false)).M_tubed.framing ∪
          Set.range (out (k, false, true)).M_tubed.framing ∪
          Set.range (out (k, true, false)).M_tubed.framing ∪
          Set.range (out (k, true, true)).M_tubed.framing) :=
      swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r B.hslip_lf
        (fun k => ⟨(B.slipChart k).chart.scaledEmbed 0,
          Or.inl (Or.inl (Or.inl (Or.inl ((B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
            ⟨0, mem_closedBall_self (by norm_num), rfl⟩)))),
          (B.slipChart k).chart.scaledEmbed_subset_imgBall (B.slipChart k).scale_four.le
            ⟨0, mem_closedBall_self (by norm_num), rfl⟩⟩)
        hM_fine_small
    refine (swarmW14_locallyFinite_reindex hlf_k (f := Prod.fst) fun k => by
      have hfin : (({k} : Set S.κ) ×ˢ (Set.univ : Set (Bool × Bool))).Finite :=
        (Set.finite_singleton k).prod Set.finite_univ
      exact hfin.subset fun ⟨l, sb⟩ hl => ⟨hl, trivial⟩).subset fun ⟨k, isSym, isB⟩ => by
        cases isSym <;> cases isB
        · exact fun _ h => Or.inl (Or.inl (Or.inl (Or.inr h)))
        · exact fun _ h => Or.inl (Or.inl (Or.inr h))
        · exact fun _ h => Or.inl (Or.inr h)
        · exact fun _ h => Or.inr h
  -- Package final `SwarmW14Stage1Meridians B`
  refine ⟨{
    off := off_idx
    u_g := u_g
    M_raw := fun idx => (out idx).M_raw
    M_tubed := fun idx => (out idx).M_tubed
    g_clear := fun idx => (out idx).g_clear
    ρ_s := fun idx => (out idx).ρ_s
    imgBall := fun idx => (out idx).imgBall
    flip_b := fun idx => (out idx).flip_b
    hρ_pos := fun idx => (out idx).hρ_pos
    hρ_half := fun idx => (out idx).hρ_lt.trans_le (hρcap_half idx)
    hraw_core := fun idx => (out idx).hraw_core
    hprep := fun idx => (out idx).hprep
    hbij := fun idx => (out idx).hbij
    hout := fun idx => (out idx).hout
    hin := fun idx => (out idx).hin
    hclear := fun idx => (out idx).hclear
    hrng_sub := fun idx => (out idx).hrng_sub
    hcore_out := fun idx => (out idx).hcore_out
    hcore_tube := fun idx => (out idx).hcore_tube_mem
    hcore_in := fun idx x hx => by rw [(out idx).hcore_in x hx, B.hG'_eq]
    hM_fine_small := hM_fine_small
    hM_lf := hM_lf
    hM_disj_col := fun idx l => by
      rw [Set.disjoint_left]; intro m hm hcol
      rcases (out idx).hrng_sub hm with (hraw | himg) | hgc
      · exact Set.disjoint_left.mp (swarmW14RawMerDisc_disj_col B idx l) hraw hcol
      · exact Set.disjoint_left.mp (out idx).himg_disj_base himg
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, hcol⟩))))))))
      · obtain ⟨⟨y, w⟩, hyw⟩ := (out idx).hgc_rng hgc
        obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε idx y w
        exact hεd_avoid (swarmW14TargetDisc B idx) y w' hw'.le
          (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨l, by rw [← hw_eq, hyw]; exact hcol⟩))))
    hM_cor_int_disj_core := fun k isB => by
      rw [Set.disjoint_left]; rintro _ ⟨x, hx1, rfl⟩ hcore
      have hbody : (out (k, false, isB)).M_tubed.core x ∈ (pkg.lift k).model.toThickened.thickening :=
        (pkg.lift k).model.toThickened.coreSurface_subset hcore
      have hnot_added : (out (k, false, isB)).M_tubed.core x ∉
          (out (k, false, isB)).imgBall ∪ Set.range (out (k, false, isB)).g_clear.framing := by
        rintro (himg | hgc)
        · exact Set.disjoint_left.mp (out (k, false, isB)).himg_disj_base himg
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨k, Or.inl hbody⟩)))))))
        · exact Set.disjoint_left.mp (hGclear_disj_slip (k, false, isB) k) hgc
            (swarmW14_corBall2_subset_slipImg B k (Set.image_mono Metric.ball_subset_closedBall
              ((pkg.lift k).body_in_ball2 hbody)))
      by_cases h38 : (3 / 8 : ℝ) * (out (k, false, isB)).ρ_s ≤ ‖(x : Euc 2)‖
      · rw [(out (k, false, isB)).hcore_out x h38] at hcore
        let L := pkg.lift k
        let C := (pkg.CC.chart k).chart
        have hInj : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) :=
          C.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
        have hT_sub4 : DiffTop.CliffordTorus 1 ⊆ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hsq : ‖z‖ ^ 2 = 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
            simp only [Real.norm_eq_abs, sq_abs]; linarith [hz.1, hz.2]
          nlinarith [norm_nonneg z]
        have hrot_norm : ∀ θ : ℝ, ‖rotAngle2D θ torusBaseE0‖ = 1 := fun θ => by
          have hsq : ‖rotAngle2D θ torusBaseE0‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [rotAngle2D, torusBaseE0, Real.cos_sq_add_sin_sq]
          nlinarith [norm_nonneg (rotAngle2D θ torusBaseE0)]
        rw [L.body_eq] at hcore
        obtain ⟨w, hwT, hwm⟩ := hcore.1
        cases isB
        · obtain ⟨z, ⟨hz1, hz2⟩, hzm⟩ : L.meridianA.core x ∈ C.scaledEmbed ''
              {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ swarmMeridianRadiusA ∧
                (euc4ToEuc2Prod z).2 = swarmMeridianNormalA} := L.meridianA_core_eq ▸ ⟨x, rfl⟩
          have hnA : ‖swarmMeridianNormalA‖ = 1 + 1 / 64 := by
            unfold swarmMeridianNormalA; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
          have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
            unfold swarmMeridianRadiusA at hz1; rw [hz2, hnA] at hsq
            nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1]
          have hzw : z = w := hInj hz4 (hT_sub4 hwT) (hzm.trans hwm.symm)
          subst hzw
          have hnorm2 : ‖(euc4ToEuc2Prod z).2‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith [hwT.2]
          rw [hz2, hnA] at hnorm2; norm_num at hnorm2
        · obtain ⟨z, ⟨hz1, hz2⟩, hzm⟩ : L.meridianB.core x ∈ C.scaledEmbed ''
              {z : Euc4 | (euc4ToEuc2Prod z).1 = swarmMeridianNormalB ∧
                ‖(euc4ToEuc2Prod z).2‖ ≤ swarmMeridianRadiusB} := L.meridianB_core_eq ▸ ⟨x, rfl⟩
          have hnB : ‖swarmMeridianNormalB‖ = 1 - 1 / 64 := by
            unfold swarmMeridianNormalB; rw [norm_smul, Real.norm_of_nonneg (by norm_num), hrot_norm, mul_one]
          have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 := by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
                Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
              simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
            unfold swarmMeridianRadiusB at hz2; rw [hz1, hnB] at hsq
            nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).2]
          have hzw : z = w := hInj hz4 (hT_sub4 hwT) (hzm.trans hwm.symm)
          subst hzw
          have hnorm1 : ‖(euc4ToEuc2Prod z).1‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
            linarith [hwT.1]
          rw [hz1, hnB] at hnorm1; norm_num at hnorm1
      · by_cases h12 : 1 / 2 * ((3 / 8 : ℝ) * (out (k, false, isB)).ρ_s) ≤ ‖(x : Euc 2)‖
        · exact hnot_added (Or.inl ((out (k, false, isB)).hcore_tube_mem x h12 (lt_of_not_ge h38)))
        · exact hnot_added (Or.inr (by
            rw [(out (k, false, isB)).hcore_in x (le_of_not_ge h12)]
            exact (out (k, false, isB)).g_clear.range_core_subset ⟨_, (out (k, false, isB)).hgc_flip _⟩))
    hM_added_disj_body_punc := fun idx l => by
      rw [Set.disjoint_left]; rintro m (himg | hgc) hbp
      · exact Set.disjoint_left.mp (out idx).himg_disj_base himg
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hbp⟩)))))))
      · exact Set.disjoint_left.mp (hGclear_disj_slip idx l) hgc
          (swarmW14_corBall2_subset_slipImg B l (Set.image_mono Metric.ball_subset_closedBall
            (hbp.elim (fun h => (pkg.lift l).body_in_ball2 h) (fun h => (pkg.lift l).puncture_in_ball2 h))))
    hM_added_disj_outMer := fun idx l b => by
      rw [Set.disjoint_left]; rintro m (himg | hgc) hom
      · exact Set.disjoint_left.mp (out idx).himg_disj_base himg
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨(l, b), hom⟩))))))
      · exact Set.disjoint_left.mp (hGclear_disj_slip idx l) hgc
          (swarmW14_corBall2_subset_slipImg B l (Set.image_mono Metric.ball_subset_closedBall
            (by rcases hom with ⟨p, _, rfl⟩; cases b
                · exact (pkg.lift l).meridianA_in_ball2 ⟨p, rfl⟩
                · exact (pkg.lift l).meridianB_in_ball2 ⟨p, rfl⟩)))
    hM_added_disj_symOuter := fun idx l => by
      rw [Set.disjoint_left]; rintro m (himg | hgc) hso
      · exact Set.disjoint_left.mp (out idx).himg_disj_base himg
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hso⟩)))))
      · rcases hso with ⟨z, hz, rfl⟩
        exact Set.disjoint_left.mp (hGclear_disj_slip idx l) hgc
          ((B.slipChart l).chart.scaledEmbed_subset_imgBall (B.slipChart l).scale_four.le
            ⟨z, Metric.closedBall_subset_closedBall (by norm_num) hz.1.1, rfl⟩)
    hM_cor_disj_symOuter := fun k isB l => by
      rw [Set.disjoint_left]; intro m hm hso
      rcases (out (k, false, isB)).hrng_sub hm with (hraw | himg) | hgc
      · have h2 : m ∈ (pkg.CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 := by
          cases isB
          · exact Set.image_mono Metric.ball_subset_closedBall ((pkg.lift k).meridianA_in_ball2 hraw)
          · exact Set.image_mono Metric.ball_subset_closedBall ((pkg.lift k).meridianB_in_ball2 hraw)
        exact Set.disjoint_left.mp (swarmW14_corBall2_disj_symShield B k l) h2
          (Set.image_mono swarmW14_symModelOuterSet_sub_shield hso)
      · exact Set.disjoint_left.mp (out (k, false, isB)).himg_disj_base himg
          (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hso⟩)))))
      · rcases hso with ⟨z, hz, rfl⟩
        exact Set.disjoint_left.mp (hGclear_disj_slip (k, false, isB) l) hgc
          ((B.slipChart l).chart.scaledEmbed_subset_imgBall (B.slipChart l).scale_four.le
            ⟨z, Metric.closedBall_subset_closedBall (by norm_num) hz.1.1, rfl⟩)
    hGclear_disj_slipImg := hGclear_disj_slip
    hImg_disj_W := fun idx l => by
      rw [Set.disjoint_left]; intro m himg hmW
      exact Set.disjoint_left.mp (out idx).himg_disj_base himg
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hmW⟩))))))))
    hM_disj_W_core_band := fun idx l => by
      rw [Set.disjoint_left]; intro m hm ⟨x, hx, hxEq⟩
      rcases (out idx).hrng_sub hm with (hraw | himg) | hgc
      · exact Set.disjoint_left.mp (swarmW14RawMerDisc_disj_W B idx l) hraw ⟨x, hxEq⟩
      · exact Set.disjoint_left.mp (out idx).himg_disj_base himg
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (mem_iUnion.mpr ⟨l, (S.whitney l).range_core_subset ⟨x, hxEq⟩⟩))))))))
      · obtain ⟨⟨y, w⟩, hyw⟩ := (out idx).hgc_rng hgc
        obtain ⟨w', hw', hw_eq⟩ := hgp_sub_ε idx y w
        exact hεd_avoid (swarmW14TargetDisc B idx) y w' hw'.le
          (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, (x, ⟨0, mem_closedBall_self zero_le_one⟩), hx,
            by rw [← hw_eq, hyw]; exact hxEq⟩)))
    hOnly_in_ne := hOnly_in_ne
    hOnly_in_self := hOnly_in_self
    hM_inter_disj_W_ne := hM_inter_disj_W_ne
    hM_inter_disj_W_self := hM_inter_disj_W_self
    hW_hit_spec := hW_hit_spec
    hM_transverse_ne := fun idx₁ idx₂ hne => (hPair_ne idx₁ idx₂ hne).1
    hM_transverse_self := fun idx => (hPair_self idx).1
    hM_clause6_ne := fun idx₁ idx₂ hne => (hPair_ne idx₁ idx₂ hne).2
    hM_clause6_self := fun idx => (hPair_self idx).2
  }⟩

end Stage1MeridiansBuild

end Poincare4DModern.Core
