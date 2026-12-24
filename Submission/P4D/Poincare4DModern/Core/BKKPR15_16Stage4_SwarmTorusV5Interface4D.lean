import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusV4Canon4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar A Internal `v5` Stage 3 → Stage 4 Interface (`SwarmTorusV5Interface4D`)

Defines `P1APreparedStage3Output_piece_v5`, `P1APreparedStage3Output_v5`,
`SwarmCliffordModelLiftEq_v5`, and the complete `_piece_v5` Stage 4 preparation stack
(`toOG`, `toOG_twoRound`, `whitneyBad`, `choosePunctures`, `P1ABaseFamily_piece_v5`,
`P1ATorusChartPieces_piece_v5`, `P1ASeparatedBaseFamilies_piece_v5`, `exists_final_inwardMatch`)
strictly obeying Claude Lead's W2 selection rule (`coord_lead/W2/CLAUDE_LEAD_MSG_02.md` §1c W2):
remove **ONLY** obstructed fields that are projected **0 times** by the Stage 4 bridge
(`Stage4Piece*`, `SwarmTorusV4Interface4D`, `SwarmTorusV4Canon4D`) AND **0 times** by all
active Frontier #3 `SwarmTorus*` files.

## Exhaustive List of Removed Fields from `P1APreparedStage3Output_piece` (16 of 81 Fields)

Every single removed field below belongs to the obstructed asymmetric 1-cap / 2-copy
half-contraction mechanism and has **0 projections** across the bridge and all active
Frontier #3 `SwarmTorus*` files (only `contraction_neck_in_body` had 1 struct-update copy
in the standalone reparametrization audit `SwarmTorusInterfaceAudit4D.lean`):

1.  `contraction`
2.  `contraction_cap_index`
3.  `contraction_offset`
4.  `contraction_offset_distinct`
5.  `contraction_cap_param`
6.  `contraction_param_embedding`
7.  `contraction_param_disjoint`
8.  `contraction_cap_agrees`
9.  `contraction_neck`
10. `contraction_neck_annulus`
11. `contraction_param_cover`
12. `contraction_neck_in_body`
13. `contraction_clear`
14. `contraction_small`
15. `contraction_unique_hit`
16. `final_tubing`

## Critical Retention Audit: `final_cap_whitney_clear` (RETAINED!)

All **65 remaining fields** of `P1APreparedStage3Output_piece` are retained — explicitly
including **`final_cap_whitney_clear`**, which has **0 projections** in the Stage 4 bridge
(`Stage4Piece*`, `V4Interface`, `V4Canon`) but **11 projections across 8 active Frontier #3
`SwarmTorus*` files**:
- `SwarmTorusDirectV4_Stage1Assembly.lean` (L371)
- `SwarmTorusOblig2B_02_Stage1ExactClearance.lean` (L624, imported by Claude-gated `04A`/`04B`)
- `SwarmTorusParallelLift4D.lean` (L664, L670)
- `SwarmTorusPreparation4D.lean` (L145)
- `SwarmTorusRound2Prod_04_PureStage1Closer.lean` (L94)
- `SwarmTorusStage1Necks4D.lean` (L1338, L1540, Claude-gated `54432`)
- `SwarmTorusStage2Integration4D.lean` (L396, L758, Claude-gated `57654`)
- `SwarmTorusTwoRoundS2_03_GeneralIntegration.lean` (L532)

Mathematically, `final_cap_whitney_clear` ("the caps of `{Σ^c_k}` miss `{W_k}`") is the
genuine output of BKKPR Proposition 16.1 (pp. 228–232, achieved via **symmetric** contraction
`S_k` + pushing `{D'_l}` off `{S_k}` to new `{W_l}` + tubing caps into `{S_l}`) and the
required input of BKKPR Proposition 16.2 (p. 233). Removing only the 16 broken 1-cap
contraction fields keeps both Frontier #2 and Frontier #3 mathematically sound and W4
mechanically portable.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: `P1APreparedStage3Output_piece_v5` (65 Fields = 81 − 16) -/

/-- `v5` prepared Stage 3 output: identical to `P1APreparedStage3Output_piece` minus ONLY the 16
obstructed asymmetric 1-cap/2-copy contraction fields (`contraction` × 15 and `final_tubing` × 1),
retaining all 65 remaining fields including `final_cap_whitney_clear`. -/
structure P1APreparedStage3Output_piece_v5
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι) where
  S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)
  pushTubes : S.Stage3FramingPushoutTubes
  charts : S.OuterCollarMatchesTwistedModel
  excision : P1ARelativeCollarExcision
    (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
    (stage3WhitneyObstacle P S.F')
  q : S.κ → M
  q_core : ∀ k, q k ∈ Set.range (S.whitney k).core
  q_clean : ∀ k l, k ≠ l → q k ∉ Set.range (S.whitney l).core
  collarDomain : S.κ → Set Euc4
  collarExt : S.κ → Euc4 → M
  collarDomain_open : ∀ k, IsOpen (collarDomain k)
  collarDomain_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ collarDomain k
  collarExt_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (collarExt k) (collarDomain k)
  collarExt_regular : ∀ k z, z ∈ collarDomain k →
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z)
  collarExt_eq : ∀ k p, collarExt k (handleToEuc4 p.1) = (S.outerCollar k).collarMap p
  inner_match : ∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
    (S.outerCollar k).collarMap p = (S.whitney k).framing (preparedInnerHandle p hp)
  cornerSide : S.κ → Bool
  cornerChart : ∀ k, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
    (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
    (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
    ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint (cornerSide k)))
  clifford : ∀ k, ManifoldCliffordTorusData (cornerChart k).chart
  clifford_torus : ∀ k, (clifford k).torus =
    (cornerChart k).chart.scaledEmbed '' DiffTop.CliffordTorus 1
  clifford_capA : ∀ k, (clifford k).capA =
    (cornerChart k).chart.scaledEmbed '' DiffTop.meridionalDiscA 1
  clifford_capB : ∀ k, (clifford k).capB =
    (cornerChart k).chart.scaledEmbed '' DiffTop.meridionalDiscB 1
  b_Sigma : S.κ → FramedDiskBoundary M (stage3WhitneyObstacle P S.F')
  transverseSurface : ∀ k, EmbeddedCappedSurface4D (b_Sigma k)
  genus_one : ∀ k, (transverseSurface k).body.genus = 1
  torusPuncture : ∀ k, CInfFramedDisc (b_Sigma k)
  puncture_core_embedding : ∀ k, IsEmbedding (torusPuncture k).core
  puncture_core_in_torus : ∀ k, Set.range (torusPuncture k).core ⊆ (clifford k).torus
  body_eq : ∀ k, (transverseSurface k).body.coreSurface =
    (clifford k).torus \
      ((torusPuncture k).core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
  puncture_avoids_whitney : ∀ k,
    Disjoint (Set.range (torusPuncture k).framing) (⋃ l, Set.range (S.whitney l).core)
  puncture_avoids_basis : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Disjoint (Set.range (torusPuncture k).framing)
      (Set.range (preparedCapBoundary (transverseSurface k) j).map)
  body_chart : ∀ k, (transverseSurface k).body.thickening ⊆ (clifford k).tubNhd
  puncture_chart : ∀ k, Set.range (torusPuncture k).framing ⊆ (clifford k).tubNhd
  transverse_small : ∀ k, HasControlDiameter r
    (stage4PieceRadius_A3 η_fill)
    (transverseSurface k).carrier
  transverse_lf : LocallyFinite (fun k => (transverseSurface k).carrier)
  body_pw : Pairwise (fun k l =>
    Disjoint (transverseSurface k).body.thickening (transverseSurface l).body.thickening)
  body_hit : ∀ k, (transverseSurface k).body.coreSurface ∩ Set.range (S.whitney k).core = {q k}
  body_off_diag : ∀ k l, k ≠ l →
    Disjoint (transverseSurface k).body.coreSurface (Set.range (S.whitney l).core)
  body_transverse : ∀ k, ∃ x : ClosedD2, (S.whitney k).core x = q k ∧
    (q k = (cornerChart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))) ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
      (fun u : Euc 2 => (cornerChart k).chart.scaledEmbed
        (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0
  meridian : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    CInfFramedDisc (preparedWeakenBoundary (preparedCapBoundary (transverseSurface k) j)
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P S.F'))
  meridian_radius : ∀ k, PreparedCapIndex (transverseSurface k) → ℝ
  meridian_normal : ∀ k, PreparedCapIndex (transverseSurface k) → Euc 2
  meridian_radius_near : ∀ k j, |meridian_radius k j - 1| < 1 / 8
  meridian_normal_near : ∀ k j,
    ‖meridian_normal k j - (WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ < 1 / 8
  meridian_core_eq : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Set.range (meridian k j).core =
      (cornerChart k).chart.scaledEmbed '' (Sum.elim
        (fun (_ : Fin (transverseSurface k).body.genus) => {z : Euc4 |
          ‖(euc4ToEuc2Prod z).1‖ ≤ meridian_radius k j ∧
          (euc4ToEuc2Prod z).2 = meridian_normal k j})
        (fun (_ : Fin (transverseSurface k).body.genus) => {z : Euc4 |
          (euc4ToEuc2Prod z).1 = meridian_normal k j ∧
          ‖(euc4ToEuc2Prod z).2‖ ≤ meridian_radius k j}) j)
  meridian_unique_sheet_hit : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    let i := Sum.elim (fun _ => (S.whitneyPair k).secondDisc)
      (fun _ => (S.whitneyPair k).firstDisc) j
    ∃ x y : ClosedD2, (meridian k j).core x = (S.F' i).core y ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (meridian k j))
        (discCoreMap4D (S.F' i)) x.1 y.1 ∧
      ∀ l u v, (meridian k j).core u = (S.F' l).core v → l = i ∧ u = x ∧ v = y
  meridian_tubed : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    CInfFramedDisc (preparedWeakenBoundary (preparedCapBoundary (transverseSurface k) j)
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P S.F'))
  meridian_dual_tube : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    ∃ (off : ClosedD2) (g : CInfFramedSphere M K), off.1 ≠ 0 ∧
      Set.range g.core = Set.range ((S.G' (Sum.elim
        (fun _ => (S.whitneyPair k).secondDisc) (fun _ => (S.whitneyPair k).firstDisc) j)).parallelPushoff off) ∧
      PreparedFramedPipeReplacement (meridian k j) (meridian_tubed k j) g
  meridian_tubed_clear : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Disjoint (Set.range (meridian_tubed k j).framing) (stage3WhitneyObstacle P S.F')
  -- 16 obstructed asymmetric 1-cap/2-copy contraction fields omitted here (listed in file header).
  final_cap_whitney_clear : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Disjoint (Set.range (preparedCapFraming (transverseSurface k) j))
      (⋃ l, Set.range (S.whitney l).core)
  transverse_outer_clear : ∀ k,
    Disjoint (transverseSurface k).carrier
      (⋃ l, (S.outerCollar l).collarMap '' outerCollarClosedHalf)
  caps_alg_trivial_distinct :
    ∀ k l (j : PreparedCapIndex (transverseSurface k))
      (j' : PreparedCapIndex (transverseSurface l)),
      (⟨k, j⟩ : Σ k : S.κ, PreparedCapIndex (transverseSurface k)) ≠ ⟨l, j'⟩ →
      Nonempty (SignedDeltaAlgebraicallyTrivial r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P S.F')
        (preparedCapCore (transverseSurface k) j) (preparedCapCore (transverseSurface l) j'))
  caps_self_trivial : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    Nonempty (SignedDiscSelfIntersectionTrivial4D r (stage4PieceRadius_A3 η_fill) (stage3WhitneyObstacle P S.F')
      (preparedCapCore (transverseSurface k) j))
  central_core_clear : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (S.whitney k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf
  foreign_core_clear : ∀ k l, k ≠ l → Disjoint (Set.range (S.whitney k).core)
    (Set.range (S.outerCollar l).collarMap)
  bandStart : S.κ → ℝ
  bandStart_pos : ∀ k, 0 < bandStart k
  bandStart_lt_half : ∀ k, bandStart k < 1 / 2
  band_regular_injective : ∀ k (p q : StandardHandle),
    ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
    ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
    ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
    (S.whitney k).framing p = (S.whitney k).framing q → p = q
  band_own_clear : ∀ k (p : StandardHandle),
    bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
    (S.whitney k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf
  band_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
    bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (S.whitney k).framing p ∉ Set.range (S.outerCollar l).collarMap
  private_hit_room : ∀ k, ∃ x : ClosedD2,
    (S.whitney k).core x = q k ∧ 0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < bandStart k ∧
    ∀ l y, (S.whitney l).core y = q k → (l, y) = (k, x)
  transverse_model : ∀ k, SmoothModelSurfaceStage4D (b_Sigma k)
  transverse_model_eq : ∀ k, (transverse_model k).toThickened = (transverseSurface k).body
  transverse_cap_smooth : ∀ k (j : PreparedCapIndex (transverseSurface k)),
    ∃ D : SmoothCap4D (preparedCapBoundary (transverseSurface k) j),
      D.disc.framing = preparedCapFraming (transverseSurface k) j
  transverse_full_collar_clear : ∀ k l,
    Disjoint (transverseSurface k).carrier (Set.range (S.outerCollar l).collarMap)

/-! ## Section 2: Forgetful Projection `_piece → _piece_v5` & Core Stage-4 Projections -/

section PieceV5Ops

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Forgetful projection dropping only the 16 obstructed 1-cap contraction fields. -/
def P1APreparedStage3Output_piece.toV5
    (Q : P1APreparedStage3Output_piece η_fill P) : P1APreparedStage3Output_piece_v5 η_fill P where
  S := Q.S
  pushTubes := Q.pushTubes
  charts := Q.charts
  excision := Q.excision
  q := Q.q
  q_core := Q.q_core
  q_clean := Q.q_clean
  collarDomain := Q.collarDomain
  collarExt := Q.collarExt
  collarDomain_open := Q.collarDomain_open
  collarDomain_contains := Q.collarDomain_contains
  collarExt_smooth := Q.collarExt_smooth
  collarExt_regular := Q.collarExt_regular
  collarExt_eq := Q.collarExt_eq
  inner_match := Q.inner_match
  cornerSide := Q.cornerSide
  cornerChart := Q.cornerChart
  clifford := Q.clifford
  clifford_torus := Q.clifford_torus
  clifford_capA := Q.clifford_capA
  clifford_capB := Q.clifford_capB
  b_Sigma := Q.b_Sigma
  transverseSurface := Q.transverseSurface
  genus_one := Q.genus_one
  torusPuncture := Q.torusPuncture
  puncture_core_embedding := Q.puncture_core_embedding
  puncture_core_in_torus := Q.puncture_core_in_torus
  body_eq := Q.body_eq
  puncture_avoids_whitney := Q.puncture_avoids_whitney
  puncture_avoids_basis := Q.puncture_avoids_basis
  body_chart := Q.body_chart
  puncture_chart := Q.puncture_chart
  transverse_small := Q.transverse_small
  transverse_lf := Q.transverse_lf
  body_pw := Q.body_pw
  body_hit := Q.body_hit
  body_off_diag := Q.body_off_diag
  body_transverse := Q.body_transverse
  meridian := Q.meridian
  meridian_radius := Q.meridian_radius
  meridian_normal := Q.meridian_normal
  meridian_radius_near := Q.meridian_radius_near
  meridian_normal_near := Q.meridian_normal_near
  meridian_core_eq := Q.meridian_core_eq
  meridian_unique_sheet_hit := Q.meridian_unique_sheet_hit
  meridian_tubed := Q.meridian_tubed
  meridian_dual_tube := Q.meridian_dual_tube
  meridian_tubed_clear := Q.meridian_tubed_clear
  final_cap_whitney_clear := Q.final_cap_whitney_clear
  transverse_outer_clear := Q.transverse_outer_clear
  caps_alg_trivial_distinct := Q.caps_alg_trivial_distinct
  caps_self_trivial := Q.caps_self_trivial
  central_core_clear := Q.central_core_clear
  foreign_core_clear := Q.foreign_core_clear
  bandStart := Q.bandStart
  bandStart_pos := Q.bandStart_pos
  bandStart_lt_half := Q.bandStart_lt_half
  band_regular_injective := Q.band_regular_injective
  band_own_clear := Q.band_own_clear
  band_foreign_clear := Q.band_foreign_clear
  private_hit_room := Q.private_hit_room
  transverse_model := Q.transverse_model
  transverse_model_eq := Q.transverse_model_eq
  transverse_cap_smooth := Q.transverse_cap_smooth
  transverse_full_collar_clear := Q.transverse_full_collar_clear

namespace P1APreparedStage3Output_piece_v5

theorem inner_subset (Q : P1APreparedStage3Output_piece_v5 η_fill P) (k : Q.S.κ) :
    (Q.S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
      (Q.S.whitney k).framing '' handleInterior := by
  rintro x ⟨p, hp, rfl⟩
  have hle : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 := hp.2.1.le
  refine ⟨preparedInnerHandle p hle, ?_, (Q.inner_match k p hle).symm⟩
  constructor
  · rw [mem_ball_zero_iff]
    change ‖(2 : ℝ) • (p.1.1 : Euc 2)‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hp.2.1]
  · exact mem_ball_zero_iff.mpr hp.2.2

/-- Fine Prop. 16.1 output `TwoScaleProp16_1Output` projected directly from `_piece_v5`. -/
def toOG (Q : P1APreparedStage3Output_piece_v5 η_fill P) :
    TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill where
  disc' := Q.S.F'
  disc'_small := fun i => hasControlDiameter_mono_radius
    (stage4PieceRadius_le_outer η_fill) (Q.S.F'_small i)
  disc'_lf := Q.S.FG'_lf.subset fun _ => Set.subset_union_left
  framing_open_on_interior := Q.S.framing_open_on_interior
  dual' := Q.S.G'
  dual'_small := fun i => hasControlDiameter_mono_radius
    (stage4PieceRadius_le_outer η_fill) (Q.S.G'_small i)
  geom_dual_diag := Q.S.geom_dual_diag
  geom_dual_diag_unique := Q.S.geom_dual_diag_unique
  geom_dual_off_diag := Q.S.geom_dual_off_diag
  κ := Q.S.κ
  b_W := Q.S.b_W
  b_W_pw := Q.S.b_W_pw
  whitney := Q.S.whitney
  whitney_small := fun k => hasControlDiameter_mono_radius
    (stage4PieceRadius_le_outer η_fill) (Q.S.whitney_small k)
  whitney_lf := Q.S.whitney_lf
  whitney_bij_fderiv := Q.S.whitney_bij_fderiv
  whitney_dp_open := Q.S.whitney_dp_open
  whitney_finite_dp := Q.S.whitney_finite_dp
  b_Sigma := Q.b_Sigma
  transverseCapSurf := Q.transverseSurface
  transverse_pos_genus := fun k => (Q.genus_one k).ge
  transverseCapSurf_small := fun k => hasControlDiameter_mono_radius
    (stage4PieceRadius_le_outer η_fill) (Q.transverse_small k)
  transverseCapSurf_lf := Q.transverse_lf
  transverseBody_pw := Q.body_pw
  transverse_hit := fun k => by
    have hx : Q.q k ∈ (Q.transverseSurface k).body.coreSurface ∩ Set.range (Q.S.whitney k).core := by
      rw [Q.body_hit k]; exact Set.mem_singleton _
    exact ⟨_, hx.1, hx.2⟩
  transverse_off_diag := Q.body_off_diag
  caps_alg_trivial_distinct := fun k l j j' h =>
    (Q.caps_alg_trivial_distinct k l j j' h).map
      (fun T => T.enlargeRadius (stage4PieceRadius_le_fill η_fill))
  caps_self_trivial := fun k j => (Q.caps_self_trivial k j).map
    (fun T => { T with controlled_whitney := fun p =>
      (T.controlled_whitney p).map (fun W => W.enlargeRadius (stage4PieceRadius_le_fill η_fill)) })
  b_W_K := Q.S.b_W_K
  outerCollar := Q.S.outerCollar
  outerCollar_small := fun k => hasControlDiameter_mono_radius
    (stage4PieceRadius_le_outer η_fill) (Q.S.outerCollar_small k)
  outerCollar_lf := Q.S.outerCollar_lf
  outerCollar_pw := Q.S.outerCollar_pw
  outerCollar_avoid_bdy := Q.S.outerCollar_avoid_bdy
  one_connected_compl_eta :=
    Q.excision.one_connected
      (Q.S.one_connected_compl_cores_of_P
        (fun t => (stage4PieceRadius_le_fineStage3_A3 η_fill t).trans (p1aFineStage3Radius_le_pipe η_fill t))
        (fun t => (p1aPieceInputRadius_le_piece η_fill t).trans (stage4PieceRadius_le_outer η_fill t))
        (fun _ => le_rfl))
  collar_extension_of_flat_interior := fun ε hle W _ =>
    Q.S.collar_extension_of_flat_interior_of_twisted_model Q.pushTubes Q.charts ε
      (fun t => (stage4PieceRadius_le_outer η_fill t).trans (hle t)) W

/-- Two-round rebased V3 `TwoScaleProp16_1Output` at `(p1aRebasedOuterRadius η_fill, η_fill)`. -/
def toOG_twoRound
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Q : P1APreparedStage3Output_piece_v5 (stage4TwoRoundEta_v4 η_fill) P) :
    TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill :=
  let hPieceLe : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4PieceRadius_A3 η_fill t :=
    stage4PieceRadius_twoRound_le_piece η_fill
  let hOuterLe : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ p1aRebasedOuterRadius η_fill t :=
    fun t => (hPieceLe t).trans (stage4PieceRadius_le_outer η_fill t)
  let hFillLe : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ η_fill t :=
    fun t => (hPieceLe t).trans (stage4PieceRadius_le_fill η_fill t)
  let hExcBig : P1ARelativeCollarExcision
      (fun k => (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P Q.S.F') :=
    { U := Q.excision.U
      U_open := Q.excision.U_open
      U_lf := Q.excision.U_lf
      U_pw := Q.excision.U_pw
      contains := Q.excision.contains
      small := fun k => hasControlDiameter_mono_radius
        (chainControlRadius_mono_radius (stage4TwoRoundEta_v4_le_fill η_fill) (by omega))
        (Q.excision.small k)
      move := Q.excision.move }
  { disc' := Q.S.F'
    disc'_small := fun i => hasControlDiameter_mono_radius hOuterLe (Q.S.F'_small i)
    disc'_lf := Q.S.FG'_lf.subset fun _ => Set.subset_union_left
    framing_open_on_interior := Q.S.framing_open_on_interior
    dual' := Q.S.G'
    dual'_small := fun i => hasControlDiameter_mono_radius hOuterLe (Q.S.G'_small i)
    geom_dual_diag := Q.S.geom_dual_diag
    geom_dual_diag_unique := Q.S.geom_dual_diag_unique
    geom_dual_off_diag := Q.S.geom_dual_off_diag
    κ := Q.S.κ
    b_W := Q.S.b_W
    b_W_pw := Q.S.b_W_pw
    whitney := Q.S.whitney
    whitney_small := fun k => hasControlDiameter_mono_radius hOuterLe (Q.S.whitney_small k)
    whitney_lf := Q.S.whitney_lf
    whitney_bij_fderiv := Q.S.whitney_bij_fderiv
    whitney_dp_open := Q.S.whitney_dp_open
    whitney_finite_dp := Q.S.whitney_finite_dp
    b_Sigma := Q.b_Sigma
    transverseCapSurf := Q.transverseSurface
    transverse_pos_genus := fun k => (Q.genus_one k).ge
    transverseCapSurf_small := fun k => hasControlDiameter_mono_radius hOuterLe (Q.transverse_small k)
    transverseCapSurf_lf := Q.transverse_lf
    transverseBody_pw := Q.body_pw
    transverse_hit := fun k => by
      have hx : Q.q k ∈ (Q.transverseSurface k).body.coreSurface ∩ Set.range (Q.S.whitney k).core := by
        rw [Q.body_hit k]; exact Set.mem_singleton _
      exact ⟨_, hx.1, hx.2⟩
    transverse_off_diag := Q.body_off_diag
    caps_alg_trivial_distinct := fun k l j j' h =>
      (Q.caps_alg_trivial_distinct k l j j' h).map (fun T => T.enlargeRadius hFillLe)
    caps_self_trivial := fun k j => (Q.caps_self_trivial k j).map
      (fun T => { T with controlled_whitney := fun p =>
        (T.controlled_whitney p).map (fun W => W.enlargeRadius hFillLe) })
    b_W_K := Q.S.b_W_K
    outerCollar := Q.S.outerCollar
    outerCollar_small := fun k => hasControlDiameter_mono_radius hOuterLe (Q.S.outerCollar_small k)
    outerCollar_lf := Q.S.outerCollar_lf
    outerCollar_pw := Q.S.outerCollar_pw
    outerCollar_avoid_bdy := Q.S.outerCollar_avoid_bdy
    one_connected_compl_eta :=
      hExcBig.one_connected
        (Q.S.one_connected_compl_cores_of_P
          (fun t => ((hPieceLe t).trans (stage4PieceRadius_le_fineStage3_A3 η_fill t)).trans
            (p1aFineStage3Radius_le_pipe η_fill t))
          (fun t => (p1aPieceInputRadius_le_piece _ t).trans (hOuterLe t))
          (fun _ => le_rfl))
    collar_extension_of_flat_interior := fun ε hle W _ =>
      Q.S.collar_extension_of_flat_interior_of_twisted_model Q.pushTubes Q.charts ε
        (fun t => (hOuterLe t).trans (hle t)) W }

def whitneyBad (Q : P1APreparedStage3Output_piece_v5 η_fill P) (k : Q.S.κ) : Set ClosedD2 :=
  {x | ∃ l : Q.S.κ, ∃ y : ClosedD2, (k, x) ≠ (l, y) ∧
    (Q.S.whitney k).core x = (Q.S.whitney l).core y}

def CrossGeneric (Q : P1APreparedStage3Output_piece_v5 η_fill P) : Prop :=
  ∀ k l : Q.S.κ, k ≠ l → ∀ x y : ClosedD2,
    IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
      (discCoreMap4D (Q.S.whitney l)) x.1 y.1

def CrossGeneric_v4 (Q : P1APreparedStage3Output_piece_v5 η_fill P) : Prop :=
  (∀ (k l : Q.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
      (discCoreMap4D (Q.S.whitney l)) x.1 y.1) ∧
  (∀ (k l m : Q.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (Q.S.whitney k).core x = (Q.S.whitney l).core y →
    (Q.S.whitney k).core x ≠ (Q.S.whitney m).core z)

theorem CrossGeneric_v4.toCrossGeneric
    {Q : P1APreparedStage3Output_piece_v5 η_fill P} (h : Q.CrossGeneric_v4) :
    Q.CrossGeneric := fun k l hkl x y =>
  h.1 k l x y (fun heq => hkl (congrArg Prod.fst heq))

def BadCentral (Q : P1APreparedStage3Output_piece_v5 η_fill P) : Prop :=
  ∀ k : Q.S.κ, ∀ x ∈ Q.whitneyBad k, ‖(x : Euc 2)‖ < 1 / 2

def BandReady (Q : P1APreparedStage3Output_piece_v5 η_fill P) (k : Q.S.κ) (a : ℝ) : Prop :=
  0 < a ∧ a < 1 / 2 ∧
  ∀ p q : StandardHandle,
    ((p.2 : Euc 2) = 0 ∨ a ≤ ‖(p.1 : Euc 2)‖) →
    ((q.2 : Euc 2) = 0 ∨ a ≤ ‖(q.1 : Euc 2)‖) →
    ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
    (Q.S.whitney k).framing p = (Q.S.whitney k).framing q → p = q

def bodyObstacle_v4 (Q : P1APreparedStage3Output_piece_v5 η_fill P) : Set M :=
  stage3WhitneyObstacle P Q.S.F' ∪
    (⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : Q.S.κ, (Q.transverseSurface m).body.thickening ∪ Set.range (Q.torusPuncture m).framing)

theorem finite_whitneyBad (Q : P1APreparedStage3Output_piece_v5 η_fill P)
    (hCross : Q.CrossGeneric) (k : Q.S.κ) : (Q.whitneyBad k).Finite := by
  have hsm (i : Q.S.κ) : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
      (discCoreMap4D (Q.S.whitney i)) :=
    (Q.S.whitney i).contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  let A (i : Q.S.κ) := Set.range (Q.S.whitney i).framing
  let J : Set Q.S.κ := {l | (A l ∩ A k).Nonempty}
  have hJ : J.Finite := Q.S.whitney_lf.finite_nonempty_inter_compact
    (isCompact_range (Q.S.whitney k).framing.continuous)
  let D (l : Q.S.κ) : Set (ClosedD2 × ClosedD2) :=
    {p | (k, p.1) ≠ (l, p.2) ∧ (Q.S.whitney k).core p.1 = (Q.S.whitney l).core p.2}
  have hD (l : Q.S.κ) : (D l).Finite := by
    by_cases h : k = l
    · subst l; simpa [D] using Q.S.whitney_finite_dp k
    · have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
          discCoreMap4D (Q.S.whitney k) p.1 = discCoreMap4D (Q.S.whitney l) p.2}.Finite :=
        finite_manifold_transverse_intersections (by norm_num)
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) (hsm k).contMDiffOn
          (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _) (hsm l).contMDiffOn
          (fun x hx y hy => hCross k l h ⟨x, hx⟩ ⟨y, hy⟩)
      let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
      have hf : Function.Injective f := fun p q hpq =>
        Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
      refine (hfin.preimage hf.injOn).subset fun p hp => ⟨p.1.2, p.2.2, ?_⟩
      exact (discCoreMap4D_eq_core (Q.S.whitney k) p.1).trans
        (hp.2.trans (discCoreMap4D_eq_core (Q.S.whitney l) p.2).symm)
  refine (hJ.biUnion (fun l _ => (hD l).image Prod.fst)).subset ?_
  rintro x ⟨l, y, hne, heq⟩
  have hl : l ∈ J := ⟨(Q.S.whitney k).core x,
    (Q.S.whitney l).range_core_subset ⟨y, heq.symm⟩,
    (Q.S.whitney k).range_core_subset ⟨x, rfl⟩⟩
  exact mem_biUnion hl ⟨(x, y), ⟨hne, heq⟩, rfl⟩

private theorem v5_finite_center_radii {X : Type*} [MetricSpace X] {A : Set X}
    (hA : A.Finite) (r₀ : A → ℝ) (hr₀ : ∀ a : A, 0 < r₀ a) :
    ∃ ρ : A → ℝ, (∀ a, 0 < ρ a) ∧ (∀ a, ρ a ≤ r₀ a) ∧
      Pairwise (fun a b : A => ρ a + ρ b < dist a.1 b.1) := by
  classical
  let _ : Fintype A := hA.fintype
  let ρ : A → ℝ := fun a =>
    let others : Finset A := Finset.univ.filter fun b => b ≠ a
    if h : others.Nonempty then min (r₀ a) ((others.inf' h fun b => dist a.1 b.1) / 3) else r₀ a
  refine ⟨ρ, fun a => ?_, fun a => ?_, fun a b hab => ?_⟩
  · dsimp only [ρ]; split_ifs with h
    · refine lt_min (hr₀ a) (div_pos ((Finset.lt_inf'_iff h).mpr fun b hb => ?_) (by norm_num))
      exact dist_pos.mpr fun heq => (Finset.mem_filter.mp hb).2 (Subtype.ext heq.symm)
    · exact hr₀ a
  · dsimp only [ρ]; split_ifs; exact min_le_left _ _; exact le_rfl
  · have ha_mem : b ∈ Finset.univ.filter fun c : A => c ≠ a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hab.symm⟩
    have hb_mem : a ∈ Finset.univ.filter fun c : A => c ≠ b :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩
    have hra : ρ a ≤ dist a.1 b.1 / 3 := by
      dsimp only [ρ]; rw [dite_eq_left ⟨b, ha_mem⟩]
      exact (min_le_right _ _).trans
        (div_le_div_of_nonneg_right (Finset.inf'_le _ ha_mem) (by norm_num))
    have hrb : ρ b ≤ dist b.1 a.1 / 3 := by
      dsimp only [ρ]; rw [dite_eq_left ⟨a, hb_mem⟩]
      exact (min_le_right _ _).trans
        (div_le_div_of_nonneg_right (Finset.inf'_le _ hb_mem) (by norm_num))
    rw [dist_comm b.1 a.1] at hrb
    have hpos : 0 < dist a.1 b.1 := dist_pos.mpr fun h => hab (Subtype.ext h)
    linarith

theorem exists_whitney_punctures (Q : P1APreparedStage3Output_piece_v5 η_fill P)
    (hCross : Q.CrossGeneric) (k : Q.S.κ)
    (hAway : ∀ x ∈ Q.whitneyBad k, ‖(x : Euc 2)‖ < 1 / 2) :
    ∃ (g : ℕ) (u : Fin g → Euc 2) (δ : Fin g → ℝ),
      1 ≤ g ∧ (∀ j, 0 < δ j) ∧
      (∀ j, ‖u j‖ + δ j < 1 / 2) ∧
      Pairwise (fun i j => δ i + δ j < ‖u i - u j‖) ∧
      (∀ x ∈ Q.whitneyBad k, ∃ j, u j = (x : Euc 2)) ∧
      (∀ x : ClosedD2, (Q.S.whitney k).core x = Q.q k →
        ∀ j, δ j < ‖(x : Euc 2) - u j‖) := by
  classical
  let A : Set (Euc 2) := Subtype.val '' Q.whitneyBad k ∪ {0}
  have hA : A.Finite :=
    ((Q.finite_whitneyBad hCross k).image Subtype.val).union (Set.finite_singleton _)
  have hAhalf (a : A) : ‖a.1‖ < (1 / 2 : ℝ) := by
    rcases a.2 with ⟨x, hx, hxa⟩ | hz
    · rw [← hxa]; exact hAway x hx
    · rw [Set.mem_singleton_iff.mp hz]; norm_num
  let _ : Fintype A := hA.fintype
  let _ : Nonempty A := ⟨⟨0, Or.inr (Set.mem_singleton 0)⟩⟩
  let g := Fintype.card A
  let e : Fin g ≃ A := (Fintype.equivFin A).symm
  obtain ⟨x₀, hx₀, hx₀pos, _, hx₀unique⟩ := Q.private_hit_room k
  have hx₀Not : (x₀ : Euc 2) ∉ A := by
    intro h
    rcases h with ⟨x, hx, heq⟩ | hz
    · have ex : x = x₀ := Subtype.ext heq; subst x
      obtain ⟨l, y, hne, heq⟩ := hx
      exact hne ((hx₀unique l y (heq.symm.trans hx₀)).symm)
    · have hz' : (x₀ : Euc 2) = 0 := Set.mem_singleton_iff.mp hz
      rw [hz', norm_zero] at hx₀pos; exact lt_irrefl _ hx₀pos
  have hdist (a : A) : 0 < ‖(x₀ : Euc 2) - a.1‖ :=
    norm_pos_iff.mpr fun hz => hx₀Not ((sub_eq_zero.mp hz).symm ▸ a.2)
  let r₀ : A → ℝ := fun a => min ((1 / 2 - ‖a.1‖) / 2) (‖(x₀ : Euc 2) - a.1‖ / 2)
  have hr₀ (a : A) : 0 < r₀ a := lt_min (by linarith [hAhalf a]) (by linarith [hdist a])
  obtain ⟨ρ, hρpos, hρle, hρgap⟩ := v5_finite_center_radii hA r₀ hr₀
  refine ⟨g, fun j => (e j).1, fun j => ρ (e j), Fintype.card_pos, fun j => hρpos (e j), ?_, ?_, ?_, ?_⟩
  · intro j; have hle := (hρle (e j)).trans (min_le_left _ _); have hlt := hAhalf (e j); linarith
  · intro i j hij; simpa [dist_eq_norm] using hρgap (e.injective.ne hij)
  · intro x hx; refine ⟨e.symm ⟨x.1, Or.inl ⟨x, hx, rfl⟩⟩, ?_⟩; simp
  · intro x hx j
    have hxeq : x = x₀ := congrArg Prod.snd (hx₀unique k x hx)
    subst hxeq
    have hle := (hρle (e j)).trans (min_le_right _ _)
    have hpos := hdist (e j)
    linarith

theorem protected_band_subset_collar
    (Q : P1APreparedStage3Output_piece_v5 η_fill P) (k : Q.S.κ) :
    (Q.S.whitney k).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖}
      ⊆ range (Q.S.outerCollar k).collarMap := by
  rintro _ ⟨p, hp, rfl⟩
  have hp1 : ‖(p.1 : Euc2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
  let u : Euc2 := (1 / 2 : ℝ) • p.1.1
  have hu : ‖u‖ = (1 / 2 : ℝ) * ‖(p.1 : Euc2)‖ := by
    dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  let q : outerCollarAnnulus := ⟨(⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2), by
    change (1 / 4 : ℝ) ≤ ‖u‖; rw [hu]; linarith [show (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ from hp]⟩
  have hq : ‖(q.1.1 : Euc2)‖ ≤ 1 / 2 := by change ‖u‖ ≤ _; rw [hu]; linarith
  have hEq : preparedInnerHandle q hq = p := by
    apply Prod.ext
    · apply Subtype.ext
      change (2 : ℝ) • ((1 / 2 : ℝ) • p.1.1) = p.1.1
      rw [smul_smul, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_smul]
    · rfl
  exact ⟨q, by rw [Q.inner_match k q hq, hEq]⟩

end P1APreparedStage3Output_piece_v5

/-! ## Section 3: `_piece_v5` Punctures, Base Families, Torus Pieces, Inward Collar & Separated Bases -/

structure P1APunctureChoice_piece_v5 (Q : P1APreparedStage3Output_piece_v5 η_fill P) (k : Q.S.κ) where
  g : ℕ
  hg : 1 ≤ g
  u : Fin g → Euc 2
  radiusMax : Fin g → ℝ
  radiusMax_pos : ∀ j, 0 < radiusMax j
  half : ∀ j, ‖u j‖ + radiusMax j < 1 / 2
  gap : Pairwise (fun i j => radiusMax i + radiusMax j < ‖u i - u j‖)
  hits : ∀ x ∈ Q.whitneyBad k, ∃ j, u j = (x : Euc 2)
  private_hit_clear : ∀ x : ClosedD2, (Q.S.whitney k).core x = Q.q k →
    ∀ j, radiusMax j < ‖(x : Euc 2) - u j‖

def P1APreparedStage3Output_piece_v5.choosePunctures
    (Q : P1APreparedStage3Output_piece_v5 η_fill P) (hCross : Q.CrossGeneric) (hAway : Q.BadCentral)
    (k : Q.S.κ) : P1APunctureChoice_piece_v5 Q k :=
  Classical.choice (show Nonempty (P1APunctureChoice_piece_v5 Q k) from by
    obtain ⟨g, u, δ, hg, hpos, hhalf, hgap, hhits, hclear⟩ :=
      Q.exists_whitney_punctures hCross k (hAway k)
    exact ⟨⟨g, hg, u, δ, hpos, hhalf, hgap, hhits, hclear⟩⟩)

namespace P1APunctureChoice_piece_v5

variable {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
  (C : P1APunctureChoice_piece_v5 Q k)

def Sizes : Type := {δ : Fin C.g → ℝ // ∀ j, 0 < δ j ∧ δ j ≤ C.radiusMax j}

theorem size_pos (δ : C.Sizes) (j : Fin C.g) : 0 < δ.1 j := (δ.2 j).1

theorem size_half (δ : C.Sizes) (j : Fin C.g) : ‖C.u j‖ + δ.1 j < 1 / 2 :=
  (add_le_add (le_refl ‖C.u j‖) (δ.2 j).2).trans_lt (C.half j)

theorem size_in (δ : C.Sizes) (j : Fin C.g) : ‖C.u j‖ + δ.1 j < 1 :=
  (C.size_half δ j).trans (by norm_num)

theorem size_gap (δ : C.Sizes) : Pairwise (fun i j => δ.1 i + δ.1 j < ‖C.u i - C.u j‖) :=
  fun i j hij => (add_le_add (δ.2 i).2 (δ.2 j).2).trans_lt (C.gap hij)

theorem retained_core (δ : C.Sizes) (x : ClosedD2) (l : Q.S.κ) (y : ClosedD2)
    (hret : ∀ j, δ.1 j ≤ ‖(x : Euc 2) - C.u j‖)
    (heq : (Q.S.whitney k).core x = (Q.S.whitney l).core y) :
    (k, x) = (l, y) := by
  by_contra hne
  obtain ⟨j, hj⟩ := C.hits x ⟨l, y, hne, heq⟩
  have h := hret j
  rw [hj, sub_self, norm_zero] at h
  exact (not_le_of_gt (C.size_pos δ j)) h

end P1APunctureChoice_piece_v5

def P1ABaseChartOK_piece_v5 {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece_v5 Q k) (δ : C.Sizes) (F : Euc4 → M) (UF : Set Euc4) : Prop :=
  IsOpen UF ∧ ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F UF ∧
  (∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
  (handleToEuc4 '' {p : StandardHandle | ∀ j, δ.1 j ≤ ‖(p.1 : Euc 2) - C.u j‖}) ⊆ UF ∧
  Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j, δ.1 j ≤ ‖(p.1 : Euc 2) - C.u j‖}) ∧
  Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ.1 j ≤ ‖(p.1 : Euc 2) - C.u j‖}))
    (stage3WhitneyObstacle P Q.S.F') ∧
  (∀ p : attachingRegion, F (handleToEuc4 p.1) = (Q.S.b_W k).map p) ∧
  (Q.S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
    F '' (handleToEuc4 '' (handleInterior ∩
      {p : StandardHandle | ∀ j, δ.1 j < ‖(p.1 : Euc 2) - C.u j‖}))

structure P1ABaseFamily_piece_v5 {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece_v5 Q k) (δ : C.Sizes) (a : ℝ) where
  ρmax : ℝ
  ρmax_pos : 0 < ρmax
  ρmax_le : ρmax ≤ 1
  OK : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
    ∃ UF : Set Euc4, P1ABaseChartOK_piece_v5 C δ ((Q.S.whitney k).extMap ∘ preparedThinMap ρ a) UF
  collarOK : ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
    let F := (Q.S.whitney k).extMap ∘ preparedThinMap ρ a
    (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 1 →
      F (handleToEuc4 p) ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    ∀ l, k ≠ l → ∀ p : StandardHandle,
      F (handleToEuc4 p) ∉ Set.range (Q.S.outerCollar l).collarMap

namespace P1ABaseFamily_piece_v5

variable {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
  {C : P1APunctureChoice_piece_v5 Q k} {δ : C.Sizes} {a : ℝ}
  (B : P1ABaseFamily_piece_v5 C δ a)

def Thinning : Type := {ρ : ℝ // 0 < ρ ∧ ρ ≤ B.ρmax}

def F (ρ : B.Thinning) : Euc4 → M :=
  (Q.S.whitney k).extMap ∘ preparedThinMap ρ.1 a

def UF (ρ : B.Thinning) : Set Euc4 := Classical.choose (B.OK ρ.1 ρ.2.1 ρ.2.2)

theorem chartOK (ρ : B.Thinning) : P1ABaseChartOK_piece_v5 C δ (B.F ρ) (B.UF ρ) :=
  Classical.choose_spec (B.OK ρ.1 ρ.2.1 ρ.2.2)

theorem closed_inward_match (ρ : B.Thinning) (ha : a < 1 / 2)
    (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2) :
    (Q.S.outerCollar k).collarMap p = B.F ρ
      (euc2ProdToEuc4 ((2 : ℝ) • p.1.1.1, p.1.2.1)) := by
  let q := preparedInnerHandle p hp
  have hq : (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
    change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hpmin : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
    linarith
  have ht : preparedThinMap ρ.1 a (handleToEuc4 q) = handleToEuc4 q := by
    unfold handleToEuc4
    rw [preparedThinMap_product_eq_v3, thinNormalScale_eq_one (by linarith : 2 * a < 1) (by linarith), one_smul]
  change (Q.S.outerCollar k).collarMap p =
    (Q.S.whitney k).extMap (preparedThinMap ρ.1 a (handleToEuc4 q))
  rw [ht, (Q.S.whitney k).extMap_eq]
  exact Q.inner_match k p hp

end P1ABaseFamily_piece_v5

structure P1ATorusChartPieces_piece_v5 {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
    (C : P1APunctureChoice_piece_v5 Q k) (δ : C.Sizes) (F : Euc4 → M) where
  torusMap : Fin C.g → Euc4 → M
  torusOpenDom : Fin C.g → Set Euc4
  htor_open : ∀ j, IsOpen (torusOpenDom j)
  htor_cd : ∀ j, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (torusMap j) (torusOpenDom j)
  htor_bij : ∀ j, ∀ z ∈ torusOpenDom j,
    Function.Bijective (fderiv ℝ (chartAt Euc4 (torusMap j z) ∘ torusMap j) z)
  htor_dom : ∀ j, modelPuncturedTorus4D ⊆ torusOpenDom j
  htor_inj : ∀ j, InjOn (torusMap j) modelPuncturedTorus4D
  htor_pw : Pairwise (fun i j => Disjoint (torusMap i '' modelPuncturedTorus4D)
    (torusMap j '' modelPuncturedTorus4D))
  htor_K : ∀ j, Disjoint (torusMap j '' modelPuncturedTorus4D) (stage3WhitneyObstacle P Q.S.F')
  seamParam : Fin C.g → (BoundaryS1 ≃ₜ torusPuncturedBdry)
  hseam_glue : ∀ (j : Fin C.g) (p : attachingRegion),
    F (handleToEuc4 (⟨C.u j + δ.1 j • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff]
      calc ‖C.u j + δ.1 j • (p.1.1 : Euc 2)‖ ≤ ‖C.u j‖ + ‖δ.1 j • (p.1.1 : Euc 2)‖ :=
            norm_add_le _ _
        _ = ‖C.u j‖ + δ.1 j := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (C.size_pos δ j),
          mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := (C.size_in δ j).le⟩, p.1.2)) =
      torusMap j (torusThickMap
        (seamParam j ⟨p.1.1.1, p.2⟩).1.1.1
        (seamParam j ⟨p.1.1.1, p.2⟩).1.2.1
        p.1.2.1)
  hbase_inter_torus : ∀ j : Fin C.g,
    (F '' (handleToEuc4 '' {p : StandardHandle | ∀ l, δ.1 l ≤ ‖(p.1 : Euc 2) - C.u l‖})) ∩
      (torusMap j '' modelPuncturedTorus4D) =
    F '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc 2) - C.u j‖ = δ.1 j})
  hseam_open : ∀ (j : Fin C.g) (p : StandardHandle),
    ‖(p.1 : Euc 2) - C.u j‖ = δ.1 j → (p.2 : Euc 2) ∈ OpenD2 →
    ∃ W : Set M, IsOpen W ∧ F (handleToEuc4 p) ∈ W ∧
      W ⊆ F '' (handleToEuc4 '' (handleInterior ∩
        {q : StandardHandle | ∀ l, δ.1 l < ‖(q.1 : Euc 2) - C.u l‖})) ∪
        (torusMap j '' modelPuncturedTorus4DInt) ∪
        F '' (handleToEuc4 '' ({q : StandardHandle | ‖(q.1 : Euc 2) - C.u j‖ = δ.1 j} ∩
          {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))

def P1ATorusChartPieces_piece_v5.tubing {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece_v5 Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily_piece_v5 C δ a) (ρ : B.Thinning) (t : P1ATorusChartPieces_piece_v5 C δ (B.F ρ)) :
    Stage1PuncturedTubing (Q.toOG.b_W k) ((Q.toOG.outerCollar k).collarMap '' outerCollarInnerOpen) where
  g := C.g
  hg := C.hg
  u := C.u
  δ := δ.1
  hδ0 := C.size_pos δ
  hu_in := C.size_in δ
  hu_disj := C.size_gap δ
  F := B.F ρ
  UF := B.UF ρ
  hUF_open := (B.chartOK ρ).1
  hF_cd := (B.chartOK ρ).2.1
  hF_bij := (B.chartOK ρ).2.2.1
  hF_dom := (B.chartOK ρ).2.2.2.1
  hF_inj := (B.chartOK ρ).2.2.2.2.1
  hF_K := (B.chartOK ρ).2.2.2.2.2.1
  hF_b := (B.chartOK ρ).2.2.2.2.2.2.1
  torusMap := t.torusMap
  torusOpenDom := t.torusOpenDom
  htor_open := t.htor_open
  htor_cd := t.htor_cd
  htor_bij := t.htor_bij
  htor_dom := t.htor_dom
  htor_inj := t.htor_inj
  htor_pw := t.htor_pw
  htor_K := t.htor_K
  seamParam := t.seamParam
  hseam_glue := t.hseam_glue
  hbase_inter_torus := t.hbase_inter_torus
  hseam_open := t.hseam_open
  preserves := (B.chartOK ρ).2.2.2.2.2.2.2

theorem P1ATorusChartPieces_piece_v5.exists_final_inwardMatch
    {Q : P1APreparedStage3Output_piece_v5 η_fill P} {k : Q.S.κ}
    {C : P1APunctureChoice_piece_v5 Q k} {δ : C.Sizes} {a : ℝ}
    (B : P1ABaseFamily_piece_v5 C δ a) (ρ : B.Thinning) (ha : a < 1 / 2)
    (t : P1ATorusChartPieces_piece_v5 C δ (B.F ρ))
    (A : Stage2BasisAttachments (P1ATorusChartPieces_piece_v5.tubing B ρ t).stage) :
    let G := A.grope.toSmoothModelHeight2Grope4D A.finiteTopCapDoublePoints
    ∃ e : Euc2 ≃ₜ Euc2,
      ContDiff ℝ ∞ (e : Euc2 → Euc2) ∧
      ContDiff ℝ ∞ (e.symm : Euc2 → Euc2) ∧
      e '' ClosedD2 = ClosedD2 ∧
      (∀ z ∈ BoundaryS1, e z = z) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 →
        (Q.toOG.outerCollar k).collarMap p = G.stage1.baseMap
          (euc2ProdToEuc4 (e ((2 : ℝ) • p.1.1.1), p.1.2.1))) ∧
      (∀ (p : outerCollarAnnulus), ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2 →
        ∀ j : Fin G.stage1.toThickened.genus,
          punctureRadius G.stage1.toThickened.genus <
            ‖e ((2 : ℝ) • p.1.1.1) - punctureCenter G.stage1.toThickened.genus j‖) :=
  (P1ATorusChartPieces_piece_v5.tubing B ρ t).exists_diskReparam_inwardMatch
    (Q.toOG.outerCollar k) (C.size_half δ) (B.closed_inward_match ρ ha)

structure P1ASeparatedBaseFamilies_piece_v5
    (Q : P1APreparedStage3Output_piece_v5 η_fill P)
    (C : ∀ k : Q.S.κ, P1APunctureChoice_piece_v5 Q k)
    (δ : ∀ k : Q.S.κ, (C k).Sizes) where
  a : Q.S.κ → ℝ
  a_room : ∀ k, Q.bandStart k < a k ∧ a k < 1 / 2
  base : ∀ k : Q.S.κ, P1ABaseFamily_piece_v5 (C k) (δ k) (a k)
  N : Q.S.κ → Set M
  N_compact : ∀ k, IsCompact (N k)
  N_separated : Pairwise (Disjoint on N)
  N_lf : LocallyFinite N
  N_clear : ∀ k, Disjoint (N k) (stage3WhitneyObstacle P Q.S.F')
  N_small : ∀ k, HasControlDiameter r (stage4LoopFillRadius_A3 η_fill) (N k)
  base_sub : ∀ k (ρ : (base k).Thinning),
    (base k).F ρ '' (handleToEuc4 '' {p : StandardHandle |
      ∀ j : Fin (C k).g, (δ k).1 j ≤ ‖(p.1 : Euc2) - (C k).u j‖}) ⊆ interior (N k)

end PieceV5Ops

/-! ## Section 4: `P1APreparedStage3Output_v5` & `SwarmCliffordModelLiftEq_v5` -/

/-- Repaired internal Stage 3 → Stage 4 `v5` prepared output: identical to
`P1APreparedStage3Output_v4` over `P1APreparedStage3Output_piece_v5` (all 6 certification
clauses preserved verbatim). -/
structure P1APreparedStage3Output_v5
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι) where
  Q : P1APreparedStage3Output_piece_v5 η_fill P
  torusPuncture_cap : ∀ k, SmoothCap4D (Q.b_Sigma k)
  torusPuncture_cap_eq : ∀ k, (torusPuncture_cap k).disc.framing = (Q.torusPuncture k).framing
  torusPuncture_inj : ∀ k, Function.Injective (Q.torusPuncture k).framing
  torusPuncture_open_disj_body : ∀ k,
    Disjoint ((Q.torusPuncture k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Q.transverseSurface k).body.thickening
  torusPuncture_seam_smooth : ∀ k,
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ (u v : Euc 2), r₀ < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v) ∈ (Q.transverse_model k).baseOpenDom ∧
        (torusPuncture_cap k).disc.extMap (euc2ProdToEuc4 (u, v)) =
          (Q.transverse_model k).baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v))
  torusPuncture_collar_clear : ∀ k l,
    Disjoint (Set.range (Q.torusPuncture k).framing) (Set.range (Q.S.outerCollar l).collarMap)
  torusPuncture_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (Set.range (Q.torusPuncture k).framing)
      ((Q.transverseSurface l).body.thickening ∪ Set.range (Q.torusPuncture l).framing)
  cap_foreign_body_clear : ∀ k l, k ≠ l → ∀ (j : PreparedCapIndex (Q.transverseSurface k)),
    Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
      (Q.transverseSurface l).body.thickening
  cap_puncture_clear : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k)),
    Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
      (Set.range (Q.torusPuncture l).framing)
  crossGeneric_v4 : Q.CrossGeneric_v4
  badCentral : Q.BadCentral
  body_foreign_whitney_clear : ∀ k l, k ≠ l →
    Disjoint (Q.transverseSurface k).body.thickening (Set.range (Q.S.whitney l).core)
  body_own_whitney_model : ∀ k,
    Set.range (Q.S.whitney k).core ∩
      ((Q.transverseSurface k).body.thickening ∪ Set.range (Q.torusPuncture k).framing) ⊆
      (Q.cornerChart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)
  clifford_model : ∀ k,
    SwarmLiftedCliffordModel (Q.cornerChart k).chart
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
  clifford_model_bSigma_map : ∀ k (p : attachingRegion),
    (clifford_model k).b_Sigma.map p = (Q.b_Sigma k).map p
  clifford_model_thickening_eq : ∀ k,
    (clifford_model k).model.toThickened.thickening = (Q.transverseSurface k).body.thickening
  clifford_model_puncture_eq : ∀ k,
    (clifford_model k).punctureCap.disc.framing = (Q.torusPuncture k).framing
  clifford_model_basisA_map : ∀ k (p : attachingRegion),
    ((clifford_model k).model.toThickened.basisA ((0 : Fin 1).cast (clifford_model k).genus_one.symm)).map p =
      (preparedCapBoundary (Q.transverseSurface k) (Sum.inl ((0 : Fin 1).cast (Q.genus_one k).symm))).map p
  clifford_model_basisB_map : ∀ k (p : attachingRegion),
    ((clifford_model k).model.toThickened.basisB ((0 : Fin 1).cast (clifford_model k).genus_one.symm)).map p =
      (preparedCapBoundary (Q.transverseSurface k) (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm))).map p
  capB_matches_model_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    preparedCapFraming (Q.transverseSurface k) (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm)) p =
      (Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
    SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j)
  capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
    (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j
  cap_transverse : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
    (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
    IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth l j').disc) x.1 y.1
  cap_inter_central : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
    (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
    (capSmooth k j).disc.core x = (capSmooth l j').disc.core y →
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2
  caps_alg_trivial_distinct_signed : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l)),
    (⟨k, j⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k)) ≠ ⟨l, j'⟩ →
    ∃ T : SignedDeltaAlgebraicallyTrivial r (stage4PieceRadius_A3 η_fill)
        (stage3WhitneyObstacle P Q.S.F')
        (preparedCapCore (Q.transverseSurface k) j)
        (preparedCapCore (Q.transverseSurface l) j'),
      (∀ p : T.points,
        (if T.sign p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1) ∧
      (∀ p : T.points,
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface l) j')
              p.1.1 (T.pairInvolution p).1.1 p.1.2 (T.pairInvolution p).1.2
              (by simpa [T.eq_coincidence] using p.2)
              (by simpa [T.eq_coincidence] using (T.pairInvolution p).2) z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))
  caps_self_trivial_signed : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
    ∃ T : SignedDiscSelfIntersectionTrivial4D r (stage4PieceRadius_A3 η_fill)
        (stage3WhitneyObstacle P Q.S.F')
        (preparedCapCore (Q.transverseSurface k) j),
      (∀ p : T.points,
        (if T.sign p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1) ∧
      (∀ p : T.points,
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface k) j)
              p.1.1 (T.pairInvolution p).1.1 p.1.2 (T.pairInvolution p).1.2
              ((Set.ext_iff.mp T.eq_offdiag_coincidence p.1).mp p.2).2
              ((Set.ext_iff.mp T.eq_offdiag_coincidence (T.pairInvolution p).1).mp
                (T.pairInvolution p).2).2 z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))

section V5LiftAndForget

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

theorem P1APreparedStage3Output_v5.crossGeneric (Qv : P1APreparedStage3Output_v5 η_fill P) :
    Qv.Q.CrossGeneric :=
  Qv.crossGeneric_v4.toCrossGeneric

/-- Forgetful projection `P1APreparedStage3Output_v4 → P1APreparedStage3Output_v5`. -/
def P1APreparedStage3Output_v4.toV5 (Qv : P1APreparedStage3Output_v4 η_fill P) :
    P1APreparedStage3Output_v5 η_fill P where
  Q := Qv.Q.toV5
  torusPuncture_cap := Qv.torusPuncture_cap
  torusPuncture_cap_eq := Qv.torusPuncture_cap_eq
  torusPuncture_inj := Qv.torusPuncture_inj
  torusPuncture_open_disj_body := Qv.torusPuncture_open_disj_body
  torusPuncture_seam_smooth := Qv.torusPuncture_seam_smooth
  torusPuncture_collar_clear := Qv.torusPuncture_collar_clear
  torusPuncture_foreign_clear := Qv.torusPuncture_foreign_clear
  cap_foreign_body_clear := Qv.cap_foreign_body_clear
  cap_puncture_clear := Qv.cap_puncture_clear
  crossGeneric_v4 := Qv.crossGeneric_v4
  badCentral := Qv.badCentral
  body_foreign_whitney_clear := Qv.body_foreign_whitney_clear
  body_own_whitney_model := Qv.body_own_whitney_model
  clifford_model := Qv.clifford_model
  clifford_model_bSigma_map := Qv.clifford_model_bSigma_map
  clifford_model_thickening_eq := Qv.clifford_model_thickening_eq
  clifford_model_puncture_eq := Qv.clifford_model_puncture_eq
  clifford_model_basisA_map := Qv.clifford_model_basisA_map
  clifford_model_basisB_map := Qv.clifford_model_basisB_map
  capB_matches_model_collar := Qv.capB_matches_model_collar
  capSmooth := Qv.capSmooth
  capSmooth_eq := Qv.capSmooth_eq
  cap_transverse := Qv.cap_transverse
  cap_inter_central := Qv.cap_inter_central
  caps_alg_trivial_distinct_signed := Qv.caps_alg_trivial_distinct_signed
  caps_self_trivial_signed := Qv.caps_self_trivial_signed

/-- Exact `v5` counterpart of `SwarmCliffordModelLiftEq`. -/
structure SwarmCliffordModelLiftEq_v5 (Qv : P1APreparedStage3Output_v5 η_fill P) where
  body_thickening_eq : ∀ k : Qv.Q.S.κ,
    (Qv.Q.transverseSurface k).body.thickening =
      (Qv.Q.cornerChart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening
  puncture_framing_eq : ∀ k : Qv.Q.S.κ,
    ∀ p : StandardHandle,
      (Qv.Q.torusPuncture k).framing p =
        (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelPuncture.framing p)
  basisA_map_eq : ∀ (k : Qv.Q.S.κ) (p : attachingRegion),
    (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p =
      (Qv.Q.cornerChart k).chart.scaledEmbed
        ((swarmModelStage.toThickened.basisA swarmModelIdx0).map p)
  basisB_map_eq : ∀ (k : Qv.Q.S.κ) (p : attachingRegion),
    (preparedCapBoundary (Qv.Q.transverseSurface k)
      (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).map p =
      (Qv.Q.cornerChart k).chart.scaledEmbed
        ((swarmModelStage.toThickened.basisB swarmModelIdx0).map p)

theorem SwarmCliffordModelLiftEq.toV5
    {Qv : P1APreparedStage3Output_v4 η_fill P} (hLift : SwarmCliffordModelLiftEq Qv) :
    SwarmCliffordModelLiftEq_v5 Qv.toV5 where
  body_thickening_eq := hLift.body_thickening_eq
  puncture_framing_eq := hLift.puncture_framing_eq
  basisA_map_eq := hLift.basisA_map_eq
  basisB_map_eq := hLift.basisB_map_eq

theorem swarmLiftCliffordModel_satisfies_liftEq_v5
    (Qv : P1APreparedStage3Output_v5 η_fill P)
    (hObsBody : ∀ k, Disjoint
      ((Qv.Q.cornerChart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hObsPunc : ∀ k, Disjoint
      ((Qv.Q.cornerChart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F'))
    (hEq : ∀ k, Qv.clifford_model k =
      swarmLiftCliffordModel (Qv.Q.cornerChart k).chart (Qv.Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Qv.Q.S.F')
        (hObsBody k) (hObsPunc k)) :
    SwarmCliffordModelLiftEq_v5 Qv where
  body_thickening_eq k := by rw [← Qv.clifford_model_thickening_eq k, hEq k]; rfl
  puncture_framing_eq k p := by
    have h1 := congrFun (congrArg DFunLike.coe (Qv.clifford_model_puncture_eq k)) p
    rw [← h1, hEq k]; rfl
  basisA_map_eq k p := by rw [← Qv.clifford_model_basisA_map k p, hEq k]; rfl
  basisB_map_eq k p := by rw [← Qv.clifford_model_basisB_map k p, hEq k]; rfl

lemma SwarmCliffordModelLiftEq_v5.obs_body_disjoint
    {Qv : P1APreparedStage3Output_v5 η_fill P} (hLift : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ) :
    Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' swarmModelStage.toThickened.thickening)
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
  rw [← hLift.body_thickening_eq k]; exact (Qv.Q.transverseSurface k).body.disjoint_K

lemma SwarmCliffordModelLiftEq_v5.obs_puncture_disjoint
    {Qv : P1APreparedStage3Output_v5 η_fill P} (hLift : SwarmCliffordModelLiftEq_v5 Qv) (k : Qv.Q.S.κ) :
    Disjoint ((Qv.Q.cornerChart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing)
      (stage3WhitneyObstacle P Qv.Q.S.F') := by
  have hrange : (Qv.Q.cornerChart k).chart.scaledEmbed '' Set.range swarmModelPuncture.framing =
      Set.range (Qv.Q.torusPuncture k).framing := by
    ext y; simp only [Set.mem_image, Set.mem_range]
    exact ⟨fun ⟨_, ⟨p, hp⟩, hy⟩ => ⟨p, by rw [hLift.puncture_framing_eq k p, hp, hy]⟩,
      fun ⟨p, hp⟩ => ⟨swarmModelPuncture.framing p, ⟨p, rfl⟩, (hLift.puncture_framing_eq k p).symm.trans hp⟩⟩
  rw [hrange]; exact (Qv.Q.torusPuncture k).disjoint_K

end V5LiftAndForget

end Poincare4DModern.Core
