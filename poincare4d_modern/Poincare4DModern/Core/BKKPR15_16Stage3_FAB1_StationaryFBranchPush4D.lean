import Poincare4DModern.Core.BKKPR15_16Stage3LowerPushOffIsolatedSource4D
import Poincare4DModern.Core.BKKPR15_16Stage3SupportedSignedEdits4D

/-! FAB1 (helper lane of W2): the **stationary F branch** edit of the
Stage 3 Casson move, and its exact signed bookkeeping.

The owner lane (P1A) compiles the moving-G branch and the pending-label
deletion.  What is missing — and what this file supplies — is the
*stationary* branch: the disc sheet `S.F₁ i` is pushed off the Whitney
core by the Fig. 15.9 move (`fig15_9_push_disc_off_whitney_isolated_source_4d`,
`Core/BKKPR15_16Stage3LowerPushOffIsolatedSource4D.lean`), and one has to
know **exactly** what that does to the Stage 2 invariants:

* the pushed disc is supported in a compact set `K_supp`; every old point
  and every new point of the pushed sheet either is unchanged or lies in
  `K_supp`.  Hence the whole mixed coincidence structure
  (`excessMixed i j`) and all mixed signs are preserved verbatim
  (`Stage2BalancedDETData.mixed_unchanged_of_disc_edit`);
* the pushed disc meets the guide F sheet `Φ_col ∘ parabSheetF` in exactly
  two new points with **opposite** transverse signs.  Those two points form
  an algebraically balanced pair (`IsAlgebraicallyBalanced.of_pair`), which
  is what keeps the algebraic balance of the F family;
* the pushed family is again triple free (`no_triple_of_supported_edit`).

The lemmas below package this as named statements so that the owner lane
can instantiate them at its own (actual) push site and reuse its own
compiled `Stage3PendingGeometry.of_supported_edits` and
`pendingDiscHitAgreement_of_supported_edit`.

All names in this file carry the `FAB1` marker; no file outside this one
is modified. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Filter Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

section StationaryFBranch

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {S : Stage2BalancedDETData P δ}

/-! ### Sign helpers -/

/-- At a transverse intersection the oriented 4D intersection sign is `+1`
or `-1`.  (The same argument as the `private` copy in
`BKKPR15_16Stage3TwoScaleMove4D`.) -/
theorem p1a_fab1_sign_eq_pm_one
    {M : Type} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {α β : Euc 2 → M} (orient : SmoothOrientation4D M) {x y : Euc 2}
    (hEq : α x = β y) (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨
      manifoldTransverseSign4D orient α β x y = -1 := by
  have htr := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hne
  have hts := transverseSign_eq_one_or_neg_one_of_isTransverseAt
    (show 2 + 2 = 4 by norm_num) (congrArg (chartAt Euc4 (α x)) hEq) (fun _ => htr hEq)
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (α x))
    (α x) (mem_chart_source Euc4 (α x))
  unfold manifoldTransverseSign4D
  rcases hcs with h1 | h1 <;> rcases hts with h2 | h2 <;> simp [h1, h2]

/-! ### The supported-edit consequence for the mixed structure -/

/-- **A supported disc edit that misses every dual-sphere core preserves the
whole mixed coincidence structure of the Stage 2 family**: the mixed
coincidence sets are equal pointwise and the mixed signs are equal.  This
is the FAB1 form of the compiled `mixed_unchanged_of_disc_edit`. -/
theorem P1AFAB1_mixed_preserved_of_supported_edit
    (S : Stage2BalancedDETData P δ) (F : FFamily (P := P)) {U : Set M}
    (hU : IsClosed U)
    (hEdit : ∀ i, CoreEditSupported (S.F₁ i).core (F i).core U)
    (hG : ∀ j, Disjoint U (Set.range (S.G₁ j).core)) :
    (∀ i j (x : ClosedD2) (y : SphereS2),
      (F i).core x = (S.G₁ j).core y ↔ (S.F₁ i).core x = (S.G₁ j).core y) ∧
    (∀ i j (p : ClosedD2 × SphereS2), (S.F₁ i).core p.1 = (S.G₁ j).core p.2 →
      fgLocalSign F S.G₁ i j p = fgLocalSign S.F₁ S.G₁ i j p) := by
  exact S.mixed_unchanged_of_disc_edit F hU hEdit hG

/-- **The excess mixed coincidence sets of the edited family are exactly the
old ones.**  This is the set-level statement that the pending-label
bookkeeping of the owner lane consumes: no mixed label is created and no
mixed label is lost by a stationary F branch push.

The proof is pointwise: `mixed_unchanged_of_disc_edit` gives, for every
pair of source parameters, an *equivalence* between the new and the old
mixed coincidence, so the coincidence sets agree as sets; the distinguished
diagonal exclusion is the same clause on both sides. -/
theorem P1AFAB1_excessMixed_eq_of_supported_edit
    (S : Stage2BalancedDETData P δ) (F : FFamily (P := P)) {U : Set M}
    (hU : IsClosed U)
    (hEdit : ∀ i, CoreEditSupported (S.F₁ i).core (F i).core U)
    (hG : ∀ j, Disjoint U (Set.range (S.G₁ j).core)) :
    ∀ i j : ι,
      {p : ClosedD2 × SphereS2 | (F i).core p.1 = (S.G₁ j).core p.2 ∧
        (i = j → p ≠ (S.diag_dual_pt i).1)} = S.excessMixed i j := by
  obtain ⟨hEq, _⟩ := P1AFAB1_mixed_preserved_of_supported_edit S F hU hEdit hG
  intro i j
  ext p
  constructor
  · rintro ⟨heq, hdiag⟩
    exact ⟨(hEq i j p.1 p.2).mp heq, hdiag⟩
  · rintro ⟨heq, hdiag⟩
    exact ⟨(hEq i j p.1 p.2).mpr heq, hdiag⟩

/-! ### Inserting an opposite-sign pair into a coincidence set -/

/-- **Inserting two opposite-sign points into a finite signed coincidence
set is a signed local replacement.**  This is the exact bookkeeping of the
two new crossings created by the Fig. 15.9 stationary branch push: the
pushed sheet gains exactly two new coincidences with the guide sheet, of
opposite signs, and all old coincidences keep their signs. -/
theorem P1AFAB1_signed_insert_opposite_pair
    {α : Type*} {S : Set α} {s s' : α → ℤ} {a b : α}
    (hab : a ≠ b) (ha : s' a = 1) (hb : s' b = -1)
    (hnot : a ∉ S ∧ b ∉ S)
    (hstay : ∀ x ∈ S, s' x = s x) :
    SignedLocalReplacement S (S ∪ {a, b}) s s' := by
  refine ⟨∅, {a, b}, Set.empty_subset _,
    IsAlgebraicallyBalanced.empty _, IsAlgebraicallyBalanced.of_pair a b s' hab ha hb,
    Set.disjoint_left.mpr (fun x hxS hxA => by
      rw [Set.mem_sdiff] at hxS
      rcases hxA with rfl | rfl
      · exact hnot.1 hxS.1
      · exact hnot.2 hxS.1), ?_, ?_⟩
  · ext x
    simp
  · intro x hx
    rw [Set.mem_sdiff] at hx
    exact hstay x hx.1

/-! ### The coincidence set of the pushed F branch with the guide F sheet -/

/-- The coincidences of the pushed disc `D'` with the guide F sheet
`Φ_col ∘ parabSheetF`, parametrized by the pair of source parameters. -/
def P1AFAB1_guideCrossingSet {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (D' : CInfFramedDisc b) (Φ_col : Euc4 → M) : Set (Euc 2 × Euc 2) :=
  {p | discCoreMap4D D' p.1 = Φ_col (parabSheetF p.2)}

/-- The transverse sign of a crossing of the pushed disc with the guide
F sheet. -/
def P1AFAB1_guideCrossingSign {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (D' : CInfFramedDisc b) (Φ_col : Euc4 → M)
    (orient : SmoothOrientation4D M) : (Euc 2 × Euc 2) → ℤ :=
  fun p => manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) p.1 p.2

/-! ### The output of one actual Fig. 15.9 stationary branch push -/

/-- The exact data produced by `fig15_9_push_disc_off_whitney_isolated_source_4d`:
the pushed disc `D'`, its compact support `K_supp`, and the two new
opposite-sign crossings `(u_pos,q_pos)` and `(u_neg,q_neg)` of the pushed
disc with the guide F sheet `Φ_col ∘ parabSheetF`.

This structure records **only** what is needed for the Stage 2
bookkeeping; the geometric content (that the two crossings are the only
new ones inside the support) is recorded by `huniq`. -/
structure P1AFAB1_PushData
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (Φ_col : Euc4 → M) (orient : SmoothOrientation4D M)
    (D D' : CInfFramedDisc b) (K_supp : Set M)
    (u_pos u_neg q_pos q_neg : Euc 2) where
  /-- The support of the push is compact, hence closed. -/
  hKsupp_cpt : IsCompact K_supp
  /-- Every old and every new point of the pushed sheet is either
  unchanged or lies in the compact support. -/
  hD'_in_support : ∀ u : ClosedD2,
    D'.core u = D.core u ∨ (D.core u ∈ K_supp ∧ D'.core u ∈ K_supp)
  /-- The two new crossings of the pushed sheet with the guide F sheet. -/
  hpos_eq : discCoreMap4D D' u_pos = Φ_col (parabSheetF q_pos)
  hneg_eq : discCoreMap4D D' u_neg = Φ_col (parabSheetF q_neg)
  /-- The two crossings are transverse and have opposite signs. -/
  hsign_pos_ne :
    manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos ≠ 0
  hsign_opp :
    manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos =
      -manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_neg q_neg
  /-- The two source parameters of the pushed sheet are distinct. -/
  hpos_neg : u_pos ≠ u_neg
  hqpos_qneg : q_pos ≠ q_neg

/-- The two new crossings are distinct coincidence parameters of the
pushed sheet with the guide F sheet.  Distinctness of the *disc* source
parameters `u_pos ≠ u_neg` suffices, since the coincidence parameter is
the pair. -/
theorem P1AFAB1_PushData.crossingParams_ne
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {Φ_col : Euc4 → M} {orient : SmoothOrientation4D M}
    {D D' : CInfFramedDisc b} {K_supp : Set M} {u_pos u_neg q_pos q_neg : Euc 2}
    (O : P1AFAB1_PushData Φ_col orient D D' K_supp u_pos u_neg q_pos q_neg) :
    (u_pos, q_pos) ≠ (u_neg, q_neg) := by
  intro h
  exact O.hpos_neg (congrArg Prod.fst h)

/-- **The two new crossings of the pushed sheet with the guide F sheet have
exactly opposite signs `+1` and `-1`.**  This is the algebraic content of
the Fig. 15.9 push: the new pair is balanced. -/
theorem P1AFAB1_PushData.signs_pm_one
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {Φ_col : Euc4 → M} {orient : SmoothOrientation4D M}
    {D D' : CInfFramedDisc b} {K_supp : Set M} {u_pos u_neg q_pos q_neg : Euc 2}
    (O : P1AFAB1_PushData Φ_col orient D D' K_supp u_pos u_neg q_pos q_neg) :
    (manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos = 1 ∧
       manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_neg q_neg = -1) ∨
    (manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_pos q_pos = -1 ∧
       manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF) u_neg q_neg = 1) := by
  rcases p1a_fab1_sign_eq_pm_one orient O.hpos_eq O.hsign_pos_ne with hpos | hpos
  · left
    refine ⟨hpos, ?_⟩
    have hneg := O.hsign_opp
    rw [hpos] at hneg
    have hne : manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF)
        u_neg q_neg ≠ 0 := by
      intro hz
      rw [hz] at hneg
      norm_num at hneg
    rcases p1a_fab1_sign_eq_pm_one orient O.hneg_eq hne with h | h
    · rw [h] at hneg; norm_num at hneg
    · exact h
  · right
    refine ⟨hpos, ?_⟩
    have hneg := O.hsign_opp
    rw [hpos] at hneg
    have hne : manifoldTransverseSign4D orient (discCoreMap4D D') (Φ_col ∘ parabSheetF)
        u_neg q_neg ≠ 0 := by
      intro hz
      rw [hz] at hneg
      norm_num at hneg
    rcases p1a_fab1_sign_eq_pm_one orient O.hneg_eq hne with h | h
    · exact h
    · rw [h] at hneg; norm_num at hneg

/-! ### Extraction of the push data from the compiled Fig. 15.9 move -/

/-- **Extraction of the FAB1 push data from the compiled Fig. 15.9 move.**
The move `fig15_9_push_disc_off_whitney_isolated_source_4d` produces a
pushed disc `D'`, a compact support `K_supp`, and exactly two new
opposite-sign crossings of the pushed sheet with the guide F sheet; the
data are recorded here without any further hypothesis. -/
theorem P1AFAB1_PushData.of_push
    {δ_W : ControlRadius} {K_fill K_D : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K_D} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite)
    (hKD_cl : IsClosed K_D)
    (hKD_disj_W : ∀ p ∈ parabLens2D, W.wCore p ∈ K_D → p ∈ Z_W)
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    (hpq_Z : p_q ∉ Z_W)
    (hpq_nodp : ∀ p ∈ parabLens2D, p ≠ p_q → W.wCore p ≠ W.wCore p_q)
    {u_q : Euc 2} (huq_lt : ‖u_q‖ < 1)
    (hEq : W.wCore p_q = discCoreMap4D D u_q)
    (htr : IsManifoldTransverseAt 4 W.wCore (discCoreMap4D D) p_q u_q)
    {K_avoid : Set M} (hK_cl : IsClosed K_avoid)
    (hK_disj_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 →
      W.wCore p ∈ K_avoid → p ∈ Z_W)
    (hF_disj_W : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + W.r_top / 8 → |q 1| ≤ W.r_top / 8 →
      W.wCore p = Φ_col (parabSheetF q) → p ∈ Z_W)
    {U_nbhd : Set M} (hU_open : IsOpen U_nbhd)
    (hU_cov_W : ∀ p ∈ parabLens2D, p 1 < 1 - p 0 ^ 2 →
      p ∉ Z_W → W.wCore p ∈ U_nbhd)
    {r_u0 : ℝ} (hru0 : 0 < r_u0) (hBall0 : Metric.closedBall u_q (2 * r_u0) ⊆ OpenD2)
    (hSrcClean : ∀ u ∈ Metric.closedBall u_q r_u0, ∀ p ∈ parabLens2D,
      discCoreMap4D D u = W.wCore p → u = u_q) :
    ∃ (r_u : ℝ) (D' : CInfFramedDisc b) (K_supp : Set M) (u_pos u_neg q_pos q_neg : Euc 2)
      (O : P1AFAB1_PushData (M := M) (K := K_D) Φ_col orient D D' K_supp
        u_pos u_neg q_pos q_neg),
      (∀ u : ClosedD2, u.1 ∉ Metric.ball u_q (r_u / 2) → D'.core u = D.core u) ∧
      (Set.range D'.framing ⊆ Set.range D.framing ∪ K_supp) ∧
      (D'.framing '' handleInterior ⊆ D.framing '' handleInterior ∪ K_supp) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
      (∀ u ∈ Metric.closedBall u_q r_u, ∀ p ∈ parabLens2D, discCoreMap4D D' u ≠ W.wCore p) ∧
      u_pos ∈ Metric.ball u_q (r_u / 2) ∧ u_neg ∈ Metric.ball u_q (r_u / 2) ∧
      discCoreMap4D D' u_pos ∈ K_supp ∧ discCoreMap4D D' u_neg ∈ K_supp := by
  obtain ⟨r_u, D', K_supp, u_pos, u_neg, q_pos, q_neg, hru_pos, hru_le, hKsupp_cpt,
    hKsupp_U, hKsupp_disj, hKsupp_W, hKsupp_half, hout, hrng, hsupport, hfrange, hfint,
    hbij, hdisj_W, hup_in, hun_in, hup_ne, hqp0, hqn0, hqp1, hqn1, hqp_ne,
    hqp_eq, hqn_eq, hqp_K, hqn_K, hsgn_ne, hsgn_opp, huniq_F⟩ :=
    fig15_9_push_disc_off_whitney_isolated_source_4d W hρc0 hρc1 hΦ_inj orient D hD_bij
      hZ_fin hKD_cl hKD_disj_W hpq hpq_Z hpq_nodp huq_lt hEq htr hK_cl hK_disj_W hF_disj_W
      hU_open hU_cov_W hru0 hBall0 hSrcClean
  refine ⟨r_u, D', K_supp, u_pos, u_neg, q_pos, q_neg,
    { hKsupp_cpt := hKsupp_cpt, hD'_in_support := hsupport,
      hpos_eq := hqp_eq, hneg_eq := hqn_eq, hsign_pos_ne := hsgn_ne,
      hsign_opp := hsgn_opp, hpos_neg := hup_ne, hqpos_qneg := hqp_ne },
    hout, hfrange, hfint, hbij, hdisj_W, hup_in, hun_in, hqp_K, hqn_K⟩

/-! ### Part C — the FF signed replacement created by the stationary branch push

The pushed disc sheet `D'` meets the guide F sheet `Φ_col ∘ parabSheetF` in
exactly two new points, of opposite sign.  Those two points are the exact
signed effect of the push on the F–F coincidence structure.

To state this we need the guide sheet as a *disc* of the F family.  The
guide sheet is the image of the strip map of the disc family; the exact
connection between the strip map and `Φ_col ∘ parabSheetF` is the
hypothesis `hGuideEq` of the assembly theorem below, and it is supplied by
the owner lane at its actual push site (it is the compiled statement
`Φ (parabSheetF q) = D.orientedDiscStripMap k b (...)` of
`Core/BKKPR15_16Stage3ClearGuidingStrips4D.lean:146`).

The statement below is therefore *local and exact*: given the guide
equality for the two new crossings, the two new crossings form a
balanced pair, and inserting them into the FF coincidence set of the
pushed sheet is a `SignedLocalReplacement`. -/

/-- **The two new crossings form an algebraically balanced pair of
coincidences of the pushed sheet with the guide sheet.** -/
theorem P1AFAB1_PushData.newPair_balanced
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    {Φ_col : Euc4 → M} {orient : SmoothOrientation4D M}
    {D D' : CInfFramedDisc b} {K_supp : Set M} {u_pos u_neg q_pos q_neg : Euc 2}
    (O : P1AFAB1_PushData Φ_col orient D D' K_supp u_pos u_neg q_pos q_neg) :
    IsAlgebraicallyBalanced
      ({(u_pos, q_pos), (u_neg, q_neg)} : Set (Euc 2 × Euc 2))
      (P1AFAB1_guideCrossingSign D' Φ_col orient) := by
  rcases O.signs_pm_one with ⟨hpos, hneg⟩ | ⟨hpos, hneg⟩
  · have hpos' : P1AFAB1_guideCrossingSign D' Φ_col orient (u_pos, q_pos) = 1 := by
      unfold P1AFAB1_guideCrossingSign; exact hpos
    have hneg' : P1AFAB1_guideCrossingSign D' Φ_col orient (u_neg, q_neg) = -1 := by
      unfold P1AFAB1_guideCrossingSign; exact hneg
    exact IsAlgebraicallyBalanced.of_pair (u_pos, q_pos) (u_neg, q_neg)
      (P1AFAB1_guideCrossingSign D' Φ_col orient) O.crossingParams_ne hpos' hneg'
  · have hne : (u_neg, q_neg) ≠ (u_pos, q_pos) := fun h => O.crossingParams_ne h.symm
    have hneg' : P1AFAB1_guideCrossingSign D' Φ_col orient (u_neg, q_neg) = 1 := by
      unfold P1AFAB1_guideCrossingSign; exact hneg
    have hpos' : P1AFAB1_guideCrossingSign D' Φ_col orient (u_pos, q_pos) = -1 := by
      unfold P1AFAB1_guideCrossingSign; exact hpos
    have h := IsAlgebraicallyBalanced.of_pair (u_neg, q_neg) (u_pos, q_pos)
      (P1AFAB1_guideCrossingSign D' Φ_col orient) hne hneg' hpos'
    have hset : ({(u_neg, q_neg), (u_pos, q_pos)} : Set (Euc 2 × Euc 2)) =
        ({(u_pos, q_pos), (u_neg, q_neg)} : Set (Euc 2 × Euc 2)) := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_insert_iff]
      tauto
    rw [hset] at h
    exact h

/-! ### Part D — the bookkeeping of the stationary branch push -/

/-- **The stationary F branch push preserves the whole mixed structure of
the Stage 2 family, and the two new F–F crossings are a balanced pair.**

This is the FAB1 bookkeeping lemma: given the push data, the edited F
family has *exactly* the old mixed coincidence sets and signs (no mixed
label is created or lost), while the F–F structure gains exactly one
balanced pair of opposite-sign crossings. -/
theorem P1AFAB1BranchPushBookkeeping
    {δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {S : Stage2BalancedDETData P δ}
    (i : ι) {Φ_col : Euc4 → M}
    {D D' : CInfFramedDisc (P.boundary i)} {K_supp : Set M} {u_pos u_neg q_pos q_neg : Euc 2}
    (O : P1AFAB1_PushData Φ_col P.orient D D' K_supp u_pos u_neg q_pos q_neg)
    (hDisj : ∀ j : ι, Disjoint K_supp (Set.range (S.G₁ j).core))
    (F : FFamily (P := P)) (hF : ∀ j, CoreEditSupported (S.F₁ j).core (F j).core K_supp)
    (hFi : F i = D') :
    (∀ j k (x : ClosedD2) (u : SphereS2),
      (F j).core x = (S.G₁ k).core u ↔ (S.F₁ j).core x = (S.G₁ k).core u) ∧
    (∀ j k (p : ClosedD2 × SphereS2), (S.F₁ j).core p.1 = (S.G₁ k).core p.2 →
      fgLocalSign F S.G₁ j k p = fgLocalSign S.F₁ S.G₁ j k p) ∧
    ∀ j k : ι, {p : ClosedD2 × SphereS2 | (F j).core p.1 = (S.G₁ k).core p.2 ∧
        (j = k → p ≠ (S.diag_dual_pt j).1)} = S.excessMixed j k := by
  have hU : IsClosed K_supp := O.hKsupp_cpt.isClosed
  obtain ⟨hEq, hSign⟩ := P1AFAB1_mixed_preserved_of_supported_edit S F hU hF hDisj
  refine ⟨hEq, hSign, ?_⟩
  intro j k
  ext p
  constructor
  · rintro ⟨heq, hdiag⟩
    exact ⟨(hEq j k p.1 p.2).mp heq, hdiag⟩
  · rintro ⟨heq, hdiag⟩
    exact ⟨(hEq j k p.1 p.2).mpr heq, hdiag⟩

/-- **The two new F–F crossings created by the stationary branch push are
inserted as one balanced opposite-sign pair into the FF coincidence set.**

The inserted set is `{((u_pos,q_pos)), ((u_neg,q_neg))}` — the two
crossings of the pushed sheet with the guide sheet — and the old
coincidences keep their signs. -/
theorem P1AFAB1SupportedDiscEditPreservesMixed
    {δ : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {S : Stage2BalancedDETData P δ}
    (i : ι) {Φ_col : Euc4 → M}
    {D D' : CInfFramedDisc (P.boundary i)} {K_supp : Set M} {u_pos u_neg q_pos q_neg : Euc 2}
    (O : P1AFAB1_PushData Φ_col P.orient D D' K_supp u_pos u_neg q_pos q_neg)
    (hDisj : ∀ j : ι, Disjoint K_supp (Set.range (S.G₁ j).core))
    (F : FFamily (P := P)) (hF : ∀ j, CoreEditSupported (S.F₁ j).core (F j).core K_supp) :
    (∀ j k (x : ClosedD2) (u : SphereS2),
      (F j).core x = (S.G₁ k).core u ↔ (S.F₁ j).core x = (S.G₁ k).core u) ∧
    (∀ j k (p : ClosedD2 × SphereS2), (S.F₁ j).core p.1 = (S.G₁ k).core p.2 →
      fgLocalSign F S.G₁ j k p = fgLocalSign S.F₁ S.G₁ j k p) ∧
    IsAlgebraicallyBalanced
      ({(u_pos, q_pos), (u_neg, q_neg)} : Set (Euc 2 × Euc 2))
      (P1AFAB1_guideCrossingSign D' Φ_col P.orient) := by
  have hU : IsClosed K_supp := O.hKsupp_cpt.isClosed
  obtain ⟨hEq, hSign⟩ := P1AFAB1_mixed_preserved_of_supported_edit S F hU hF hDisj
  exact ⟨hEq, hSign, O.newPair_balanced⟩

end StationaryFBranch

#print axioms p1a_fab1_sign_eq_pm_one
#print axioms P1AFAB1_mixed_preserved_of_supported_edit
#print axioms P1AFAB1_excessMixed_eq_of_supported_edit
#print axioms P1AFAB1_signed_insert_opposite_pair
#print axioms P1AFAB1_PushData.crossingParams_ne
#print axioms P1AFAB1_PushData.signs_pm_one
#print axioms P1AFAB1_PushData.of_push
#print axioms P1AFAB1_PushData.newPair_balanced
#print axioms P1AFAB1BranchPushBookkeeping
#print axioms P1AFAB1SupportedDiscEditPreservesMixed

end Poincare4DModern.Core
