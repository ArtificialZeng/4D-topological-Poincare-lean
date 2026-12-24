import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A8_LocalStageAttach4D
import Submission.P4D.Poincare4DModern.Core.OAIV3BalancedCapSeparation4D
import Submission.P4D.Poincare4DModern.Core.OAIGeometricMeridianFilling4D
import Submission.P4D.Poincare4DModern.Core.OAITowerWhitneyBridge4D
import Submission.P4D.Poincare4DModern.Core.OAIFixedProductCollar4D
import Submission.P4D.OAI.DifferentialTopology.Handles.TowerCollars
import Submission.P4D.OAI.DifferentialTopology.Handles.ExtendFamily
import Submission.P4D.OAI.DifferentialTopology.Handles.Meridians
import Submission.P4D.OAI.DifferentialTopology.Handles.PuncturedSquares

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# W2-A8 Continuation 1 — Module 2: 3-Level Collared OAI Tower Chart & Dual-Sphere Meridian

Assembles a complete 3-level `[.uncapped, .uncapped, .partiallyCapped]` admissible `CollaredTower`
in ONE smooth open embedding `Φ : W ⊆ complexTwoSpace ↪ M` from:
1. A9's 2-level `.uncapped` body-stage realization equipped with disjoint local framed outlet
   disks (`OAIBodyStagesWithOutletDisks_A8`, matching A9's announced `OAIBodyStagesRealization_A9`),
2. P1B's balanced separated first-layer caps (`V3BalancedCoreCaps Q`), and
3. A8's `kinkyDisc_oai_stage_in_outletDisk_open_A8`.

Also proves:
- `annularCollar_A8`: explicit exterior OAI `Collar W` on `{(z, 0) | 1 ≤ ‖z‖ < R}` for any open
  `W ⊆ complexTwoSpace` disjoint from the outer rim `{(z, 0) | ‖z‖ = R}`.
- `exists_separated_open_nbhds_of_closure_disjoint_A8`: finite `Metric.infDist` separation of open
  interiors whose closures may touch on a common closed skeleton `B` (handles Stage-2 `.first`/`.second`
  outlets touching at `(1, 1)` on a torus!).
- `hasTrivialMeridian_of_dualSphere_and_rootPath_A8`: derives `HasTrivialMeridian V W_supp x_col`
  on the exterior collar from a single transverse dual sphere `s : C(SphereS2, complexTwoSpace)`
  meeting `W_supp` once at a regular root point `x_hit` connected to `x_col` along the regular sheet
  locus (using `TransverseSquare.trivialMeridian`, `exists_puncturedSphere_meridianFill`, and
  `HasTrivialMeridian.propagate_connected`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology
open OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold

/-! ## Section 1: Standard framed circle, annular exterior collar, and metric separation -/

section StandardCollarAndSeparation

/-- The standard framed attaching circle `id : ℂ × ℂ → ℂ × ℂ`. -/
def standardFramedCircle_A8 : FramedCircle where
  chart := id
  diffeoOn := (IsDiffeomorphism.identity complexTwoSpace).diffeoOn attachingCircle
  nullFrameLoop := by
    obtain ⟨_, s, hs, _, _⟩ := OAIBridge.exists_multiKink_towerStage_balanced_nonvacuous
    exact s.surface.attachingBoundary.nullFrameLoop.congrNear hs

lemma standardFramedCircle_A8_support :
    standardFramedCircle_A8.support = attachingCircle := by
  change id '' attachingCircle = attachingCircle
  exact image_id _

/-- The open-ended annular collar sheet `{(z, 0) | 1 ≤ ‖z‖ < R}`. -/
def annularCollarSet_A8 (R : ℝ) : Set complexTwoSpace :=
  {p : complexTwoSpace | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ < R ∧ p.2 = 0}

/-- The closed compact annular collar `{(z, 0) | 1 ≤ ‖z‖ ≤ R}`. -/
def closedAnnularCollarSet_A8 (R : ℝ) : Set complexTwoSpace :=
  {p : complexTwoSpace | 1 ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ R ∧ p.2 = 0}

/-- The outer rim circle `{(z, 0) | ‖z‖ = R}` removed to make `annularCollarSet_A8 R` closed in `W`. -/
def annularCollarRim_A8 (R : ℝ) : Set complexTwoSpace :=
  {p : complexTwoSpace | ‖p.1‖ = R ∧ p.2 = 0}

lemma isCompact_closedAnnularCollarSet_A8 (R : ℝ) : IsCompact (closedAnnularCollarSet_A8 R) := by
  have hsub : closedAnnularCollarSet_A8 R ⊆ closedBall (0 : ℂ) R ×ˢ ({(0 : ℂ)} : Set ℂ) := by
    rintro ⟨z, w⟩ ⟨_, hle, hw⟩
    exact ⟨mem_closedBall_zero_iff.mpr hle, hw⟩
  have hcl : IsClosed (closedAnnularCollarSet_A8 R) :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
      ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
        (isClosed_eq continuous_snd continuous_const))
  exact ((isCompact_closedBall (0 : ℂ) R).prod isCompact_singleton).of_isClosed_subset hcl hsub

lemma isClosed_annularCollarRim_A8 (R : ℝ) : IsClosed (annularCollarRim_A8 R) :=
  (isClosed_eq (continuous_norm.comp continuous_fst) continuous_const).inter
    (isClosed_eq continuous_snd continuous_const)

lemma annularCollarSet_A8_sdiff_attaching (R : ℝ) :
    annularCollarSet_A8 R \ attachingCircle =
      {p : complexTwoSpace | 1 < ‖p.1‖ ∧ ‖p.1‖ < R ∧ p.2 = 0} := by
  ext ⟨z, w⟩
  simp only [annularCollarSet_A8, Set.mem_sdiff, Set.mem_ofPred_eq, attachingCircle_iff]
  constructor
  · rintro ⟨⟨h1, hR, hw⟩, hna⟩
    refine ⟨lt_of_le_of_ne h1 (fun heq => hna ⟨heq.symm, hw⟩), hR, hw⟩
  · rintro ⟨h1, hR, hw⟩
    exact ⟨⟨h1.le, hR, hw⟩, fun h => h1.ne' h.1⟩

/-- Explicit OAI exterior `Collar W` on `annularCollarSet_A8 R` whenever `W` is open, contains
`annularCollarSet_A8 R`, and avoids the outer rim `annularCollarRim_A8 R`. -/
def annularCollar_A8 {W : Set complexTwoSpace} {R : ℝ} (hR : 1 < R)
    (hW_open : IsOpen W)
    (h_sub : annularCollarSet_A8 R ⊆ W)
    (h_rim : Disjoint W (annularCollarRim_A8 R)) : Collar W where
  boundary := standardFramedCircle_A8
  support := annularCollarSet_A8 R
  containsBoundary := by
    rw [standardFramedCircle_A8_support]
    rintro ⟨z, w⟩ hp
    rw [attachingCircle_iff] at hp
    exact ⟨hp.1.ge, hp.1.symm ▸ hR, hp.2⟩
  subset := h_sub
  openComplement := by
    have heq : W \ annularCollarSet_A8 R = W \ closedAnnularCollarSet_A8 R := by
      ext ⟨z, w⟩
      simp only [Set.mem_sdiff, annularCollarSet_A8, closedAnnularCollarSet_A8, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hW, hnot⟩
        refine ⟨hW, fun ⟨h1, hle, hw⟩ => ?_⟩
        rcases hle.eq_or_lt with heqR | hltR
        · exact disjoint_left.mp h_rim hW ⟨heqR, hw⟩
        · exact hnot ⟨h1, hltR, hw⟩
      · rintro ⟨hW, hnot⟩
        exact ⟨hW, fun ⟨h1, hlt, hw⟩ => hnot ⟨h1, hlt.le, hw⟩⟩
    rw [heq]
    exact hW_open.sdiff (isCompact_closedAnnularCollarSet_A8 R).isClosed
  boundaryModel := by
    intro x hx
    have hx_att := (attachingCircle_iff.mp hx)
    have hop : IsOpen {p : complexTwoSpace | ‖p.1‖ < R} :=
      isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
    have hx_mem : x ∈ {p : complexTwoSpace | ‖p.1‖ < R} := by
      change ‖x.1‖ < R; linarith [hx_att.1]
    filter_upwards [hop.mem_nhds hx_mem] with y hy
    change y ∈ annularCollarSet_A8 R ↔ y ∈ zeroSlice {z : ℂ | 1 ≤ ‖z‖}
    simp only [annularCollarSet_A8, zeroSlice, mem_prod, Set.mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hy, h2⟩⟩
  regularInterior := by
    intro x hx
    rw [standardFramedCircle_A8_support, annularCollarSet_A8_sdiff_attaching] at hx
    refine ⟨id, x, rfl, (IsDiffeomorphism.identity complexTwoSpace).localDiffeoAt x, hx.2.2, ?_⟩
    have hop : IsOpen {p : complexTwoSpace | 1 < ‖p.1‖ ∧ ‖p.1‖ < R} :=
      (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
        (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const)
    filter_upwards [hop.mem_nhds ⟨hx.1, hx.2.1⟩] with y hy
    change y ∈ annularCollarSet_A8 R ↔ y.2 = 0
    simp only [annularCollarSet_A8, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2.2, fun h2 => ⟨hy.1.le, hy.2, h2⟩⟩
  connected := by
    rw [standardFramedCircle_A8_support, annularCollarSet_A8_sdiff_attaching]
    let φ : ℝ × ℝ → complexTwoSpace := fun p => ((p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I), 0)
    have hφ_cont : Continuous φ := by
      refine Continuous.prodMk ?_ continuous_const
      exact (Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
    have h_img : φ '' (Ioo 1 R ×ˢ (univ : Set ℝ)) =
        {p : complexTwoSpace | 1 < ‖p.1‖ ∧ ‖p.1‖ < R ∧ p.2 = 0} := by
      ext ⟨z, w⟩
      constructor
      · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hrR⟩, _⟩, hEq⟩
        have hEq1 : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := congrArg Prod.fst hEq
        have hEq2 : (0 : ℂ) = w := congrArg Prod.snd hEq
        have hnorm : ‖z‖ = r := by
          rw [← hEq1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Complex.norm_exp_ofReal_mul_I, mul_one]
        exact ⟨hnorm.symm ▸ hr1, hnorm.symm ▸ hrR, hEq2.symm⟩
      · rintro ⟨hz1, hzR, hw⟩
        subst hw
        refine ⟨(‖z‖, Complex.arg z), ⟨⟨hz1, hzR⟩, trivial⟩, ?_⟩
        exact Prod.ext (Complex.norm_mul_exp_arg_mul_I z) rfl
    rw [← h_img]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image φ hφ_cont.continuousOn

/-- **Finite `Metric.infDist` separation for open interiors whose closures may touch on a common
closed set `B`** (e.g., Stage-2 `.first`/`.second` outlet disks touching at `(1, 1)` on a torus,
or cap open interiors touching at their attaching circles on `bodyCarrier`). -/
theorem exists_separated_open_nbhds_of_closure_disjoint_A8
    {X : Type} [MetricSpace X] {T : Type} [Finite T]
    {B : Set X} (hB_closed : IsClosed B)
    (A : T → Set X)
    (hAB : ∀ t, Disjoint (A t) B)
    (hAA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A t₁)) (A t₂)) :
    ∃ U : T → Set X,
      (∀ t, IsOpen (U t)) ∧
      (∀ t, A t ⊆ U t) ∧
      (∀ t, Disjoint (U t) B) ∧
      Pairwise (fun t₁ t₂ => Disjoint (U t₁) (U t₂)) := by
  classical
  let U_B : T → Set X := fun t =>
    if B.Nonempty then {x : X | Metric.infDist x (A t) < Metric.infDist x B} else univ
  let U_pair : T → T → Set X := fun t t' =>
    if t' ≠ t ∧ (A t').Nonempty then {x : X | Metric.infDist x (A t) < Metric.infDist x (A t')} else univ
  let U : T → Set X := fun t =>
    if (A t).Nonempty then U_B t ∩ ⋂ t' : T, U_pair t t' else ∅
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [U]
    split_ifs with hne
    · have hUB : IsOpen (U_B t) := by
        dsimp only [U_B]
        split_ifs
        · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
        · exact isOpen_univ
      have hUp : ∀ t', IsOpen (U_pair t t') := by
        intro t'; dsimp only [U_pair]
        split_ifs
        · exact isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
        · exact isOpen_univ
      exact hUB.inter (isOpen_iInter_of_finite hUp)
    · exact isOpen_empty
  · intro t x hx
    have hne : (A t).Nonempty := ⟨x, hx⟩
    dsimp only [U]
    rw [ite_eq_left hne]
    refine ⟨?_, mem_iInter.mpr fun t' => ?_⟩
    · dsimp only [U_B]
      split_ifs with hBne
      · change Metric.infDist x (A t) < Metric.infDist x B
        rw [Metric.infDist_zero_of_mem hx]
        exact (hB_closed.notMem_iff_infDist_pos hBne).mp (disjoint_left.mp (hAB t) hx)
      · trivial
    · dsimp only [U_pair]
      split_ifs with hp
      · change Metric.infDist x (A t) < Metric.infDist x (A t')
        rw [Metric.infDist_zero_of_mem hx, ← Metric.infDist_closure]
        exact (isClosed_closure.notMem_iff_infDist_pos (hp.2.mono subset_closure)).mp
          (disjoint_right.mp (hAA t' t hp.1) hx)
      · trivial
  · intro t
    rw [disjoint_left]
    intro x hxU hxB
    dsimp only [U] at hxU
    split_ifs at hxU with hne
    · have hBne : B.Nonempty := ⟨x, hxB⟩
      have hlt : Metric.infDist x (A t) < Metric.infDist x B := by
        have h1 := hxU.1
        dsimp only [U_B] at h1
        rwa [ite_eq_left hBne] at h1
      rw [Metric.infDist_zero_of_mem hxB] at hlt
      exact Metric.infDist_nonneg.not_gt hlt
    · exact hxU.elim
  · intro t₁ t₂ hne
    rw [disjoint_left]
    intro x hx₁ hx₂
    dsimp only [U] at hx₁ hx₂
    split_ifs at hx₁ with h1
    · split_ifs at hx₂ with h2
      · have hlt₁ : Metric.infDist x (A t₁) < Metric.infDist x (A t₂) := by
          have hm := mem_iInter.mp hx₁.2 t₂
          dsimp only [U_pair] at hm
          rwa [ite_eq_left ⟨hne.symm, h2⟩] at hm
        have hlt₂ : Metric.infDist x (A t₂) < Metric.infDist x (A t₁) := by
          have hm := mem_iInter.mp hx₂.2 t₁
          dsimp only [U_pair] at hm
          rwa [ite_eq_left ⟨hne, h1⟩] at hm
        linarith
      · exact hx₂.elim
    · exact hx₁.elim

/-- Helper: every compact subset `K` of an open set `U` in a metric space has an open neighborhood
`O` whose closure lies inside `U`. -/
lemma exists_open_closure_subset_of_compact_A8
    {X : Type} [MetricSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ O : Set X, IsOpen O ∧ K ⊆ O ∧ closure O ⊆ U := by
  obtain ⟨r, hr, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨thickening (r / 2) K, isOpen_thickening, self_subset_thickening (half_pos hr) K, ?_⟩
  intro x hx
  apply hthick
  have hx_ct := Metric.mem_cthickening_iff.mp (closure_thickening_subset_cthickening (r / 2) K hx)
  exact Metric.mem_thickening_iff_infEDist_lt.mpr
    (hx_ct.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (by linarith)))

/-- Helper: nonzero `manifoldTransverseSign4D` implies `IsManifoldTransverseAt 4`. -/
lemma isManifoldTransverseAt_of_sign_ne_zero_A8
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc2 → M} {x y : Euc2}
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    IsManifoldTransverseAt 4 α β x y := by
  intro _
  have hts : transverseSign (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (α x) ∘ α) (chartAt Euc4 (α x) ∘ β) x y ≠ 0 := by
    intro h0
    apply hne
    unfold manifoldTransverseSign4D
    dsimp only
    rw [h0, mul_zero]
  have hdet : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num)
      (chartAt Euc4 (α x) ∘ α) (chartAt Euc4 (α x) ∘ β) x y).toLinearMap ≠ 0 := by
    intro h0
    apply hts
    unfold transverseSign
    simp [h0]
  exact (transverseDiffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num)
    (chartAt Euc4 (α x) ∘ α) (chartAt Euc4 (α x) ∘ β) x y).mp hdet

end StandardCollarAndSeparation

/-! ## Section 2: A9 Body-Stage Interface with Outlet Disks and 3-Level Tower Gluing -/

section BodyStagesAndGluing

/-- Explicit `.uncapped` outlet constructor for a `TowerStage .uncapped`. -/
def uncappedOutlet_A8 (r : TowerStage .uncapped) (p : r.surface.sites.sites) (f : TorusFactor) :
    r.Outlet :=
  ⟨(p, f), Or.inl rfl⟩

/-- **A9 2-level `.uncapped` body-stage realization equipped with exterior collar room and
disjoint local framed outlet disks** (exact match to A9's announced `OAIBodyStagesRealization_A9`
at `INTERFACE_NOTES.md:1112-1202` plus the additive outlet-disk and collar-room fields requested
in W2-A8's 14:27Z CLAIM). -/
structure OAIBodyStagesWithOutletDisks_A8
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (U_body : Set M) where
  -- Stage 1 and Stage 2 `.uncapped` OAI `TowerStage`s
  r₁ : TowerStage .uncapped
  r₂ : r₁.Outlet → TowerStage .uncapped
  -- Exact handle-site bijections with `G`'s stage genera (`.first ↔ stage2A`, `.second ↔ stage2B`)
  siteEquiv₁ : Fin G.stage1.toThickened.genus ≃ r₁.surface.sites.sites
  siteEquiv₂ : ∀ (j : Fin G.stage1.toThickened.genus) (f : TorusFactor),
    Fin (match f with | .first => (G.stage2A j).toThickened.genus | .second => (G.stage2B j).toThickened.genus) ≃
      (r₂ (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)).surface.sites.sites
  -- Incoming boundary germ normalized to `id`
  stage1_attaching_germ : SameBoundaryGerm r₁.surface.attachingBoundary.chart id
  -- Admissibility between Stage 1 and Stage 2 (2-level `[.uncapped, .uncapped]` tower)
  stage2_boundaryMatches : ∀ o : r₁.Outlet,
    SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart
  stage2_disjoint_stage1 : ∀ o : r₁.Outlet,
    Disjoint (r₂ o).interiorSupport r₁.support
  stage2_pw_disjoint : Pairwise fun o₁ o₂ : r₁.Outlet =>
    Disjoint (r₂ o₁).interiorSupport (r₂ o₂).interiorSupport
  -- Smooth open model chart `Φ : W ⊆ complexTwoSpace ↪ M` (`V = Φ '' W ⊆ U_body`)
  W : Set complexTwoSpace
  V : Set M
  openW : IsOpen W
  openV : IsOpen V
  Φ : complexTwoSpace → M
  Φ_inv : M → complexTwoSpace
  chart : V ≃ₜ W
  Φ_eq_chart_symm : ∀ z : W, Φ z.1 = (chart.symm z).1
  Φ_inv_eq_chart : ∀ y : V, Φ_inv y.1 = (chart y).1
  Φ_smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  Φ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  V_sub_U : V ⊆ U_body
  support_sub_W :
    (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).support ⊆ W
  -- Exact containment in `G`'s body carrier
  body_image_sub :
    Φ '' (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).support ⊆
      G.toEmbeddedCappedGrope4D.bodyCarrier
  -- Exterior annular collar room inside `W` disjoint from `bodyTower.interiorSupport`
  R_col : ℝ
  R_col_gt_one : 1 < R_col
  collar_sub_W : annularCollarSet_A8 R_col ⊆ W
  collar_disj_bodyInt : Disjoint (annularCollarSet_A8 R_col)
    (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).interiorSupport
  -- Full-width incoming product collar agreement (matches A9's `incoming_collar_eq` & `OAIWhitneyFixedCollar`)
  R_in : ℝ
  R_in_pos : 0 < R_in
  t₀_in : ℝ
  t₀_in_lt : t₀_in < 1
  incoming_collar_eq : ∀ (u v : Euc2), t₀_in ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
    let z : complexTwoSpace := (oaiEuc2Iso u, R_in • oaiEuc2Iso v)
    z ∈ W ∧ r₁.surface.attachingBoundary.chart z = z ∧ Φ z = G.stage1.baseMap (euc2ProdToEuc4 (u, v))
  -- Disjoint local framed outlet disks in `complexTwoSpace` at every Stage-2 terminal outlet
  outletDisk :
    (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).Terminal →
      ambientSelfMap
  outletDisk_diffeo : ∀ t, DiffeoOn (outletDisk t) (zeroSlice closedUnitDisk)
  outletDisk_germ : ∀ t, SameBoundaryGerm (outletDisk t)
    ((Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).terminalBoundary t).chart
  outletDisk_disj_body : ∀ t,
    Disjoint (outletDisk t '' zeroSlice (ball (0 : ℂ) 1))
      (Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))).support
  outletDisk_disj_collar : ∀ t,
    Disjoint (outletDisk t '' zeroSlice (ball (0 : ℂ) 1)) (annularCollarSet_A8 R_col)
  outletDisk_pw_disjoint : Pairwise fun t₁ t₂ =>
    Disjoint (outletDisk t₁ '' zeroSlice (ball (0 : ℂ) 1))
      (outletDisk t₂ '' zeroSlice (ball (0 : ℂ) 1))

namespace OAIBodyStagesWithOutletDisks_A8

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M} {b : FramedDiskBoundary M K}
  {G : SmoothModelHeight2Grope4D b} {U_body : Set M}

/-- The 2-level `[.uncapped, .uncapped]` body tower. -/
def bodyTower (B : OAIBodyStagesWithOutletDisks_A8 G U_body) : Tower :=
  Tower.attach B.r₁ (fun o => Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂)))

lemma bodyTower_hasLevels (B : OAIBodyStagesWithOutletDisks_A8 G U_body) :
    B.bodyTower.HasLevels [.uncapped, .uncapped] := by
  refine ⟨[.uncapped], rfl, fun o => ⟨[], rfl, fun _ => rfl⟩⟩

lemma bodyTower_admissible (B : OAIBodyStagesWithOutletDisks_A8 G U_body) :
    B.bodyTower.Admissible := by
  refine Tower.Admissible.make (fun o => ?_) B.stage2_boundaryMatches ?_ ?_
  · refine Tower.Admissible.make (fun _ => Tower.admissible_leaf)
      (fun _ => SameBoundaryGerm.refl)
      (fun _ => by
        simp [Tower.interiorSupport, Tower.support])
      (fun o₂ o₂' _ => by
        simp [Tower.interiorSupport, Tower.support])
  · intro o
    have hint : (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).interiorSupport =
        (B.r₂ o).interiorSupport := by
      have hsup : (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).support =
          (B.r₂ o).support := by
        rw [Tower.support, union_eq_left]
        exact iUnion_subset fun o₂ => ((B.r₂ o).tips o₂).trans (B.r₂ o).nostrict
      rw [Tower.interiorSupport, hsup, (B.r₂ o).interiorSupport_eq]; rfl
    rw [hint]
    exact B.stage2_disjoint_stage1 o
  · intro o₁ o₂ hne
    have hint (o : B.r₁.Outlet) :
        (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).interiorSupport =
          (B.r₂ o).interiorSupport := by
      have hsup : (Tower.attach (B.r₂ o) (fun o₂ => Tower.terminal ((B.r₂ o).outletCircle o₂))).support =
          (B.r₂ o).support := by
        rw [Tower.support, union_eq_left]
        exact iUnion_subset fun o₂ => ((B.r₂ o).tips o₂).trans (B.r₂ o).nostrict
      rw [Tower.interiorSupport, hsup, (B.r₂ o).interiorSupport_eq]; rfl
    rw [hint o₁, hint o₂]
    exact B.stage2_pw_disjoint hne

/-- Stage-1 outlet bijection `B.r₁.Outlet ≃ Fin g₁ ⊕ Fin g₁`. -/
def stage1OutletEquiv (B : OAIBodyStagesWithOutletDisks_A8 G U_body) :
    B.r₁.Outlet ≃ Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus where
  toFun o :=
    match o.1.2 with
    | .first => .inl (B.siteEquiv₁.symm o.1.1)
    | .second => .inr (B.siteEquiv₁.symm o.1.1)
  invFun i :=
    match i with
    | .inl j => uncappedOutlet_A8 B.r₁ (B.siteEquiv₁ j) .first
    | .inr j => uncappedOutlet_A8 B.r₁ (B.siteEquiv₁ j) .second
  left_inv o := by
    rcases o with ⟨⟨p, f⟩, hf⟩
    cases f <;> exact Subtype.ext (Prod.ext (B.siteEquiv₁.apply_symm_apply p) rfl)
  right_inv i := by
    cases i <;> simp [uncappedOutlet_A8]

/-- Stage-2 outlet bijection over each Stage-1 branch index. -/
def stage2OutletEquiv (B : OAIBodyStagesWithOutletDisks_A8 G U_body)
    (i : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    (B.r₂ (B.stage1OutletEquiv.symm i)).Outlet ≃
      Fin (height2BranchStage G i).toThickened.genus ⊕ Fin (height2BranchStage G i).toThickened.genus :=
  match i with
  | .inl j =>
    { toFun := fun o =>
        match o.1.2 with
        | .first => .inl ((B.siteEquiv₂ j .first).symm o.1.1)
        | .second => .inr ((B.siteEquiv₂ j .first).symm o.1.1)
      invFun := fun k =>
        match k with
        | .inl l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .first l) .first
        | .inr l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .first l) .second
      left_inv := fun o => by
        rcases o with ⟨⟨q, f⟩, hf⟩
        cases f <;> exact Subtype.ext (Prod.ext ((B.siteEquiv₂ j .first).apply_symm_apply q) rfl)
      right_inv := fun k => by
        rcases k with l | l
        · exact congrArg Sum.inl ((B.siteEquiv₂ j .first).symm_apply_apply l)
        · exact congrArg Sum.inr ((B.siteEquiv₂ j .first).symm_apply_apply l) }
  | .inr j =>
    { toFun := fun o =>
        match o.1.2 with
        | .first => .inl ((B.siteEquiv₂ j .second).symm o.1.1)
        | .second => .inr ((B.siteEquiv₂ j .second).symm o.1.1)
      invFun := fun k =>
        match k with
        | .inl l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .second l) .first
        | .inr l => uncappedOutlet_A8 (B.r₂ _) (B.siteEquiv₂ j .second l) .second
      left_inv := fun o => by
        rcases o with ⟨⟨q, f⟩, hf⟩
        cases f <;> exact Subtype.ext (Prod.ext ((B.siteEquiv₂ j .second).apply_symm_apply q) rfl)
      right_inv := fun k => by
        rcases k with l | l
        · exact congrArg Sum.inl ((B.siteEquiv₂ j .second).symm_apply_apply l)
        · exact congrArg Sum.inr ((B.siteEquiv₂ j .second).symm_apply_apply l) }

/-- Explicit bijection between `B.bodyTower.Terminal` and `Height2CapIndex G`. -/
def capIndexEquiv (B : OAIBodyStagesWithOutletDisks_A8 G U_body) :
    B.bodyTower.Terminal ≃ Height2CapIndex G :=
  (Equiv.sigmaCongrRight fun o₁ => Equiv.sigmaPUnit ((B.r₂ o₁).Outlet)).trans
    ((Equiv.sigmaCongrLeft' B.stage1OutletEquiv).trans
      (Equiv.sigmaCongrRight B.stage2OutletEquiv))

lemma injOn_Φ (B : OAIBodyStagesWithOutletDisks_A8 G U_body) : InjOn B.Φ B.W := by
  intro x hx y hy hEq
  have h1 : B.chart.symm ⟨x, hx⟩ = B.chart.symm ⟨y, hy⟩ := by
    apply Subtype.ext
    rw [← B.Φ_eq_chart_symm ⟨x, hx⟩, ← B.Φ_eq_chart_symm ⟨y, hy⟩, hEq]
  exact congrArg Subtype.val (B.chart.symm.injective h1)

lemma Φ_mapsTo_V (B : OAIBodyStagesWithOutletDisks_A8 G U_body) {x : complexTwoSpace} (hx : x ∈ B.W) :
    B.Φ x ∈ B.V := by
  rw [B.Φ_eq_chart_symm ⟨x, hx⟩]
  exact (B.chart.symm ⟨x, hx⟩).2

end OAIBodyStagesWithOutletDisks_A8

/-- **3-Level Collared OAI Tower in ONE Smooth Open Chart (`A8ThreeLevelCollaredChart`)**:
Assembles Stage 1 (`.uncapped`) + Stage 2 (`.uncapped`) + Stage 3 (`.partiallyCapped`) + exterior
annular `Collar W` inside a single smooth open embedding `Φ : W ⊆ complexTwoSpace ↪ M` inside `Ω`. -/
structure A8ThreeLevelCollaredChart
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (U_body Ω Ω_caps : Set M)
    (B : OAIBodyStagesWithOutletDisks_A8 G U_body) where
  W : Set complexTwoSpace
  V : Set M
  openW : IsOpen W
  openV : IsOpen V
  Φ : complexTwoSpace → M
  Φ_inv : M → complexTwoSpace
  chart : V ≃ₜ W
  Φ_eq_chart_symm : ∀ z : W, Φ z.1 = (chart.symm z).1
  Φ_inv_eq_chart : ∀ y : V, Φ_inv y.1 = (chart y).1
  Φ_smooth : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ W
  Φ_inv_smooth : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv V
  Φ_bij : ∀ z ∈ W, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z)
  V_sub : V ⊆ Ω
  R_col' : ℝ
  R_col'_gt_one : 1 < R_col'
  R_col'_lt : R_col' < B.R_col
  ct : CollaredTower W
  levels : ct.tower.HasLevels [.uncapped, .uncapped, .partiallyCapped]
  attaching_germ : SameBoundaryGerm ct.tower.attachingBoundary.chart id
  collar_eq : ct.collar.support = annularCollarSet_A8 R_col'
  collar_bdy_eq : ct.collar.boundary = standardFramedCircle_A8
  body_sub_tower : B.bodyTower.support ⊆ ct.tower.support
  Φ_eq_on_body : EqOn Φ B.Φ B.bodyTower.support
  Φ_eq_on_collar : EqOn Φ B.Φ ct.collar.support
  stage3_int_sub : Φ '' (ct.tower.interiorSupport \ B.bodyTower.interiorSupport) ⊆ Ω_caps
  terminal_outlets_sub : ∀ j : ct.tower.Terminal, Φ '' (ct.tower.terminalBoundary j).support ⊆ Ω_caps

/-- **Main 3-Level Tower Chart Gluing Theorem (`exists_threeLevel_collaredTower_chart_A8`)**:
Given A9's 2-level body realization `B` with disjoint outlet disks and a balanced regular
triple-free first-layer cap `f t` on every Stage-2 terminal outlet `t : B.bodyTower.Terminal`
whose open interiors are pairwise disjoint and avoid `G.bodyCarrier` and
`B.Φ '' closedAnnularCollarSet_A8 ((1 + B.R_col) / 2)`, with collar germ matching `B.Φ`,
constructs ONE smooth open embedding `Φ : W ↪ M` carrying the complete 3-level
`[.uncapped, .uncapped, .partiallyCapped]` admissible `CollaredTower W` inside `Ω`. -/
theorem exists_threeLevel_collaredTower_chart_A8
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b)
    {U_body Ω Ω_caps : Set M}
    (hΩ_open : IsOpen Ω) (hU_sub_Ω : U_body ⊆ Ω)
    (hΩ_caps_open : IsOpen Ω_caps)
    (B : OAIBodyStagesWithOutletDisks_A8 G U_body)
    (f : ∀ t : B.bodyTower.Terminal, CInfFramedDisc (height2CapBoundary G (B.capIndexEquiv t)))
    (hf_reg : ∀ t, ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((f t).extMap (euc2ProdToEuc4 (u, 0))) ∘ (f t).extMap) (euc2ProdToEuc4 (u, 0))))
    (hf_dp_open : ∀ t, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (f t) u = discCoreMap4D (f t) v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hf_dp_transv : ∀ t, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D (f t) u = discCoreMap4D (f t) v →
      IsManifoldTransverseAt 4 (discCoreMap4D (f t)) (discCoreMap4D (f t)) u v)
    (hf_no_triple : ∀ t, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D (f t) u = discCoreMap4D (f t) v →
      discCoreMap4D (f t) u = discCoreMap4D (f t) w → u = v ∨ u = w ∨ v = w)
    (hf_bal : ∀ t, discSelfInterSignSum orient (f t) = 0)
    (hf_core_sub : ∀ t, Set.range (f t).core ⊆ Ω)
    (hf_int_caps : ∀ t, ∀ u : Euc2, ‖u‖ < 1 → (f t).extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_caps)
    (hf_int_disj_body : ∀ t, Disjoint ((f t).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      G.toEmbeddedCappedGrope4D.bodyCarrier)
    (hf_int_disj_collar : ∀ t, Disjoint ((f t).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
      (B.Φ '' closedAnnularCollarSet_A8 ((1 + B.R_col) / 2)))
    (hf_int_pw : Pairwise fun t₁ t₂ =>
      Disjoint ((f t₁).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
        ((f t₂).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))))
    (hf_collar_match : ∀ t,
      (B.Φ ∘ (B.bodyTower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((f t).extMap ∘ complexTwoToEuc4CLE_A8)) :
    Nonempty (A8ThreeLevelCollaredChart G U_body Ω Ω_caps B) := by
  classical
  let T := B.bodyTower.Terminal
  let R' : ℝ := (1 + B.R_col) / 2
  have hR'_gt1 : 1 < R' := by dsimp only [R']; linarith [B.R_col_gt_one]
  have hR'_lt : R' < B.R_col := by dsimp only [R']; linarith [B.R_col_gt_one]
  have hColClosed_sub_open : closedAnnularCollarSet_A8 R' ⊆ annularCollarSet_A8 B.R_col := by
    rintro ⟨z, w⟩ ⟨h1, hle, hw⟩
    exact ⟨h1, lt_of_le_of_lt hle hR'_lt, hw⟩
  have hColClosed_sub_W : closedAnnularCollarSet_A8 R' ⊆ B.W :=
    hColClosed_sub_open.trans B.collar_sub_W
  -- Step 1: Separate the open interiors of `B.outletDisk t` in `complexTwoSpace` from `K_base`.
  let K_base : Set complexTwoSpace := B.bodyTower.support ∪ closedAnnularCollarSet_A8 R'
  have hK_base_comp : IsCompact K_base :=
    B.bodyTower.compact_support.union (isCompact_closedAnnularCollarSet_A8 R')
  have hK_base_sub_W : K_base ⊆ B.W := union_subset B.support_sub_W hColClosed_sub_W
  let A_mod : T → Set complexTwoSpace := fun t => B.outletDisk t '' zeroSlice (ball (0 : ℂ) 1)
  have hA_mod_B : ∀ t, Disjoint (A_mod t) K_base := by
    intro t
    refine disjoint_union_right.mpr ⟨B.outletDisk_disj_body t, ?_⟩
    exact (B.outletDisk_disj_collar t).mono_right hColClosed_sub_open
  have hA_mod_cl : ∀ t, closure (A_mod t) ⊆ B.outletDisk t '' zeroSlice closedUnitDisk := by
    intro t
    have hc : IsCompact (B.outletDisk t '' zeroSlice closedUnitDisk) :=
      (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
        (B.outletDisk_diffeo t).cont
    exact closure_minimal (image_mono (prod_mono ball_subset_closedBall Subset.rfl)) hc.isClosed
  have hA_mod_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_mod t₁)) (A_mod t₂) := by
    intro t₁ t₂ hne
    refine (disjoint_left.mpr ?_).mono_left (hA_mod_cl t₁)
    rintro y ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩ hy₂
    have hw0 : w = 0 := hw; subst hw0
    have hz_le : ‖z‖ ≤ 1 := mem_closedUnitDisk_iff.mp hz
    rcases hz_le.eq_or_lt with hz1 | hzlt
    · have hatt : (z, (0 : ℂ)) ∈ attachingCircle := attachingCircle_iff.mpr ⟨hz1, rfl⟩
      have hmem_bdy : B.outletDisk t₁ (z, 0) ∈ (B.bodyTower.terminalBoundary t₁).support := by
        rw [(B.outletDisk_germ t₁).eqOn_attachingCircle hatt]
        exact mem_image_of_mem _ hatt
      exact disjoint_left.mp (B.outletDisk_disj_body t₂) hy₂ (B.bodyTower.outlet_subset t₁ hmem_bdy)
    · exact disjoint_left.mp (B.outletDisk_pw_disjoint hne)
        (mem_image_of_mem _ (⟨mem_ball_zero_iff.mpr hzlt, rfl⟩ : (z, (0 : ℂ)) ∈ zeroSlice (ball 0 1))) hy₂
  obtain ⟨U_mod, hU_mod_open, hU_mod_sub, hU_mod_disj_base, hU_mod_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hK_base_comp.isClosed A_mod hA_mod_B hA_mod_AA
  -- Step 2: Separate the open cap interiors in `M` from `K_M_base`, intersecting with `Ω_caps`.
  let K_M_base : Set M := G.toEmbeddedCappedGrope4D.bodyCarrier ∪ B.Φ '' closedAnnularCollarSet_A8 R'
  have hK_M_base_closed : IsClosed K_M_base := by
    have h1 : IsCompact G.toEmbeddedCappedGrope4D.bodyCarrier :=
      G.isCompact_bodyCarrier_v2
    have h2 : IsCompact (B.Φ '' closedAnnularCollarSet_A8 R') :=
      (isCompact_closedAnnularCollarSet_A8 R').image_of_continuousOn
        (B.Φ_smooth.continuousOn.mono hColClosed_sub_W)
    exact (h1.union h2).isClosed
  let A_M : T → Set M := fun t =>
    (f t).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2)))
  have hA_M_B : ∀ t, Disjoint (A_M t) K_M_base := fun t =>
    disjoint_union_right.mpr ⟨hf_int_disj_body t, hf_int_disj_collar t⟩
  have hA_M_cl : ∀ t, closure (A_M t) ⊆ Set.range (f t).core := by
    intro t
    have hcomp : IsCompact (Set.range (f t).core) := isCompact_range (f t).core.continuous
    refine closure_minimal ?_ hcomp.isClosed
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    refine ⟨⟨u, ball_subset_closedBall hu⟩, ?_⟩
    exact ((f t).extMap_eq (⟨u, ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
  have hA_M_AA : ∀ t₁ t₂, t₁ ≠ t₂ → Disjoint (closure (A_M t₁)) (A_M t₂) := by
    intro t₁ t₂ hne
    refine (disjoint_left.mpr ?_).mono_left (hA_M_cl t₁)
    rintro y ⟨u, rfl⟩ hy₂
    have hu_le : ‖u.1‖ ≤ 1 := mem_closedBall_zero_iff.mp u.2
    rcases hu_le.eq_or_lt with hu1 | hult
    · have hmem_bdy : (f t₁).core u ∈ Set.range (height2CapBoundary G (B.capIndexEquiv t₁)).map := by
        let p : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        exact ⟨p, ((f t₁).agrees_boundary p).symm⟩
      exact disjoint_left.mp (hf_int_disj_body t₂) hy₂
        (height2CapBoundary_subset_body G (B.capIndexEquiv t₁) hmem_bdy)
    · have hmem1 : (f t₁).core u ∈ A_M t₁ := by
        refine ⟨euc2ProdToEuc4 (u.1, 0), ⟨(u.1, 0), ⟨mem_ball_zero_iff.mpr hult, rfl⟩, rfl⟩, ?_⟩
        exact (f t₁).extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      exact disjoint_left.mp (hf_int_pw hne) hmem1 hy₂
  obtain ⟨Ω_M_raw, hΩ_M_raw_open, hΩ_M_raw_sub, hΩ_M_raw_disj_base, hΩ_M_raw_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hK_M_base_closed A_M hA_M_B hA_M_AA
  let Ω_M : T → Set M := fun t => Ω_M_raw t ∩ Ω_caps
  have hΩ_M_open : ∀ t, IsOpen (Ω_M t) := fun t => (hΩ_M_raw_open t).inter hΩ_caps_open
  have hΩ_M_core : ∀ t (u : Euc2), ‖u‖ < 1 → (f t).extMap (euc2ProdToEuc4 (u, 0)) ∈ Ω_M t := by
    intro t u hu
    refine ⟨hΩ_M_raw_sub t ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩,
      hf_int_caps t u hu⟩
  -- Step 3: Apply `kinkyDisc_oai_stage_in_outletDisk_open_A8` to every terminal outlet `t : T`.
  have hex_stage (t : T) :
      ∃ (stage : TowerStage .partiallyCapped) (W_t : Set complexTwoSpace) (Φ_t : complexTwoSpace → M),
        IsOpen W_t ∧
        stage.support ⊆ W_t ∧
        stage.interiorSupport ⊆ U_mod t ∧
        ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_t W_t ∧
        InjOn Φ_t W_t ∧
        (∀ y ∈ W_t, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_t y) ∘ Φ_t) y)) ∧
        Φ_t '' W_t ⊆ Ω ∧
        Φ_t '' stage.interiorSupport ⊆ Ω_M t ∧
        Φ_t =ᶠ[𝓝ˢ (B.bodyTower.terminalBoundary t).support] B.Φ ∧
        SameBoundaryGerm stage.surface.attachingBoundary.chart (B.bodyTower.terminalBoundary t).chart := by
    obtain ⟨stage, W_t, Φ_t, h1, h2, _, h3, _, h5, h6, h7, _, h9, h10, h11, h12, _, _⟩ :=
      kinkyDisc_oai_stage_in_outletDisk_open_A8 orient (f t) (hf_reg t) (hf_dp_open t)
        (hf_dp_transv t) (hf_no_triple t) (hf_bal t) hΩ_open (hf_core_sub t)
        (hΩ_M_open t) (hΩ_M_core t) (B.bodyTower.terminalBoundary t) B.Φ (hf_collar_match t)
        (B.outletDisk t) (B.outletDisk_diffeo t) (B.outletDisk_germ t)
        (show (0 : ℝ) < 1 / 4 by norm_num) (show (0 : ℝ) < 1 / 4 by norm_num)
        (hU_mod_open t) (hU_mod_sub t)
    exact ⟨stage, W_t, Φ_t, h1, h2, h3, h5, h6, h7, h9, h10, h11, h12⟩
  choose stage W_t Φ_t hW_t_open hst_sub_W hst_int_U hΦ_t_cd hΦ_t_inj hΦ_t_bij
    hΦ_t_Ω hΦ_t_int hΦ_t_col hst_germ using hex_stage
  -- Step 4: Build the admissible 3-level tower `tower_3` via `Tower.DisjointExtensions.admissible_graft`.
  let child : T → Tower := fun t =>
    Tower.attach (stage t) (fun o => Tower.terminal ((stage t).outletCircle o))
  have hchild_supp (t : T) : (child t).support = (stage t).support := by
    rw [Tower.support, union_eq_left]
    exact iUnion_subset fun o => ((stage t).tips o).trans (stage t).nostrict
  have hchild_int (t : T) : (child t).interiorSupport = (stage t).interiorSupport := by
    rw [Tower.interiorSupport, hchild_supp t, (stage t).interiorSupport_eq]; rfl
  have hchild_adm (t : T) : (child t).Admissible :=
    Tower.Admissible.make (fun _ => Tower.admissible_leaf)
      (fun _ => SameBoundaryGerm.refl)
      (fun _ => by
        simp [Tower.interiorSupport, Tower.support])
      (fun o₁ o₂ _ => by
        simp [Tower.interiorSupport, Tower.support])
  have hchild_levels (t : T) : (child t).HasLevels [.partiallyCapped] :=
    ⟨[], rfl, fun _ => rfl⟩
  have hdisjExt : B.bodyTower.DisjointExtensions child := by
    refine ⟨B.bodyTower_admissible, hchild_adm, fun t => hst_germ t, ?_, ?_⟩
    · intro t
      rw [hchild_int t]
      exact (hU_mod_disj_base t).mono (hst_int_U t) subset_union_left
    · intro t₁ t₂ hne
      rw [hchild_int t₁, hchild_int t₂]
      exact (hU_mod_pw hne).mono (hst_int_U t₁) (hst_int_U t₂)
  let tower_3 : Tower := B.bodyTower.extend child
  have h_adm_3 : tower_3.Admissible := hdisjExt.admissible_graft
  have h_levels_3 : tower_3.HasLevels [.uncapped, .uncapped, .partiallyCapped] :=
    Tower.depth_graft B.bodyTower_hasLevels hchild_levels
  -- Step 5: Glue `B.Φ` and `Φ_t` cleanly on an open neighborhood `W_glued` of compact `K_tot`!
  have hex_patch (t : T) :
      ∃ (O_t W_ti : Set complexTwoSpace),
        IsOpen O_t ∧ IsOpen W_ti ∧
        (B.bodyTower.terminalBoundary t).support ⊆ O_t ∧
        O_t ⊆ B.W ∩ W_t t ∧
        EqOn (Φ_t t) B.Φ O_t ∧
        (stage t).support \ O_t ⊆ W_ti ∧
        W_ti ⊆ W_t t ∧
        closure W_ti ⊆ U_mod t ∧
        Φ_t t '' W_ti ⊆ Ω_M t := by
    have hEq_nhd : {x | x ∈ B.W ∧ x ∈ W_t t ∧ Φ_t t x = B.Φ x} ∈
        𝓝ˢ (B.bodyTower.terminalBoundary t).support :=
      Filter.inter_mem
        (B.openW.mem_nhdsSet.mpr ((B.bodyTower.outlet_subset t).trans B.support_sub_W))
        (Filter.inter_mem
          ((hW_t_open t).mem_nhdsSet.mpr (((hst_germ t).framedCircle_image_eq.symm ▸ (stage t).inlet_subset).trans (hst_sub_W t)))
          (hΦ_t_col t))
    obtain ⟨O_t, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
    have hK_int_comp : IsCompact ((stage t).support \ O_t) :=
      (hchild_supp t ▸ (child t).compact_support).diff hO_open
    have hK_int_sub_int : (stage t).support \ O_t ⊆ (stage t).interiorSupport := by
      rintro x ⟨hx_s, hx_nO⟩
      rw [(stage t).interiorSupport_eq]
      refine ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ?_)⟩
      rwa [(hst_germ t).framedCircle_image_eq] at hx_b
    let U_ti : Set complexTwoSpace := (W_t t ∩ U_mod t) ∩ (W_t t ∩ (Φ_t t ⁻¹' Ω_M t))
    have hU_ti_open : IsOpen U_ti :=
      ((hW_t_open t).inter (hU_mod_open t)).inter
        ((hΦ_t_cd t).continuousOn.isOpen_inter_preimage (hW_t_open t) (hΩ_M_open t))
    have hK_int_sub_Uti : (stage t).support \ O_t ⊆ U_ti := by
      intro x hx
      have hx_int := hK_int_sub_int hx
      exact ⟨⟨hst_sub_W t hx.1, hst_int_U t hx_int⟩,
        ⟨hst_sub_W t hx.1, hΦ_t_int t (mem_image_of_mem _ hx_int)⟩⟩
    obtain ⟨W_ti, hW_ti_open, hK_sub_Wti, hcl_Wti⟩ :=
      exists_open_closure_subset_of_compact_A8 hK_int_comp hU_ti_open hK_int_sub_Uti
    refine ⟨O_t, W_ti, hO_open, hW_ti_open, hg_sub_O,
      fun x hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩,
      fun x hx => (hO_prop hx).2.2,
      hK_sub_Wti,
      fun x hx => (hcl_Wti (subset_closure hx)).1.1,
      hcl_Wti.trans (fun _ h => h.1.2),
      image_subset_iff.mpr (fun x hx => (hcl_Wti (subset_closure hx)).2.2)⟩
  choose O_t W_ti hO_open hWti_open hg_sub_O hO_sub hO_eq hKint_sub hWti_sub_Wt hcl_Wti hWti_img using hex_patch
  let W_body_s : Set complexTwoSpace := B.W \ ⋃ t : T, closure (W_ti t)
  have hW_body_s_open : IsOpen W_body_s :=
    B.openW.sdiff (isClosed_iUnion_of_finite fun t => isClosed_closure)
  have hK_base_sub_Wbs : K_base ⊆ W_body_s := by
    intro x hx
    refine ⟨hK_base_sub_W hx, fun hmem => ?_⟩
    obtain ⟨t, ht⟩ := mem_iUnion.mp hmem
    exact disjoint_left.mp (hU_mod_disj_base t) (hcl_Wti t ht) hx
  let O_t' : T → Set complexTwoSpace := fun t =>
    O_t t \ ⋃ t' : {t' : T // t' ≠ t}, closure (W_ti t'.1)
  have hO'_open : ∀ t, IsOpen (O_t' t) := fun t =>
    (hO_open t).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  let W_t_s : T → Set complexTwoSpace := fun t => O_t' t ∪ W_ti t
  have hWt_s_open : ∀ t, IsOpen (W_t_s t) := fun t => (hO'_open t).union (hWti_open t)
  have hWt_s_sub_Wt : ∀ t, W_t_s t ⊆ W_t t := fun t =>
    union_subset (sdiff_subset.trans ((hO_sub t).trans inter_subset_right)) (hWti_sub_Wt t)
  have hst_sub_Wts : ∀ t, (stage t).support ⊆ W_t_s t := by
    intro t x hx
    by_cases hxO : x ∈ O_t t
    · refine Or.inl ⟨hxO, fun hmem => ?_⟩
      obtain ⟨⟨t', hne⟩, ht'⟩ := mem_iUnion.mp hmem
      have hxU' : x ∈ U_mod t' := hcl_Wti t' ht'
      by_cases hxb : x ∈ (stage t).surface.attachingBoundary.support
      · rw [(hst_germ t).framedCircle_image_eq] at hxb
        exact disjoint_left.mp (hU_mod_disj_base t') hxU' (Or.inl (B.bodyTower.outlet_subset t hxb))
      · exact disjoint_left.mp (hU_mod_pw hne) hxU' (hst_int_U t ((stage t).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
    · exact Or.inr (hKint_sub t ⟨hx, hxO⟩)
  -- Pairwise agreement on all overlaps:
  have h_agree_body (t : T) {x : complexTwoSpace} (hxt : x ∈ W_t_s t) (hxb : x ∈ W_body_s) :
      Φ_t t x = B.Φ x := by
    rcases hxt with hxO | hxti
    · exact hO_eq t hxO.1
    · exfalso; exact hxb.2 (mem_iUnion.mpr ⟨t, subset_closure hxti⟩)
  have h_agree_pair (t₁ t₂ : T) {x : complexTwoSpace} (hx₁ : x ∈ W_t_s t₁) (hx₂ : x ∈ W_t_s t₂) :
      Φ_t t₁ x = Φ_t t₂ x := by
    by_cases heq : t₁ = t₂
    · subst heq; rfl
    · have hn₁ : x ∉ W_ti t₁ := by
        intro h1
        rcases hx₂ with hxO₂ | hxti₂
        · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨t₁, heq⟩, subset_closure h1⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure h1))
            (hcl_Wti t₂ (subset_closure hxti₂))
      have hn₂ : x ∉ W_ti t₂ := by
        intro h2
        rcases hx₁ with hxO₁ | hxti₁
        · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨t₂, Ne.symm heq⟩, subset_closure h2⟩)
        · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Wti t₁ (subset_closure hxti₁))
            (hcl_Wti t₂ (subset_closure h2))
      have hO₁ : x ∈ O_t t₁ := (hx₁.resolve_right hn₁).1
      have hO₂ : x ∈ O_t t₂ := (hx₂.resolve_right hn₂).1
      rw [hO_eq t₁ hO₁, hO_eq t₂ hO₂]
  -- Define `W_glued` and `Φ_glued`.
  let W_glued : Set complexTwoSpace := W_body_s ∪ ⋃ t : T, W_t_s t
  have hW_glued_open : IsOpen W_glued := hW_body_s_open.union (isOpen_iUnion hWt_s_open)
  let Φ_glued : complexTwoSpace → M := fun x =>
    if h : ∃ t : T, x ∈ W_t_s t then Φ_t (Classical.choose h) x else B.Φ x
  have hΦ_glued_eq_t (t : T) : EqOn Φ_glued (Φ_t t) (W_t_s t) := by
    intro x hx
    have hex : ∃ t' : T, x ∈ W_t_s t' := ⟨t, hx⟩
    dsimp only [Φ_glued]
    rw [dite_eq_left hex]
    exact h_agree_pair (Classical.choose hex) t (Classical.choose_spec hex) hx
  have hΦ_glued_eq_body : EqOn Φ_glued B.Φ W_body_s := by
    intro x hx
    dsimp only [Φ_glued]
    split_ifs with hex
    · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
    · rfl
  have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := by
    intro x hx
    rcases hx with hxb | hxt
    · have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ B.Φ x :=
        B.Φ_smooth.contMDiffAt (B.openW.mem_nhds hxb.1)
      have hev : Φ_glued =ᶠ[𝓝 x] B.Φ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb) fun y hy => hΦ_glued_eq_body hy
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ (Φ_t t) x :=
        (hΦ_t_cd t).contMDiffAt ((hW_t_open t).mem_nhds (hWt_s_sub_Wt t hxt))
      have hev : Φ_glued =ᶠ[𝓝 x] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hxt) fun y hy => hΦ_glued_eq_t t hy
      exact (hcd.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
    intro z hz
    rcases hz with hzb | hzt
    · have hev : Φ_glued =ᶠ[𝓝 z] B.Φ :=
        Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun y hy => hΦ_glued_eq_body hy
      have hEqz : Φ_glued z = B.Φ z := hev.eq_of_nhds
      rw [hEqz]
      have hevc : (chartAt Euc4 (B.Φ z) ∘ Φ_glued) =ᶠ[𝓝 z] (chartAt Euc4 (B.Φ z) ∘ B.Φ) :=
        hev.fun_comp (chartAt Euc4 (B.Φ z))
      rw [hevc.fderiv_eq]
      exact B.Φ_bij z hzb.1
    · obtain ⟨t, hzt⟩ := mem_iUnion.mp hzt
      have hev : Φ_glued =ᶠ[𝓝 z] Φ_t t :=
        Filter.eventually_of_mem ((hWt_s_open t).mem_nhds hzt) fun y hy => hΦ_glued_eq_t t hy
      have hEqz : Φ_glued z = Φ_t t z := hev.eq_of_nhds
      rw [hEqz]
      have hevc : (chartAt Euc4 (Φ_t t z) ∘ Φ_glued) =ᶠ[𝓝 z] (chartAt Euc4 (Φ_t t z) ∘ Φ_t t) :=
        hev.fun_comp (chartAt Euc4 (Φ_t t z))
      rw [hevc.fderiv_eq]
      exact hΦ_t_bij t z (hWt_s_sub_Wt t hzt)
  have hΦ_glued_Ω : Φ_glued '' W_glued ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with hxb | hxt
    · rw [hΦ_glued_eq_body hxb]
      exact hU_sub_Ω (B.V_sub_U (B.Φ_mapsTo_V hxb.1))
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxt
      rw [hΦ_glued_eq_t t hxt]
      exact hΦ_t_Ω t (mem_image_of_mem _ (hWt_s_sub_Wt t hxt))
  -- Step 6: Prove `InjOn Φ_glued K_tot` on compact `K_tot := tower_3.support ∪ closedAnnularCollarSet_A8 R'`,
  -- then apply `exists_open_diffeo_of_compact_injOn`!
  let K_tot : Set complexTwoSpace := tower_3.support ∪ closedAnnularCollarSet_A8 R'
  have hK_tot_eq : K_tot = K_base ∪ ⋃ t : T, (stage t).interiorSupport := by
    dsimp only [K_tot, K_base, tower_3]
    rw [hdisjExt.compatible.W_extend]
    simp_rw [hchild_int]
    exact union_right_comm _ _ _
  have hK_tot_comp : IsCompact K_tot :=
    tower_3.compact_support.union (isCompact_closedAnnularCollarSet_A8 R')
  have hK_tot_sub : K_tot ⊆ W_glued := by
    rw [hK_tot_eq]
    refine union_subset (hK_base_sub_Wbs.trans subset_union_left) (iUnion_subset fun t => ?_)
    exact (((stage t).nostrict).trans (hst_sub_Wts t)).trans
      ((subset_iUnion W_t_s t).trans subset_union_right)
  have hK_tot_inj : InjOn Φ_glued K_tot := by
    intro x hx y hy hEq
    rw [hK_tot_eq] at hx hy
    have hbase_mem (z : complexTwoSpace) (hz : z ∈ K_base) : Φ_glued z ∈ K_M_base := by
      rw [hΦ_glued_eq_body (hK_base_sub_Wbs hz)]
      rcases hz with hzb | hzc
      · exact Or.inl (B.body_image_sub (mem_image_of_mem _ hzb))
      · exact Or.inr (mem_image_of_mem _ hzc)
    have hcap_mem (t : T) (z : complexTwoSpace) (hz : z ∈ (stage t).interiorSupport) :
        Φ_glued z ∈ Ω_M_raw t := by
      rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hz))]
      exact (hΦ_t_int t (mem_image_of_mem _ hz)).1
    rcases hx with hxb | hxc <;> rcases hy with hyb | hyc
    · rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb), hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
      exact B.injOn_Φ (hK_base_sub_W hxb) (hK_base_sub_W hyb) hEq
    · obtain ⟨t, hyt⟩ := mem_iUnion.mp hyc
      exfalso
      exact disjoint_left.mp (hΩ_M_raw_disj_base t) (hcap_mem t y hyt) (hEq ▸ hbase_mem x hxb)
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
      exfalso
      exact disjoint_left.mp (hΩ_M_raw_disj_base t) (hcap_mem t x hxt) (hEq.symm ▸ hbase_mem y hyb)
    · obtain ⟨t₁, hxt₁⟩ := mem_iUnion.mp hxc
      obtain ⟨t₂, hyt₂⟩ := mem_iUnion.mp hyc
      by_cases hteq : t₁ = t₂
      · subst hteq
        rw [hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hxt₁)),
            hΦ_glued_eq_t t₁ (hst_sub_Wts t₁ ((stage t₁).nostrict hyt₂))] at hEq
        exact hΦ_t_inj t₁ (hst_sub_W t₁ ((stage t₁).nostrict hxt₁))
          (hst_sub_W t₁ ((stage t₁).nostrict hyt₂)) hEq
      · exfalso
        exact disjoint_left.mp (hΩ_M_raw_pw hteq) (hcap_mem t₁ x hxt₁) (hEq ▸ hcap_mem t₂ y hyt₂)
  -- Transport `exists_open_diffeo_of_compact_injOn` across `complexTwoToEuc4CLE_A8`:
  let U_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W_glued
  let K_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' K_tot
  let F_euc : Euc4 → M := Φ_glued ∘ complexTwoToEuc4CLE_A8.symm
  have hU_euc_open : IsOpen U_euc := hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous
  have hK_euc_comp : IsCompact K_euc := by
    have heq : K_euc = complexTwoToEuc4CLE_A8 '' K_tot := by
      ext z; constructor
      · intro hz; exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, ContinuousLinearEquiv.apply_symm_apply _ _⟩
      · rintro ⟨x, hx, rfl⟩
        change complexTwoToEuc4CLE_A8.symm (complexTwoToEuc4CLE_A8 x) ∈ K_tot
        rwa [ContinuousLinearEquiv.symm_apply_apply]
    rw [heq]; exact hK_tot_comp.image complexTwoToEuc4CLE_A8.continuous
  have hKU_euc : K_euc ⊆ U_euc := preimage_mono hK_tot_sub
  have hF_euc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_euc U_euc :=
    hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
  have hF_euc_bij : ∀ z ∈ U_euc, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_euc z) ∘ F_euc) z) := by
    intro z hz
    have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) (complexTwoToEuc4CLE_A8.symm z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_glued (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        (hΦ_glued_cd.contMDiffAt (hW_glued_open.mem_nhds hz))
    have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
    have hcomp := (hdiff.hasFDerivAt.comp z complexTwoToEuc4CLE_A8.symm.hasFDerivAt).fderiv
    have hfn : chartAt Euc4 (F_euc z) ∘ F_euc =
        (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) ∘ ⇑complexTwoToEuc4CLE_A8.symm := rfl
    rw [hfn, hcomp]
    exact (hΦ_glued_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
  have hF_euc_inj : InjOn F_euc K_euc := by
    intro x hx y hy hEq
    exact complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq)
  obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, hF_inj_W, hFW_open, hinv_cd, hinv_left, hinv_right⟩ :=
    exists_open_diffeo_of_compact_injOn hU_euc_open hK_euc_comp hKU_euc hF_euc_cd hF_euc_bij hF_euc_inj
  -- Pull back to `W_raw ⊆ W_glued` and cut the outer collar rim `annularCollarRim_A8 R'`.
  let W_raw : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
  have hW_raw_open : IsOpen W_raw := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
  have hW_raw_sub : W_raw ⊆ W_glued := fun x hx => by
    have h1 := hWeuc_sub_U hx
    simpa [U_euc] using h1
  have hK_tot_sub_Wraw : K_tot ⊆ W_raw := fun x hx =>
    hK_sub_Weuc (by simpa [K_euc] using hx)
  let W_3 : Set complexTwoSpace := W_raw \ annularCollarRim_A8 R'
  have hW_3_open : IsOpen W_3 := hW_raw_open.sdiff (isClosed_annularCollarRim_A8 R')
  have hW_3_sub_raw : W_3 ⊆ W_raw := sdiff_subset
  have hW_3_sub_glued : W_3 ⊆ W_glued := hW_3_sub_raw.trans hW_raw_sub
  let Φ_inv_3 : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
  have hΦ_inj_raw : InjOn Φ_glued W_raw := by
    intro x hx y hy hEq
    have hEq' : F_euc (complexTwoToEuc4CLE_A8 x) = F_euc (complexTwoToEuc4CLE_A8 y) := by
      simpa [F_euc] using hEq
    exact complexTwoToEuc4CLE_A8.injective (hF_inj_W hx hy hEq')
  have hΦ_inv_left : ∀ z ∈ W_raw, Φ_inv_3 (Φ_glued z) = z := by
    intro z hz
    dsimp only [Φ_inv_3, Function.comp_apply]
    have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
    simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_apply]
  have hΦ_inv_right : ∀ y ∈ Φ_glued '' W_raw, Φ_glued (Φ_inv_3 y) = y := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hΦ_inv_left z hz]
  let V_3 : Set M := Φ_glued '' W_3
  have hV_3_sub_raw : V_3 ⊆ Φ_glued '' W_raw := image_mono hW_3_sub_raw
  have hV_raw_eq : Φ_glued '' W_raw = F_euc '' W_euc := by
    ext m; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
    · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_raw] using hz, rfl⟩
  have hinv_cd_raw : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_3 (Φ_glued '' W_raw) := by
    rw [hV_raw_eq]
    exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
  have hV_3_open : IsOpen V_3 := by
    have heq : V_3 = (Φ_glued '' W_raw) ∩ Φ_inv_3 ⁻¹' W_3 := by
      ext m; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨mem_image_of_mem _ hx.1, by rw [mem_preimage, hΦ_inv_left x hx.1]; exact hx⟩
      · rintro ⟨hm, hpre⟩
        exact ⟨Φ_inv_3 m, hpre, hΦ_inv_right m hm⟩
    rw [heq]
    exact hinv_cd_raw.continuousOn.isOpen_inter_preimage (hV_raw_eq ▸ hFW_open) hW_3_open
  let chart_3 : V_3 ≃ₜ W_3 :=
    { toFun := fun y => ⟨Φ_inv_3 y.1, by
        rcases y.2 with ⟨x, hx, hEq⟩
        rw [← hEq, hΦ_inv_left x hx.1]; exact hx⟩
      invFun := fun z => ⟨Φ_glued z.1, mem_image_of_mem _ z.2⟩
      left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 (hV_3_sub_raw y.2))
      right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2.1)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont := (hinv_cd_raw.mono hV_3_sub_raw).continuousOn
        exact hcont.comp_continuous continuous_subtype_val (fun y => y.2)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont := (hΦ_glued_cd.mono hW_3_sub_glued).continuousOn
        exact hcont.comp_continuous continuous_subtype_val (fun z => z.2) }
  -- Step 7: Build `collar_3 : Collar W_3` and `ct_3 : CollaredTower W_3`!
  have hcol_sub_W3 : annularCollarSet_A8 R' ⊆ W_3 := by
    rintro ⟨z, w⟩ ⟨h1, hlt, hw⟩
    refine ⟨hK_tot_sub_Wraw (Or.inr ⟨h1, hlt.le, hw⟩), ?_⟩
    rintro ⟨heqR, _⟩
    exact hlt.ne heqR
  have hW3_disj_rim : Disjoint W_3 (annularCollarRim_A8 R') :=
    disjoint_left.mpr fun _ h => h.2
  let collar_3 : Collar W_3 := annularCollar_A8 hR'_gt1 hW_3_open hcol_sub_W3 hW3_disj_rim
  have hatt_tower3 : SameBoundaryGerm tower_3.attachingBoundary.chart id :=
    hdisjExt.compatible.entrance.trans B.stage1_attaching_germ
  have h_occ : tower_3.interiorSupport ⊆ W_3 \ collar_3.support := by
    intro x hx
    have hx_nrim : x ∉ annularCollarRim_A8 R' := by
      intro hrim
      have hx_in_col : x ∈ annularCollarSet_A8 B.R_col :=
        ⟨by linarith [hrim.1], by linarith [hrim.1], hrim.2⟩
      have hx_in_cR : x ∈ closedAnnularCollarSet_A8 R' :=
        ⟨by linarith [hrim.1], hrim.1.le, hrim.2⟩
      rw [hdisjExt.interiorSupport_extend] at hx
      rcases hx with hxb | hxc
      · exact disjoint_left.mp B.collar_disj_bodyInt hx_in_col hxb
      · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
        rw [hchild_int t] at hxt
        exact disjoint_left.mp (hU_mod_disj_base t) (hst_int_U t hxt) (Or.inr hx_in_cR)
    have hx_ncol : x ∉ collar_3.support := by
      intro hcol
      have hx_in_col : x ∈ annularCollarSet_A8 B.R_col :=
        ⟨hcol.1, lt_trans hcol.2.1 hR'_lt, hcol.2.2⟩
      have hx_in_cR : x ∈ closedAnnularCollarSet_A8 R' :=
        ⟨hcol.1, hcol.2.1.le, hcol.2.2⟩
      rw [hdisjExt.interiorSupport_extend] at hx
      rcases hx with hxb | hxc
      · exact disjoint_left.mp B.collar_disj_bodyInt hx_in_col hxb
      · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
        rw [hchild_int t] at hxt
        exact disjoint_left.mp (hU_mod_disj_base t) (hst_int_U t hxt) (Or.inr hx_in_cR)
    exact ⟨⟨hK_tot_sub_Wraw (Or.inl (tower_3.nostrict hx)), hx_nrim⟩, hx_ncol⟩
  let ct_3 : CollaredTower W_3 :=
    { collar := collar_3
      tower := tower_3
      admissible := h_adm_3
      sameBoundary := hatt_tower3
      occupiesExterior := h_occ }
  -- Step 8: Verify the Stage-3 interior & terminal outlet image containment in `Ω_caps`!
  have hst3_int_sub : Φ_glued '' (ct_3.tower.interiorSupport \ B.bodyTower.interiorSupport) ⊆ Ω_caps := by
    rintro _ ⟨x, ⟨hx3, hxnb⟩, rfl⟩
    change x ∈ tower_3.interiorSupport at hx3
    rw [hdisjExt.interiorSupport_extend] at hx3
    rcases hx3 with hxb | hxc
    · exact (hxnb hxb).elim
    · obtain ⟨t, hxt⟩ := mem_iUnion.mp hxc
      rw [hchild_int t] at hxt
      rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hxt))]
      exact (hΦ_t_int t (mem_image_of_mem _ hxt)).2
  have hterm_sub : ∀ j : ct_3.tower.Terminal, Φ_glued '' (ct_3.tower.terminalBoundary j).support ⊆ Ω_caps := by
    intro j
    rintro _ ⟨x, hx, rfl⟩
    -- Every terminal boundary of `tower_3` is an outlet circle of some Level-3 `stage t`, which lies in `(stage t).interiorSupport`!
    rcases j with ⟨o₁, o₂, ⟨o₃, ⟨⟩⟩⟩
    let t : T := ⟨o₁, o₂, ()⟩
    have hx_out : x ∈ ((stage t).outletCircle o₃).support := hx
    have hx_int : x ∈ (stage t).interiorSupport :=
      Or.inl ((stage t).surface.outgoingBoundary_subset_interior o₃.1 hx_out)
    rw [hΦ_glued_eq_t t (hst_sub_Wts t ((stage t).nostrict hx_int))]
    exact (hΦ_t_int t (mem_image_of_mem _ hx_int)).2
  refine ⟨{
    W := W_3
    V := V_3
    openW := hW_3_open
    openV := hV_3_open
    Φ := Φ_glued
    Φ_inv := Φ_inv_3
    chart := chart_3
    Φ_eq_chart_symm := fun _ => rfl
    Φ_inv_eq_chart := fun _ => rfl
    Φ_smooth := hΦ_glued_cd.mono hW_3_sub_glued
    Φ_inv_smooth := hinv_cd_raw.mono hV_3_sub_raw
    Φ_bij := fun z hz => hΦ_glued_bij z (hW_3_sub_glued hz)
    V_sub := (image_mono hW_3_sub_glued).trans hΦ_glued_Ω
    R_col' := R'
    R_col'_gt_one := hR'_gt1
    R_col'_lt := hR'_lt
    ct := ct_3
    levels := h_levels_3
    attaching_germ := hatt_tower3
    collar_eq := rfl
    collar_bdy_eq := rfl
    body_sub_tower := hdisjExt.compatible.subset_graft
    Φ_eq_on_body := fun x hx => hΦ_glued_eq_body (hK_base_sub_Wbs (Or.inl hx))
    Φ_eq_on_collar := fun x hx =>
      hΦ_glued_eq_body (hK_base_sub_Wbs (Or.inr ⟨hx.1, hx.2.1.le, hx.2.2⟩))
    stage3_int_sub := hst3_int_sub
    terminal_outlets_sub := hterm_sub
  }⟩

/-- **Exact P1B-item-3 Specialization (`exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8`)**:
Applies `exists_threeLevel_collaredTower_chart_A8` directly to P1B's compiled `V3BalancedCoreCaps Q`
(first separating full frames via P1B's compiled `V3BalancedCoreCaps.exists_separatedFrames`),
landing all Stage-3 interiors and terminal outlets strictly inside `interior (N₀ k) ∩ OG.obstacleWExtᶜ`
so every terminal outlet feeds P1B's compiled `exists_secondLayer_controlledFills` directly! -/
theorem exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M} {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    {Q : P1BGeometricHandoffV3 OG N₀ G_W}
    (E : V3BalancedCoreCaps Q)
    (hE_pair : Pairwise (fun j j' : Σ k, Height2CapIndex (G_W k) =>
      Disjoint (range (E.cap j.1 j.2).disc.framing) (range (E.cap j'.1 j'.2).disc.framing)))
    (k : OG.κ) {U_body Ω : Set M}
    (hΩ_open : IsOpen Ω) (hU_sub_Ω : U_body ⊆ Ω)
    (hN₀_sub_Ω : N₀ k ⊆ Ω)
    (B : OAIBodyStagesWithOutletDisks_A8 (G_W k) U_body)
    (h_collar_disj_caps : ∀ t : B.bodyTower.Terminal,
      Disjoint ((E.cap k (B.capIndexEquiv t)).disc.extMap ''
          (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))))
        (B.Φ '' closedAnnularCollarSet_A8 ((1 + B.R_col) / 2)))
    (h_collar_match : ∀ t : B.bodyTower.Terminal,
      (B.Φ ∘ (B.bodyTower.terminalBoundary t).chart) =ᶠ[𝓝ˢ attachingCircle]
        ((E.cap k (B.capIndexEquiv t)).disc.extMap ∘ complexTwoToEuc4CLE_A8)) :
    Nonempty (A8ThreeLevelCollaredChart (G_W k) U_body Ω (interior (N₀ k) ∩ OG.obstacleWExtᶜ) B) := by
  have hΩ_caps_open : IsOpen (interior (N₀ k) ∩ OG.obstacleWExtᶜ) :=
    isOpen_interior.inter OG.isClosed_obstacleWExt.isOpen_compl
  let f : ∀ t : B.bodyTower.Terminal, CInfFramedDisc (height2CapBoundary (G_W k) (B.capIndexEquiv t)) :=
    fun t => (E.cap k (B.capIndexEquiv t)).disc
  have h_open_img_sub (t : B.bodyTower.Terminal) :
      (f t).extMap '' (euc2ProdToEuc4 '' (OpenD2 ×ˢ ({(0 : Euc2)} : Set Euc2))) ⊆
        (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩
    have hv0 : v = 0 := hv; subst hv0
    let p : StandardHandle := (⟨u, ball_subset_closedBall hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact ⟨p, hu, ((f t).extMap_eq p).symm⟩
  refine exists_threeLevel_collaredTower_chart_A8 P.orient (G_W k) hΩ_open hU_sub_Ω hΩ_caps_open B f
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h_collar_disj_caps ?_ h_collar_match
  · intro t u hu
    exact (E.cap k (B.capIndexEquiv t)).bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro t u hu v hv huv hEq
    -- By `SmoothCap4D.open_disj_bdy` and `FramedDiskBoundary.isEmbedding`, no double point lies on `S¹`!
    have hcore (w : Euc2) (hw : w ∈ ClosedD2) : discCoreMap4D (f t) w = (f t).core ⟨w, hw⟩ :=
      (f t).extMap_eq (⟨w, hw⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore u hu, hcore v hv] at hEq
    have hlt_u : ‖u‖ < 1 := by
      by_contra hnu
      have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hnu)
      have hv_le : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
      rcases hv_le.eq_or_lt with hv1 | hvlt
      · let pu : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
        have hbm : (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map pu =
            (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map pv := by
          rw [← (f t).agrees_boundary pu, ← (f t).agrees_boundary pv]
          exact hEq
        have hp_eq := (height2CapBoundary (G_W k) (B.capIndexEquiv t)).isEmbedding.injective hbm
        exact huv (congrArg (fun p : attachingRegion => p.1.1.1) hp_eq)
      · let pu : attachingRegion := ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
        have hmem_bdy : (f t).core ⟨v, hv⟩ ∈ Set.range (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map :=
          ⟨pu, ((f t).agrees_boundary pu).symm.trans hEq⟩
        have hmem_int : (f t).core ⟨v, hv⟩ ∈ (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
          ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hvlt, rfl⟩
        exact disjoint_left.mp (E.cap k (B.capIndexEquiv t)).open_disj_bdy hmem_int hmem_bdy
    have hlt_v : ‖v‖ < 1 := by
      by_contra hnv
      have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp hnv)
      let pv : attachingRegion := ⟨(⟨v, hv⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hv1⟩
      have hmem_bdy : (f t).core ⟨u, hu⟩ ∈ Set.range (height2CapBoundary (G_W k) (B.capIndexEquiv t)).map :=
        ⟨pv, ((f t).agrees_boundary pv).symm.trans hEq.symm⟩
      have hmem_int : (f t).core ⟨u, hu⟩ ∈ (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
        ⟨(⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt_u, rfl⟩
      exact disjoint_left.mp (E.cap k (B.capIndexEquiv t)).open_disj_bdy hmem_int hmem_bdy
    exact ⟨hlt_u, hlt_v⟩
  · intro t u hu v hv huv hEq
    have hcore (w : Euc2) (hw : w ∈ ClosedD2) : discCoreMap4D (f t) w = (f t).core ⟨w, hw⟩ :=
      (f t).extMap_eq (⟨w, hw⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore u hu, hcore v hv] at hEq
    exact isManifoldTransverseAt_of_sign_ne_zero_A8 P.orient
      (E.cap_sign k (B.capIndexEquiv t) ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEq)
  · intro t u hu v hv w hw h1 h2
    have hcore (z : Euc2) (hz : z ∈ ClosedD2) : discCoreMap4D (f t) z = (f t).core ⟨z, hz⟩ :=
      (f t).extMap_eq (⟨z, hz⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hcore u hu, hcore v hv] at h1
    rw [hcore u hu, hcore w hw] at h2
    by_cases huv : u = v; · exact Or.inl huv
    by_cases huw : u = w; · exact Or.inr (Or.inl huw)
    by_cases hvw : v = w; · exact Or.inr (Or.inr hvw)
    exact (E.cap_no_triple k (B.capIndexEquiv t) ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩
      (fun h => huv (congrArg Subtype.val h))
      (fun h => huw (congrArg Subtype.val h))
      (fun h => hvw (congrArg Subtype.val h)) h1 h2).elim
  · intro t; exact E.cap_balance k (B.capIndexEquiv t)
  · intro t
    have hcore_sub_frame : Set.range (f t).core ⊆ Set.range (f t).framing := by
      rintro _ ⟨u, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    exact (hcore_sub_frame.trans (E.cap_sub k (B.capIndexEquiv t))).trans hN₀_sub_Ω
  · intro t u hu
    have hmem : (f t).extMap (euc2ProdToEuc4 (u, 0)) ∈
        (f t).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} :=
      h_open_img_sub t ⟨euc2ProdToEuc4 (u, 0), ⟨(u, 0), ⟨mem_ball_zero_iff.mpr hu, rfl⟩, rfl⟩, rfl⟩
    exact ⟨E.cap_open_int k (B.capIndexEquiv t) hmem, E.cap_open_ext k (B.capIndexEquiv t) hmem⟩
  · intro t
    exact (E.cap_open_body k (B.capIndexEquiv t) k).mono_left (h_open_img_sub t)
  · intro t₁ t₂ hne
    have hne' : (⟨k, B.capIndexEquiv t₁⟩ : Σ l, Height2CapIndex (G_W l)) ≠ ⟨k, B.capIndexEquiv t₂⟩ := by
      intro hEq
      have h2 := eq_of_heq (Sigma.mk.inj_iff.mp hEq).2
      exact hne (B.capIndexEquiv.injective h2)
    exact (hE_pair hne').mono
      ((h_open_img_sub t₁).trans (image_subset_range _ _))
      ((h_open_img_sub t₂).trans (image_subset_range _ _))

end BodyStagesAndGluing

/-! ## Section 3: Dual-Sphere Meridian Witness & Propagation to Exterior Collar -/

section DualSphereMeridian

/-- **Dual-sphere trivial meridian propagation (`hasTrivialMeridian_of_dualSphere_and_rootPath_A8`)**:
Given ANY open `V ⊆ complexTwoSpace`, sheet set `W_supp`, a continuous dual sphere
`s : C(SphereS2, complexTwoSpace)` inside `V` hitting `W_supp` at a unique point `s p = x_hit`,
a transverse square `sq` matching `s ∘ patch` at `x_hit`, and a preconnected regular-sheet path
`P ⊆ V ∩ regularLocus W_supp` connecting `x_hit` to `x_col`, proves `HasTrivialMeridian V W_supp x_col`!

Unlike `meridianSupport_of_dualSphere_P1C`, this does NOT require `HasInessentialNeighborhood V (range s)`
(only `range s ⊆ V`, which is ALL `HasTrivialMeridian` needs for `P1CSecondLayerSeparated`!). -/
theorem hasTrivialMeridian_of_dualSphere_and_rootPath_A8
    {V W_supp : Set complexTwoSpace} {x_hit x_col : complexTwoSpace}
    (hV_open : IsOpen V)
    (s : C(SphereS2, complexTwoSpace)) (p : SphereS2)
    (hs_sub : Set.range s ⊆ V)
    (h_hit : s p = x_hit)
    (h_unique : ∀ u, s u ∈ W_supp → u = p)
    (h_reg : RegularSheetPoint W_supp x_hit)
    {f : coordinatePlane → complexTwoSpace}
    (sq : TransverseSquare W_supp x_hit f)
    (patch : coordinatePlane → SphereS2)
    (h_patch_cont : ContinuousOn patch centeredSquare)
    (h_patch_eq : EqOn f (s ∘ patch) centeredSquare)
    {P : Set complexTwoSpace}
    (hP_conn : IsPreconnected P)
    (hP_sub : P ⊆ V ∩ regularLocus W_supp)
    (h_hit_P : x_hit ∈ P)
    (h_col_P : x_col ∈ P) :
    HasTrivialMeridian V W_supp x_col := by
  have mapSq_s : MapsTo f centeredSquare (Set.range s) := fun u hu =>
    ⟨patch u, (h_patch_eq hu).symm⟩
  have mapSq_V : MapsTo f centeredSquare V := mapSq_s.mono_right hs_sub
  have perimeter := square_crossing.admissibleBoundary.compactOpenNhds
  let l : timeParameter → SphereS2 := patch ∘ rectangleLoop halfInterval halfInterval
  have hlc : Continuous l :=
    (h_patch_cont.mono sdiff_subset).comp_continuous perimeter.continuous perimeter.mapsInto
  have hlend : l 1 = l 0 := by simp [l]
  obtain ⟨gamma, hgamma, hfactor⟩ := exists_circle_factorization hlc hlend
  let g : C(BoundaryS1, SphereS2) := ⟨gamma, hgamma⟩
  have hmiss (z : BoundaryS1) : g z ≠ p := by
    obtain ⟨t, rfl⟩ := planeCircleParam_surj z
    change gamma (planeCircleParam t) ≠ p
    rw [← show l t = gamma (planeCircleParam t) from congrFun hfactor t]
    intro eq
    have hq := perimeter.mapsInto t
    exact sq.avoids hq (by
      rw [h_patch_eq hq.1]
      change s (l t) ∈ W_supp
      rw [eq, h_hit]
      exact h_reg.mem_support)
  obtain ⟨F, hb, hfmiss⟩ := exists_puncturedSphere_meridianFill p g hmiss
  let L := Set.range s \ W_supp
  let gl : BoundaryS1 → L := fun z =>
    ⟨s (g z), ⟨⟨_, rfl⟩, fun h => hmiss z (h_unique _ h)⟩⟩
  let Dl : ClosedD2 → L := fun u =>
    ⟨s (F u), ⟨⟨_, rfl⟩, fun h => hfmiss u (h_unique _ h)⟩⟩
  have hd : HasDiskExtension gl := by
    refine ⟨Dl, (s.continuous.comp F.continuous).subtype_mk _, ?_⟩
    funext z
    apply Subtype.ext
    exact congrArg s (hb z)
  have h_kills_s : TransverseSquare.KillsMeridianAt L f := by
    apply sq.finiteDisjointSupports_trivialTransport mapSq_s
    intro D _ H hH
    have hHL : IsPathTransport (univ : Set L) (fun q => H (Subtype.val ∘ q)) :=
      hH.pullback continuous_subtype_val.continuousOn (fun q _ => q.2)
    have he := hd.trivialForAllTransports _ hHL
    change H (Subtype.val ∘ (gl ∘ planeCircleParam)) = 1 at he
    have heq : Subtype.val ∘ (gl ∘ planeCircleParam) =
        f ∘ rectangleLoop halfInterval halfInterval := by
      funext t
      change s (gamma (planeCircleParam t)) = f (rectangleLoop halfInterval halfInterval t)
      rw [← show l t = gamma (planeCircleParam t) from congrFun hfactor t]
      exact (h_patch_eq (perimeter.mapsInto t).1).symm
    rwa [heq] at he
  have h_kills_V : TransverseSquare.KillsMeridianAt (V \ W_supp) f := fun hH =>
    h_kills_s (hH.restrict (sdiff_subset_sdiff_left hs_sub))
  have h_hit_mer : HasTrivialMeridian V W_supp x_hit :=
    sq.trivialMeridian (hV_open.mem_nhds (hP_sub h_hit_P).1) mapSq_V h_reg h_kills_V
  exact h_hit_mer.propagate_connected hV_open hP_conn hP_sub h_hit_P x_col h_col_P

end DualSphereMeridian

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.annularCollar_A8
#print axioms Poincare4DModern.Core.exists_separated_open_nbhds_of_closure_disjoint_A8
#print axioms Poincare4DModern.Core.exists_threeLevel_collaredTower_chart_A8
#print axioms Poincare4DModern.Core.exists_threeLevel_collaredTower_chart_of_V3BalancedCoreCaps_A8
#print axioms Poincare4DModern.Core.hasTrivialMeridian_of_dualSphere_and_rootPath_A8
