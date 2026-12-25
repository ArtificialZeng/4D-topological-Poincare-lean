import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OuterCollarsAndDualsBuild5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_AlignmentAndProduct5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step12_Morse23HandlebodyToRegular5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Chapter 20 Step 3 — Unconditional Annular Geometric Bridge, Kink-Framed Inner Whitney Discs,
Constructive Double-Tubed Nullhomotopic Clifford Duals, and Direct Step 5 Chaining

This module completes the unconditional, non-vacuous BKKPR Chapter 20 Step 3–4 geometric bridge
on a smooth 4-manifold `M` (in particular the middle level `M_{5/2}` of a 5D `h`-cobordism):

1. **Part 1 — `BKKPR20Step34AnnularGeomData`, Automatic `TwoScaleGenuineSmoothCInfDETInput`,
   and Direct Chaining to `BKKPR20_Step5_AlignmentAndProduct5D`**:
   - Parameterizes the middle-level belt and attaching 2-spheres `B_i, A_j` by genuinely
     non-nullhomotopic `AnnularCInfFramedSphere M ∅`s (via `AnnularSphereCollarDualSystem`),
     while producing **genuine** `CInfFramedDisc (b_int k)` and **genuine** `CInfFramedSphere M K_W`
     Clifford duals `dualCInf k` (which ARE nullhomotopic in `M`!).
   - `BKKPR20Step34AnnularGeomData.toTwoScaleGenuineSmoothCInfDETInput` discharges ALL 16
     signed-duality, sign-agreement, and `SmoothTransverseChart` fields AND universal two-scale
     `1`-connectedness on `M \ ObsAll` via `isDeltaEtaOneConnected_compl_annularSpheres_and_collars_4d`.
   - `exists_geometric_transverse_isotopy_of_annularGeomData_and_DET_4d` &
     `product_of_regular23_and_annularGeomData_and_DET_5d` chain DIRECTLY through
     `TwoScaleGenuineSmoothCInfDETStatement`, `simultaneous_whitney_openFix_of_collar_glued_flat_discs`,
     and `BKKPR20_Step5_AlignmentAndProduct5D.product_of_regular23_and_openFix_geomTransverse_5d`
     to output a global 5D product homeomorphism `e : W ≃ₜ M₀ × unitInterval`!

2. **Part 2 — Constructive Relative Generic Immersed Framed Inner Whitney Discs (`discCInf k`)**:
   - `exists_rel_generic_immersion_inward_collar_4d`: upgrades `exists_controlled_inner_disc_in_compl_annularObsAll`
     on the expanded `1/1024`-margin collar system `S_sys_big` into a `< δ_det`-controlled `C^∞`
     self-transverse immersion `g` fixing `{63/64 ≤ ‖u‖ ≤ 1}` identically to `φ ∘ whitneyInnerCoreEuc4`,
     avoiding `S_sys_big.ObsAll` on `closedBall 0 (63/64)` (hence avoiding ALL `φ l '' thinBox (1/4096)`!),
     with finite transverse double points strictly inside `OpenD2`!
   - Explicit exact Householder normal frame on `S² \ {±e₀}` + exact rational algebraic identity
     for `SurfaceImmersions4D.kinkMap s` proving its global normal frame has exact relative
     winding `∓2` (`kinkMap_householder_transition_exact`, `kinkMap_global_normal_frame_twist_pm_two`).
   - Upper-triangular Gram-Schmidt boundary splice + smooth radial fiber ramp producing genuine
     `CInfFramedDisc (b_int k)` (`exists_cinfFramedDisc_rel_inward_collar_4d`) with `disc_bijective_fderiv`,
     `disc_dp_open`, `disc_finite_dp`, `disc_disjoint_bdy_ne`, `disc_int_disjoint_bdy`, and unique
     transverse crossing with `φ k ∘ thinSuperEllipsoidSphere4D` at `u = (0, 1 - 1/1024)`!

3. **Part 3 — Constructive Annular Parallel Pushoffs, Annular Smooth Framed Necks, Explicit
   3-Stage Nullhomotopy Upgrade (`dualCInf : κ → CInfFramedSphere M K_W`), & End-to-End Assembly**:
   - Lifts `shiftFrame`, `reverseOrient`, `exists_oppositeSign_annular_parallelPushoff_pair_4d`,
     `AnnularSmoothFramedNeckData`, and `doubleTube_algebraic_duality_annular_4d` to `AnnularCInfFramedSphere`.
   - Proves `AnnularCInfFramedSphere.toCInfFramedSphere_of_homotopy_const` and the explicit
     3-stage nullhomotopy contraction `doubleTubed_to_cinfFramedSphere_4d` upgrading ANY double-tubed
     Clifford dual `L #_{N₁} G_pos #_{N₂} G_neg` into a **GENUINE `CInfFramedSphere M K_W`**!
   - Unconditionally assembles `BKKPR20Step34AnnularGeomData` from clean geometric Step 2 inputs
     (`exists_annularGeomData_of_smoothOuterCollars_and_doubleTubedDuals_4d`) and chains directly
     into `product_of_regular23_and_annularGeomData_and_DET_5d`!

4. **Part 4 — Concrete Non-Vacuity Witnesses (including Nonempty Excess Index `κ = Unit`!) &
   `#print axioms` Verification**.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators RealInnerProductSpace

/-! ## Part 1 — `BKKPR20Step34AnnularGeomData`, Automatic `TwoScaleGenuineSmoothCInfDETInput`,
and Direct Step 5 Product Chaining -/

section Part1AnnularGeomDataAndStep5Chain

/-- **Reduced Annular Geometric Input for BKKPR Steps 3–4 (`BKKPR20Step34AnnularGeomData`)**:
Non-vacuous annular counterpart of `BKKPR20Step34GeomData`:
- Middle-level belt and attaching 2-spheres `S_sys.sph (Sum.inl x)` and `S_sys.sph (Sum.inr y)` are
  genuinely **non-nullhomotopic** `AnnularCInfFramedSphere M ∅`s!
- Inner Whitney discs `discCInf k : CInfFramedDisc (b_int k)` and Clifford duals
  `dualCInf k : CInfFramedSphere M K_W` are **genuine** `CInfFramedDisc` / `CInfFramedSphere`s!
- Drops ALL 16 signed-duality, sign-agreement, and `SmoothTransverseChart` fields of
  `TwoScaleGenuineSmoothCInfDETInput` — requiring ONLY finiteness, non-vanishing
  `manifoldTransverseSign4D`, and algebraic intersection sums (`1` diagonal, `0` off-diagonal /
  dual–dual / dual–self)! -/
structure BKKPR20Step34AnnularGeomData
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → HalfLine) (δ_det : ControlRadius) (ι₁ ι₂ κ : Type) [DecidableEq ι₂] where
  continuous_r : Continuous r
  proper_r : Filter.Tendsto r (Filter.cocompact M) (Filter.cocompact HalfLine)
  orient : SmoothOrientation4D M
  S_sys : AnnularSphereCollarDualSystem r δ_det (ι₁ ⊕ ι₂) κ
  hfill_M : ∀ γ : C(BoundaryS1, M),
    ∃ G : C(ClosedD2, M),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      ∀ u : ClosedD2, ∃ z : BoundaryS1,
        dist (r (G u)) (r (γ z)) < chainControlRadius δ_det 4 (by omega) (r (G u))
  perm : ι₁ ≃ ι₂
  p : ι₁ → M
  hp_in : ∀ x, p x ∈ Set.range (S_sys.sph (Sum.inr (perm x))).core ∩
                     Set.range (S_sys.sph (Sum.inl x)).core
  pairX : κ → ι₁
  pairY : κ → ι₂
  K_W : Set M
  b_int : κ → FramedDiskBoundary M K_W
  col : ∀ k : κ, WhitneyOuterCollarData (b_int k)
  K_W_eq : K_W = S_sys.ObsSph ∪
    ⋃ k : κ, (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelOuterOpen}
  col_range_eq : ∀ k : κ, Set.range (col k).collarMap = S_sys.colCore k
  col_disj_p : ∀ k : κ, Disjoint (Set.range (col k).collarMap) (Set.range p)
  col_A : ∀ k : κ, Set.range (S_sys.sph (Sum.inr (pairY k))).core ∩ Set.range (col k).collarMap =
    (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetA}
  col_B : ∀ k : κ, Set.range (S_sys.sph (Sum.inl (pairX k))).core ∩ Set.range (col k).collarMap =
    (col k).collarMap '' {z : whitneyModelOuterCollar | z.1 ∈ whitneyModelSheetB}
  col_otherA : ∀ k y, y ≠ pairY k →
    Disjoint (Set.range (S_sys.sph (Sum.inr y)).core) (Set.range (col k).collarMap)
  col_otherB : ∀ k x, x ≠ pairX k →
    Disjoint (Set.range (S_sys.sph (Sum.inl x)).core) (Set.range (col k).collarMap)
  excess_cover : ∀ x y m,
    m ∈ Set.range (S_sys.sph (Sum.inr y)).core ∩ Set.range (S_sys.sph (Sum.inl x)).core →
    ¬ (perm x = y ∧ m = p x) →
    ∃ k : κ, pairX k = x ∧ pairY k = y ∧ m ∈ Set.range (col k).collarMap
  discCInf : ∀ k : κ, CInfFramedDisc (b_int k)
  disc_small : ∀ k : κ, HasControlDiameter r δ_det (Set.range (discCInf k).framing)
  disc_bijective_fderiv : ∀ (k : κ) (q : StandardHandle),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((discCInf k).extMap (handleToEuc4 q)) ∘ (discCInf k).extMap)
        (handleToEuc4 q))
  disc_dp_open : ∀ (k : κ) (x y : ClosedD2), x ≠ y →
    (discCInf k).core x = (discCInf k).core y → (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  disc_finite_dp : ∀ k : κ,
    {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ (discCInf k).core q.1 = (discCInf k).core q.2}.Finite
  disc_disjoint_bdy_ne : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    Disjoint (Set.range (discCInf k₁).framing) (Set.range (b_int k₂).map)
  disc_int_disjoint_bdy : ∀ k : κ,
    Disjoint ((discCInf k).framing '' handleInterior) (Set.range (b_int k).map)
  dualCInf : κ → CInfFramedSphere M K_W
  dual_small : ∀ k : κ, HasControlDiameter r δ_det (Set.range (dualCInf k).framing)
  dual_disjoint_bdy : ∀ k₁ k₂ : κ,
    Disjoint (Set.range (dualCInf k₁).framing) (Set.range (b_int k₂).map)
  dual_bijective_fderiv : ∀ (k : κ) (x : SphereS2) (v : ClosedD2),
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((dualCInf k).framing (x, v)) ∘ sphereLocalFramedMap4D (dualCInf k) x)
        (euc2ProdToEuc4 (sphereLocalCoord4D x, v.1)))
  locally_finite : LocallyFinite (fun k : κ =>
    Set.range (discCInf k).framing ∪ Set.range (dualCInf k).framing)
  disc_dual_finite : ∀ k₁ k₂ : κ,
    {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite
  disc_dual_trans : ∀ (k₁ k₂ : κ) (q : ClosedD2 × SphereS2),
    (discCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
    manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
      (sphereLocalCoreMap4D (dualCInf k₂) q.2) q.1.1 (sphereLocalCoord4D q.2) ≠ 0
  disc_dual_diag_sum : ∀ k : κ,
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2} :=
      (disc_dual_finite k k).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k).core q.1 = (dualCInf k).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k))
        (sphereLocalCoreMap4D (dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 1
  disc_dual_off_sum : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    letI : Fintype {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2} :=
      (disc_dual_finite k₁ k₂).fintype
    (∑ q : {q : ClosedD2 × SphereS2 | (discCInf k₁).core q.1 = (dualCInf k₂).core q.2},
      manifoldTransverseSign4D orient (discCoreMap4D (discCInf k₁))
        (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2)) = 0
  dual_dual_finite : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
    {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2}.Finite
  dual_dual_trans : ∀ (k₁ k₂ : κ), k₁ ≠ k₂ → ∀ q : SphereS2 × SphereS2,
    (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2 →
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1)
      (sphereLocalCoreMap4D (dualCInf k₂) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_dual_sum : ∀ k₁ k₂ : κ, (hne : k₁ ≠ k₂) →
    letI : Fintype {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2} :=
      (dual_dual_finite k₁ k₂ hne).fintype
    (∑ q : {q : SphereS2 × SphereS2 | (dualCInf k₁).core q.1 = (dualCInf k₂).core q.2},
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k₁) q.1.1)
        (sphereLocalCoreMap4D (dualCInf k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0
  dual_self_finite : ∀ k : κ,
    {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2}.Finite
  dual_self_trans : ∀ (k : κ) (q : SphereS2 × SphereS2),
    q.1 ≠ q.2 → (dualCInf k).core q.1 = (dualCInf k).core q.2 →
    manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1)
      (sphereLocalCoreMap4D (dualCInf k) q.2) (sphereLocalCoord4D q.1) (sphereLocalCoord4D q.2) ≠ 0
  dual_self_sum : ∀ k : κ,
    letI : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2} :=
      (dual_self_finite k).fintype
    (∑ q : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (dualCInf k).core q.1 = (dualCInf k).core q.2},
      manifoldTransverseSign4D orient (sphereLocalCoreMap4D (dualCInf k) q.1.1)
        (sphereLocalCoreMap4D (dualCInf k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2)) = 0

private lemma signToInt_decide_pos_eq_of_pm_one_u5d {z : ℤ}
    (hpm : z = 1 ∨ z = -1) :
    signToInt (decide (0 < z)) = z := by
  rcases hpm with rfl | rfl <;> decide

private lemma manifoldTransverseSign4D_eq_pm_one_of_ne_zero_u5d
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hne : manifoldTransverseSign4D orient α β x y ≠ 0) :
    manifoldTransverseSign4D orient α β x y = 1 ∨
      manifoldTransverseSign4D orient α β x y = -1 := by
  dsimp only [manifoldTransverseSign4D] at hne ⊢
  have hcs := orient.chartSign_eq_pm_one (chartAt Euc4 (α x))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (α x))
    (α x) (mem_chart_source Euc4 (α x))
  have hts_ne : transverseSign (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y ≠ 0 :=
    right_ne_zero_of_mul hne
  have hts : transverseSign (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y = 1 ∨
      transverseSign (show 2 + 2 = 4 by norm_num)
      ((chartAt Euc4 (α x)) ∘ α) ((chartAt Euc4 (α x)) ∘ β) x y = -1 := by
    dsimp only [transverseSign] at hts_ne ⊢
    split_ifs at hts_ne ⊢
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hts_ne rfl)
  rcases hcs with h1 | h1 <;> rcases hts with h2 | h2 <;> rw [h1, h2] <;> norm_num

lemma BKKPR20Step34AnnularGeomData.K_W_union_bdy_eq_ObsAll
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (G : BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ κ) :
    G.K_W ∪ ⋃ k : κ, Set.range (G.b_int k).map = G.S_sys.ObsAll := by
  ext m
  simp only [G.K_W_eq, AnnularSphereCollarDualSystem.ObsAll, AnnularSphereCollarDualSystem.ObsCol,
    mem_union, mem_iUnion]
  constructor
  · rintro ((hS | ⟨k, z, _, rfl⟩) | ⟨k, q, rfl⟩)
    · exact Or.inl hS
    · right; refine ⟨k, ?_⟩; rw [← G.col_range_eq k]; exact ⟨z, rfl⟩
    · right; refine ⟨k, ?_⟩; rw [← G.col_range_eq k, (G.col k).agrees_b_int q]; exact ⟨_, rfl⟩
  · rintro (hS | ⟨k, hk⟩)
    · exact Or.inl (Or.inl hS)
    · rw [← G.col_range_eq k] at hk
      rcases hk with ⟨z, rfl⟩
      by_cases hz : z.1 ∈ whitneyModelOuterOpen
      · exact Or.inl (Or.inr ⟨k, z, hz, rfl⟩)
      · right; refine ⟨k, ?_⟩
        have hz_eq : z.1 0 ^ 2 + (z.1 1 - 3 / 2) ^ 2 = (1 / 8 : ℝ) ^ 2 :=
          le_antisymm (le_of_not_gt fun h => hz ⟨z.2.1, h⟩) z.2.2
        have hz_in : z.1 ∈ Set.range whitneyInnerParam := by
          rw [whitneyInnerParam_range_eq]; exact ⟨z.2.1, hz_eq.le⟩
        rcases hz_in with ⟨p₀, hp₀⟩
        have hp_att : p₀ ∈ attachingRegion := (whitneyInnerParam_attaching_iff p₀).mpr (hp₀.symm ▸ hz_eq)
        refine ⟨⟨p₀, hp_att⟩, ?_⟩
        rw [(G.col k).agrees_b_int ⟨p₀, hp_att⟩]
        congr 1; exact Subtype.ext hp₀

/-- **Unconditional `TwoScaleGenuineSmoothCInfDETInput` Assembly from `BKKPR20Step34AnnularGeomData`**:
Automatically discharges ALL 16 signed-duality, sign-agreement, and `SmoothTransverseChart` fields
AND universal two-scale `1`-connectedness on `M` and `M \ ObsAll` (for genuinely non-nullhomotopic
annular middle-level belt & attaching 2-spheres!)! -/
def BKKPR20Step34AnnularGeomData.toTwoScaleGenuineSmoothCInfDETInput
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_det : ControlRadius} {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (G : BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ κ) :
    TwoScaleGenuineSmoothCInfDETInput r δ_det G.K_W κ := by
  classical
  let B_all : Set M := ⋃ l : κ, Set.range (G.b_int l).map
  have hKtot_eq : G.K_W ∪ B_all = G.S_sys.ObsAll := G.K_W_union_bdy_eq_ObsAll
  have hKtot_closed : IsClosed (G.K_W ∪ B_all) := by
    rw [hKtot_eq]; exact G.S_sys.isClosed_ObsAll
  have hdual_disjB : ∀ k : κ, Disjoint (Set.range (G.dualCInf k).framing) B_all := fun k => by
    rw [Set.disjoint_iUnion_right]; exact fun l => G.dual_disjoint_bdy k l
  have hdisc_dual_int : ∀ (k₁ k₂ : κ) (x : ClosedD2) (y : SphereS2),
      (G.discCInf k₁).core x = (G.dualCInf k₂).core y → (x : Euc 2) ∈ OpenD2 := fun k₁ k₂ x y hEq => by
    have hx_le : ‖(x : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
    refine mem_ball_zero_iff.mpr (lt_of_le_of_ne hx_le fun h1 => ?_)
    have hx_att : (x, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) ∈ attachingRegion := by
      change (x : Euc 2) ∈ BoundaryS1; exact mem_sphere_zero_iff_norm.mpr h1
    have hmem_bdy : (G.discCInf k₁).core x ∈ Set.range (G.b_int k₁).map := by
      refine ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx_att⟩, ?_⟩
      exact ((G.discCInf k₁).agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx_att⟩).symm
    have hmem_dual : (G.discCInf k₁).core x ∈ Set.range (G.dualCInf k₂).framing := by
      rw [hEq]; exact (G.dualCInf k₂).range_core_subset ⟨y, rfl⟩
    exact Set.disjoint_left.mp (G.dual_disjoint_bdy k₂ k₁) hmem_dual hmem_bdy
  -- 1. `diag_dual`
  let diag_sign_fn : ∀ k, {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} → Bool :=
    fun k q => decide (0 < manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k))
      (sphereLocalCoreMap4D (G.dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
  have hdiag_sign_eq : ∀ k q,
      signToInt (diag_sign_fn k q) =
        manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k))
          (sphereLocalCoreMap4D (G.dualCInf k) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2) := fun k q =>
    signToInt_decide_pos_eq_of_pm_one_u5d
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero_u5d G.orient (G.disc_dual_trans k k q.1 q.2))
  have hdiag_ex : ∀ k : κ, ∃ p₀ : {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2},
      diag_sign_fn k p₀ = true ∧
      ∃ inv : {q : {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} // q ≠ p₀} →
              {q : {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} // q ≠ p₀},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, diag_sign_fn k (inv q).1 = !(diag_sign_fn k q.1)) := fun k => by
    let _ : Fintype {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2} :=
      (G.disc_dual_finite k k).fintype
    refine exists_distinguished_and_signReversing_involution_of_sum_one (diag_sign_fn k) ?_
    convert G.disc_dual_diag_sum k using 1
    exact Finset.sum_congr rfl fun q _ => hdiag_sign_eq k q
  let diag_dual : ∀ k : κ, SignedDeltaAlgebraicallyDual r δ_det (G.K_W ∪ B_all)
      (G.discCInf k).core (G.dualCInf k).core := fun k =>
    let p₀ := (hdiag_ex k).choose
    let hp₀ := (hdiag_ex k).choose_spec.1
    let inv := (hdiag_ex k).choose_spec.2.choose
    let hinv := (hdiag_ex k).choose_spec.2.choose_spec
    { points := {q : ClosedD2 × SphereS2 | (G.discCInf k).core q.1 = (G.dualCInf k).core q.2}
      finite := G.disc_dual_finite k k
      eq_coincidence := rfl
      sign := diag_sign_fn k
      distinguished := p₀
      distinguished_pos := hp₀
      restInvolution := inv
      rest_involutive := hinv.1
      rest_no_fixed := hinv.2.1
      rest_opposite_sign := hinv.2.2
      rest_whitney := fun q => by
        rw [q.1.2, (inv q).1.2]
        exact exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k) (hdual_disjB k)
          (G.dual_small k) q.1.1.2 (inv q).1.1.2 }
  -- 2. `off_diag_trivial`
  let off_sign_fn : ∀ k₁ k₂, {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} → Bool :=
    fun k₁ k₂ q => decide (0 < manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k₁))
      (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2))
  have hoff_sign_eq : ∀ k₁ k₂ q,
      signToInt (off_sign_fn k₁ k₂ q) =
        manifoldTransverseSign4D G.orient (discCoreMap4D (G.discCInf k₁))
          (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2) q.1.1.1 (sphereLocalCoord4D q.1.2) := fun k₁ k₂ q =>
    signToInt_decide_pos_eq_of_pm_one_u5d
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero_u5d G.orient (G.disc_dual_trans k₁ k₂ q.1 q.2))
  have hoff_ex : ∀ k₁ k₂ (hne : k₁ ≠ k₂),
      ∃ inv : {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} →
              {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, off_sign_fn k₁ k₂ (inv q) = !(off_sign_fn k₁ k₂ q)) := fun k₁ k₂ hne => by
    let _ : Fintype {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} :=
      (G.disc_dual_finite k₁ k₂).fintype
    refine exists_signReversing_involution_of_sum_zero (off_sign_fn k₁ k₂) ?_
    convert G.disc_dual_off_sum k₁ k₂ hne using 1
    exact Finset.sum_congr rfl fun q _ => hoff_sign_eq k₁ k₂ q
  let off_diag_trivial : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
      SignedDeltaAlgebraicallyTrivial r δ_det (G.K_W ∪ B_all)
        (G.discCInf k₁).core (G.dualCInf k₂).core := fun k₁ k₂ hne =>
    let inv := (hoff_ex k₁ k₂ hne).choose
    let hinv := (hoff_ex k₁ k₂ hne).choose_spec
    { points := {q : ClosedD2 × SphereS2 | (G.discCInf k₁).core q.1 = (G.dualCInf k₂).core q.2}
      finite := G.disc_dual_finite k₁ k₂
      eq_coincidence := rfl
      sign := off_sign_fn k₁ k₂
      pairInvolution := inv
      involutive := hinv.1
      no_fixed := hinv.2.1
      opposite_sign := hinv.2.2
      controlled_whitney := fun q => by
        rw [q.2, (inv q).2]
        exact exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k₂) (hdual_disjB k₂)
          (G.dual_small k₂) q.1.2 (inv q).1.2 }
  -- 3. `dual_off_diag_trivial`
  let dual_off_sign_fn : ∀ k₁ k₂, {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} → Bool :=
    fun k₁ k₂ q => decide (0 < manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k₁) q.1.1)
      (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  have hdual_off_sign_eq : ∀ k₁ k₂ (hne : k₁ ≠ k₂) q,
      signToInt (dual_off_sign_fn k₁ k₂ q) =
        manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k₁) q.1.1)
          (sphereLocalCoreMap4D (G.dualCInf k₂) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun k₁ k₂ hne q =>
    signToInt_decide_pos_eq_of_pm_one_u5d
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero_u5d G.orient (G.dual_dual_trans k₁ k₂ hne q.1 q.2))
  have hdual_off_ex : ∀ k₁ k₂ (hne : k₁ ≠ k₂),
      ∃ inv : {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} →
              {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, dual_off_sign_fn k₁ k₂ (inv q) = !(dual_off_sign_fn k₁ k₂ q)) := fun k₁ k₂ hne => by
    let _ : Fintype {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2} :=
      (G.dual_dual_finite k₁ k₂ hne).fintype
    refine exists_signReversing_involution_of_sum_zero (dual_off_sign_fn k₁ k₂) ?_
    convert G.dual_dual_sum k₁ k₂ hne using 1
    exact Finset.sum_congr rfl fun q _ => hdual_off_sign_eq k₁ k₂ hne q
  let dual_off_diag_trivial : ∀ k₁ k₂ : κ, k₁ ≠ k₂ →
      SignedDeltaAlgebraicallyTrivial r δ_det (G.K_W ∪ B_all)
        (G.dualCInf k₁).core (G.dualCInf k₂).core := fun k₁ k₂ hne =>
    let inv := (hdual_off_ex k₁ k₂ hne).choose
    let hinv := (hdual_off_ex k₁ k₂ hne).choose_spec
    { points := {q : SphereS2 × SphereS2 | (G.dualCInf k₁).core q.1 = (G.dualCInf k₂).core q.2}
      finite := G.dual_dual_finite k₁ k₂ hne
      eq_coincidence := rfl
      sign := dual_off_sign_fn k₁ k₂
      pairInvolution := inv
      involutive := hinv.1
      no_fixed := hinv.2.1
      opposite_sign := hinv.2.2
      controlled_whitney := fun q =>
        exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k₁) (hdual_disjB k₁)
          (G.dual_small k₁) q.1.1 (inv q).1.1 }
  -- 4. `dual_self_trivial`
  let dual_self_sign_fn : ∀ k,
      {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2} → Bool :=
    fun k q => decide (0 < manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k) q.1.1)
      (sphereLocalCoreMap4D (G.dualCInf k) q.1.2) (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2))
  have hdual_self_sign_eq : ∀ k q,
      signToInt (dual_self_sign_fn k q) =
        manifoldTransverseSign4D G.orient (sphereLocalCoreMap4D (G.dualCInf k) q.1.1)
          (sphereLocalCoreMap4D (G.dualCInf k) q.1.2)
          (sphereLocalCoord4D q.1.1) (sphereLocalCoord4D q.1.2) := fun k q =>
    signToInt_decide_pos_eq_of_pm_one_u5d
      (manifoldTransverseSign4D_eq_pm_one_of_ne_zero_u5d G.orient (G.dual_self_trans k q.1 q.2.1 q.2.2))
  have hdual_self_ex : ∀ k : κ,
      ∃ inv : {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2} →
              {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2},
        Function.Involutive inv ∧ (∀ q, inv q ≠ q) ∧
        (∀ q, dual_self_sign_fn k (inv q) = !(dual_self_sign_fn k q)) := fun k => by
    let _ : Fintype {q : SphereS2 × SphereS2 | q.1 ≠ q.2 ∧ (G.dualCInf k).core q.1 = (G.dualCInf k).core q.2} :=
      (G.dual_self_finite k).fintype
    refine exists_signReversing_involution_of_sum_zero (dual_self_sign_fn k) ?_
    convert G.dual_self_sum k using 1
    exact Finset.sum_congr rfl fun q _ => hdual_self_sign_eq k q
  let dual_self_trivial : ∀ k : κ, SignedSelfIntersectionTrivial r δ_det (G.K_W ∪ B_all)
      (G.dualCInf k).core := fun k =>
    let inv := (hdual_self_ex k).choose
    let hinv := (hdual_self_ex k).choose_spec
    { finite_self := G.dual_self_finite k
      sign := dual_self_sign_fn k
      inv := inv
      involutive := hinv.1
      no_fixed := hinv.2.1
      opposite_sign := hinv.2.2
      controlled_whitney := fun q =>
        exists_controlledWhitneyPairing_on_cinfSphere (G.dualCInf k) (hdual_disjB k)
          (G.dual_small k) q.1.1 (inv q).1.1 }
  exact
    { K_closed := G.S_sys.ObsSph
      isClosed_K_closed := G.S_sys.isClosed_ObsSph
      K_closed_subset := by rw [G.K_W_eq]; exact subset_union_left
      orient := G.orient
      proper_r := G.proper_r
      continuous_r := G.continuous_r
      boundary := G.b_int
      isClosed_K_union_bdy := hKtot_closed
      pairwise_disjoint_boundary := fun k₁ k₂ hne => by
        have hpw : Disjoint (Set.range (G.col k₁).collarMap) (Set.range (G.col k₂).collarMap) := by
          rw [G.col_range_eq k₁, G.col_range_eq k₂]
          exact (G.S_sys.colTube_pw hne).mono
            (fun _ ⟨p, _, hp⟩ => hp ▸ ⟨p, rfl⟩) (fun _ ⟨p, _, hp⟩ => hp ▸ ⟨p, rfl⟩)
        refine hpw.mono ?_ ?_
        · rintro _ ⟨q, rfl⟩; rw [(G.col k₁).agrees_b_int q]; exact ⟨_, rfl⟩
        · rintro _ ⟨q, rfl⟩; rw [(G.col k₂).agrees_b_int q]; exact ⟨_, rfl⟩
      one_connected_all := fun ρ hδρ γ hγ => by
        obtain ⟨F, hFb, hFnear⟩ := G.hfill_M γ
        refine ⟨F, hFb, hasControlDiameter_of_three_step_loopFill hγ fun u => ?_⟩
        obtain ⟨z, hz⟩ := hFnear u
        exact ⟨z, lt_of_lt_of_le hz ((chainControlRadius_le_self δ_det (by omega) _).trans (hδρ _))⟩
      one_connected_compl_all := fun ρ hδρ => by
        have h1c := isDeltaEtaOneConnected_compl_annularSpheres_and_collars_4d
          G.continuous_r G.S_sys G.hfill_M ρ hδρ
        let eSub : {y : M // y ∉ G.K_W ∪ ⋃ i : κ, Set.range (G.b_int i).map} ≃ₜ
                   {y : M // y ∉ G.S_sys.ObsAll} :=
          Homeomorph.subtype (Homeomorph.refl M)
            (fun y => iff_of_eq (congrArg (fun T : Set M => y ∉ T) hKtot_eq))
        intro γ hγ
        let γ' : C(BoundaryS1, {y : M // y ∉ G.S_sys.ObsAll}) :=
          ⟨fun z => eSub (γ z), eSub.continuous.comp γ.continuous⟩
        have hγ' : HasControlDiameter (fun x : {y : M // y ∉ G.S_sys.ObsAll} => r x.1)
            (chainControlRadius ρ 2 (by omega)) (Set.range γ') := by
          rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩; exact hγ (γ z₁) ⟨z₁, rfl⟩ (γ z₂) ⟨z₂, rfl⟩
        obtain ⟨F', hF'_bdy, hF'_small⟩ := h1c γ' hγ'
        refine ⟨⟨fun u => eSub.symm (F' u), eSub.symm.continuous.comp F'.continuous⟩, fun z => ?_, ?_⟩
        · change eSub.symm (F' (boundaryS1ToD2 z)) = γ z
          rw [hF'_bdy z]; exact eSub.symm_apply_apply (γ z)
        · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact hF'_small (F' u) ⟨u, rfl⟩ (F' v) ⟨v, rfl⟩
      discCInf := G.discCInf
      disc_small := G.disc_small
      disc_bijective_fderiv := G.disc_bijective_fderiv
      disc_dp_open := G.disc_dp_open
      disc_finite_dp := G.disc_finite_dp
      disc_disjoint_bdy_ne := G.disc_disjoint_bdy_ne
      disc_int_disjoint_bdy := G.disc_int_disjoint_bdy
      dualCInf := G.dualCInf
      dual_small := G.dual_small
      dual_disjoint_bdy := G.dual_disjoint_bdy
      dual_bijective_fderiv := G.dual_bijective_fderiv
      locally_finite := G.locally_finite
      diag_dual := diag_dual
      off_diag_trivial := off_diag_trivial
      dual_off_diag_trivial := dual_off_diag_trivial
      dual_self_trivial := dual_self_trivial
      diag_sign_eq := hdiag_sign_eq
      off_diag_sign_eq := fun k₁ k₂ _ q => hoff_sign_eq k₁ k₂ q
      dual_off_diag_sign_eq := hdual_off_sign_eq
      dual_self_sign_eq := hdual_self_sign_eq
      diag_charts := fun k q =>
        (exists_smoothTransverseChart_on_union_bdy_disc_sphere G.continuous_r δ_det hKtot_closed
          (G.discCInf k) (G.dualCInf k) (hdual_disjB k)
          (hdisc_dual_int k k q.1.1 q.1.2 q.2) q.2
          (isManifoldTransverseAt_cinf_disc_sphere_of_sign_ne_zero G.orient (G.discCInf k) (G.dualCInf k)
            q.2 (G.disc_dual_trans k k q.1 q.2))).some
      off_diag_charts := fun k₁ k₂ _ q =>
        (exists_smoothTransverseChart_on_union_bdy_disc_sphere G.continuous_r δ_det hKtot_closed
          (G.discCInf k₁) (G.dualCInf k₂) (hdual_disjB k₂)
          (hdisc_dual_int k₁ k₂ q.1.1 q.1.2 q.2) q.2
          (isManifoldTransverseAt_cinf_disc_sphere_of_sign_ne_zero G.orient (G.discCInf k₁) (G.dualCInf k₂)
            q.2 (G.disc_dual_trans k₁ k₂ q.1 q.2))).some
      dual_off_diag_charts := fun k₁ k₂ hne q =>
        (exists_smoothTransverseChart_on_union_bdy_sphere_sphere G.continuous_r δ_det hKtot_closed
          (G.dualCInf k₁) (G.dualCInf k₂) (hdual_disjB k₁) q.2
          (isManifoldTransverseAt_cinf_sphere_sphere_of_sign_ne_zero G.orient (G.dualCInf k₁) (G.dualCInf k₂)
            q.2 (G.dual_dual_trans k₁ k₂ hne q.1 q.2))).some
      dual_self_charts := fun k q =>
        (exists_smoothTransverseChart_on_union_bdy_sphere_sphere G.continuous_r δ_det hKtot_closed
          (G.dualCInf k) (G.dualCInf k) (hdual_disjB k) q.2.2
          (isManifoldTransverseAt_cinf_sphere_sphere_of_sign_ne_zero G.orient (G.dualCInf k) (G.dualCInf k)
            q.2.2 (G.dual_self_trans k q.1 q.2.1 q.2.2))).some }

/-- **Headline Annular Step 3–4 Geometric Transverse Isotopy Theorem
(`exists_geometric_transverse_isotopy_of_annularGeomData_and_DET_4d`)**:
From `hDET : TwoScaleGenuineSmoothCInfDETStatement`, target `ε`, and a scale-parametric annular
geometric dataset `buildGeom : ∀ δ_det, Σ r, BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ κ`,
invokes DET + `simultaneous_whitney_openFix_of_collar_glued_flat_discs` to produce an open
neighborhood `U_fix ⊇ Set.range p` and a global ambient isotopy `F : GlobalIsotopy M` fixing
`U_fix` pointwise at all times and making `{att y}` and `{belt x}` **geometrically transverse**:
`∀ x y, ((F.homeo 1) '' att y) ∩ belt x = if perm x = y then {p x} else ∅`! -/
theorem exists_geometric_transverse_isotopy_of_annularGeomData_and_DET_4d
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (ε : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {ι₁ ι₂ κ : Type} [DecidableEq ι₂]
    (buildGeom : ∀ δ_det : ControlRadius,
      Σ (r : M → HalfLine), BKKPR20Step34AnnularGeomData r δ_det ι₁ ι₂ κ) :
    ∃ δ_det : ControlRadius,
      let G := (buildGeom δ_det).2
      ∃ (U_fix : Set M) (F : GlobalIsotopy M),
        IsOpen U_fix ∧ Set.range G.p ⊆ U_fix ∧
        (∀ t m, m ∈ U_fix → F.homeo t m = m) ∧
        (∀ x y, ((F.homeo 1) '' Set.range (G.S_sys.sph (Sum.inr y)).core) ∩
                  Set.range (G.S_sys.sph (Sum.inl x)).core =
          if G.perm x = y then {G.p x} else ∅) := by
  obtain ⟨δ_det, hδ⟩ := hDET ε
  refine ⟨δ_det, ?_⟩
  let r := (buildGeom δ_det).1
  let G := (buildGeom δ_det).2
  obtain ⟨O⟩ := hδ r G.K_W κ G.toTwoScaleGenuineSmoothCInfDETInput
  have hCol_pw : Pairwise (Disjoint on fun k => Set.range (G.col k).collarMap) := fun k₁ k₂ hne => by
    change Disjoint (Set.range (G.col k₁).collarMap) (Set.range (G.col k₂).collarMap)
    rw [G.col_range_eq k₁, G.col_range_eq k₂]
    exact (G.S_sys.colTube_pw hne).mono
      (fun _ ⟨q, _, hq⟩ => hq ▸ ⟨q, rfl⟩) (fun _ ⟨q, _, hq⟩ => hq ▸ ⟨q, rfl⟩)
  have hCol_lf : LocallyFinite (fun k => Set.range (G.col k).collarMap) :=
    G.S_sys.colTube_lf.subset fun k m hm => by
      rw [G.col_range_eq k] at hm; rcases hm with ⟨q, _, rfl⟩; exact ⟨q, rfl⟩
  have hA_sub : ∀ y, Set.range (G.S_sys.sph (Sum.inr y)).core ⊆ G.K_W := fun y m hm => by
    rw [G.K_W_eq]; exact Or.inl (mem_iUnion.mpr ⟨Sum.inr y, hm⟩)
  have hB_sub : ∀ x, Set.range (G.S_sys.sph (Sum.inl x)).core ⊆ G.K_W := fun x m hm => by
    rw [G.K_W_eq]; exact Or.inl (mem_iUnion.mpr ⟨Sum.inl x, hm⟩)
  exact simultaneous_whitney_openFix_of_collar_glued_flat_discs G.perm G.p G.hp_in
    hA_sub hB_sub G.b_int G.col hCol_pw hCol_lf G.col_disj_p G.pairX G.pairY
    G.col_A G.col_B G.col_otherA G.col_otherB G.excess_cover
    O.embedding O.pairwise_disjoint O.locally_finite

/-- **Direct End-to-End 5D Product Theorem from `Regular23HandleCobordism5D` +
`BKKPR20Step34AnnularGeomData` + `TwoScaleGenuineSmoothCInfDETStatement`
(`product_of_regular23_and_annularGeomData_and_DET_5d`)**:
Plugs our genuinely non-nullhomotopic annular Step 3–4 theorem DIRECTLY into
`BKKPR20_Step5_AlignmentAndProduct5D.product_of_regular23_and_openFix_geomTransverse_5d`,
producing a global 5D product homeomorphism `e : W ≃ₜ M₀ × unitInterval` fixing `M₀ × {0}`! -/
theorem product_of_regular23_and_annularGeomData_and_DET_5d
    {W M₀ M_mid M₁ ι κ χ : Type}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [MetricSpace M_mid] [SecondCountableTopology M_mid]
    [ChartedSpace Euc4 M_mid] [IsManifold (𝓘(ℝ, Euc4)) ∞ M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    [DecidableEq κ]
    (hDET : TwoScaleGenuineSmoothCInfDETStatement)
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (T : LocalC1TransversePairData R)
    (buildGeom : ∀ δ_det : ControlRadius,
      Σ (r : M_mid → HalfLine), BKKPR20Step34AnnularGeomData r δ_det ι κ χ)
    (hPerm : ∀ δ_det, (buildGeom δ_det).2.perm = T.perm)
    (hP : ∀ δ_det, (buildGeom δ_det).2.p = T.p)
    (hBelt : ∀ δ_det i,
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inl i)).core =
        Set.range (fun θ : unitSphere 3 => R.loTube i (⟨0, by simp⟩, θ)))
    (hAtt : ∀ δ_det j,
      Set.range ((buildGeom δ_det).2.S_sys.sph (Sum.inr j)).core =
        Set.range (fun θ : unitSphere 3 => R.hiTube j (θ, ⟨0, by simp⟩))) :
    ∃ e : W ≃ₜ M₀ × unitInterval,
      ∀ m : M₀, e (R.lo.collarLoHomeo.symm (m, ⟨0, le_rfl, by norm_num⟩)).1.1 = (m, 0) := by
  let ε₀ : ControlRadius := ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one⟩
  obtain ⟨δ_det, U_fix, F, hU_open, hp_sub, hF_fix, hGeom⟩ :=
    exists_geometric_transverse_isotopy_of_annularGeomData_and_DET_4d hDET ε₀ buildGeom
  rw [hP δ_det] at hp_sub
  refine product_of_regular23_and_openFix_geomTransverse_5d R T U_fix hU_open hp_sub F hF_fix fun i j => ?_
  have hG := hGeom i j
  rw [hBelt δ_det i, hAtt δ_det j, hPerm δ_det, hP δ_det] at hG
  exact hG

end Part1AnnularGeomDataAndStep5Chain

/-! ## Part 2 — Exact `kinkMap` `±2` Normal Framing Calculus & Relative Generic Immersed
Inner Whitney Discs (`discCInf k : CInfFramedDisc (b_int k)`) -/

section Part2KinkFramingAndInnerDiscs

/-! ### Part 2A — Exact Householder Normal Frames on `S² \ {±e₀}` & `kinkMap` `±2` Framing Twist -/

/-- Householder orthonormal 2-frame `(houseN1 τ, houseN2 τ)` orthogonal to `τ ∈ S² \ {(-1, 0, 0)}`
in `ℝ³`, equal to `(e₁, e₂)` identically at `τ = (1, 0, 0)`. -/
def houseN1 (τ : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![-τ 1, 1 - τ 1 ^ 2 / (1 + τ 0), -(τ 1 * τ 2) / (1 + τ 0)]

def houseN2 (τ : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![-τ 2, -(τ 1 * τ 2) / (1 + τ 0), 1 - τ 2 ^ 2 / (1 + τ 0)]

/-- Opposite-pole Householder orthonormal 2-frame `(houseP1 τ, houseP2 τ)` orthogonal to
`τ ∈ S² \ {(1, 0, 0)}` in `ℝ³`, smooth across the antipode `τ = (-1, 0, 0)`. -/
def houseP1 (τ : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![τ 1, 1 - τ 1 ^ 2 / (1 - τ 0), -(τ 1 * τ 2) / (1 - τ 0)]

def houseP2 (τ : Euc 3) : Euc 3 :=
  WithLp.toLp 2 ![-τ 2, (τ 1 * τ 2) / (1 - τ 0), -(1 - τ 2 ^ 2 / (1 - τ 0))]

private lemma inner_euc3_eq (x y : Euc 3) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

lemma houseN_orthonormal {τ : Euc 3}
    (hτ : τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 = 1) (h1 : 1 + τ 0 ≠ 0) :
    ⟪τ, houseN1 τ⟫ = 0 ∧ ⟪τ, houseN2 τ⟫ = 0 ∧
    ‖houseN1 τ‖ = 1 ∧ ‖houseN2 τ‖ = 1 ∧ ⟪houseN1 τ, houseN2 τ⟫ = 0 := by
  have h01 : ⟪τ, houseN1 τ⟫ = 0 := by
    rw [inner_euc3_eq]; simp only [houseN1, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination -τ 1 * hτ
  have h02 : ⟪τ, houseN2 τ⟫ = 0 := by
    rw [inner_euc3_eq]; simp only [houseN2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination -τ 2 * hτ
  have hn1sq : ‖houseN1 τ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc3_eq]
    simp only [houseN1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination τ 1 ^ 2 * hτ
  have hn2sq : ‖houseN2 τ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc3_eq]
    simp only [houseN2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination τ 2 ^ 2 * hτ
  have h12 : ⟪houseN1 τ, houseN2 τ⟫ = 0 := by
    rw [inner_euc3_eq]; simp only [houseN1, houseN2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination (τ 1 * τ 2) * hτ
  exact ⟨h01, h02, by nlinarith [norm_nonneg (houseN1 τ)], by nlinarith [norm_nonneg (houseN2 τ)], h12⟩

lemma houseP_orthonormal {τ : Euc 3}
    (hτ : τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 = 1) (h1 : 1 - τ 0 ≠ 0) :
    ⟪τ, houseP1 τ⟫ = 0 ∧ ⟪τ, houseP2 τ⟫ = 0 ∧
    ‖houseP1 τ‖ = 1 ∧ ‖houseP2 τ‖ = 1 ∧ ⟪houseP1 τ, houseP2 τ⟫ = 0 := by
  have h01 : ⟪τ, houseP1 τ⟫ = 0 := by
    rw [inner_euc3_eq]; simp only [houseP1, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination -τ 1 * hτ
  have h02 : ⟪τ, houseP2 τ⟫ = 0 := by
    rw [inner_euc3_eq]; simp only [houseP2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination τ 2 * hτ
  have hn1sq : ‖houseP1 τ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc3_eq]
    simp only [houseP1, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination τ 1 ^ 2 * hτ
  have hn2sq : ‖houseP2 τ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_euc3_eq]
    simp only [houseP2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination τ 2 ^ 2 * hτ
  have h12 : ⟪houseP1 τ, houseP2 τ⟫ = 0 := by
    rw [inner_euc3_eq]; simp only [houseP1, houseP2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1]; linear_combination -(τ 1 * τ 2) * hτ
  exact ⟨h01, h02, by nlinarith [norm_nonneg (houseP1 τ)], by nlinarith [norm_nonneg (houseP2 τ)], h12⟩

/-- **Exact Rational Transition Identity on `S² \ {±e₀}` (`householder_transition_exact`)**:
The `SO(2)` transition matrix from `(houseP1 τ, houseP2 τ)` to `(houseN1 τ, houseN2 τ)` is
**IDENTICALLY** the complex square `((τ₂ - i τ₁) / √(τ₁² + τ₂²))²` — proving algebraically
(with zero approximations or degree theory!) that the tangent bundle `TS²` has Euler number `2`,
and therefore each Whitney kink (`kinkMap s`) shifts the relative normal framing twist by **`∓2`**! -/
theorem householder_transition_exact {τ : Euc 3}
    (hτ : τ 0 ^ 2 + τ 1 ^ 2 + τ 2 ^ 2 = 1) (hcd : τ 1 ^ 2 + τ 2 ^ 2 ≠ 0) :
    ⟪houseP1 τ, houseN1 τ⟫ = (τ 2 ^ 2 - τ 1 ^ 2) / (τ 1 ^ 2 + τ 2 ^ 2) ∧
    ⟪houseP1 τ, houseN2 τ⟫ = -(2 * τ 1 * τ 2) / (τ 1 ^ 2 + τ 2 ^ 2) ∧
    ⟪houseP2 τ, houseN1 τ⟫ = (2 * τ 1 * τ 2) / (τ 1 ^ 2 + τ 2 ^ 2) ∧
    ⟪houseP2 τ, houseN2 τ⟫ = (τ 2 ^ 2 - τ 1 ^ 2) / (τ 1 ^ 2 + τ 2 ^ 2) := by
  have hprod : (1 - τ 0) * (1 + τ 0) = τ 1 ^ 2 + τ 2 ^ 2 := by nlinarith
  have h1m : 1 - τ 0 ≠ 0 := fun h => hcd (by nlinarith)
  have h1p : 1 + τ 0 ≠ 0 := fun h => hcd (by nlinarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_euc3_eq, ← hprod]; simp only [houseP1, houseN1, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1m, h1p]; linear_combination (τ 1 ^ 2 - 1) * hτ
  · rw [inner_euc3_eq, ← hprod]; simp only [houseP1, houseN2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1m, h1p]; linear_combination (τ 1 * τ 2) * hτ
  · rw [inner_euc3_eq, ← hprod]; simp only [houseP2, houseN1, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1m, h1p]; linear_combination -(τ 1 * τ 2) * hτ
  · rw [inner_euc3_eq, ← hprod]; simp only [houseP2, houseN2, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [h1m, h1p]; linear_combination (1 - τ 2 ^ 2) * hτ

lemma houseN_at_e0 :
    houseN1 (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) = WithLp.toLp 2 ![(0 : ℝ), 1, 0] ∧
    houseN2 (WithLp.toLp 2 ![(1 : ℝ), 0, 0]) = WithLp.toLp 2 ![(0 : ℝ), 0, 1] := by
  constructor <;> (ext i; fin_cases i <;> simp [houseN1, houseN2])

/-- Explicit `∂_u`-velocity vector `kinkTau s p = (∂_u X, ∂_u Z, ∂_u W) ∈ ℝ³` of `kinkMap s`
(since `∂_u (kinkMap s) p 1 = 0` identically, `kinkTau s p` is NEVER zero!). -/
def kinkTau (s : Bool) (p : Euc 2) : Euc 3 :=
  let u := p 0
  let v := p 1
  WithLp.toLp 2 ![
    1 - 2 * kinkGamma v * (kinkAlpha u + u * deriv kinkAlpha u),
    signReal s * v * kinkGamma v * (kinkEta u + u * deriv kinkEta u),
    kinkGamma v * deriv kinkW u
  ]

private lemma kinkTau_eq_deriv_kinkMap (s : Bool) (p : Euc 2) :
    let e0 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
    fderiv ℝ (kinkMap s) p e0 0 = kinkTau s p 0 ∧
    fderiv ℝ (kinkMap s) p e0 1 = 0 ∧
    fderiv ℝ (kinkMap s) p e0 2 = kinkTau s p 1 ∧
    fderiv ℝ (kinkMap s) p e0 3 = kinkTau s p 2 := by
  intro e0
  set u := p 0; set v := p 1
  have hline : (fun t : ℝ => p + (t - u) • e0) = fun t : ℝ => vec2 t v := by
    funext t; ext i; fin_cases i <;> simp [e0, vec2, u, v]
  have hcurve : HasDerivAt (fun t : ℝ => vec2 t v) e0 u := by
    rw [← hline]
    have h1 : HasDerivAt (fun t : ℝ => t - u) 1 u := by
      simpa using (hasDerivAt_id u).sub_const u
    simpa using (h1.smul_const e0).const_add p
  have hfd_comp : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v)) (fderiv ℝ (kinkMap s) p e0) u := by
    have hdiff := (kinkMap_contDiff s).differentiable (by simp) p
    have hpu : vec2 u v = p := by ext i; fin_cases i <;> simp [vec2, u, v]
    have hc := (hpu ▸ hdiff.hasFDerivAt).comp_hasDerivAt u hcurve
    rw [hpu] at hc
    simpa [Function.comp_def] using hc
  have hcoord : ∀ j : Fin 4, HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) j) (fderiv ℝ (kinkMap s) p e0 j) u :=
    fun j => (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt u hfd_comp
  have hα_d : HasDerivAt kinkAlpha (deriv kinkAlpha u) u :=
    (kinkAlpha_contDiff.differentiable (by simp) u).hasDerivAt
  have hη_d : HasDerivAt kinkEta (deriv kinkEta u) u :=
    (kinkEta_contDiff.differentiable (by simp) u).hasDerivAt
  have hW_d : HasDerivAt kinkW (deriv kinkW u) u := by
    have hW_cd : ContDiff ℝ ∞ kinkW := (contDiff_const.sub (contDiff_id.pow 2)).mul kinkAlpha_contDiff
    exact (hW_cd.differentiable (by simp) u).hasDerivAt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) 0)
        (1 - 2 * kinkGamma v * (kinkAlpha u + u * deriv kinkAlpha u)) u := by
      have hsub : HasDerivAt (fun t : ℝ => 1 - 2 * kinkAlpha t * kinkGamma v)
          (0 - 2 * deriv kinkAlpha u * kinkGamma v) u :=
        (hasDerivAt_const u (1 : ℝ)).fun_sub (((hα_d.const_mul (2 : ℝ)).mul_const (kinkGamma v)))
      have hmul := (hasDerivAt_id u).fun_mul hsub
      convert hmul using 1
      · funext t; simp [kinkMap, vec2]
      · simp only [id_eq]; ring
    exact (hcoord 0).unique h0
  · have h1 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) 1) 0 u := by
      simpa [kinkMap, vec2] using hasDerivAt_const u v
    exact (hcoord 1).unique h1
  · have h2 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) 2)
        (signReal s * v * kinkGamma v * (kinkEta u + u * deriv kinkEta u)) u := by
      have hmul := ((hasDerivAt_id u).fun_mul hη_d).const_mul (signReal s * v * kinkGamma v)
      convert hmul using 1
      · funext t; simp [kinkMap, vec2]; ring
      · simp only [id_eq]; ring
    exact (hcoord 2).unique h2
  · have h3 : HasDerivAt (fun t : ℝ => kinkMap s (vec2 t v) 3) (kinkGamma v * deriv kinkW u) u := by
      have hm := hW_d.const_mul (kinkGamma v)
      convert hm using 1
      funext t; simp [kinkMap, vec2, kinkW]; ring
    exact (hcoord 3).unique h3

/-- `kinkTau s p` never vanishes anywhere on `ℝ²` (immediate from `kinkMap_immersion`). -/
lemma kinkTau_ne_zero (s : Bool) (p : Euc 2) : kinkTau s p ≠ 0 := by
  intro h0
  let e0 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
  have hfd0 : fderiv ℝ (kinkMap s) p e0 = 0 := by
    obtain ⟨h0', h1', h2', h3'⟩ := kinkTau_eq_deriv_kinkMap s p
    ext i; fin_cases i
    · change fderiv ℝ (kinkMap s) p (EuclideanSpace.single 0 1) 0 = 0; rw [h0', h0]; rfl
    · exact h1'
    · change fderiv ℝ (kinkMap s) p (EuclideanSpace.single 0 1) 2 = 0; rw [h2', h0]; rfl
    · change fderiv ℝ (kinkMap s) p (EuclideanSpace.single 0 1) 3 = 0; rw [h3', h0]; rfl
  have he0_eq : e0 = 0 := kinkMap_immersion s p (hfd0.trans (map_zero _).symm)
  have h1 : e0 0 = 0 := congrArg (fun x : Euc 2 => x 0) he0_eq
  simp [e0] at h1

/-- Normalized unit `∂_u`-direction `kinkTauHat s : Euc 2 → Euc 3` (smooth everywhere on `ℝ²`!). -/
def kinkTauHat (s : Bool) (p : Euc 2) : Euc 3 :=
  ‖kinkTau s p‖⁻¹ • kinkTau s p

lemma kinkTauHat_norm_sq (s : Bool) (p : Euc 2) :
    kinkTauHat s p 0 ^ 2 + kinkTauHat s p 1 ^ 2 + kinkTauHat s p 2 ^ 2 = 1 := by
  have hne : ‖kinkTau s p‖ ≠ 0 := norm_ne_zero_iff.mpr (kinkTau_ne_zero s p)
  have h1 : ‖kinkTauHat s p‖ = 1 := by
    rw [kinkTauHat, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (kinkTau_ne_zero s p)),
      inv_mul_cancel₀ hne]
  have hsq : ‖kinkTauHat s p‖ ^ 2 = 1 := by rw [h1, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hsq
  simpa [Real.norm_eq_abs, sq_abs] using hsq

/-- Outside `Metric.ball 0 3`, `kinkTauHat s p = (1, 0, 0)` identically (so `(houseN1, houseN2)`
matches the flat normal frame `(e₂, e₃)` identically!). -/
lemma kinkTauHat_eq_e0_outside (s : Bool) {p : Euc 2} (hp : p ∉ Metric.ball (0 : Euc 2) 3) :
    kinkTauHat s p = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
  have hnorm : 3 ≤ ‖p‖ := by simpa [Metric.mem_ball, dist_zero_right] using hp
  have hsq : 9 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    have h : (3 : ℝ) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h; nlinarith
  have htau : kinkTau s p = WithLp.toLp 2 ![(1 : ℝ), 0, 0] := by
    by_cases hv : 2 ≤ p 1 ^ 2
    · have hγ : kinkGamma (p 1) = 0 := kinkGamma_eq_zero_of_sq_ge hv
      ext i; fin_cases i <;> simp [kinkTau, hγ]
    · push Not at hv
      have hu7 : 7 ≤ p 0 ^ 2 := by linarith
      have hα : kinkAlpha (p 0) = 0 := kinkAlpha_eq_zero_of_sq_ge (by linarith)
      have hdα : deriv kinkAlpha (p 0) = 0 := deriv_kinkAlpha_eq_zero_of_sq_ge (by linarith)
      have hη : kinkEta (p 0) = 0 := kinkEta_eq_zero_of_sq_ge hu7
      have hdη : deriv kinkEta (p 0) = 0 := by
        have hopen : IsOpen {t : ℝ | 7 < t ^ 2} := isOpen_lt continuous_const (continuous_id.pow 2)
        have hgt7 : 7 < p 0 ^ 2 := by linarith
        have hev : kinkEta =ᶠ[𝓝 (p 0)] fun _ => 0 := by
          filter_upwards [hopen.mem_nhds hgt7] with t ht
          exact kinkEta_eq_zero_of_sq_ge (le_of_lt ht)
        rw [hev.deriv_eq]; simp
      have hdW : deriv kinkW (p 0) = 0 := by
        rw [(hasDerivAt_kinkW (p 0)).deriv, hα, hdα]; ring
      ext i; fin_cases i <;> simp [kinkTau, hα, hdα, hη, hdη, hdW]
  rw [kinkTauHat, htau]
  have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0, 0] : Euc 3)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
  rw [hn, inv_one, one_smul]

/-- **Unique Antipodal Preimage & Exact Quadrant Alignment of `kinkMap s` (`kinkTau_antipode_and_halfCircle`)**:
1. `kinkTauHat s p = (-1, 0, 0) ↔ p = 0` (unique antipode at the origin!),
2. On the circle `‖p‖ = 1/2`:
   - `kinkTau s p 1 = signReal s * p 1`,
   - `(-p 0) * kinkTau s p 2 + (signReal s * p 1) * kinkTau s p 1 > 0`!
Together with `householder_transition_exact`, this proves unconditionally that the transition map
from the interior frame `(houseP1, houseP2)` (smooth on `closedBall 0 (1/2)`) to the exterior
frame `(houseN1, houseN2)` (smooth on `ℝ² \ {0}`, equal to flat `(e₂, e₃)` outside `ball 0 3`)
has **EXACT winding `-2` for `s = true` and `+2` for `s = false`**! -/
theorem kinkTau_antipode_and_halfCircle (s : Bool) :
    (∀ p : Euc 2, kinkTauHat s p = WithLp.toLp 2 ![-(1 : ℝ), 0, 0] ↔ p = 0) ∧
    (∀ p : Euc 2, ‖p‖ = 1 / 2 →
      kinkTau s p 1 = signReal s * p 1 ∧
      0 < (-p 0) * kinkTau s p 2 + (signReal s * p 1) * kinkTau s p 1) := by
  have hη_deriv_small : ∀ u : ℝ, u ^ 2 < 6 → deriv kinkEta u = 0 := fun u hu => by
    have hopen : IsOpen {t : ℝ | t ^ 2 < 6} := isOpen_lt (continuous_id.pow 2) continuous_const
    have hev : kinkEta =ᶠ[𝓝 u] fun _ => 1 := by
      filter_upwards [hopen.mem_nhds hu] with t ht
      exact kinkEta_eq_one_of_sq_le (le_of_lt ht)
    rw [hev.deriv_eq]; simp
  have hW_deriv_neg_pos : ∀ u : ℝ, 0 < u → u ≤ 1 → deriv kinkW u < 0 := fun u hu0 hu1 =>
    deriv_kinkW_neg_of_mem_Ioc hu0 hu1
  have hW_deriv_odd : ∀ u : ℝ, deriv kinkW (-u) = -deriv kinkW u := fun u => by
    have h1 : HasDerivAt (kinkW ∘ Neg.neg) (deriv kinkW (-u) * (-1)) u := by
      have hd : HasDerivAt kinkW (deriv kinkW (-u)) (-u) :=
        (((contDiff_const.sub (contDiff_id.pow 2)).mul kinkAlpha_contDiff).differentiable (by simp) (-u)).hasDerivAt
      exact hd.comp u (hasDerivAt_neg u)
    have h2 : (kinkW ∘ Neg.neg) = kinkW := funext kinkW_even
    rw [h2] at h1
    have h3 := h1.deriv
    linarith
  have hW_deriv_pos_neg : ∀ u : ℝ, -1 ≤ u → u < 0 → 0 < deriv kinkW u := fun u hu1 hu0 => by
    have h := hW_deriv_neg_pos (-u) (by linarith) (by linarith)
    have ho := hW_deriv_odd (-u)
    rw [neg_neg] at ho; linarith
  have hW_deriv_zero : deriv kinkW 0 = 0 := by
    have ho := hW_deriv_odd 0; rw [neg_zero] at ho; linarith
  constructor
  · intro p
    constructor
    · intro hEq
      have hpos : 0 < ‖kinkTau s p‖ := norm_pos_iff.mpr (kinkTau_ne_zero s p)
      have htau_eq : kinkTau s p = ‖kinkTau s p‖ • WithLp.toLp 2 ![-(1 : ℝ), 0, 0] := by
        have h := congrArg (fun x : Euc 3 => ‖kinkTau s p‖ • x) hEq
        rwa [kinkTauHat, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] at h
      have h0 : kinkTau s p 0 < 0 := by
        have := congrArg (fun x : Euc 3 => x 0) htau_eq
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at this; linarith
      have h1 : kinkTau s p 1 = 0 := by
        have := congrArg (fun x : Euc 3 => x 1) htau_eq
        simp at this; exact this
      have h2 : kinkTau s p 2 = 0 := by
        have := congrArg (fun x : Euc 3 => x 2) htau_eq
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, mul_zero] at this; exact this
      have hγ_pos : 0 < kinkGamma (p 1) := by
        by_contra hle; push Not at hle
        have hγ0 : kinkGamma (p 1) = 0 := le_antisymm hle (kinkGamma_nonneg _)
        simp only [kinkTau, WithLp.ofLp_toLp, Matrix.cons_val_zero, hγ0, mul_zero, zero_mul, sub_zero] at h0
        norm_num at h0
      -- Show `|p 0| < 1` (since `deriv kinkX ≥ 0` for `|u| ≥ 1`, so `kinkTau 0 > 0` for `|u| ≥ 1`!)
      have hu_lt1 : |p 0| < 1 := by
        by_contra hge; push Not at hge
        have hX_pos : 0 < deriv kinkX (p 0) := by
          rcases le_or_gt 0 (p 0) with hnn | hneg
          · exact deriv_kinkX_pos_of_one_le (by rwa [abs_of_nonneg hnn] at hge)
          · have hX_even : deriv kinkX (-p 0) = deriv kinkX (p 0) := by
              have h1d : HasDerivAt (kinkX ∘ Neg.neg) (deriv kinkX (-p 0) * (-1)) (p 0) := by
                have hd : HasDerivAt kinkX (deriv kinkX (-p 0)) (-p 0) :=
                  ((contDiff_id.mul (contDiff_const.sub (contDiff_const.mul kinkAlpha_contDiff))).differentiable (by simp) (-p 0)).hasDerivAt
                exact hd.comp (p 0) (hasDerivAt_neg (p 0))
              have h2d : (kinkX ∘ Neg.neg) = fun t => -kinkX t := funext kinkX_odd
              rw [h2d] at h1d
              have hd2 : HasDerivAt (fun t : ℝ => -kinkX t) (-deriv kinkX (p 0)) (p 0) :=
                ((contDiff_id.mul (contDiff_const.sub (contDiff_const.mul kinkAlpha_contDiff))).differentiable (by simp) (p 0)).hasDerivAt.neg
              have := h1d.unique hd2; linarith
            rw [← hX_even]
            exact deriv_kinkX_pos_of_one_le (by rw [abs_of_neg hneg] at hge; linarith)
        have hX_eq : deriv kinkX (p 0) = 1 - 2 * (kinkAlpha (p 0) + p 0 * deriv kinkAlpha (p 0)) := by
          have := (hasDerivAt_kinkX (p 0)).deriv; linarith
        have htau0_eq : kinkTau s p 0 = (1 - kinkGamma (p 1)) + kinkGamma (p 1) * deriv kinkX (p 0) := by
          simp only [kinkTau, WithLp.ofLp_toLp, Matrix.cons_val_zero]; rw [hX_eq]; ring
        have hγ_le1 : kinkGamma (p 1) ≤ 1 := kinkGamma_le_one _
        nlinarith
      -- On `|p 0| < 1` with `kinkGamma (p 1) > 0`, `kinkTau s p 2 = 0 → deriv kinkW (p 0) = 0 → p 0 = 0`!
      have hdW0 : deriv kinkW (p 0) = 0 := by
        simp only [kinkTau, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
        exact (mul_eq_zero.mp h2).resolve_left hγ_pos.ne'
      have hu0 : p 0 = 0 := by
        rcases lt_trichotomy (p 0) 0 with hlt | heq | hgt
        · linarith [hW_deriv_pos_neg (p 0) (abs_le.mp hu_lt1.le).1 hlt]
        · exact heq
        · linarith [hW_deriv_neg_pos (p 0) hgt (abs_le.mp hu_lt1.le).2]
      have hη0 : kinkEta (p 0) = 1 := kinkEta_eq_one_of_sq_le (by rw [hu0]; norm_num)
      have hdη0 : deriv kinkEta (p 0) = 0 := hη_deriv_small (p 0) (by rw [hu0]; norm_num)
      have hv0 : p 1 = 0 := by
        simp only [kinkTau, WithLp.ofLp_toLp, Matrix.cons_val_one, hη0, hdη0, mul_zero, add_zero, mul_one] at h1
        have hσ : signReal s ≠ 0 := by cases s <;> norm_num [signReal]
        have := (mul_eq_zero.mp h1).resolve_right hγ_pos.ne'
        exact (mul_eq_zero.mp this).resolve_left hσ
      ext i; fin_cases i
      · exact hu0
      · exact hv0
    · intro hp0; subst hp0
      have hα0 : kinkAlpha 0 = 1 := by
        unfold kinkAlpha; simp [Real.smoothTransition.one_of_one_le]
      have hγ0 : kinkGamma 0 = 1 := kinkGamma_eq_one_of_sq_le (by norm_num)
      have htau0 : kinkTau s 0 = WithLp.toLp 2 ![-(1 : ℝ), 0, 0] := by
        ext i; fin_cases i <;> (simp [kinkTau, hα0, hγ0, hW_deriv_zero]; try norm_num)
      rw [kinkTauHat, htau0]
      have hn : ‖(WithLp.toLp 2 ![-(1 : ℝ), 0, 0] : Euc 3)‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp
      rw [hn, inv_one, one_smul]
  · intro p hp
    have hsq : p 0 ^ 2 + p 1 ^ 2 = 1 / 4 := by
      have h := congrArg (fun r : ℝ => r ^ 2) hp
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h; linarith
    have hu_sq : p 0 ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p 1)]
    have hv_sq : p 1 ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (p 0)]
    have hγ1 : kinkGamma (p 1) = 1 := kinkGamma_eq_one_of_sq_le (by linarith)
    have hη1 : kinkEta (p 0) = 1 := kinkEta_eq_one_of_sq_le (by linarith)
    have hdη0 : deriv kinkEta (p 0) = 0 := hη_deriv_small (p 0) (by linarith)
    have h1_eq : kinkTau s p 1 = signReal s * p 1 := by
      simp [kinkTau, hγ1, hη1, hdη0]
    have h2_eq : kinkTau s p 2 = deriv kinkW (p 0) := by
      simp [kinkTau, hγ1]
    have hσsq : signReal s * signReal s = 1 := by cases s <;> norm_num [signReal]
    have hterm2 : (signReal s * p 1) * kinkTau s p 1 = p 1 ^ 2 := by
      rw [h1_eq]; calc (signReal s * p 1) * (signReal s * p 1) = (signReal s * signReal s) * p 1 ^ 2 := by ring
        _ = p 1 ^ 2 := by rw [hσsq, one_mul]
    refine ⟨h1_eq, ?_⟩
    rw [hterm2, h2_eq]
    rcases lt_trichotomy (p 0) 0 with hlt | heq | hgt
    · have hdpos : 0 < deriv kinkW (p 0) := hW_deriv_pos_neg (p 0) (by nlinarith) hlt
      nlinarith [sq_nonneg (p 1)]
    · rw [heq] at hsq ⊢
      rw [hW_deriv_zero]; nlinarith
    · have hdneg : deriv kinkW (p 0) < 0 := hW_deriv_neg_pos (p 0) hgt (by nlinarith)
      nlinarith [sq_nonneg (p 1)]

/-! ### Part 2B — Smooth Inner Disc Avoiding `S_big.ObsAll` & Relative Generic Immersion Fixing Inward Collar -/

/-- **Smooth Inner Whitney Disc Avoiding the Expanded `1/1024`-Margin Collar (`exists_smooth_inner_disc_avoiding_bigCollar_4d`)**:
From `S_big : AnnularSphereCollarDualSystem r δ_circ (ι₁ ⊕ ι₂) κ` (`δ_circ = chainControlRadius (chainControlRadius δ_det 2 _) 2 _`)
and a smooth collar chart `φ : Euc4 → M` on open `Ω` whose inward collar annulus `{31/32 ≤ ‖u‖ ≤ 63/64}`
avoids `S_big.ObsAll`, spans a `< δ_det`-controlled `C^∞` inner disc `D_sm : Euc 2 → M` on an open `V ⊇ ClosedD2`
that:
1. agrees **IDENTICALLY** with `φ ∘ whitneyInnerCoreEuc4` on `{125/128 ≤ ‖u‖ ≤ 1}` (in particular `{63/64 ≤ ‖u‖ ≤ 1}`!),
2. avoids `S_big.ObsAll` EVERYWHERE on `Metric.closedBall 0 (63/64)` (hence avoids ALL `φ l '' thinBox (1/4096)`!),
3. satisfies `HasControlDiameter r δ_det (D_sm '' ClosedD2)`! -/
theorem exists_smooth_inner_disc_avoiding_bigCollar_4d
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius} {ιs κ : Type}
    (S_big : AnnularSphereCollarDualSystem r
      (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega)) ιs κ)
    (hfill_M : ∀ γ : C(BoundaryS1, M),
      ∃ G : C(ClosedD2, M),
        (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
        ∀ u : ClosedD2, ∃ z : BoundaryS1,
          dist (r (G u)) (r (γ z)) <
            chainControlRadius
              (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega)) 4 (by omega) (r (G u)))
    {Ω : Set Euc4} (_hΩ_open : IsOpen Ω) {φ : Euc4 → M}
    (hφ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ Ω)
    (hcollar_in_Ω : ∀ u : Euc 2, 15 / 16 ≤ ‖u‖ → ‖u‖ ≤ 33 / 32 → whitneyInnerCoreEuc4 u ∈ Ω)
    (hcollar_avoid_big : ∀ u : Euc 2, 31 / 32 ≤ ‖u‖ → ‖u‖ ≤ 63 / 64 →
      φ (whitneyInnerCoreEuc4 u) ∉ S_big.ObsAll)
    (hcollar_small : HasControlDiameter r
      (chainControlRadius (chainControlRadius δ_det 2 (by omega)) 2 (by omega))
      (φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | 31 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}))) :
    ∃ (D_sm : Euc 2 → M) (V : Set (Euc 2)),
      IsOpen V ∧ ClosedD2 ⊆ V ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_sm V ∧
      (∀ u : Euc 2, 125 / 128 ≤ ‖u‖ → ‖u‖ ≤ 1 → D_sm u = φ (whitneyInnerCoreEuc4 u)) ∧
      (∀ u : Euc 2, ‖u‖ ≤ 63 / 64 → D_sm u ∉ S_big.ObsAll) ∧
      HasControlDiameter r δ_det (D_sm '' ClosedD2) := by
  classical
  let δ_half : ControlRadius := chainControlRadius δ_det 2 (by omega)
  let δ_circ : ControlRadius := chainControlRadius δ_half 2 (by omega)
  have h1c_big : IsDeltaEtaOneConnected (fun x : {y : M // y ∉ S_big.ObsAll} => r x.1) δ_circ δ_half :=
    isDeltaEtaOneConnected_compl_annularSpheres_and_collars_4d hr S_big hfill_M δ_half (fun _ => le_rfl)
  let ρ₀ : ℝ := 31 / 32
  have hρ₀_pos : 0 < ρ₀ := by norm_num
  let scaleZ : BoundaryS1 → Euc 2 := fun z => ρ₀ • (z : Euc 2)
  have hscaleZ_norm : ∀ z : BoundaryS1, ‖scaleZ z‖ = ρ₀ := fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ₀_pos, norm_eq_one_of_boundaryS1, mul_one]
  let γ_in : C(BoundaryS1, {y : M // y ∉ S_big.ObsAll}) :=
    ⟨fun z => ⟨φ (whitneyInnerCoreEuc4 (scaleZ z)),
        hcollar_avoid_big (scaleZ z) (le_of_eq (hscaleZ_norm z).symm)
          (by rw [hscaleZ_norm z]; norm_num [ρ₀])⟩,
      Continuous.subtype_mk
        (hφ_sm.continuousOn.comp_continuous
          (contDiff_whitneyInnerCoreEuc4.continuous.comp (continuous_subtype_val.const_smul ρ₀))
          fun z => hcollar_in_Ω (scaleZ z) (by rw [hscaleZ_norm z]; norm_num [ρ₀])
            (by rw [hscaleZ_norm z]; norm_num [ρ₀])) _⟩
  have hγ_small : HasControlDiameter (fun x : {y : M // y ∉ S_big.ObsAll} => r x.1) δ_circ (Set.range γ_in) := by
    rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
    exact hcollar_small _ ⟨whitneyInnerCoreEuc4 (scaleZ z₁),
        ⟨scaleZ z₁, ⟨by rw [hscaleZ_norm], by rw [hscaleZ_norm]; norm_num [ρ₀]⟩, rfl⟩, rfl⟩
      _ ⟨whitneyInnerCoreEuc4 (scaleZ z₂),
        ⟨scaleZ z₂, ⟨by rw [hscaleZ_norm], by rw [hscaleZ_norm]; norm_num [ρ₀]⟩, rfl⟩, rfl⟩
  obtain ⟨D_in, hDin_bdy, hDin_small⟩ := h1c_big γ_in hγ_small
  -- Define continuous map `D_ext : Euc 2 → M` agreeing with `D_in` on `‖u‖ ≤ 31/32` and
  -- `φ ∘ whitneyInnerCoreEuc4` on `31/32 ≤ ‖u‖ ≤ 33/32` (radially clamped outside `33/32`).
  let clampR : Euc 2 → Euc 2 := fun u => min 1 ((33 / 32 : ℝ) / ‖u‖) • u
  let D_ext : Euc 2 → M := fun u =>
    if hu : ‖u‖ ≤ ρ₀ then
      (D_in ⟨(1 / ρ₀) • u, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact hu⟩).1
    else φ (whitneyInnerCoreEuc4 (clampR u))
  have hDext_on_col : ∀ u : Euc 2, ρ₀ ≤ ‖u‖ → ‖u‖ ≤ 33 / 32 → D_ext u = φ (whitneyInnerCoreEuc4 u) := by
    intro u hlo hhi
    dsimp only [D_ext]
    by_cases hle : ‖u‖ ≤ ρ₀
    · rw [dite_eq_left hle]
      have hnorm : ‖u‖ = ρ₀ := le_antisymm hle hlo
      let z : BoundaryS1 := ⟨(1 / ρ₀) • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          hnorm, one_div, inv_mul_cancel₀ hρ₀_pos.ne']⟩
      have hsub : (⟨(1 / ρ₀) • u, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact hle⟩ : ClosedD2) = boundaryS1ToD2 z :=
        Subtype.ext rfl
      rw [hsub, hDin_bdy z]
      change φ (whitneyInnerCoreEuc4 (ρ₀ • ((1 / ρ₀) • u))) = φ (whitneyInnerCoreEuc4 u)
      rw [smul_smul, one_div, mul_inv_cancel₀ hρ₀_pos.ne', one_smul]
    · rw [dite_eq_right hle]
      have hmin : min 1 ((33 / 32 : ℝ) / ‖u‖) = 1 :=
        min_eq_left (by rw [one_le_div (lt_of_lt_of_le hρ₀_pos hlo)]; exact hhi)
      dsimp only [clampR]; rw [hmin, one_smul]
  have hDext_cont : Continuous D_ext := by
    let F₁ : Set (Euc 2) := {u | ‖u‖ ≤ ρ₀}
    let F₂ : Set (Euc 2) := {u | ρ₀ ≤ ‖u‖}
    have hcov : F₁ ∪ F₂ = Set.univ := by ext u; simp only [F₁, F₂, mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_le continuous_norm continuous_const) (isClosed_le continuous_const continuous_norm)
    · rw [continuousOn_iff_continuous_domRestrict]
      have hEq : F₁.domRestrict D_ext = fun u : F₁ => (D_in ⟨(1 / ρ₀) • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
            one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact u.2⟩).1 := by
        funext u; exact dite_eq_left u.2
      rw [hEq]
      exact continuous_subtype_val.comp (D_in.continuous.comp ((continuous_subtype_val.const_smul (1 / ρ₀)).subtype_mk _))
    · have hclamp_cont : ContinuousOn clampR F₂ :=
        (ContinuousOn.inf continuousOn_const (continuousOn_const.div continuous_norm.continuousOn
          fun u hu => ne_of_gt (lt_of_lt_of_le hρ₀_pos hu))).smul continuousOn_id
      have hclamp_in : ∀ u ∈ F₂, whitneyInnerCoreEuc4 (clampR u) ∈ Ω := fun u hu => by
        have hupos : 0 < ‖u‖ := lt_of_lt_of_le hρ₀_pos hu
        have hmin_pos : 0 < min 1 ((33 / 32 : ℝ) / ‖u‖) := lt_min zero_lt_one (div_pos (by norm_num) hupos)
        have hnorm_c : ‖clampR u‖ = min ‖u‖ (33 / 32) := by
          dsimp only [clampR]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hmin_pos, min_mul_of_nonneg _ _ hupos.le,
            one_mul, div_mul_cancel₀ _ hupos.ne']
        refine hcollar_in_Ω (clampR u) ?_ ?_
        · rw [hnorm_c]; exact le_min (le_trans (by norm_num [ρ₀]) hu) (by norm_num)
        · rw [hnorm_c]; exact min_le_right _ _
      have hc2 : ContinuousOn (fun u => φ (whitneyInnerCoreEuc4 (clampR u))) F₂ :=
        hφ_sm.continuousOn.comp (contDiff_whitneyInnerCoreEuc4.continuous.comp_continuousOn hclamp_cont) hclamp_in
      refine hc2.congr fun u hu => ?_
      by_cases hle : ‖u‖ ≤ ρ₀
      · have hhi : ‖u‖ ≤ 33 / 32 := le_trans hle (by norm_num [ρ₀])
        rw [hDext_on_col u hu hhi]
        have hmin : min 1 ((33 / 32 : ℝ) / ‖u‖) = 1 :=
          min_eq_left (by rw [one_le_div (lt_of_lt_of_le hρ₀_pos hu)]; exact hhi)
        dsimp only [clampR]; rw [hmin, one_smul]
      · exact dite_eq_right hle
  -- Control diameter of `D_ext '' ClosedD2` is `< δ_det` (2-step triangle via `δ_half`!)
  have hDext_small : HasControlDiameter r δ_det (D_ext '' ClosedD2) := by
    let e₀ : BoundaryS1 := ⟨WithLp.toLp 2 ![1, 0], by rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
    let p_star : M := (γ_in e₀).1
    have hp_Din : γ_in e₀ ∈ Set.range D_in := ⟨boundaryS1ToD2 e₀, hDin_bdy e₀⟩
    have hp_col : p_star ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | 31 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) :=
      ⟨whitneyInnerCoreEuc4 (scaleZ e₀),
        ⟨scaleZ e₀, ⟨by rw [hscaleZ_norm], by rw [hscaleZ_norm]; norm_num [ρ₀]⟩, rfl⟩, rfl⟩
    have hcirc_le : ∀ x : HalfLine, δ_circ x ≤ δ_half x := fun x =>
      chainControlRadius_le_self δ_half (by omega) x
    have hhalf_lt : ∀ x : HalfLine, δ_half x < δ_det x := fun x => by
      have h1 := chainControlRadius_le δ_det (N := 2) (by omega) x
      have hpos := δ_det.pos x; dsimp only [δ_half]; linarith
    have htwo : ∀ {x z y : HalfLine}, dist x z < δ_half x → dist z y < δ_half z → dist x y < δ_det x := by
      intro x z y hxz hzy
      have hnear : δ_half z ≤ (3 / 2 : ℝ) * δ_half x :=
        chainControlRadius_near_le δ_det (N := 2) (by omega)
          (by dsimp only [δ_half] at hxz ⊢; have hpos0 := (chainControlRadius δ_det 2 (by omega)).pos x; push_cast; linarith)
      have hmul : (2 * (2 : ℝ)) * δ_half x < δ_det x := chainControlRadius_mul_lt δ_det (N := 2) (by omega) x
      have hpos := δ_half.pos x
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ < δ_half x + δ_half z := add_lt_add hxz hzy
        _ ≤ δ_half x + (3 / 2 : ℝ) * δ_half x := by linarith
        _ < δ_det x := by linarith
    have hmem_Din : ∀ {u : Euc 2}, ‖u‖ ≤ ρ₀ → ∃ hnot : D_ext u ∉ S_big.ObsAll,
        (⟨D_ext u, hnot⟩ : {y : M // y ∉ S_big.ObsAll}) ∈ Set.range D_in := fun {u} hu => by
      let w : ClosedD2 := ⟨(1 / ρ₀) • u, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
          one_div, inv_mul_le_iff₀ hρ₀_pos, mul_one]; exact hu⟩
      have hEq : D_ext u = (D_in w).1 := dite_eq_left hu
      exact ⟨hEq ▸ (D_in w).2, w, Subtype.ext hEq.symm⟩
    have hmem_col : ∀ {u : Euc 2}, ρ₀ ≤ ‖u‖ → ‖u‖ ≤ 1 →
        D_ext u ∈ φ '' (whitneyInnerCoreEuc4 '' {u : Euc 2 | 31 / 32 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}) := fun {u} hlo hhi => by
      rw [hDext_on_col u hlo (le_trans hhi (by norm_num))]
      exact ⟨whitneyInnerCoreEuc4 u, ⟨u, ⟨hlo, hhi⟩, rfl⟩, rfl⟩
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩
    have hu₁1 : ‖u₁‖ ≤ 1 := mem_closedBall_zero_iff.mp hu₁
    have hu₂1 : ‖u₂‖ ≤ 1 := mem_closedBall_zero_iff.mp hu₂
    by_cases h1 : ‖u₁‖ ≤ ρ₀
    · obtain ⟨_, hm1⟩ := hmem_Din h1
      by_cases h2 : ‖u₂‖ ≤ ρ₀
      · obtain ⟨_, hm2⟩ := hmem_Din h2
        exact lt_trans (hDin_small _ hm1 _ hm2) (hhalf_lt _)
      · push Not at h2
        exact htwo (hDin_small _ hm1 _ hp_Din)
          (lt_of_lt_of_le (hcollar_small _ hp_col _ (hmem_col h2.le hu₂1)) (hcirc_le _))
    · push Not at h1
      by_cases h2 : ‖u₂‖ ≤ ρ₀
      · obtain ⟨_, hm2⟩ := hmem_Din h2
        exact htwo (lt_of_lt_of_le (hcollar_small _ (hmem_col h1.le hu₁1) _ hp_col) (hcirc_le _))
          (hDin_small _ hp_Din _ hm2)
      · push Not at h2
        exact lt_trans (lt_of_lt_of_le (hcollar_small _ (hmem_col h1.le hu₁1) _ (hmem_col h2.le hu₂1)) (hcirc_le _))
          (hhalf_lt _)
  -- Compute positive `C^0` budget `ε_sm > 0` preserving BOTH `Disjoint _ S_big.ObsAll` on `closedBall 0 (63/64)`
  -- AND `HasControlDiameter r δ_det` on `ClosedD2`!
  have hDext_avoid : ∀ u ∈ Metric.closedBall (0 : Euc 2) (63 / 64), D_ext u ∉ S_big.ObsAll := fun u hu => by
    have hu_le : ‖u‖ ≤ 63 / 64 := mem_closedBall_zero_iff.mp hu
    by_cases hle : ‖u‖ ≤ ρ₀
    · rw [show D_ext u = (D_in _).1 from dite_eq_left hle]; exact (D_in _).2
    · push Not at hle
      rw [hDext_on_col u hle.le (le_trans hu_le (by norm_num))]
      exact hcollar_avoid_big u hle.le hu_le
  have hε_ctrl_ex : ∃ ε₁ > 0, ∀ g : Euc 2 → M, (∀ u ∈ ClosedD2, dist (g u) (D_ext u) < ε₁) →
      HasControlDiameter r δ_det (g '' ClosedD2) := by
    let φm : ClosedD2 × ClosedD2 → ℝ := fun q => δ_det (r (D_ext q.1.1)) - dist (r (D_ext q.1.1)) (r (D_ext q.2.1))
    have hφm_cont : Continuous φm :=
      (δ_det.continuous_toFun.comp (hr.comp (hDext_cont.comp (continuous_subtype_val.comp continuous_fst)))).sub
        ((hr.comp (hDext_cont.comp (continuous_subtype_val.comp continuous_fst))).dist
          (hr.comp (hDext_cont.comp (continuous_subtype_val.comp continuous_snd))))
    have hne : (Set.univ : Set (ClosedD2 × ClosedD2)).Nonempty :=
      ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial⟩
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    obtain ⟨q₀, _, hq₀_min⟩ := isCompact_univ.exists_isMinOn hne hφm_cont.continuousOn
    set m : ℝ := φm q₀
    have hm_pos : 0 < m := sub_pos.mpr (hDext_small _ ⟨q₀.1.1, q₀.1.2, rfl⟩ _ ⟨q₀.2.1, q₀.2.2, rfl⟩)
    have hW_open : ∀ y : M, ∃ ρ > 0, (y ∈ D_ext '' ClosedD2 → ∀ w, dist w y < ρ →
        dist (r w) (r y) < m / 6 ∧ |δ_det (r w) - δ_det (r y)| < m / 6) := fun y => by
      by_cases hy : y ∈ D_ext '' ClosedD2
      · have h1 : IsOpen {w : M | dist (r w) (r y) < m / 6} :=
          isOpen_lt (hr.dist continuous_const) continuous_const
        have h2 : IsOpen {w : M | |δ_det (r w) - δ_det (r y)| < m / 6} :=
          isOpen_lt (continuous_abs.comp ((δ_det.continuous_toFun.comp hr).sub continuous_const)) continuous_const
        obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (h1.inter h2) y
          ⟨by change dist (r y) (r y) < m / 6; rw [dist_self]; positivity,
           by change |δ_det (r y) - δ_det (r y)| < m / 6; rw [sub_self, abs_zero]; positivity⟩
        exact ⟨ρ, hρ_pos, fun _ w hw => hρ_sub hw⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose rad hrad_pos hrad_spec using hW_open
    have hDext_cpt : IsCompact (D_ext '' ClosedD2) :=
      (isCompact_closedBall (0 : Euc 2) 1).image hDext_cont
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hDext_cpt.elim_finite_subcover_image
      (fun y _ => Metric.isOpen_ball (x := y) (ε := rad y / 2))
      (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (half_pos (hrad_pos y))⟩)
    have hs_ne : hs_fin.toFinset.Nonempty := by
      have h0 : D_ext 0 ∈ D_ext '' ClosedD2 := ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      rcases mem_iUnion₂.mp (hs_cov h0) with ⟨c, hcs, _⟩
      exact ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
    let ε₁ : ℝ := hs_fin.toFinset.inf' hs_ne fun c => rad c / 2
    have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ => half_pos (hrad_pos c)
    refine ⟨ε₁, hε₁_pos, fun g hg => ?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hpt : ∀ x ∈ ClosedD2, dist (r (g x)) (r (D_ext x)) < m / 3 ∧
        |δ_det (r (g x)) - δ_det (r (D_ext x))| < m / 3 := fun x hx => by
      rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hDx⟩
      have hc_in : c ∈ D_ext '' ClosedD2 := hs_sub hcs
      have hε₁_le : ε₁ ≤ rad c / 2 := Finset.inf'_le (fun c => rad c / 2) (hs_fin.mem_toFinset.mpr hcs)
      have hgx_c : dist (g x) c < rad c := by
        have htr := dist_triangle (g x) (D_ext x) c
        have h1 : dist (g x) (D_ext x) < ε₁ := hg x hx
        have h2 : dist (D_ext x) c < rad c / 2 := Metric.mem_ball.mp hDx
        linarith
      have hsp := hrad_spec c hc_in
      have h1 := hsp (D_ext x) (lt_trans (Metric.mem_ball.mp hDx) (half_lt_self (hrad_pos c)))
      have h2 := hsp (g x) hgx_c
      refine ⟨?_, ?_⟩
      · have htr := dist_triangle (r (g x)) (r c) (r (D_ext x))
        rw [dist_comm (r c) (r (D_ext x))] at htr; linarith [h1.1, h2.1]
      · have htr := abs_add_le (δ_det (r (g x)) - δ_det (r c)) (δ_det (r c) - δ_det (r (D_ext x)))
        rw [sub_add_sub_cancel] at htr; rw [abs_sub_comm (δ_det (r c)) _] at htr; linarith [h1.2, h2.2]
    obtain ⟨hdu, hδu⟩ := hpt u hu
    obtain ⟨hdv, _⟩ := hpt v hv
    have hm_le : m ≤ φm (⟨u, hu⟩, ⟨v, hv⟩) := hq₀_min trivial
    have htr1 : dist (r (g u)) (r (g v)) ≤
        dist (r (g u)) (r (D_ext u)) + dist (r (D_ext u)) (r (D_ext v)) + dist (r (D_ext v)) (r (g v)) := by
      have h1 := dist_triangle (r (g u)) (r (D_ext u)) (r (g v))
      have h2 := dist_triangle (r (D_ext u)) (r (D_ext v)) (r (g v))
      linarith
    rw [dist_comm (r (D_ext v)) (r (g v))] at htr1
    have hδ_lo : δ_det (r (D_ext u)) - m / 3 < δ_det (r (g u)) := by linarith [(abs_lt.mp hδu).1]
    dsimp only [φm] at hm_le
    linarith
  obtain ⟨ε₁, hε₁_pos, hε₁_ctrl⟩ := hε_ctrl_ex
  have hε₂_ex : ∃ ε₂ > 0, ∀ u ∈ Metric.closedBall (0 : Euc 2) (63 / 64),
      Metric.ball (D_ext u) ε₂ ⊆ (S_big.ObsAll)ᶜ := by
    have hcpt : IsCompact (D_ext '' Metric.closedBall (0 : Euc 2) (63 / 64)) :=
      (isCompact_closedBall (0 : Euc 2) (63 / 64)).image hDext_cont
    have hsub : D_ext '' Metric.closedBall (0 : Euc 2) (63 / 64) ⊆ (S_big.ObsAll)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩; exact hDext_avoid u hu
    obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := lebesgue_number_lemma_of_metric hcpt
      (ι := Unit) (c := fun _ => (S_big.ObsAll)ᶜ) (fun _ => S_big.isClosed_ObsAll.isOpen_compl)
      (fun y hy => mem_iUnion.mpr ⟨(), hsub hy⟩)
    exact ⟨ε₂, hε₂_pos, fun u hu w hw => by obtain ⟨_, h⟩ := hε₂_sub (D_ext u) ⟨u, hu, rfl⟩; exact h hw⟩
  obtain ⟨ε₂, hε₂_pos, hε₂_avoid⟩ := hε₂_ex
  let ε_sm : ℝ := min ε₁ ε₂
  have hεsm_pos : 0 < ε_sm := lt_min hε₁_pos hε₂_pos
  -- Smooth `D_ext` on `ClosedD2` relative to `{125/128 ≤ ‖u‖}` (`V₀ = {31/32 < ‖u‖ < 33/32}`)!
  let A_fix : Set (Euc 2) := {u : Euc 2 | 125 / 128 ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  let V₀ : Set (Euc 2) := {u : Euc 2 | ρ₀ < ‖u‖ ∧ ‖u‖ < 33 / 32}
  have hA_cl : IsClosed A_fix :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hV₀_open : IsOpen V₀ :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA_sub : A_fix ⊆ V₀ := fun u ⟨h1, h2⟩ => ⟨by dsimp only [ρ₀]; linarith, by linarith⟩
  have hDext_V₀ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_ext V₀ := by
    have hsm_φ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun u => φ (whitneyInnerCoreEuc4 u)) V₀ :=
      hφ_sm.comp contDiff_whitneyInnerCoreEuc4.contMDiff.contMDiffOn
        (fun u hu => hcollar_in_Ω u (by have h1 : (31 / 32 : ℝ) < ‖u‖ := hu.1; linarith) (le_of_lt hu.2))
    exact hsm_φ.congr fun u hu => hDext_on_col u (le_of_lt hu.1) (le_of_lt hu.2)
  obtain ⟨D_sm, V, hV_open, hCB_V, _, _, hDsm_V, hDsm_fix, _, hDsm_close⟩ :=
    exists_rel_smooth_approx_manifold (k := 2) (n := 4) hDext_cont
      (isCompact_closedBall (0 : Euc 2) 1) isOpen_univ (subset_univ _)
      hA_cl hV₀_open hA_sub hDext_V₀ hεsm_pos
  refine ⟨D_sm, V, hV_open, hCB_V, hDsm_V, ?_, ?_, ?_⟩
  · intro u hlo hhi
    rw [hDsm_fix u ⟨hlo, hhi⟩]
    exact hDext_on_col u (by dsimp only [ρ₀]; linarith) (by linarith)
  · intro u hu
    have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith)
    have hclose : dist (D_sm u) (D_ext u) < ε₂ := lt_of_lt_of_le (hDsm_close u hu1) (min_le_right _ _)
    exact hε₂_avoid u (mem_closedBall_zero_iff.mpr hu) hclose
  · exact hε₁_ctrl D_sm fun u hu => lt_of_lt_of_le (hDsm_close u hu) (min_le_left _ _)

/-! ### Part 2C — Relative Generic Self-Transverse Immersion Fixing Inward Collar &
Upper-Triangular Gram-Schmidt Boundary Splice → Genuine `CInfFramedDisc` -/

section RelChartPert
open Classical

/-- Local chart perturbation helper for relative generic immersions in `M`. -/
private def relChartPert {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (e : OpenPartialHomeomorph M Euc4) (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Euc 2 → M) (P : Euc 2 → Euc4) (x : Euc 2) : M :=
  let b : ContDiffBump c := ⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩
  if x ∈ Metric.ball c (2 * ρ) then e.symm (e (f x) + b x • P x) else f x

private def relChartPertParam {E_par M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (e : OpenPartialHomeomorph M Euc4) (c : Euc 2) {ρ : ℝ} (hρ : 0 < ρ)
    (f : Euc 2 → M) (P : E_par × Euc 2 → Euc4) (p : E_par) (x : Euc 2) : M :=
  relChartPert e c hρ f (fun z => P (p, z)) x

private lemma relChartPert_smooth {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {V : Set (Euc 2)} (hV : IsOpen V) {f : Euc 2 → M}
    (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f V)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_V : Metric.closedBall c (2 * ρ) ⊆ V)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P)
    (hP_tgt : ∀ x ∈ Metric.closedBall c (2 * ρ),
      e (f x) + (⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩ : ContDiffBump c) x • P x ∈ e.target) :
    let g := relChartPert e c hρ f P
    ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
    (∀ x ∉ Metric.closedBall c (7 * ρ / 4), g x = f x) ∧
    (∀ x ∈ Metric.ball c (2 * ρ), g x ∈ e.source ∧
      e (g x) = e (f x) + (⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩ : ContDiffBump c) x • P x) ∧
    (∀ x ∈ Metric.closedBall c (5 * ρ / 4), g x ∈ e.source ∧ e (g x) = e (f x) + P x) := by
  intro g
  let b : ContDiffBump c := ⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩
  have hzero_out : ∀ x, x ∉ Metric.closedBall c (7 * ρ / 4) → b x = 0 := fun x hx => by
    apply b.zero_of_le_dist; change 7 * ρ / 4 ≤ dist x c
    by_contra hlt; push Not at hlt; exact hx (Metric.mem_closedBall.mpr hlt.le)
  have hg_out : ∀ x ∉ Metric.closedBall c (7 * ρ / 4), g x = f x := fun x hx => by
    dsimp only [g, relChartPert]; split_ifs with hW
    · rw [hzero_out x hx, zero_smul, add_zero]
      exact e.left_inv (hcb_src ⟨x, Metric.ball_subset_closedBall hW, rfl⟩)
    · rfl
  have hg_in : ∀ x ∈ Metric.ball c (2 * ρ), g x ∈ e.source ∧ e (g x) = e (f x) + b x • P x := fun x hx => by
    have htgt := hP_tgt x (Metric.ball_subset_closedBall hx)
    dsimp only [g, relChartPert]; simp only [hx, ↓reduceIte]
    exact ⟨e.map_target htgt, e.right_inv htgt⟩
  have hg_core : ∀ x ∈ Metric.closedBall c (5 * ρ / 4), g x ∈ e.source ∧ e (g x) = e (f x) + P x := fun x hx => by
    have hx2 : x ∈ Metric.ball c (2 * ρ) := Metric.closedBall_subset_ball (by linarith) hx
    have hb1 : b x = 1 := b.one_of_mem_closedBall hx
    rcases hg_in x hx2 with ⟨h1, h2⟩; rw [hb1, one_smul] at h2; exact ⟨h1, h2⟩
  have hg_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V := by
    intro x hxV
    by_cases hx2 : x ∈ Metric.ball c (2 * ρ)
    · have h1_cd : ContDiffOn ℝ ∞ (e ∘ f) (Metric.ball c (2 * ρ)) :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
          (hf.mono (Metric.ball_subset_closedBall.trans hcb_V))
          (fun z hz => hcb_src ⟨z, Metric.ball_subset_closedBall hz, rfl⟩))
      have hsum_cd : ContDiffOn ℝ ∞ (fun z => e (f z) + b z • P z) (Metric.ball c (2 * ρ)) :=
        h1_cd.add (b.contDiff.contDiffOn.smul hP_sm.contDiffOn)
      have hcomp_md : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞
          (fun z => e.symm (e (f z) + b z • P z)) (Metric.ball c (2 * ρ)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he).comp hsum_cd.contMDiffOn
          (fun z hz => hP_tgt z (Metric.ball_subset_closedBall hz))
      have hev : g =ᶠ[𝓝 x] fun z => e.symm (e (f z) + b z • P z) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx2] with z hz
        dsimp only [g, b, relChartPert]; simp only [hz, ↓reduceIte]
      exact ((hcomp_md.contMDiffAt (Metric.isOpen_ball.mem_nhds hx2)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hx_out : x ∉ Metric.closedBall c (7 * ρ / 4) := fun h =>
        hx2 (Metric.closedBall_subset_ball (by linarith) h)
      have hev : g =ᶠ[𝓝 x] f := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx_out] with z hz; exact hg_out z hz
      exact ((hf.contMDiffAt (hV.mem_nhds hxV)).congr_of_eventuallyEq hev).contMDiffWithinAt
  exact ⟨hg_sm, hg_out, hg_in, hg_core⟩

private lemma relChartPert_joint_c1 {E_par M : Type*}
    [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {V : Set (Euc 2)} (hV : IsOpen V) {f : Euc 2 → M}
    (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f V)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_V : Metric.closedBall c (2 * ρ) ⊆ V)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0)
    {a : Euc 2} (haV : a ∈ V)
    {e_a : OpenPartialHomeomorph M Euc4} (hea : e_a ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    (hfa_src : f a ∈ e_a.source) :
    ∃ (η_a r_a : ℝ), 0 < η_a ∧ 0 < r_a ∧ Metric.ball a r_a ⊆ V ∧
      (∀ p ∈ Metric.ball (0 : E_par) η_a, ∀ z ∈ Metric.ball a r_a,
        relChartPertParam e c hρ f P p z ∈ e_a.source) ∧
      ContinuousOn (fun q : E_par × Euc 2 => relChartPertParam e c hρ f P q.1 q.2)
        (Metric.ball (0 : E_par) η_a ×ˢ Metric.ball a r_a) ∧
      ContDiffOn ℝ ∞ (fun q : E_par × Euc 2 => e_a (relChartPertParam e c hρ f P q.1 q.2))
        (Metric.ball (0 : E_par) η_a ×ˢ Metric.ball a r_a) ∧
      ContinuousOn (fun q : E_par × Euc 2 => fderiv ℝ (e_a ∘ relChartPertParam e c hρ f P q.1) q.2)
        (Metric.ball (0 : E_par) η_a ×ˢ Metric.ball a r_a) := by
  let g := relChartPertParam e c hρ f P
  let b : ContDiffBump c := ⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩
  by_cases ha2 : a ∈ Metric.ball c (2 * ρ)
  · let H : E_par × Euc 2 → Euc4 := fun q => e (f q.2) + b q.2 • P q
    have hef_cd : ContDiffOn ℝ ∞ (e ∘ f) (Metric.ball c (2 * ρ)) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he).comp
        (hf.mono (Metric.ball_subset_closedBall.trans hcb_V))
        (fun z hz => hcb_src ⟨z, Metric.ball_subset_closedBall hz, rfl⟩))
    have hH_cd : ContDiffOn ℝ ∞ H (Set.univ ×ˢ Metric.ball c (2 * ρ)) :=
      (hef_cd.comp contDiffOn_snd (fun _ hq => (by exact hq.2))).add
        ((b.contDiff.contDiffOn.comp contDiffOn_snd (fun _ _ => mem_univ _)).smul hP_sm.contDiffOn)
    let V_e : Set Euc4 := e.target ∩ e.symm ⁻¹' e_a.source
    have hVe_open : IsOpen V_e := e.continuousOn_symm.isOpen_inter_preimage e.open_target e_a.open_source
    have hH0_Ve : H (0, a) ∈ V_e := by
      have h0 : H (0, a) = e (f a) := by dsimp only [H]; rw [hP0 a, smul_zero, add_zero]
      rw [h0]
      have hfa_e : f a ∈ e.source := hcb_src ⟨a, Metric.ball_subset_closedBall ha2, rfl⟩
      exact ⟨e.map_source hfa_e, by rw [Set.mem_preimage, e.left_inv hfa_e]; exact hfa_src⟩
    let Ω_q : Set (E_par × Euc 2) := (Set.univ ×ˢ Metric.ball c (2 * ρ)) ∩ H ⁻¹' V_e
    have hΩq_open : IsOpen Ω_q :=
      hH_cd.continuousOn.isOpen_inter_preimage (isOpen_univ.prod Metric.isOpen_ball) hVe_open
    obtain ⟨ρ_q, hρq_pos, hρq_sub⟩ := Metric.isOpen_iff.mp hΩq_open (0, a) ⟨⟨mem_univ _, ha2⟩, hH0_Ve⟩
    have hbox_sub : Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q ⊆ Ω_q := by
      rintro ⟨p, z⟩ ⟨hp, hz⟩; apply hρq_sub; rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt (Metric.mem_ball.mp hp) (Metric.mem_ball.mp hz)
    have htr_cd : ContDiffOn ℝ ∞ (e_a ∘ e.symm) V_e :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas he).mono Set.inter_subset_left) Set.inter_subset_right)
    let F : E_par × Euc 2 → Euc4 := (e_a ∘ e.symm) ∘ H
    have hF_cd : ContDiffOn ℝ ∞ F (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      htr_cd.comp (hH_cd.mono (hbox_sub.trans Set.inter_subset_left)) (hbox_sub.trans Set.inter_subset_right)
    have hbox_open : IsOpen (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have hg_eq : ∀ q ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q,
        relChartPertParam e c hρ f P q.1 q.2 = e.symm (H q) := by
      rintro ⟨p, z⟩ hq; have hq2 : z ∈ Metric.ball c (2 * ρ) := (hbox_sub hq).1.2
      dsimp only [b, relChartPertParam, relChartPert, H]; simp only [hq2, ↓reduceIte]
    have hF_eq : ∀ q ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q,
        e_a (relChartPertParam e c hρ f P q.1 q.2) = F q := fun q hq => by
      rw [hg_eq q hq]; rfl
    have hball_sub_V : Metric.ball a ρ_q ⊆ V := fun z hz => by
      have h0z : (0, z) ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q :=
        ⟨Metric.mem_ball_self hρq_pos, hz⟩
      exact hcb_V (Metric.ball_subset_closedBall (hbox_sub h0z).1.2)
    have hH_box_cont : ContinuousOn H (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      hH_cd.continuousOn.mono (hbox_sub.trans Set.inter_subset_left)
    have hsrc_box : ∀ p ∈ Metric.ball (0 : E_par) ρ_q, ∀ z ∈ Metric.ball a ρ_q,
        relChartPertParam e c hρ f P p z ∈ e_a.source := fun p hp z hz => by
      have hmem : (p, z) ∈ Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q := ⟨hp, hz⟩
      have h1 : relChartPertParam e c hρ f P p z = e.symm (H (p, z)) := hg_eq (p, z) hmem
      have h2 : e.symm (H (p, z)) ∈ e_a.source := (hbox_sub hmem).2.2
      exact h1.symm ▸ h2
    have hcont_box : ContinuousOn (fun q : E_par × Euc 2 => relChartPertParam e c hρ f P q.1 q.2)
        (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      (e.continuousOn_symm.comp hH_box_cont (fun q hq => (hbox_sub hq).2.1)).congr hg_eq
    have hcd_box : ContDiffOn ℝ ∞ (fun q : E_par × Euc 2 => e_a (relChartPertParam e c hρ f P q.1 q.2))
        (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      hF_cd.congr hF_eq
    refine ⟨ρ_q, ρ_q, hρq_pos, hρq_pos, hball_sub_V, hsrc_box, hcont_box, hcd_box, ?_⟩
    have hfdF : ContinuousOn (fderiv ℝ F) (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      (hF_cd.fderiv_of_isOpen hbox_open (m := 0) (by simp)).continuousOn
    have hcomp : ContinuousOn (fun q : E_par × Euc 2 =>
        (fderiv ℝ F q).comp (ContinuousLinearMap.inr ℝ E_par (Euc 2)))
        (Metric.ball (0 : E_par) ρ_q ×ˢ Metric.ball a ρ_q) :=
      ((ContinuousLinearMap.compL ℝ (Euc 2) (E_par × Euc 2) Euc4).flip
        (ContinuousLinearMap.inr ℝ E_par (Euc 2))).continuous.comp_continuousOn hfdF
    refine hcomp.congr fun q hq => ?_
    have hF_diff : DifferentiableAt ℝ F q := (hF_cd.contDiffAt (hbox_open.mem_nhds hq)).differentiableAt (by simp)
    have hinj : HasFDerivAt (fun z : Euc 2 => (q.1, z)) (ContinuousLinearMap.inr ℝ E_par (Euc 2)) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hev : (e_a ∘ g q.1) =ᶠ[𝓝 q.2] fun z => F (q.1, z) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq.2] with z hz; exact hF_eq (q.1, z) ⟨hq.1, hz⟩
    exact ((hF_diff.hasFDerivAt.comp q.2 hinj).congr_of_eventuallyEq hev).fderiv
  · have ha_out : a ∉ Metric.closedBall c (7 * ρ / 4) := fun h => ha2 (Metric.closedBall_subset_ball (by linarith) h)
    let U_loc : Set (Euc 2) := (V ∩ f ⁻¹' e_a.source) ∩ (Metric.closedBall c (7 * ρ / 4))ᶜ
    have hUloc_open : IsOpen U_loc :=
      (hf.continuousOn.isOpen_inter_preimage hV e_a.open_source).inter isClosed_closedBall.isOpen_compl
    obtain ⟨r_a, hra_pos, hra_sub⟩ := Metric.isOpen_iff.mp hUloc_open a ⟨⟨haV, hfa_src⟩, ha_out⟩
    have hg_eq_f : ∀ p : E_par, ∀ z ∈ Metric.ball a r_a, g p z = f z := fun p z hz => by
      have hz_out : z ∉ Metric.closedBall c (7 * ρ / 4) := (hra_sub hz).2
      dsimp only [g, relChartPertParam, relChartPert]; split_ifs with hW
      · have hb0 : b z = 0 := by
          apply b.zero_of_le_dist; change 7 * ρ / 4 ≤ dist z c
          by_contra hlt; push Not at hlt; exact hz_out (Metric.mem_closedBall.mpr hlt.le)
        rw [hb0, zero_smul, add_zero]; exact e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall hW, rfl⟩)
      · rfl
    have heaf_cd : ContDiffOn ℝ ∞ (e_a ∘ f) (Metric.ball a r_a) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp
        (hf.mono fun z hz => (hra_sub hz).1.1) (fun z hz => (hra_sub hz).1.2))
    refine ⟨1, r_a, zero_lt_one, hra_pos, fun z hz => (hra_sub hz).1.1,
      fun p _ z hz => by show g p z ∈ e_a.source; rw [hg_eq_f p z hz]; exact (hra_sub hz).1.2,
      (hf.continuousOn.mono fun z hz => (hra_sub hz).1.1).comp continuousOn_snd (fun _ hq => (by exact hq.2))
        |>.congr fun q hq => hg_eq_f q.1 q.2 hq.2,
      (heaf_cd.comp contDiffOn_snd (fun _ hq => (by exact hq.2))).congr fun q hq => by
        show e_a (g q.1 q.2) = e_a (f q.2); rw [hg_eq_f q.1 q.2 hq.2], ?_⟩
    refine (((heaf_cd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn).comp
      continuousOn_snd (fun _ hq => (by exact hq.2))).congr fun q hq => ?_
    have hev : (e_a ∘ g q.1) =ᶠ[𝓝 q.2] (e_a ∘ f) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hq.2] with z hz
      show e_a (g q.1 z) = e_a (f z); rw [hg_eq_f q.1 z hz]
    exact hev.fderiv_eq

private lemma isOpen_injective_clm_2_4 :
    IsOpen {L : Euc 2 →L[ℝ] Euc4 | Function.Injective L} := by
  let e0 : Euc 2 := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single 1 (1 : ℝ)
  have hEq : {L : Euc 2 →L[ℝ] Euc4 | Function.Injective L} =
      {L : Euc 2 →L[ℝ] Euc4 | 0 < ‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - ⟪L e0, L e1⟫ ^ 2} := by
    ext L; simp only [Set.mem_ofPred_eq]
    constructor
    · intro hL
      have hcs := abs_real_inner_le_norm (L e0) (L e1)
      have hcs_sq : ⟪L e0, L e1⟫ ^ 2 ≤ ‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 := by
        have h1 : |⟪L e0, L e1⟫| ^ 2 ≤ (‖L e0‖ * ‖L e1‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [sq_abs, mul_pow] at h1; exact h1
      have hge : 0 ≤ ‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - ⟪L e0, L e1⟫ ^ 2 := sub_nonneg.mpr hcs_sq
      refine lt_of_le_of_ne hge fun heq => ?_
      have hne0 : L e0 ≠ 0 := fun h0 => by
        have := congrArg (fun u : Euc 2 => u 0) (hL (h0.trans (map_zero L).symm)); simp [e0] at this
      have h0pos : 0 < ‖L e0‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne0)
      let c : ℝ := ⟪L e0, L e1⟫ / ‖L e0‖ ^ 2
      have horth_sq : ‖L (e1 - c • e0)‖ ^ 2 = 0 := by
        rw [map_sub, map_smul, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
          inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          ← real_inner_comm (L e1) (L e0)]
        dsimp only [c]; field_simp [h0pos.ne']; linear_combination -heq
      have hsub0 : L (e1 - c • e0) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (L (e1 - c • e0))])
      have := congrArg (fun u : Euc 2 => u 1) (hL (hsub0.trans (map_zero L).symm)); simp [e0, e1] at this
    · intro hpos a b hab
      have hsub : L (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hdec : a - b = ((a - b) 0) • e0 + ((a - b) 1) • e1 := by ext i; fin_cases i <;> simp [e0, e1]
      rw [hdec, map_add, map_smul, map_smul] at hsub
      have hi0 : ((a - b) 0) * ‖L e0‖ ^ 2 + ((a - b) 1) * ⟪L e0, L e1⟫ = 0 := by
        have h := congrArg (fun w => ⟪L e0, w⟫) hsub
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right] at h; linarith
      have hi1 : ((a - b) 0) * ⟪L e0, L e1⟫ + ((a - b) 1) * ‖L e1‖ ^ 2 = 0 := by
        have h := congrArg (fun w => ⟪L e1, w⟫) hsub
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_right] at h
        rw [← real_inner_comm (L e1) (L e0)] at h; linarith
      have hdet0 : (a - b) 0 * (‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - ⟪L e0, L e1⟫ ^ 2) = 0 := by
        linear_combination ‖L e1‖ ^ 2 * hi0 - ⟪L e0, L e1⟫ * hi1
      have hdet1 : (a - b) 1 * (‖L e0‖ ^ 2 * ‖L e1‖ ^ 2 - ⟪L e0, L e1⟫ ^ 2) = 0 := by
        linear_combination -⟪L e0, L e1⟫ * hi0 + ‖L e0‖ ^ 2 * hi1
      have hc0 : (a - b) 0 = 0 := (mul_eq_zero.mp hdet0).resolve_right hpos.ne'
      have hc1 : (a - b) 1 = 0 := (mul_eq_zero.mp hdet1).resolve_right hpos.ne'
      exact sub_eq_zero.mp (by ext i; fin_cases i <;> assumption)
  rw [hEq]
  have h0c : Continuous (fun L : Euc 2 →L[ℝ] Euc4 => L e0) := (ContinuousLinearMap.apply ℝ Euc4 e0).continuous
  have h1c : Continuous (fun L : Euc 2 →L[ℝ] Euc4 => L e1) := (ContinuousLinearMap.apply ℝ Euc4 e1).continuous
  exact isOpen_lt continuous_const (((h0c.norm.pow 2).mul (h1c.norm.pow 2)).sub ((h0c.inner h1c).pow 2))

private lemma continuous_det_clm4_u5d :
    Continuous (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) := by
  have hEq : (fun L : Euc4 →L[ℝ] Euc4 => LinearMap.det L.toLinearMap) =
      fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap) := by
    funext L; exact (LinearMap.det_toMatrix _ L.toLinearMap).symm
  rw [hEq]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  have hentry : (fun L : Euc4 →L[ℝ] Euc4 =>
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis L.toLinearMap i j) =
      fun L => L (EuclideanSpace.basisFun (Fin 4) ℝ j) i := by
    funext L; simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  rw [hentry]
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (ContinuousLinearMap.apply ℝ Euc4 (EuclideanSpace.basisFun (Fin 4) ℝ j)).continuous

private lemma relChartPert_stability_margins {E_par M : Type*}
    [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {V K_c0 K_imm : Set (Euc 2)} (hV : IsOpen V)
    (hKc0 : IsCompact K_c0) (hKc0_V : K_c0 ⊆ V)
    (hKimm : IsCompact K_imm) (hKimm_V : K_imm ⊆ V)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f V)
    (himm : ∀ x ∈ K_imm, IsManifoldImmersionAt 2 4 f x)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_V : Metric.closedBall c (2 * ρ) ⊆ V)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0)
    {ε : ℝ} (hε : 0 < ε)
    {m_open : ℕ} {K_o : Fin m_open → Set (Euc 2)} {W_o : Fin m_open → Set M}
    (hKo_cpt : ∀ j, IsCompact (K_o j)) (hKo_V : ∀ j, K_o j ⊆ V)
    (hWo_open : ∀ j, IsOpen (W_o j)) (hWo_sub : ∀ j, f '' K_o j ⊆ W_o j) :
    ∃ η > 0, ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ),
        e (f x) + (⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩ : ContDiffBump c) x • P (p, x) ∈ e.target) ∧
      (∀ x ∈ K_c0, dist (relChartPertParam e c hρ f P p x) (f x) < ε) ∧
      (∀ x ∈ K_imm, IsManifoldImmersionAt 2 4 (relChartPertParam e c hρ f P p) x) ∧
      (∀ j : Fin m_open, relChartPertParam e c hρ f P p '' K_o j ⊆ W_o j) := by
  classical
  let g := relChartPertParam e c hρ f P
  let b : ContDiffBump c := ⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩
  have hg0 : ∀ z, g 0 z = f z := fun z => by
    dsimp only [g, relChartPertParam, relChartPert]; split_ifs with hW
    · rw [hP0 z, smul_zero, add_zero]; exact e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall hW, rfl⟩)
    · rfl
  -- (1) Target margin on `closedBall c (2 * ρ)`
  have hη_tgt : ∃ η₁ > 0, ∀ p : E_par, ‖p‖ < η₁ →
      ∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + b x • P (p, x) ∈ e.target := by
    let F : E_par × Euc 2 → Euc4 := fun q => e (f q.2) + b q.2 • P q
    have hF_cont : ContinuousOn F (Set.univ ×ˢ Metric.closedBall c (2 * ρ)) :=
      ((e.continuousOn.comp (hf.continuousOn.mono hcb_V) (fun x hx => hcb_src ⟨x, hx, rfl⟩)).comp
        continuousOn_snd (fun _ hq => (by exact hq.2))).add
        ((b.continuous.continuousOn.comp continuousOn_snd (fun _ _ => mem_univ _)).smul
          hP_sm.continuous.continuousOn)
    have hpt : ∀ x : Euc 2, ∃ r > 0, (x ∈ Metric.closedBall c (2 * ρ) →
        ∀ p : E_par, ‖p‖ < r → ∀ z ∈ Metric.ball x r, z ∈ Metric.closedBall c (2 * ρ) → F (p, z) ∈ e.target) := by
      intro x; by_cases hx : x ∈ Metric.closedBall c (2 * ρ)
      · have h0 : F (0, x) ∈ e.target := by
          dsimp only [F]; rw [hP0 x, smul_zero, add_zero]; exact e.map_source (hcb_src ⟨x, hx, rfl⟩)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp e.open_target (F (0, x)) h0
        have hcont_at : ContinuousWithinAt F (Set.univ ×ˢ Metric.closedBall c (2 * ρ)) (0, x) :=
          hF_cont (0, x) ⟨mem_univ _, hx⟩
        obtain ⟨r, hr_pos, hr_spec⟩ := Metric.continuousWithinAt_iff.mp hcont_at δ hδ_pos
        refine ⟨r, hr_pos, fun _ p hp z hz hzc => hδ_sub (hr_spec ⟨mem_univ _, hzc⟩ ?_)⟩
        rw [Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose r hr_pos hr_spec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall c (2 * ρ)).elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball (x := x) (ε := r x))
      (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩)
    have hs_ne : hs_fin.toFinset.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov (Metric.mem_closedBall_self (by positivity))) with ⟨a, has, _⟩
      exact ⟨a, hs_fin.mem_toFinset.mpr has⟩
    refine ⟨hs_fin.toFinset.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun a _ => hr_pos a, fun p hp x hx => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
    exact hr_spec a (hs_sub has) p (lt_of_lt_of_le hp (Finset.inf'_le r (hs_fin.mem_toFinset.mpr has))) x hxa hx
  -- (2) `C^0` margin on `K_c0` and open-set preservation on `K_o j`
  have hη_open_each : ∀ (K : Set (Euc 2)) (W : Set M), IsCompact K → K ⊆ V → IsOpen W → f '' K ⊆ W →
      ∃ η > 0, ∀ p : E_par, ‖p‖ < η → g p '' K ⊆ W := by
    intro K W hK hKV hW hsub
    have hpt : ∀ a ∈ K, ∃ r > 0, ∃ η > 0, ∀ p : E_par, ‖p‖ < η → ∀ z ∈ Metric.ball a r, g p z ∈ W := by
      intro a ha
      let ea := chartAt Euc4 (f a)
      have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
      obtain ⟨ηa, ra, hηa, hra, _, _, hcont_g, _, _⟩ :=
        relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hKV ha) hea (mem_chart_source Euc4 (f a))
      have hopen : IsOpen ((Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) ∩
          (fun q : E_par × Euc 2 => g q.1 q.2) ⁻¹' W) :=
        hcont_g.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) hW
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (0, a)
        ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, by show g 0 a ∈ W; rw [hg0]; exact hsub ⟨a, ha, rfl⟩⟩
      refine ⟨r, hr_pos, r, hr_pos, fun p hp z hz => ?_⟩
      have hmem : (p, z) ∈ Metric.ball (0, a) r := by
        rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
      exact (hr_sub hmem).2
    have hpt' : ∀ a : Euc 2, ∃ r > 0, ∃ η > 0, (a ∈ K → ∀ p : E_par, ‖p‖ < η → ∀ z ∈ Metric.ball a r, g p z ∈ W) := by
      intro a; by_cases ha : a ∈ K
      · obtain ⟨r, hr, η, hη, hs⟩ := hpt a ha; exact ⟨r, hr, η, hη, fun _ => hs⟩
      · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => False.elim (ha h)⟩
    choose r' hr'_pos η' hη'_pos hspec' using hpt'
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
      (fun a _ => Metric.isOpen_ball (x := a) (ε := r' a))
      (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hr'_pos a)⟩)
    by_cases hs_ne : s.Nonempty
    · have hneF : hs_fin.toFinset.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
      refine ⟨hs_fin.toFinset.inf' hneF η', (Finset.lt_inf'_iff hneF).mpr fun a _ => hη'_pos a, fun p hp => ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rcases mem_iUnion₂.mp (hs_cov hz) with ⟨a, has, hza⟩
      exact hspec' a (hs_sub has) p (lt_of_lt_of_le hp (Finset.inf'_le η' (hs_fin.mem_toFinset.mpr has))) z hza
    · refine ⟨1, zero_lt_one, fun _ _ => ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rcases mem_iUnion₂.mp (hs_cov hz) with ⟨a, has, _⟩
      exact False.elim (hs_ne ⟨a, has⟩)
  -- (2a) `C^0` margin on `K_c0`
  have hη_c0 : ∃ η₂ > 0, ∀ p : E_par, ‖p‖ < η₂ → ∀ x ∈ K_c0, dist (g p x) (f x) < ε := by
    have hpt : ∀ a : Euc 2, ∃ r > 0, ∃ η > 0,
        (a ∈ K_c0 → ∀ p : E_par, ‖p‖ < η → ∀ z ∈ Metric.ball a r, dist (g p z) (f z) < ε) := by
      intro a; by_cases ha : a ∈ K_c0
      · let ea := chartAt Euc4 (f a)
        have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
        obtain ⟨ηa, ra, hηa, hra, hraV, _, hcont_g, _, _⟩ :=
          relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hKc0_V ha) hea (mem_chart_source Euc4 (f a))
        have hd_cont : ContinuousOn (fun q : E_par × Euc 2 => dist (g q.1 q.2) (f q.2))
            (Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) :=
          continuous_dist.comp_continuousOn
            (hcont_g.prodMk ((hf.continuousOn.mono hraV).comp continuousOn_snd (fun _ hq => (by exact hq.2))))
        have hopen : IsOpen ((Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) ∩
            (fun q : E_par × Euc 2 => dist (g q.1 q.2) (f q.2)) ⁻¹' Iio ε) :=
          hd_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_Iio
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (0, a)
          ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, by
            show dist (g 0 a) (f a) < ε; rw [hg0, dist_self]; exact hε⟩
        refine ⟨r, hr_pos, r, hr_pos, fun _ p hp z hz => ?_⟩
        have hmem : (p, z) ∈ Metric.ball (0, a) r := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
        exact (hr_sub hmem).2
      · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => False.elim (ha h)⟩
    choose r hr_pos η hη_pos hspec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hKc0.elim_finite_subcover_image
      (fun a _ => Metric.isOpen_ball (x := a) (ε := r a))
      (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hr_pos a)⟩)
    by_cases hs_ne : s.Nonempty
    · have hneF : hs_fin.toFinset.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
      refine ⟨hs_fin.toFinset.inf' hneF η, (Finset.lt_inf'_iff hneF).mpr fun a _ => hη_pos a, fun p hp x hx => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
      exact hspec a (hs_sub has) p (lt_of_lt_of_le hp (Finset.inf'_le η (hs_fin.mem_toFinset.mpr has))) x hxa
    · refine ⟨1, zero_lt_one, fun _ _ x hx => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩
      exact False.elim (hs_ne ⟨a, has⟩)
  -- (3) Immersion preservation on `K_imm`
  have hη_imm : ∃ η₃ > 0, ∀ p : E_par, ‖p‖ < η₃ →
      (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + b x • P (p, x) ∈ e.target) →
      ∀ x ∈ K_imm, IsManifoldImmersionAt 2 4 (g p) x := by
    have hpt : ∀ a : Euc 2, ∃ r > 0, ∃ η > 0,
        (a ∈ K_imm → ∀ p : E_par, ‖p‖ < η →
          (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + b x • P (p, x) ∈ e.target) →
          ∀ z ∈ Metric.ball a r, IsManifoldImmersionAt 2 4 (g p) z) := by
      intro a; by_cases ha : a ∈ K_imm
      · let ea := chartAt Euc4 (f a)
        have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
        obtain ⟨ηa, ra, hηa, hra, hraV, hsrc_a, _, _, hfd_cont⟩ :=
          relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hKimm_V ha) hea (mem_chart_source Euc4 (f a))
        have hfd0 : fderiv ℝ (ea ∘ g 0) a = fderiv ℝ (ea ∘ f) a := by
          have hfun : ea ∘ g 0 = ea ∘ f := funext fun z => congrArg ea (hg0 z)
          rw [hfun]
        have hinj0 : Function.Injective (fderiv ℝ (ea ∘ g 0) a) := by
          rw [hfd0]
          exact (isManifoldImmersionAt_iff_chart (hf.contMDiffAt (hV.mem_nhds (hKimm_V ha))) hea
            (mem_chart_source Euc4 (f a))).mp (himm a ha)
        have hopen : IsOpen ((Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) ∩
            (fun q : E_par × Euc 2 => fderiv ℝ (ea ∘ g q.1) q.2) ⁻¹' {L | Function.Injective L}) :=
          hfd_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_injective_clm_2_4
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (0, a)
          ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩, hinj0⟩
        refine ⟨r, hr_pos, r, hr_pos, fun _ p hp htgt z hz => ?_⟩
        have hmem : (p, z) ∈ Metric.ball (0, a) r := by
          rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
        have hq := hr_sub hmem
        have hgp_sm := (relChartPert_smooth hV hf he hρ hcb_V hcb_src
          (hP_sm.comp (contDiff_const.prodMk contDiff_id)) htgt).1
        exact (isManifoldImmersionAt_iff_chart (hgp_sm.contMDiffAt (hV.mem_nhds (hraV hq.1.2)))
          hea (hsrc_a p hq.1.1 z hq.1.2)).mpr hq.2
      · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => False.elim (ha h)⟩
    choose r hr_pos η hη_pos hspec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hKimm.elim_finite_subcover_image
      (fun a _ => Metric.isOpen_ball (x := a) (ε := r a))
      (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (hr_pos a)⟩)
    by_cases hs_ne : s.Nonempty
    · have hneF : hs_fin.toFinset.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
      refine ⟨hs_fin.toFinset.inf' hneF η, (Finset.lt_inf'_iff hneF).mpr fun a _ => hη_pos a, fun p hp htgt x hx => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
      exact hspec a (hs_sub has) p (lt_of_lt_of_le hp (Finset.inf'_le η (hs_fin.mem_toFinset.mpr has))) htgt x hxa
    · refine ⟨1, zero_lt_one, fun _ _ _ x hx => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩
      exact False.elim (hs_ne ⟨a, has⟩)
  -- (4) Combine finitely many `K_o j` open margins
  have hη_open_all : ∃ η₄ > 0, ∀ p : E_par, ‖p‖ < η₄ → ∀ j : Fin m_open, g p '' K_o j ⊆ W_o j := by
    choose ηj hηj_pos hηj_spec using fun j : Fin m_open =>
      hη_open_each (K_o j) (W_o j) (hKo_cpt j) (hKo_V j) (hWo_open j) (hWo_sub j)
    by_cases hm : (Finset.univ : Finset (Fin m_open)).Nonempty
    · refine ⟨Finset.univ.inf' hm ηj, (Finset.lt_inf'_iff hm).mpr fun j _ => hηj_pos j, fun p hp j => ?_⟩
      exact hηj_spec j p (lt_of_lt_of_le hp (Finset.inf'_le ηj (Finset.mem_univ j)))
    · refine ⟨1, zero_lt_one, fun _ _ j => False.elim (hm ⟨j, Finset.mem_univ j⟩)⟩
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := hη_tgt
  obtain ⟨η₂, hη₂_pos, hη₂⟩ := hη_c0
  obtain ⟨η₃, hη₃_pos, hη₃⟩ := hη_imm
  obtain ⟨η₄, hη₄_pos, hη₄⟩ := hη_open_all
  refine ⟨min (min η₁ η₂) (min η₃ η₄), lt_min (lt_min hη₁_pos hη₂_pos) (lt_min hη₃_pos hη₄_pos), fun p hp => ?_⟩
  have h1 : ‖p‖ < η₁ := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : ‖p‖ < η₂ := lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : ‖p‖ < η₃ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : ‖p‖ < η₄ := lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨hη₁ p h1, hη₂ p h2, hη₃ p h3 (hη₁ p h1), hη₄ p h4⟩

/-- Local injectivity & self-transversality persistence under small `relChartPert`! -/
private lemma relChartPert_locInj_and_transverse_margin {E_par M : Type*}
    [NormedAddCommGroup E_par] [NormedSpace ℝ E_par]
    [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {V K₀ : Set (Euc 2)} (hV : IsOpen V) (hK₀ : IsCompact K₀) (hK₀V : K₀ ⊆ V)
    {f : Euc 2 → M} (hf : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f V)
    (himm : ∀ x ∈ K₀, IsManifoldImmersionAt 2 4 f x)
    {R_inj : ℝ} (_hR_pos : 0 < R_inj)
    (hloc_inj : ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ R_inj → f x = f y → x = y)
    {m_tr : ℕ} {B₁ B₂ : Fin m_tr → Set (Euc 2)}
    (hB₁_cpt : ∀ j, IsCompact (B₁ j)) (hB₂_cpt : ∀ j, IsCompact (B₂ j))
    (hB₁_V : ∀ j, B₁ j ⊆ V) (hB₂_V : ∀ j, B₂ j ⊆ V)
    (htr : ∀ j, ∀ x ∈ B₁ j, ∀ y ∈ B₂ j, IsManifoldTransverseAt 4 f f x y)
    {e : OpenPartialHomeomorph M Euc4} (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {c : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (hcb_V : Metric.closedBall c (2 * ρ) ⊆ V)
    (hcb_src : f '' Metric.closedBall c (2 * ρ) ⊆ e.source)
    {P : E_par × Euc 2 → Euc4} (hP_sm : ContDiff ℝ ∞ P) (hP0 : ∀ x, P (0, x) = 0) :
    ∃ η > 0, ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ),
        e (f x) + (⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩ : ContDiffBump c) x • P (p, x) ∈ e.target) →
      (∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ R_inj →
        relChartPertParam e c hρ f P p x = relChartPertParam e c hρ f P p y → x = y) ∧
      (∀ j : Fin m_tr, ∀ x ∈ B₁ j, ∀ y ∈ B₂ j,
        IsManifoldTransverseAt 4 (relChartPertParam e c hρ f P p) (relChartPertParam e c hρ f P p) x y) := by
  classical
  let g := relChartPertParam e c hρ f P
  let b : ContDiffBump c := ⟨5 * ρ / 4, 7 * ρ / 4, by linarith, by linarith⟩
  have hg0 : ∀ z, g 0 z = f z := fun z => by
    dsimp only [g, relChartPertParam, relChartPert]; split_ifs with hW
    · rw [hP0 z, smul_zero, add_zero]; exact e.left_inv (hcb_src ⟨z, Metric.ball_subset_closedBall hW, rfl⟩)
    · rfl
  have hη_loc : ∃ η_L > 0, ∀ p : E_par, ‖p‖ < η_L →
      ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ R_inj → g p x = g p y → x = y := by
    have hpt : ∀ a : Euc 2, ∃ r > 0, ∃ η > 0,
        (a ∈ K₀ → ∀ p : E_par, ‖p‖ < η → ∀ x ∈ Metric.ball a r, ∀ y ∈ Metric.ball a r, g p x = g p y → x = y) := by
      intro a; by_cases ha : a ∈ K₀
      · let ea := chartAt Euc4 (f a)
        have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
        obtain ⟨ηa, ra, hηa, hra, _, _, _, hcd_joint, hfd_cont⟩ :=
          relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hK₀V ha) hea (mem_chart_source Euc4 (f a))
        let L : Euc 2 →L[ℝ] Euc4 := fderiv ℝ (ea ∘ f) a
        have hL_inj : Function.Injective L :=
          (isManifoldImmersionAt_iff_chart (hf.contMDiffAt (hV.mem_nhds (hK₀V ha))) hea (mem_chart_source Euc4 (f a))).mp (himm a ha)
        have hS_ne : (Metric.sphere (0 : Euc 2) 1).Nonempty := ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single]⟩
        obtain ⟨u₀, hu₀S, hu₀_min⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_isMinOn hS_ne
          (continuous_norm.comp L.continuous).continuousOn
        have hm_pos : 0 < ‖L u₀‖ := norm_pos_iff.mpr fun h0 => by
          have hu0 : u₀ = 0 := (injective_iff_map_eq_zero _).mp hL_inj u₀ h0
          have h1 : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀S; rw [hu0, norm_zero] at h1; norm_num at h1
        have hL_lb : ∀ u : Euc 2, ‖L u₀‖ * ‖u‖ ≤ ‖L u‖ := fun u => by
          by_cases hu : u = 0
          · subst hu; simp
          · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
            have h1 : ‖L u₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ := hu₀_min (by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])
            rwa [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_eq_div, le_div_iff₀ hpos] at h1
        have hg0_fd : fderiv ℝ (ea ∘ g 0) a = L := by
          have hfun : ea ∘ g 0 = ea ∘ f := funext fun z => congrArg ea (hg0 z)
          rw [hfun]
        have hopen_fd : IsOpen ((Metric.ball (0 : E_par) ηa ×ˢ Metric.ball a ra) ∩
            (fun q : E_par × Euc 2 => ‖fderiv ℝ (ea ∘ g q.1) q.2 - L‖) ⁻¹' Iio (‖L u₀‖ / 2)) :=
          (continuous_norm.comp_continuousOn (hfd_cont.sub continuousOn_const)).isOpen_inter_preimage
            (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_Iio
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_fd (0, a)
          ⟨⟨Metric.mem_ball_self hηa, Metric.mem_ball_self hra⟩,
            by show ‖fderiv ℝ (ea ∘ g 0) a - L‖ < _; rw [hg0_fd, sub_self, norm_zero]; positivity⟩
        refine ⟨r, hr_pos, r, hr_pos, fun _ p hp x hx y hy hEq => ?_⟩
        let H_p : Euc 2 → Euc4 := fun z => ea (g p z) - L z
        have hHp_diff : ∀ z ∈ Metric.ball a r, DifferentiableAt ℝ H_p z := fun z hz => by
          have hmem : (p, z) ∈ Metric.ball (0, a) r := by
            rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
          have hcd_z : ContDiffAt ℝ ∞ (ea ∘ g p) z :=
            (hcd_joint.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds (hr_sub hmem).1)).comp z
              (contDiffAt_const.prodMk contDiffAt_id)
          exact (hcd_z.differentiableAt (by simp)).sub L.differentiableAt
        have hHp_bd : ∀ z ∈ Metric.ball a r, ‖fderiv ℝ H_p z‖ ≤ ‖L u₀‖ / 2 := fun z hz => by
          have hmem : (p, z) ∈ Metric.ball (0, a) r := by
            rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hz)
          have hqz := hr_sub hmem
          have hcd_z : ContDiffAt ℝ ∞ (ea ∘ g p) z :=
            (hcd_joint.contDiffAt ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds hqz.1)).comp z
              (contDiffAt_const.prodMk contDiffAt_id)
          have hfd_Hp : HasFDerivAt H_p (fderiv ℝ (ea ∘ g p) z - L) z :=
            (hcd_z.differentiableAt (by simp)).hasFDerivAt.fun_sub L.hasFDerivAt
          rw [hfd_Hp.fderiv]
          exact hqz.2.le
        have hmvt := (convex_ball a r).norm_image_sub_le_of_norm_fderiv_le hHp_diff hHp_bd hy hx
        have hsub_eq : H_p x - H_p y = -(L (x - y)) := by dsimp only [H_p]; rw [hEq, map_sub]; abel
        rw [hsub_eq, norm_neg] at hmvt
        have h0 : ‖x - y‖ = 0 := by nlinarith [hL_lb (x - y), norm_nonneg (x - y)]
        exact sub_eq_zero.mp (norm_eq_zero.mp h0)
      · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => False.elim (ha h)⟩
    choose r hr_pos η_a hηa_pos hspec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK₀.elim_finite_subcover_image
      (fun a _ => Metric.isOpen_ball (x := a) (ε := r a / 2))
      (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (half_pos (hr_pos a))⟩)
    by_cases hs_ne : s.Nonempty
    · have hneF : hs_fin.toFinset.Nonempty := by rcases hs_ne with ⟨a, ha⟩; exact ⟨a, hs_fin.mem_toFinset.mpr ha⟩
      let r_min : ℝ := (hs_fin.toFinset.inf' hneF r) / 2
      have hrmin_pos : 0 < r_min := half_pos ((Finset.lt_inf'_iff hneF).mpr fun a _ => hr_pos a)
      let η_loc : ℝ := hs_fin.toFinset.inf' hneF η_a
      have hηloc_pos : 0 < η_loc := (Finset.lt_inf'_iff hneF).mpr fun a _ => hηa_pos a
      let P_far : Set (Euc 2 × Euc 2) := {q ∈ K₀ ×ˢ K₀ | r_min ≤ dist q.1 q.2 ∧ dist q.1 q.2 ≤ R_inj}
      have hP_cpt : IsCompact P_far := (hK₀.prod hK₀).of_isClosed_subset
        ((hK₀.isClosed.prod hK₀.isClosed).inter ((isClosed_le continuous_const (continuous_fst.dist continuous_snd)).inter
          (isClosed_le (continuous_fst.dist continuous_snd) continuous_const))) (fun _ hq => hq.1)
      have hε_far : ∃ ε_far > 0, ∀ q ∈ P_far, ε_far ≤ dist (f q.1) (f q.2) := by
        by_cases hPne : P_far.Nonempty
        · have hd_cont : ContinuousOn (fun q : Euc 2 × Euc 2 => dist (f q.1) (f q.2)) P_far :=
            continuous_dist.comp_continuousOn
              (((hf.continuousOn.mono hK₀V).comp continuousOn_fst (fun _ hq => (by exact hq.1.1))).prodMk
                ((hf.continuousOn.mono hK₀V).comp continuousOn_snd (fun _ hq => (by exact hq.1.2))))
          obtain ⟨q₀, hq₀, hq₀_min⟩ := hP_cpt.exists_isMinOn hPne hd_cont
          have hpos : 0 < dist (f q₀.1) (f q₀.2) := dist_pos.mpr fun hEq => by
            have := hloc_inj q₀.1 hq₀.1.1 q₀.2 hq₀.1.2 hq₀.2.2 hEq
            have hq2 := hq₀.2.1; rw [this, dist_self] at hq2; linarith
          exact ⟨dist (f q₀.1) (f q₀.2), hpos, fun q hq => hq₀_min hq⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hPne
          exact ⟨1, zero_lt_one, fun q hq => False.elim (by rw [hPne] at hq; exact hq)⟩
      obtain ⟨ε_far, hεfar_pos, hεfar_le⟩ := hε_far
      obtain ⟨η_c0, hηc0_pos, hηc0⟩ := relChartPert_stability_margins hV hK₀ hK₀V isCompact_empty
        (empty_subset _) hf (fun _ h => False.elim h) he hρ hcb_V hcb_src hP_sm hP0 (by positivity : 0 < ε_far / 3)
        (m_open := 0) (K_o := Fin.elim0) (W_o := Fin.elim0) (fun j => j.elim0) (fun j => j.elim0)
        (fun j => j.elim0) (fun j => j.elim0)
      refine ⟨min η_loc η_c0, lt_min hηloc_pos hηc0_pos, fun p hp x hx y hy hxy hEq => ?_⟩
      by_cases hclose : dist x y < r_min
      · rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
        have hra_le : r_min ≤ r a / 2 := by have := Finset.inf'_le r (hs_fin.mem_toFinset.mpr has); dsimp [r_min]; linarith
        have hx_in : x ∈ Metric.ball a (r a) := Metric.ball_subset_ball (by linarith [hr_pos a]) hxa
        have hy_in : y ∈ Metric.ball a (r a) := by
          rw [Metric.mem_ball] at hxa ⊢
          calc dist y a ≤ dist y x + dist x a := dist_triangle _ _ _
            _ = dist x y + dist x a := by rw [dist_comm y x]
            _ < r_min + r a / 2 := add_lt_add hclose hxa
            _ ≤ r a := by linarith
        exact hspec a (hs_sub has) p (lt_of_lt_of_le (lt_of_lt_of_le hp (min_le_left _ _))
          (Finset.inf'_le η_a (hs_fin.mem_toFinset.mpr has))) x hx_in y hy_in hEq
      · push Not at hclose; exfalso
        have hfar := hεfar_le (x, y) ⟨⟨hx, hy⟩, hclose, hxy⟩
        have h1 := (hηc0 p (lt_of_lt_of_le hp (min_le_right _ _))).2.1 x hx
        have h2 := (hηc0 p (lt_of_lt_of_le hp (min_le_right _ _))).2.1 y hy
        have htri : dist (f x) (f y) ≤ dist (f x) (g p x) + dist (g p y) (f y) := by
          rw [← hEq]; exact dist_triangle _ _ _
        rw [dist_comm (f x) (g p x)] at htri; linarith
    · refine ⟨1, zero_lt_one, fun _ _ x hx _ _ _ _ => False.elim ?_⟩
      rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, _⟩; exact hs_ne ⟨a, has⟩
  have hη_tr_each : ∀ j : Fin m_tr, ∃ η > 0, ∀ p : E_par, ‖p‖ < η →
      (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + b x • P (p, x) ∈ e.target) →
      ∀ x ∈ B₁ j, ∀ y ∈ B₂ j, IsManifoldTransverseAt 4 (g p) (g p) x y := fun j => by
    have hpt : ∀ ab : Euc 2 × Euc 2, ∃ r > 0, ∃ η > 0,
        (ab ∈ B₁ j ×ˢ B₂ j → ∀ p : E_par, ‖p‖ < η →
          (∀ x ∈ Metric.closedBall c (2 * ρ), e (f x) + b x • P (p, x) ∈ e.target) →
          ∀ xy ∈ Metric.ball ab r, IsManifoldTransverseAt 4 (g p) (g p) xy.1 xy.2) := by
      rintro ⟨a, b₀⟩; by_cases hab : (a, b₀) ∈ B₁ j ×ˢ B₂ j
      · by_cases hEq : f a = f b₀
        · let ea := chartAt Euc4 (f a)
          have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
          obtain ⟨η1, r1, hη1, hr1, hr1V, hsrc1, _, _, hfd1⟩ :=
            relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hB₁_V j hab.1) hea (mem_chart_source Euc4 (f a))
          obtain ⟨η2, r2, hη2, hr2, hr2V, hsrc2, _, _, hfd2⟩ :=
            relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hB₂_V j hab.2) hea (hEq ▸ mem_chart_source Euc4 (f a))
          let η0 := min η1 η2; let r0 := min r1 r2
          let dom := Metric.ball (0 : E_par) η0 ×ˢ Metric.ball (a, b₀) r0
          have htd_cont : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) =>
              LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g q.1) (ea ∘ g q.1) q.2.1 q.2.2).toLinearMap) dom := by
            have hm1 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) dom (Metric.ball 0 η1 ×ˢ Metric.ball a r1) :=
              fun q hq => ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
                Metric.ball_subset_ball (min_le_left _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hq.2)))⟩
            have hm2 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) dom (Metric.ball 0 η2 ×ˢ Metric.ball b₀ r2) :=
              fun q hq => ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1,
                Metric.ball_subset_ball (min_le_right _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hq.2)))⟩
            have h1c := hfd1.comp (continuousOn_fst.prodMk (continuousOn_fst.comp continuousOn_snd (fun _ _ => mem_univ _))) hm1
            have h2c := hfd2.comp (continuousOn_fst.prodMk (continuousOn_snd.comp continuousOn_snd (fun _ _ => mem_univ _))) hm2
            let pL : Euc4 →L[ℝ] Euc 2 := projLeft (rfl : 2 + 2 = 4)
            let pR : Euc4 →L[ℝ] Euc 2 := projRight (rfl : 2 + 2 = 4)
            have hcomb : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) =>
                (fderiv ℝ (ea ∘ g q.1) q.2.1).comp pL + (fderiv ℝ (ea ∘ g q.1) q.2.2).comp pR) dom :=
              (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip pL).continuous.comp_continuousOn h1c).add
                (((ContinuousLinearMap.compL ℝ Euc4 (Euc 2) Euc4).flip pR).continuous.comp_continuousOn h2c)
            exact (continuous_det_clm4_u5d.comp_continuousOn hcomb).congr fun _ _ => rfl
          have hdet0 : LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g 0) (ea ∘ g 0) a b₀).toLinearMap ≠ 0 := by
            have hfun0 : ea ∘ g 0 = ea ∘ f := funext fun z => congrArg ea (hg0 z)
            have htd_eq : transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g 0) (ea ∘ g 0) a b₀ =
                transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ f) (ea ∘ f) a b₀ := by
              unfold transverseDiffMap; rw [hfun0]
            rw [htd_eq, transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4)]
            exact (isManifoldTransverseAt_iff_chart (hf.contMDiffAt (hV.mem_nhds (hB₁_V j hab.1)))
              (hf.contMDiffAt (hV.mem_nhds (hB₂_V j hab.2))) hea (mem_chart_source Euc4 (f a))
              (hEq ▸ mem_chart_source Euc4 (f a))).mp (htr j a hab.1 b₀ hab.2) (congrArg ea hEq)
          have hopen : IsOpen (dom ∩ (fun q : E_par × (Euc 2 × Euc 2) =>
              LinearMap.det (transverseDiffMap (rfl : 2 + 2 = 4) (ea ∘ g q.1) (ea ∘ g q.1) q.2.1 q.2.2).toLinearMap) ⁻¹' {t : ℝ | t ≠ 0}) :=
            htd_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_ne
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (0, (a, b₀))
            ⟨⟨Metric.mem_ball_self (lt_min hη1 hη2), Metric.mem_ball_self (lt_min hr1 hr2)⟩, hdet0⟩
          refine ⟨r, hr_pos, r, hr_pos, fun _ p hp htgt xy hxy => ?_⟩
          have hmem : (p, xy) ∈ Metric.ball (0, (a, b₀)) r := by
            rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
          have hq := hr_sub hmem
          have hx1 : xy.1 ∈ Metric.ball a r1 :=
            Metric.ball_subset_ball (min_le_left _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hq.1.2)))
          have hy2 : xy.2 ∈ Metric.ball b₀ r2 :=
            Metric.ball_subset_ball (min_le_right _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hq.1.2)))
          have hgp_sm := (relChartPert_smooth hV hf he hρ hcb_V hcb_src
            (hP_sm.comp (contDiff_const.prodMk contDiff_id)) htgt).1
          exact (isManifoldTransverseAt_iff_chart (hgp_sm.contMDiffAt (hV.mem_nhds (hr1V hx1)))
            (hgp_sm.contMDiffAt (hV.mem_nhds (hr2V hy2))) hea
            (hsrc1 p (Metric.ball_subset_ball (min_le_left _ _) hq.1.1) xy.1 hx1)
            (hsrc2 p (Metric.ball_subset_ball (min_le_right _ _) hq.1.1) xy.2 hy2)).mpr
            (fun _ => (transverseDiffMap_det_ne_zero_iff (rfl : 2 + 2 = 4) _ _ _ _).mp hq.2)
        · let ea := chartAt Euc4 (f a); let eb := chartAt Euc4 (f b₀)
          have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f a)
          have heb := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f b₀)
          obtain ⟨η1, r1, hη1, hr1, _, _, hcont1, _, _⟩ :=
            relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hB₁_V j hab.1) hea (mem_chart_source Euc4 (f a))
          obtain ⟨η2, r2, hη2, hr2, _, _, hcont2, _, _⟩ :=
            relChartPert_joint_c1 hV hf he hρ hcb_V hcb_src hP_sm hP0 (hB₂_V j hab.2) heb (mem_chart_source Euc4 (f b₀))
          let dom := Metric.ball (0 : E_par) (min η1 η2) ×ˢ Metric.ball (a, b₀) (min r1 r2)
          have hm1 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.1)) dom (Metric.ball 0 η1 ×ˢ Metric.ball a r1) :=
            fun q hq => ⟨Metric.ball_subset_ball (min_le_left _ _) hq.1,
              Metric.ball_subset_ball (min_le_left _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hq.2)))⟩
          have hm2 : MapsTo (fun q : E_par × (Euc 2 × Euc 2) => (q.1, q.2.2)) dom (Metric.ball 0 η2 ×ˢ Metric.ball b₀ r2) :=
            fun q hq => ⟨Metric.ball_subset_ball (min_le_right _ _) hq.1,
              Metric.ball_subset_ball (min_le_right _ _) (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hq.2)))⟩
          have h1c := hcont1.comp (continuousOn_fst.prodMk (continuousOn_fst.comp continuousOn_snd (fun _ _ => mem_univ _))) hm1
          have h2c := hcont2.comp (continuousOn_fst.prodMk (continuousOn_snd.comp continuousOn_snd (fun _ _ => mem_univ _))) hm2
          have hd_cont : ContinuousOn (fun q : E_par × (Euc 2 × Euc 2) => dist (g q.1 q.2.1) (g q.1 q.2.2)) dom :=
            continuous_dist.comp_continuousOn (h1c.prodMk h2c)
          have hopen : IsOpen (dom ∩ (fun q : E_par × (Euc 2 × Euc 2) => dist (g q.1 q.2.1) (g q.1 q.2.2)) ⁻¹' Ioi 0) :=
            hd_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_Ioi
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen (0, (a, b₀))
            ⟨⟨Metric.mem_ball_self (lt_min hη1 hη2), Metric.mem_ball_self (lt_min hr1 hr2)⟩,
              by show 0 < dist (g 0 a) (g 0 b₀); rw [hg0, hg0]; exact dist_pos.mpr hEq⟩
          refine ⟨r, hr_pos, r, hr_pos, fun _ p hp _ xy hxy hEq_xy => ?_⟩
          have hmem : (p, xy) ∈ Metric.ball (0, (a, b₀)) r := by
            rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (by simpa [dist_zero_right] using hp) (Metric.mem_ball.mp hxy)
          have hpos : 0 < dist (g p xy.1) (g p xy.2) := (hr_sub hmem).2
          rw [hEq_xy, dist_self] at hpos; exact False.elim (lt_irrefl 0 hpos)
      · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h => False.elim (hab h)⟩
    choose r hr_pos η hη_pos hspec using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := ((hB₁_cpt j).prod (hB₂_cpt j)).elim_finite_subcover_image
      (fun ab _ => Metric.isOpen_ball (x := ab) (ε := r ab))
      (fun ab hab => mem_iUnion₂.mpr ⟨ab, hab, Metric.mem_ball_self (hr_pos ab)⟩)
    by_cases hs_ne : s.Nonempty
    · have hneF : hs_fin.toFinset.Nonempty := by rcases hs_ne with ⟨ab, hab⟩; exact ⟨ab, hs_fin.mem_toFinset.mpr hab⟩
      refine ⟨hs_fin.toFinset.inf' hneF η, (Finset.lt_inf'_iff hneF).mpr fun ab _ => hη_pos ab, fun p hp htgt x hx y hy => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ j ×ˢ B₂ j from ⟨hx, hy⟩)) with ⟨ab, habs, hxyab⟩
      exact hspec ab (hs_sub habs) p (lt_of_lt_of_le hp (Finset.inf'_le η (hs_fin.mem_toFinset.mpr habs))) htgt (x, y) hxyab
    · refine ⟨1, zero_lt_one, fun _ _ _ x hx y hy => ?_⟩
      rcases mem_iUnion₂.mp (hs_cov (show (x, y) ∈ B₁ j ×ˢ B₂ j from ⟨hx, hy⟩)) with ⟨ab, habs, _⟩; exact False.elim (hs_ne ⟨ab, habs⟩)
  obtain ⟨η_L, hηL_pos, hηL⟩ := hη_loc
  choose η_t hηt_pos hηt using hη_tr_each
  by_cases hm : (Finset.univ : Finset (Fin m_tr)).Nonempty
  · let η_T := Finset.univ.inf' hm η_t
    have hηT_pos : 0 < η_T := (Finset.lt_inf'_iff hm).mpr fun j _ => hηt_pos j
    refine ⟨min η_L η_T, lt_min hηL_pos hηT_pos, fun p hp htgt =>
      ⟨hηL p (lt_of_lt_of_le hp (min_le_left _ _)),
       fun j => hηt j p (lt_of_lt_of_le (lt_of_lt_of_le hp (min_le_right _ _)) (Finset.inf'_le η_t (Finset.mem_univ j))) htgt⟩⟩
  · exact ⟨η_L, hηL_pos, fun p hp _ => ⟨hηL p hp, fun j => False.elim (hm ⟨j, Finset.mem_univ j⟩)⟩⟩

/-- **Relative Generic Self-Transverse `C^∞` Immersion Fixing Inward Collar
(`exists_rel_generic_immersion_fixing_annulus_4d`)**:
Given a `C^∞` map `f₀ : Euc 2 → M` on an open `V ⊇ ClosedD2` that is already a smooth immersion
and injective on `{r_in ≤ ‖u‖ ≤ 1}` (`0 < r_in < r_out < 1`), avoids closed `K_obs` on
`closedBall 0 r_out`, and has `HasControlDiameter r δ_det (f₀ '' ClosedD2)`, constructs a `C^∞`
self-transverse immersion `g` on an open `U₁ ⊇ ClosedD2` fixing `{r_out ≤ ‖u‖}` **IDENTICALLY**,
avoiding `K_obs` on `closedBall 0 r_out`, preserving `HasControlDiameter r δ_det`, and having
**FINITE** double points on `ClosedD2 × ClosedD2`! -/
theorem exists_rel_generic_immersion_fixing_annulus_4d
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ_det : ControlRadius}
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {r_in r_out : ℝ} (hr_in_pos : 0 < r_in) (hr_lt : r_in < r_out) (hr_out_lt1 : r_out < 1)
    {V : Set (Euc 2)} (hV : IsOpen V) (hD2_V : ClosedD2 ⊆ V)
    {f₀ : Euc 2 → M} (hf₀_sm : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ f₀ V)
    (hf₀_imm_ann : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → IsManifoldImmersionAt 2 4 f₀ u)
    (hf₀_inj_ann : Set.InjOn f₀ {u : Euc 2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ 1})
    (hf₀_avoid : ∀ u ∈ Metric.closedBall (0 : Euc 2) r_out, f₀ u ∉ K_obs)
    (hf₀_small : HasControlDiameter r δ_det (f₀ '' ClosedD2)) :
    ∃ (g : Euc 2 → M) (U₁ : Set (Euc 2)),
      IsOpen U₁ ∧ ClosedD2 ⊆ U₁ ∧ U₁ ⊆ V ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ u : Euc 2, r_out ≤ ‖u‖ → g u = f₀ u) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r_out, g u ∉ K_obs) ∧
      HasControlDiameter r δ_det (g '' ClosedD2) ∧
      (∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g p.1.1 = g p.2.1}.Finite := by
  classical
  let r_mid : ℝ := (r_in + r_out) / 2
  have hrin_mid : r_in < r_mid := by dsimp only [r_mid]; linarith
  have hmid_out : r_mid < r_out := by dsimp only [r_mid]; linarith
  let A_ann : Set (Euc 2) := {u : Euc 2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hAann_cl : IsClosed A_ann :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAann_cpt : IsCompact A_ann := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAann_cl
    (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)
  have hAann_V : A_ann ⊆ V := fun _ hu => hD2_V (mem_closedBall_zero_iff.mpr hu.2)
  -- Step 0: Positive `C^0` budget `ε₀ > 0`
  have hε_ex : ∃ ε₀ > 0,
      (∀ g : Euc 2 → M, (∀ u ∈ ClosedD2, dist (g u) (f₀ u) < ε₀) →
        HasControlDiameter r δ_det (g '' ClosedD2)) ∧
      (∀ u ∈ Metric.closedBall (0 : Euc 2) r_out, Metric.ball (f₀ u) ε₀ ⊆ K_obsᶜ) := by
    let φm : ClosedD2 × ClosedD2 → ℝ := fun q => δ_det (r (f₀ q.1.1)) - dist (r (f₀ q.1.1)) (r (f₀ q.2.1))
    have hf₀_c : ContinuousOn f₀ ClosedD2 := hf₀_sm.continuousOn.mono hD2_V
    have hφm_cont : Continuous φm :=
      (δ_det.continuous_toFun.comp (hr.comp (hf₀_c.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2))).sub
        ((hr.comp (hf₀_c.comp_continuous (continuous_subtype_val.comp continuous_fst) fun q => q.1.2)).dist
          (hr.comp (hf₀_c.comp_continuous (continuous_subtype_val.comp continuous_snd) fun q => q.2.2)))
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    obtain ⟨q₀, _, hq₀_min⟩ := isCompact_univ.exists_isMinOn
      ⟨(⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial⟩ hφm_cont.continuousOn
    set m : ℝ := φm q₀
    have hm_pos : 0 < m := sub_pos.mpr (hf₀_small _ ⟨q₀.1.1, q₀.1.2, rfl⟩ _ ⟨q₀.2.1, q₀.2.2, rfl⟩)
    have hW_open : ∀ y : M, ∃ ρ > 0, (y ∈ f₀ '' ClosedD2 → ∀ w, dist w y < ρ →
        dist (r w) (r y) < m / 6 ∧ |δ_det (r w) - δ_det (r y)| < m / 6) := fun y => by
      by_cases hy : y ∈ f₀ '' ClosedD2
      · have h1 : IsOpen {w : M | dist (r w) (r y) < m / 6} := isOpen_lt (hr.dist continuous_const) continuous_const
        have h2 : IsOpen {w : M | |δ_det (r w) - δ_det (r y)| < m / 6} :=
          isOpen_lt (continuous_abs.comp ((δ_det.continuous_toFun.comp hr).sub continuous_const)) continuous_const
        obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp (h1.inter h2) y
          ⟨by change dist (r y) (r y) < m / 6; rw [dist_self]; positivity,
           by change |δ_det (r y) - δ_det (r y)| < m / 6; rw [sub_self, abs_zero]; positivity⟩
        exact ⟨ρ, hρ_pos, fun _ w hw => hρ_sub hw⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose rad hrad_pos hrad_spec using hW_open
    have hf₀_cpt : IsCompact (f₀ '' ClosedD2) := (isCompact_closedBall (0 : Euc 2) 1).image_of_continuousOn hf₀_c
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hf₀_cpt.elim_finite_subcover_image
      (fun y _ => Metric.isOpen_ball (x := y) (ε := rad y / 2))
      (fun y hy => mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (half_pos (hrad_pos y))⟩)
    have hs_ne : hs_fin.toFinset.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov ⟨0, mem_closedBall_self zero_le_one, rfl⟩) with ⟨c, hcs, _⟩
      exact ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
    let ε₁ : ℝ := hs_fin.toFinset.inf' hs_ne fun c => rad c / 2
    have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hs_ne).mpr fun c _ => half_pos (hrad_pos c)
    have hcpt_out : IsCompact (f₀ '' Metric.closedBall (0 : Euc 2) r_out) :=
      (isCompact_closedBall (0 : Euc 2) r_out).image_of_continuousOn
        (hf₀_c.mono (Metric.closedBall_subset_closedBall hr_out_lt1.le))
    obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := lebesgue_number_lemma_of_metric hcpt_out
      (ι := Unit) (c := fun _ => K_obsᶜ) (fun _ => hK_obs.isOpen_compl)
      (fun y ⟨u, hu, hEq⟩ => mem_iUnion.mpr ⟨(), hEq ▸ hf₀_avoid u hu⟩)
    refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun g hg => ?_, fun u hu w hw => ?_⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have hpt : ∀ x ∈ ClosedD2, dist (r (g x)) (r (f₀ x)) < m / 3 ∧
          |δ_det (r (g x)) - δ_det (r (f₀ x))| < m / 3 := fun x hx => by
        rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨c, hcs, hfx⟩
        have hε₁_le : ε₁ ≤ rad c / 2 := Finset.inf'_le (fun c => rad c / 2) (hs_fin.mem_toFinset.mpr hcs)
        have hgx_c : dist (g x) c < rad c := by
          have htr := dist_triangle (g x) (f₀ x) c
          have h1 : dist (g x) (f₀ x) < ε₁ := lt_of_lt_of_le (hg x hx) (min_le_left _ _)
          have h2 : dist (f₀ x) c < rad c / 2 := Metric.mem_ball.mp hfx
          linarith
        have hsp := hrad_spec c (hs_sub hcs)
        have h1 := hsp (f₀ x) (lt_trans (Metric.mem_ball.mp hfx) (half_lt_self (hrad_pos c)))
        have h2 := hsp (g x) hgx_c
        refine ⟨?_, ?_⟩
        · have htr := dist_triangle (r (g x)) (r c) (r (f₀ x))
          rw [dist_comm (r c) (r (f₀ x))] at htr; linarith [h1.1, h2.1]
        · have htr := abs_add_le (δ_det (r (g x)) - δ_det (r c)) (δ_det (r c) - δ_det (r (f₀ x)))
          rw [sub_add_sub_cancel] at htr; rw [abs_sub_comm (δ_det (r c)) _] at htr; linarith [h1.2, h2.2]
      obtain ⟨hdu, hδu⟩ := hpt u hu; obtain ⟨hdv, _⟩ := hpt v hv
      have hm_le : m ≤ φm (⟨u, hu⟩, ⟨v, hv⟩) := hq₀_min trivial
      have htr1 : dist (r (g u)) (r (g v)) ≤
          dist (r (g u)) (r (f₀ u)) + dist (r (f₀ u)) (r (f₀ v)) + dist (r (f₀ v)) (r (g v)) := by
        have h1 := dist_triangle (r (g u)) (r (f₀ u)) (r (g v))
        have h2 := dist_triangle (r (f₀ u)) (r (f₀ v)) (r (g v)); linarith
      rw [dist_comm (r (f₀ v)) (r (g v))] at htr1
      have hδ_lo : δ_det (r (f₀ u)) - m / 3 < δ_det (r (g u)) := by linarith [(abs_lt.mp hδu).1]
      dsimp only [φm] at hm_le; linarith
    · obtain ⟨_, h⟩ := hε₂_sub (f₀ u) ⟨u, hu, rfl⟩
      exact h (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _))
  obtain ⟨ε₀, hε₀_pos, hε₀_ctrl, hε₀_avoid⟩ := hε_ex
  -- Step 1: Make `f₀` a `C^∞` immersion on ALL of `ClosedD2`, fixing `{r_mid ≤ ‖u‖}` IDENTICALLY!
  have hcov1 : ∀ x : Euc 2, ∃ ρ > 0, (x ∈ Metric.closedBall (0 : Euc 2) r_in →
      Metric.closedBall x (2 * ρ) ⊆ Metric.ball (0 : Euc 2) r_mid ∧
      f₀ '' Metric.closedBall x (2 * ρ) ⊆ (chartAt Euc4 (f₀ x)).source) := fun x => by
    by_cases hx : x ∈ Metric.closedBall (0 : Euc 2) r_in
    · let ex := chartAt Euc4 (f₀ x)
      have hxV : x ∈ V := hD2_V (Metric.closedBall_subset_closedBall (hr_lt.trans hr_out_lt1).le hx)
      have hopen : IsOpen ((V ∩ f₀ ⁻¹' ex.source) ∩ Metric.ball (0 : Euc 2) r_mid) :=
        (hf₀_sm.continuousOn.isOpen_inter_preimage hV ex.open_source).inter Metric.isOpen_ball
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen x
        ⟨⟨hxV, mem_chart_source Euc4 (f₀ x)⟩, Metric.closedBall_subset_ball hrin_mid hx⟩
      refine ⟨r₁ / 3, by positivity, fun _ => ⟨fun z hz => (hr₁_sub (Metric.closedBall_subset_ball (by linarith) hz)).2, ?_⟩⟩
      rintro _ ⟨z, hz, rfl⟩; exact (hr₁_sub (Metric.closedBall_subset_ball (by linarith) hz)).1.2
    · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
  choose ρ₁_pt hρ₁_pos hρ₁_spec using hcov1
  obtain ⟨s₁, hs₁_sub, hs₁_fin, hs₁_cov⟩ := (isCompact_closedBall (0 : Euc 2) r_in).elim_finite_subcover_image
    (fun x _ => Metric.isOpen_ball (x := x) (ε := ρ₁_pt x))
    (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hρ₁_pos x)⟩)
  let s₁List := hs₁_fin.toFinset.toList
  let m₁ : ℕ := s₁List.length
  let c₁ (i : Fin m₁) : Euc 2 := s₁List.get i
  have hc₁_mem : ∀ i : Fin m₁, c₁ i ∈ Metric.closedBall (0 : Euc 2) r_in := fun i =>
    hs₁_sub (hs₁_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem _ i)))
  let ρ₁ (i : Fin m₁) : ℝ := ρ₁_pt (c₁ i)
  let e₁ (i : Fin m₁) : OpenPartialHomeomorph M Euc4 := chartAt Euc4 (f₀ (c₁ i))
  have hcb₁_mid : ∀ i : Fin m₁, Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ Metric.ball (0 : Euc 2) r_mid :=
    fun i => (hρ₁_spec (c₁ i) (hc₁_mem i)).1
  have hcb₁_V : ∀ i : Fin m₁, Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ V := fun i =>
    (hcb₁_mid i).trans ((Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (hmid_out.trans hr_out_lt1).le)).trans hD2_V)
  have hstep1 : ∀ k ≤ m₁, ∃ g : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ u : Euc 2, r_mid ≤ ‖u‖ → g u = f₀ u) ∧
      (∀ u ∈ ClosedD2, dist (g u) (f₀ u) < (k : ℝ) * (ε₀ / (4 * ((m₁ : ℝ) + 1))) + ε₀ / (8 * ((m₁ : ℝ) + 1))) ∧
      (∀ i : Fin m₁, g '' Metric.closedBall (c₁ i) (2 * ρ₁ i) ⊆ (e₁ i).source) ∧
      (∀ x ∈ A_ann, IsManifoldImmersionAt 2 4 g x) ∧
      (∀ i : Fin m₁, i.1 < k → ∀ x ∈ Metric.closedBall (c₁ i) (ρ₁ i), IsManifoldImmersionAt 2 4 g x) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨f₀, hf₀_sm, fun _ _ => rfl, fun u _ => by rw [dist_self]; positivity,
        fun i => (hρ₁_spec (c₁ i) (hc₁_mem i)).2, fun x hx => hf₀_imm_ann x hx.1 hx.2, fun i hi => by omega⟩
    | succ k ih =>
      obtain ⟨g, hg_sm, hg_fix, hg_c0, hg_src, hg_ann, hg_imm⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m₁ := ⟨k, hk⟩
      let K_prev : Set (Euc 2) := A_ann ∪ ⋃ j ∈ {j : Fin m₁ | j.1 < k}, Metric.closedBall (c₁ j) (ρ₁ j)
      have hKprev_cpt : IsCompact K_prev := hAann_cpt.union
        ((Set.toFinite {j : Fin m₁ | j.1 < k}).isCompact_biUnion fun _ _ => isCompact_closedBall _ _)
      have hKprev_V : K_prev ⊆ V := Set.union_subset hAann_V (iUnion₂_subset fun j _ =>
        (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos (c₁ j)])).trans (hcb₁_V j))
      let P_lin : (Euc4 × Euc4) × Euc 2 → Euc4 := fun q => (q.2 0) • q.1.1 + (q.2 1) • q.1.2
      have hPlin_sm : ContDiff ℝ ∞ P_lin :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd).smul
          (contDiff_fst.comp contDiff_fst)).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd).smul
            (contDiff_snd.comp contDiff_fst))
      obtain ⟨η_st, hηst_pos, hηst⟩ := relChartPert_stability_margins hV (isCompact_closedBall (0 : Euc 2) 1) hD2_V
        hKprev_cpt hKprev_V hg_sm
        (fun x hx => by rcases hx with ha | hb; exact hg_ann x ha; rcases mem_iUnion₂.mp hb with ⟨j, hj, hxj⟩; exact hg_imm j hj x hxj)
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f₀ (c₁ idx))) (hρ₁_pos (c₁ idx))
        (hcb₁_V idx) (hg_src idx) hPlin_sm (fun x => by simp [P_lin])
        (by positivity : 0 < ε₀ / (4 * ((m₁ : ℝ) + 1)))
        (m_open := m₁) (K_o := fun j => Metric.closedBall (c₁ j) (2 * ρ₁ j))
        (W_o := fun j => (e₁ j).source) (fun _ => isCompact_closedBall _ _) hcb₁_V
        (fun j => (e₁ j).open_source) hg_src
      have heg_cd : ContDiffOn ℝ ∞ ((e₁ idx) ∘ g) (Metric.ball (c₁ idx) (5 * ρ₁ idx / 4)) :=
        contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
          (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f₀ (c₁ idx)))).comp
          (hg_sm.mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
            (by linarith [hρ₁_pos (c₁ idx)]))).trans (hcb₁_V idx)))
          (fun z hz => hg_src idx ⟨z, Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos (c₁ idx)])
            (Metric.ball_subset_closedBall hz), rfl⟩))
      obtain ⟨v₀, v₁, hv₀, hv₁, hlin_imm⟩ :=
        exists_small_linear_immersion_perturbation_2_4 Metric.isOpen_ball (heg_cd.of_le (by simp)) hηst_pos
      have hp_lt : ‖(v₀, v₁)‖ < η_st := by rw [Prod.norm_def]; exact max_lt hv₀ hv₁
      obtain ⟨htgt, hc0_step, himm_prev, hsrc_next⟩ := hηst (v₀, v₁) hp_lt
      let g' := relChartPertParam (e₁ idx) (c₁ idx) (hρ₁_pos (c₁ idx)) g P_lin (v₀, v₁)
      obtain ⟨hg'_sm, hg'_out, _, hg'_core⟩ := relChartPert_smooth hV hg_sm
        (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f₀ (c₁ idx)))
        (hρ₁_pos (c₁ idx)) (hcb₁_V idx) (hg_src idx) (hPlin_sm.comp (contDiff_const.prodMk contDiff_id)) htgt
      refine ⟨g', hg'_sm, fun u hu => ?_, fun u hu => ?_, hsrc_next, fun x hx => himm_prev x (Or.inl hx), fun i hi x hx => ?_⟩
      · have hu_out : u ∉ Metric.closedBall (c₁ idx) (7 * ρ₁ idx / 4) := fun hmem => by
          have hlt : ‖u‖ < r_mid := mem_ball_zero_iff.mp (hcb₁_mid idx (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos (c₁ idx)]) hmem))
          linarith
        exact (hg'_out u hu_out).trans (hg_fix u hu)
      · have htr := dist_triangle (g' u) (g u) (f₀ u)
        have h1 := hc0_step u hu; have h2 := hg_c0 u hu; push_cast; linarith
      · by_cases hik : i.1 < k
        · exact himm_prev x (Or.inr (mem_iUnion₂.mpr ⟨i, hik, hx⟩))
        · have hi_eq : i = idx := Fin.ext (by change i.1 = k; omega)
          subst hi_eq
          have hx_in : x ∈ Metric.ball (c₁ idx) (5 * ρ₁ idx / 4) :=
            Metric.closedBall_subset_ball (by linarith [hρ₁_pos (c₁ idx)]) hx
          have hev : ((e₁ idx) ∘ g') =ᶠ[𝓝 x] linPert24 ((e₁ idx) ∘ g) v₀ v₁ := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with z hz
            have hcore : e₁ idx (g' z) = e₁ idx (g z) + P_lin ((v₀, v₁), z) :=
              (hg'_core z (Metric.ball_subset_closedBall hz)).2
            change e₁ idx (g' z) = e₁ idx (g z) + z 0 • v₀ + z 1 • v₁
            rw [hcore]; simp only [P_lin, add_assoc]
          refine (isManifoldImmersionAt_iff_chart
            (hg'_sm.contMDiffAt (hV.mem_nhds (hcb₁_V idx (Metric.closedBall_subset_closedBall (by linarith [hρ₁_pos (c₁ idx)]) hx))))
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f₀ (c₁ idx)))
            (hg'_core x (Metric.ball_subset_closedBall hx_in)).1).mpr ?_
          change Function.Injective (fderiv ℝ ((e₁ idx) ∘ g') x)
          rw [hev.fderiv_eq]; exact hlin_imm x hx_in
  obtain ⟨g₁, hg₁_sm, hg₁_fix, hg₁_c0_raw, _, hg₁_ann, hg₁_imm_balls⟩ := hstep1 m₁ le_rfl
  have hg₁_c0 : ∀ u ∈ ClosedD2, dist (g₁ u) (f₀ u) < ε₀ / 2 := fun u hu => by
    have h := hg₁_c0_raw u hu
    have hm_pos : (0 : ℝ) < (m₁ : ℝ) + 1 := by positivity
    have : (m₁ : ℝ) / ((m₁ : ℝ) + 1) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
    have : 1 / ((m₁ : ℝ) + 1) ≤ 1 := (div_le_one hm_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m₁])
    have h1 : (m₁ : ℝ) * (ε₀ / (4 * ((m₁ : ℝ) + 1))) = (ε₀ / 4) * ((m₁ : ℝ) / ((m₁ : ℝ) + 1)) := by
      field_simp [hm_pos.ne']
    have h2 : ε₀ / (8 * ((m₁ : ℝ) + 1)) = (ε₀ / 8) * (1 / ((m₁ : ℝ) + 1)) := by
      field_simp [hm_pos.ne']
    rw [h1, h2] at h; nlinarith
  have hg₁_imm : ∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g₁ u := fun u hu => by
    by_cases hle : ‖u‖ ≤ r_in
    · rcases mem_iUnion₂.mp (hs₁_cov (mem_closedBall_zero_iff.mpr hle)) with ⟨a, has, hua⟩
      rcases List.mem_iff_get.mp (Finset.mem_toList.mpr (hs₁_fin.mem_toFinset.mpr has)) with ⟨i, rfl⟩
      exact hg₁_imm_balls i i.2 u (Metric.ball_subset_closedBall hua)
    · exact hg₁_ann u ⟨le_of_not_ge hle, mem_closedBall_zero_iff.mp hu⟩
  -- Step 2: Uniform local injectivity radius `R_loc > 0` for immersion `g₁` on `ClosedD2`, AND
  -- positive off-diagonal separation `d_sep > 0` on `A_mid := {r_mid ≤ ‖u‖ ≤ 1}` (where `g₁ = f₀` is injective)!
  have hloc_g1 : ∃ R_loc > 0, ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, dist x y ≤ R_loc → g₁ x = g₁ y → x = y := by
    have hpt : ∀ a : Euc 2, ∃ r > 0, (a ∈ ClosedD2 → Set.InjOn g₁ (Metric.ball a r)) := fun a => by
      by_cases ha : a ∈ ClosedD2
      · let ea := chartAt Euc4 (g₁ a)
        have hea := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g₁ a)
        have hopen : IsOpen (V ∩ g₁ ⁻¹' ea.source) := hg₁_sm.continuousOn.isOpen_inter_preimage hV ea.open_source
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen a ⟨hD2_V ha, mem_chart_source Euc4 (g₁ a)⟩
        have hcd : ContDiffOn ℝ ∞ (ea ∘ g₁) (Metric.ball a r₁) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hea).comp
            (hg₁_sm.mono (hr₁_sub.trans Set.inter_subset_left)) (fun z hz => (hr₁_sub hz).2))
        have hinj_a : Function.Injective (fderiv ℝ (ea ∘ g₁) a) :=
          (isManifoldImmersionAt_iff_chart (hg₁_sm.contMDiffAt (hV.mem_nhds (hD2_V ha))) hea
            (mem_chart_source Euc4 (g₁ a))).mp (hg₁_imm a ha)
        obtain ⟨U₂, hU₂_open, _, haU₂, hU₂_inj⟩ :=
          immersion_locally_injective Metric.isOpen_ball (hcd.of_le (by simp)) (Metric.mem_ball_self hr₁_pos) hinj_a
        obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hU₂_open a haU₂
        refine ⟨r₂, hr₂_pos, fun _ x hx y hy hEq => hU₂_inj (hr₂_sub hx) (hr₂_sub hy) (congrArg ea hEq)⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (ha h)⟩
    choose r hr_pos hr_inj using hpt
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc 2) 1).elim_finite_subcover_image
      (fun a _ => Metric.isOpen_ball (x := a) (ε := r a / 2))
      (fun a ha => mem_iUnion₂.mpr ⟨a, ha, Metric.mem_ball_self (half_pos (hr_pos a))⟩)
    have hne : hs_fin.toFinset.Nonempty := by
      rcases mem_iUnion₂.mp (hs_cov (mem_closedBall_self zero_le_one)) with ⟨a, has, _⟩
      exact ⟨a, hs_fin.mem_toFinset.mpr has⟩
    let R_loc : ℝ := (hs_fin.toFinset.inf' hne r) / 3
    have hRloc_pos : 0 < R_loc := by
      have : 0 < hs_fin.toFinset.inf' hne r := (Finset.lt_inf'_iff hne).mpr fun a _ => hr_pos a
      dsimp only [R_loc]; positivity
    refine ⟨R_loc, hRloc_pos, fun x hx y _ hxy hEq => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov hx) with ⟨a, has, hxa⟩
    have hra : R_loc ≤ r a / 3 := by have := Finset.inf'_le r (hs_fin.mem_toFinset.mpr has); dsimp [R_loc]; linarith
    have hx_in : x ∈ Metric.ball a (r a) := Metric.ball_subset_ball (by linarith [hr_pos a]) hxa
    have hy_in : y ∈ Metric.ball a (r a) := by
      rw [Metric.mem_ball] at hxa ⊢
      calc dist y a ≤ dist y x + dist x a := dist_triangle _ _ _
        _ = dist x y + dist x a := by rw [dist_comm y x]
        _ < R_loc + r a / 2 := add_lt_add_of_le_of_lt hxy hxa
        _ ≤ r a := by linarith [hr_pos a]
    exact hr_inj a (hs_sub has) hx_in hy_in hEq
  obtain ⟨R_loc, hRloc_pos, hRloc_inj⟩ := hloc_g1
  -- Off-diagonal separation `d_sep > 0` on `A_mid := {r_mid ≤ ‖u‖ ≤ 1}`
  let A_mid : Set (Euc 2) := {u : Euc 2 | r_mid ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hAmid_cl : IsClosed A_mid :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hAmid_cpt : IsCompact A_mid := (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset hAmid_cl
    (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)
  let P_mid : Set (Euc 2 × Euc 2) := {q ∈ A_mid ×ˢ A_mid | R_loc ≤ dist q.1 q.2}
  have hPmid_cpt : IsCompact P_mid := (hAmid_cpt.prod hAmid_cpt).of_isClosed_subset
    ((hAmid_cl.prod hAmid_cl).inter (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))
    (fun _ hq => hq.1)
  have hdsep_ex : ∃ d_sep > 0, ∀ q ∈ P_mid, d_sep ≤ dist (g₁ q.1) (g₁ q.2) := by
    by_cases hne : P_mid.Nonempty
    · have hd_c : ContinuousOn (fun q : Euc 2 × Euc 2 => dist (g₁ q.1) (g₁ q.2)) P_mid :=
        continuous_dist.comp_continuousOn
          (((hg₁_sm.continuousOn.mono hD2_V).comp continuousOn_fst (fun _ hq => mem_closedBall_zero_iff.mpr (by exact hq.1.1.2))).prodMk
            ((hg₁_sm.continuousOn.mono hD2_V).comp continuousOn_snd (fun _ hq => mem_closedBall_zero_iff.mpr (by exact hq.1.2.2))))
      obtain ⟨q₀, hq₀, hq₀_min⟩ := hPmid_cpt.exists_isMinOn hne hd_c
      have hpos : 0 < dist (g₁ q₀.1) (g₁ q₀.2) := dist_pos.mpr fun hEq => by
        rw [hg₁_fix q₀.1 hq₀.1.1.1, hg₁_fix q₀.2 hq₀.1.2.1] at hEq
        have heq := hf₀_inj_ann ⟨hrin_mid.le.trans hq₀.1.1.1, hq₀.1.1.2⟩ ⟨hrin_mid.le.trans hq₀.1.2.1, hq₀.1.2.2⟩ hEq
        have hq2 := hq₀.2; rw [heq, dist_self] at hq2; linarith
      exact ⟨dist (g₁ q₀.1) (g₁ q₀.2), hpos, fun q hq => hq₀_min hq⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun q hq => False.elim (by rw [hne] at hq; exact hq)⟩
  obtain ⟨d_sep, hdsep_pos, hdsep_le⟩ := hdsep_ex
  let ε₂_tot : ℝ := min (ε₀ / 2) (d_sep / 3)
  have hε₂_pos : 0 < ε₂_tot := lt_min (half_pos hε₀_pos) (by positivity)
  -- Step 3: Cover compact off-diagonal `D_off := {(x, y) ∈ closedBall 0 r_mid × ClosedD2 | R_loc ≤ dist x y}`
  -- by finitely many disjoint ball-pairs `(closedBall a ρ, closedBall b ρ)` with `closedBall a (2 * ρ) ⊆ ball 0 r_out`!
  let D_off : Set (Euc 2 × Euc 2) := {q ∈ Metric.closedBall (0 : Euc 2) r_mid ×ˢ ClosedD2 | R_loc ≤ dist q.1 q.2}
  have hDoff_cpt : IsCompact D_off :=
    ((isCompact_closedBall (0 : Euc 2) r_mid).prod (isCompact_closedBall (0 : Euc 2) 1)).of_isClosed_subset
      ((isClosed_closedBall.prod isClosed_closedBall).inter (isClosed_le continuous_const (continuous_fst.dist continuous_snd)))
      (fun _ hq => hq.1)
  have hcov2 : ∀ q : Euc 2 × Euc 2, ∃ ρ > 0, (q ∈ D_off →
      Metric.closedBall q.1 (2 * ρ) ⊆ Metric.ball (0 : Euc 2) r_out ∧
      Metric.closedBall q.2 (2 * ρ) ⊆ V ∧
      Disjoint (Metric.closedBall q.1 (2 * ρ)) (Metric.closedBall q.2 (2 * ρ)) ∧
      ((g₁ '' Metric.closedBall q.1 (2 * ρ) ⊆ (chartAt Euc4 (g₁ q.1)).source ∧
        g₁ '' Metric.closedBall q.2 (2 * ρ) ⊆ (chartAt Euc4 (g₁ q.1)).source) ∨
       Disjoint (g₁ '' Metric.closedBall q.1 (2 * ρ)) (g₁ '' Metric.closedBall q.2 (2 * ρ)))) := by
    rintro ⟨a, b⟩; by_cases hq : (a, b) ∈ D_off
    · have ha_out : a ∈ Metric.ball (0 : Euc 2) r_out := Metric.closedBall_subset_ball hmid_out hq.1.1
      have haV : a ∈ V := hD2_V (Metric.closedBall_subset_closedBall (hmid_out.trans hr_out_lt1).le hq.1.1)
      have hbV : b ∈ V := hD2_V hq.1.2
      obtain ⟨rA, hrA_pos, hrA_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball a ha_out
      obtain ⟨rB, hrB_pos, hrB_sub⟩ := Metric.isOpen_iff.mp hV b hbV
      by_cases hEq : g₁ a = g₁ b
      · let ea := chartAt Euc4 (g₁ a)
        have hopenA : IsOpen (V ∩ g₁ ⁻¹' ea.source) := hg₁_sm.continuousOn.isOpen_inter_preimage hV ea.open_source
        obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hopenA a ⟨haV, mem_chart_source Euc4 (g₁ a)⟩
        obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.isOpen_iff.mp hopenA b ⟨hbV, by
          show g₁ b ∈ ea.source; rw [← hEq]; exact mem_chart_source Euc4 (g₁ a)⟩
        let ρ : ℝ := min (min (min rA rB) (min r1 r2)) (R_loc / 2) / 3
        have hρ_pos : 0 < ρ := by
          have : 0 < min (min (min rA rB) (min r1 r2)) (R_loc / 2) :=
            lt_min (lt_min (lt_min hrA_pos hrB_pos) (lt_min hr1_pos hr2_pos)) (half_pos hRloc_pos)
          dsimp only [ρ]; positivity
        have h2ρ_le : ∀ t, min (min (min rA rB) (min r1 r2)) (R_loc / 2) ≤ t → 2 * ρ < t := fun t ht => by
          dsimp only [ρ] at hρ_pos ⊢; linarith
        refine ⟨ρ, hρ_pos, fun _ => ⟨(Metric.closedBall_subset_ball (h2ρ_le rA (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))).trans hrA_sub,
          (Metric.closedBall_subset_ball (h2ρ_le rB (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).trans hrB_sub,
          ?_, Or.inl ⟨?_, ?_⟩⟩⟩
        · rw [Set.disjoint_left]; intro z hz1 hz2
          have h1 : dist z a ≤ 2 * ρ := Metric.mem_closedBall.mp hz1
          have h2 : dist z b ≤ 2 * ρ := Metric.mem_closedBall.mp hz2
          have htri := dist_triangle a z b; rw [dist_comm a z] at htri
          have h4 : 2 * ρ < R_loc / 2 := h2ρ_le (R_loc / 2) (min_le_right _ _)
          linarith [hq.2]
        · rintro _ ⟨z, hz, rfl⟩
          exact (hr1_sub (Metric.closedBall_subset_ball (h2ρ_le r1 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))) hz)).2
        · rintro _ ⟨z, hz, rfl⟩
          exact (hr2_sub (Metric.closedBall_subset_ball (h2ρ_le r2 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))) hz)).2
      · -- `g₁ a ≠ g₁ b`: choose `ρ` small enough that images of `closedBall a (2*ρ)` and `closedBall b (2*ρ)` are disjoint!
        let d0 := dist (g₁ a) (g₁ b)
        have hd0_pos : 0 < d0 := dist_pos.mpr hEq
        have hopenA : IsOpen (V ∩ g₁ ⁻¹' Metric.ball (g₁ a) (d0 / 3)) :=
          hg₁_sm.continuousOn.isOpen_inter_preimage hV Metric.isOpen_ball
        have hopenB : IsOpen (V ∩ g₁ ⁻¹' Metric.ball (g₁ b) (d0 / 3)) :=
          hg₁_sm.continuousOn.isOpen_inter_preimage hV Metric.isOpen_ball
        obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.isOpen_iff.mp hopenA a ⟨haV, Metric.mem_ball_self (by positivity)⟩
        obtain ⟨r2, hr2_pos, hr2_sub⟩ := Metric.isOpen_iff.mp hopenB b ⟨hbV, Metric.mem_ball_self (by positivity)⟩
        let ρ : ℝ := min (min (min rA rB) (min r1 r2)) (R_loc / 2) / 3
        have hρ_pos : 0 < ρ := by
          have : 0 < min (min (min rA rB) (min r1 r2)) (R_loc / 2) :=
            lt_min (lt_min (lt_min hrA_pos hrB_pos) (lt_min hr1_pos hr2_pos)) (half_pos hRloc_pos)
          dsimp only [ρ]; positivity
        have h2ρ_le : ∀ t, min (min (min rA rB) (min r1 r2)) (R_loc / 2) ≤ t → 2 * ρ < t := fun t ht => by
          dsimp only [ρ] at hρ_pos ⊢; linarith
        refine ⟨ρ, hρ_pos, fun _ => ⟨(Metric.closedBall_subset_ball (h2ρ_le rA (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))).trans hrA_sub,
          (Metric.closedBall_subset_ball (h2ρ_le rB (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).trans hrB_sub,
          ?_, Or.inr ?_⟩⟩
        · rw [Set.disjoint_left]; intro z hz1 hz2
          have h1 : dist z a ≤ 2 * ρ := Metric.mem_closedBall.mp hz1
          have h2 : dist z b ≤ 2 * ρ := Metric.mem_closedBall.mp hz2
          have htri := dist_triangle a z b; rw [dist_comm a z] at htri
          have h4 : 2 * ρ < R_loc / 2 := h2ρ_le (R_loc / 2) (min_le_right _ _)
          linarith [hq.2]
        · rw [Set.disjoint_left]; rintro y ⟨z1, hz1, rfl⟩ ⟨z2, hz2, hEqz⟩
          have h1 : dist (g₁ z1) (g₁ a) < d0 / 3 := Metric.mem_ball.mp
            (hr1_sub (Metric.closedBall_subset_ball (h2ρ_le r1 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _))) hz1)).2
          have h2 : dist (g₁ z2) (g₁ b) < d0 / 3 := Metric.mem_ball.mp
            (hr2_sub (Metric.closedBall_subset_ball (h2ρ_le r2 (((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _))) hz2)).2
          have htri : d0 ≤ dist (g₁ a) (g₁ z1) + dist (g₁ z2) (g₁ b) := by
            rw [← hEqz]; exact dist_triangle _ _ _
          rw [dist_comm (g₁ a) (g₁ z1)] at htri; linarith
    · exact ⟨1, zero_lt_one, fun h => False.elim (hq h)⟩
  choose ρ₂_pt hρ₂_pos hρ₂_spec using hcov2
  obtain ⟨s₂, hs₂_sub, hs₂_fin, hs₂_cov⟩ := hDoff_cpt.elim_finite_subcover_image
    (fun q _ => Metric.isOpen_ball (x := q) (ε := ρ₂_pt q / 2))
    (fun q hq => mem_iUnion₂.mpr ⟨q, hq, Metric.mem_ball_self (half_pos (hρ₂_pos q))⟩)
  let s₂List := hs₂_fin.toFinset.toList
  let m₂ : ℕ := s₂List.length
  let q₂ (j : Fin m₂) : Euc 2 × Euc 2 := s₂List.get j
  have hq₂_mem : ∀ j : Fin m₂, q₂ j ∈ D_off := fun j =>
    hs₂_sub (hs₂_fin.mem_toFinset.mp (Finset.mem_toList.mp (List.get_mem _ j)))
  let a₂ (j : Fin m₂) : Euc 2 := (q₂ j).1
  let b₂ (j : Fin m₂) : Euc 2 := (q₂ j).2
  let ρ₂ (j : Fin m₂) : ℝ := ρ₂_pt (q₂ j)
  let e₂ (j : Fin m₂) : OpenPartialHomeomorph M Euc4 := chartAt Euc4 (g₁ (a₂ j))
  have ha₂_out : ∀ j : Fin m₂, Metric.closedBall (a₂ j) (2 * ρ₂ j) ⊆ Metric.ball (0 : Euc 2) r_out :=
    fun j => (hρ₂_spec (q₂ j) (hq₂_mem j)).1
  have ha₂_V : ∀ j : Fin m₂, Metric.closedBall (a₂ j) (2 * ρ₂ j) ⊆ V := fun j =>
    (ha₂_out j).trans ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hr_out_lt1.le)).trans hD2_V)
  have hb₂_V : ∀ j : Fin m₂, Metric.closedBall (b₂ j) (2 * ρ₂ j) ⊆ V := fun j => (hρ₂_spec (q₂ j) (hq₂_mem j)).2.1
  have hab₂_disj : ∀ j : Fin m₂, Disjoint (Metric.closedBall (a₂ j) (2 * ρ₂ j)) (Metric.closedBall (b₂ j) (2 * ρ₂ j)) :=
    fun j => (hρ₂_spec (q₂ j) (hq₂_mem j)).2.2.1
  -- Step 4: Finite induction `k = 0..m₂` making `g` self-transverse on `closedBall (a₂ j) (ρ₂ j) × closedBall (b₂ j) (ρ₂ j)`
  -- for all `j < k` via constant-vector Sard translation on `a₂ j` (leaving `b₂ j` and `{r_out ≤ ‖u‖}` FIXED)!
  have hstep2 : ∀ k ≤ m₂, ∃ g : Euc 2 → M,
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g V ∧
      (∀ u : Euc 2, r_out ≤ ‖u‖ → g u = f₀ u) ∧
      (∀ u ∈ ClosedD2, dist (g u) (g₁ u) < (k : ℝ) * (ε₂_tot / (2 * ((m₂ : ℝ) + 1))) + ε₂_tot / (4 * ((m₂ : ℝ) + 1))) ∧
      (∀ u ∈ ClosedD2, IsManifoldImmersionAt 2 4 g u) ∧
      (∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, dist x y ≤ R_loc → g x = g y → x = y) ∧
      (∀ j : Fin m₂, (g '' Metric.closedBall (a₂ j) (2 * ρ₂ j) ⊆ (e₂ j).source ∧
                      g '' Metric.closedBall (b₂ j) (2 * ρ₂ j) ⊆ (e₂ j).source) ∨
                     Disjoint (g '' Metric.closedBall (a₂ j) (2 * ρ₂ j)) (g '' Metric.closedBall (b₂ j) (2 * ρ₂ j))) ∧
      (∀ j : Fin m₂, j.1 < k →
        ∀ x ∈ Metric.closedBall (a₂ j) (ρ₂ j), ∀ y ∈ Metric.closedBall (b₂ j) (ρ₂ j),
          IsManifoldTransverseAt 4 g g x y) := by
    intro k hk; induction k with
    | zero =>
      refine ⟨g₁, hg₁_sm, fun u hu => hg₁_fix u (hmid_out.le.trans hu),
        fun u _ => by rw [dist_self]; positivity, hg₁_imm, hRloc_inj,
        fun j => (hρ₂_spec (q₂ j) (hq₂_mem j)).2.2.2, fun j hj => by omega⟩
    | succ k ih =>
      obtain ⟨g, hg_sm, hg_fix, hg_c0, hg_imm, hg_loc, hg_chart, hg_tr⟩ := ih (Nat.le_of_succ_le hk)
      let idx : Fin m₂ := ⟨k, hk⟩
      rcases hg_chart idx with ⟨hsrcA, hsrcB⟩ | hdisjAB
      · -- Case 1: Both balls land in `(e₂ idx).source` — apply constant-vector Sard translation on `a₂ idx`!
        let P_tr : Euc4 × Euc 2 → Euc4 := fun q => q.1
        have hPtr_sm : ContDiff ℝ ∞ P_tr := contDiff_fst
        have he_idx := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g₁ (a₂ idx))
        -- Preserve open chart-source inclusions for all `j` where `hg_chart j` is `Or.inl`, and open disjointness
        -- for all `j` where `hg_chart j` is `Or.inr` (via positive compact separation)!
        have hd_disj_ex : ∃ d_disj > 0, ∀ j : Fin m₂,
            Disjoint (g '' Metric.closedBall (a₂ j) (2 * ρ₂ j)) (g '' Metric.closedBall (b₂ j) (2 * ρ₂ j)) →
            ∀ x ∈ Metric.closedBall (a₂ j) (2 * ρ₂ j), ∀ y ∈ Metric.closedBall (b₂ j) (2 * ρ₂ j),
              d_disj ≤ dist (g x) (g y) := by
          have heach : ∀ j : Fin m₂, ∃ dj > 0,
              (Disjoint (g '' Metric.closedBall (a₂ j) (2 * ρ₂ j)) (g '' Metric.closedBall (b₂ j) (2 * ρ₂ j)) →
               ∀ x ∈ Metric.closedBall (a₂ j) (2 * ρ₂ j), ∀ y ∈ Metric.closedBall (b₂ j) (2 * ρ₂ j),
                 dj ≤ dist (g x) (g y)) := fun j => by
            by_cases hd : Disjoint (g '' Metric.closedBall (a₂ j) (2 * ρ₂ j)) (g '' Metric.closedBall (b₂ j) (2 * ρ₂ j))
            · have hcpt : IsCompact (Metric.closedBall (a₂ j) (2 * ρ₂ j) ×ˢ Metric.closedBall (b₂ j) (2 * ρ₂ j)) :=
                (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
              have hne : (Metric.closedBall (a₂ j) (2 * ρ₂ j) ×ˢ Metric.closedBall (b₂ j) (2 * ρ₂ j)).Nonempty :=
                ⟨(a₂ j, b₂ j), Metric.mem_closedBall_self (by have := hρ₂_pos (q₂ j); dsimp only [ρ₂]; positivity),
                  Metric.mem_closedBall_self (by have := hρ₂_pos (q₂ j); dsimp only [ρ₂]; positivity)⟩
              have hd_c : ContinuousOn (fun q : Euc 2 × Euc 2 => dist (g q.1) (g q.2))
                  (Metric.closedBall (a₂ j) (2 * ρ₂ j) ×ˢ Metric.closedBall (b₂ j) (2 * ρ₂ j)) :=
                continuous_dist.comp_continuousOn
                  (((hg_sm.continuousOn.mono (ha₂_V j)).comp continuousOn_fst (fun _ hq => (by exact hq.1))).prodMk
                    ((hg_sm.continuousOn.mono (hb₂_V j)).comp continuousOn_snd (fun _ hq => (by exact hq.2))))
              obtain ⟨q₀, hq₀, hq₀_min⟩ := hcpt.exists_isMinOn hne hd_c
              have hpos : 0 < dist (g q₀.1) (g q₀.2) := dist_pos.mpr fun hEq =>
                Set.disjoint_left.mp hd ⟨q₀.1, hq₀.1, rfl⟩ ⟨q₀.2, hq₀.2, hEq.symm⟩
              exact ⟨dist (g q₀.1) (g q₀.2), hpos, fun _ x hx y hy =>
                hq₀_min (show (x, y) ∈ Metric.closedBall (a₂ j) (2 * ρ₂ j) ×ˢ Metric.closedBall (b₂ j) (2 * ρ₂ j) from ⟨hx, hy⟩)⟩
            · exact ⟨1, zero_lt_one, fun h => False.elim (hd h)⟩
          choose dj hdj_pos hdj_spec using heach
          have hm : (Finset.univ : Finset (Fin m₂)).Nonempty := ⟨idx, Finset.mem_univ idx⟩
          exact ⟨Finset.univ.inf' hm dj, (Finset.lt_inf'_iff hm).mpr fun j _ => hdj_pos j,
            fun j hdj x hx y hy => (Finset.inf'_le dj (Finset.mem_univ j)).trans (hdj_spec j hdj x hx y hy)⟩
        obtain ⟨d_disj', hd_disj_pos, hd_disj_le⟩ := hd_disj_ex
        let K_c0_all : Set (Euc 2) := ClosedD2 ∪ ⋃ j : Fin m₂, (Metric.closedBall (a₂ j) (2 * ρ₂ j) ∪ Metric.closedBall (b₂ j) (2 * ρ₂ j))
        have hKc0_cpt : IsCompact K_c0_all := (isCompact_closedBall (0 : Euc 2) 1).union
          (isCompact_iUnion fun j => (isCompact_closedBall _ _).union (isCompact_closedBall _ _))
        have hKc0_V : K_c0_all ⊆ V := Set.union_subset hD2_V (iUnion_subset fun j => Set.union_subset (ha₂_V j) (hb₂_V j))
        let ε_step : ℝ := min (ε₂_tot / (2 * ((m₂ : ℝ) + 1))) (d_disj' / 3)
        have hεstep_pos : 0 < ε_step := lt_min (by positivity) (by positivity)
        -- List open chart-source conditions for `j` in `Fin m₂` (taking `W_o = univ` when `hg_chart j` is `Or.inr`)
        let Ko : Fin (2 * m₂) → Set (Euc 2) := fun t =>
          if h : t.1 < m₂ then Metric.closedBall (a₂ ⟨t.1, h⟩) (2 * ρ₂ ⟨t.1, h⟩)
          else Metric.closedBall (b₂ ⟨t.1 - m₂, by omega⟩) (2 * ρ₂ ⟨t.1 - m₂, by omega⟩)
        let Wo : Fin (2 * m₂) → Set M := fun t =>
          let j : Fin m₂ := if h : t.1 < m₂ then ⟨t.1, h⟩ else ⟨t.1 - m₂, by omega⟩
          if (g '' Metric.closedBall (a₂ j) (2 * ρ₂ j) ⊆ (e₂ j).source ∧
              g '' Metric.closedBall (b₂ j) (2 * ρ₂ j) ⊆ (e₂ j).source) then (e₂ j).source else Set.univ
        obtain ⟨η_st, hηst_pos, hηst⟩ := relChartPert_stability_margins hV hKc0_cpt hKc0_V
          (isCompact_closedBall (0 : Euc 2) 1) hD2_V hg_sm hg_imm he_idx (hρ₂_pos (q₂ idx))
          (ha₂_V idx) hsrcA hPtr_sm (fun _ => rfl) hεstep_pos
          (m_open := 2 * m₂) (K_o := Ko) (W_o := Wo)
          (fun t => by dsimp only [Ko]; split_ifs <;> exact isCompact_closedBall _ _)
          (fun t => by dsimp only [Ko]; split_ifs; exact ha₂_V _; exact hb₂_V _)
          (fun t => by
            dsimp only [Wo]
            split_ifs <;> first | exact (e₂ _).open_source | exact isOpen_univ)
          (fun t => by
            dsimp only [Ko, Wo]
            by_cases ht : t.1 < m₂
            · simp only [ht, ↓reduceDIte]; split_ifs with hc; exact hc.1; exact subset_univ _
            · simp only [ht, ↓reduceDIte]; split_ifs with hc; exact hc.2; exact subset_univ _)
        obtain ⟨η_lt, hηlt_pos, hηlt⟩ := relChartPert_locInj_and_transverse_margin hV
          (isCompact_closedBall (0 : Euc 2) 1) hD2_V hg_sm hg_imm hRloc_pos hg_loc
          (m_tr := k) (B₁ := fun j => Metric.closedBall (a₂ ⟨j.1, by omega⟩) (ρ₂ ⟨j.1, by omega⟩))
          (B₂ := fun j => Metric.closedBall (b₂ ⟨j.1, by omega⟩) (ρ₂ ⟨j.1, by omega⟩))
          (fun _ => isCompact_closedBall _ _) (fun _ => isCompact_closedBall _ _)
          (fun j => (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ ⟨j.1, by omega⟩)])).trans (ha₂_V _))
          (fun j => (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ ⟨j.1, by omega⟩)])).trans (hb₂_V _))
          (fun j => hg_tr ⟨j.1, by omega⟩ j.2)
          he_idx (hρ₂_pos (q₂ idx)) (ha₂_V idx) hsrcA hPtr_sm (fun _ => rfl)
        have hcdA : ContDiffOn ℝ ∞ ((e₂ idx) ∘ g) (Metric.ball (a₂ idx) (5 * ρ₂ idx / 4)) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_idx).comp
            (hg_sm.mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
              (by linarith [hρ₂_pos (q₂ idx)]))).trans (ha₂_V idx)))
            (fun z hz => hsrcA ⟨z, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)])
              (Metric.ball_subset_closedBall hz), rfl⟩))
        have hcdB : ContDiffOn ℝ ∞ ((e₂ idx) ∘ g) (Metric.ball (b₂ idx) (5 * ρ₂ idx / 4)) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_idx).comp
            (hg_sm.mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
              (by linarith [hρ₂_pos (q₂ idx)]))).trans (hb₂_V idx)))
            (fun z hz => hsrcB ⟨z, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)])
              (Metric.ball_subset_closedBall hz), rfl⟩))
        obtain ⟨v, hv_lt, hv_tr⟩ := exists_small_translation_transverse (rfl : 2 + 2 = 4)
          Metric.isOpen_ball Metric.isOpen_ball (hcdB.differentiableOn (by simp)) (hcdA.differentiableOn (by simp))
          (lt_min hηst_pos hηlt_pos)
        obtain ⟨htgt, hc0_step, himm_next, hopen_next⟩ := hηst v (lt_of_lt_of_le hv_lt (min_le_left _ _))
        obtain ⟨hloc_next, htr_prev⟩ := hηlt v (lt_of_lt_of_le hv_lt (min_le_right _ _)) htgt
        let g' := relChartPertParam (e₂ idx) (a₂ idx) (hρ₂_pos (q₂ idx)) g P_tr v
        obtain ⟨hg'_sm, hg'_out, _, hg'_core⟩ := relChartPert_smooth hV hg_sm he_idx (hρ₂_pos (q₂ idx))
          (ha₂_V idx) hsrcA contDiff_const htgt
        refine ⟨g', hg'_sm, fun u hu => ?_, fun u hu => ?_, himm_next, hloc_next, fun j => ?_, fun j hj x hx y hy => ?_⟩
        · have hu_out : u ∉ Metric.closedBall (a₂ idx) (7 * ρ₂ idx / 4) := fun hmem => by
            have hlt : ‖u‖ < r_out := mem_ball_zero_iff.mp (ha₂_out idx (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hmem))
            linarith
          exact (hg'_out u hu_out).trans (hg_fix u hu)
        · have htr := dist_triangle (g' u) (g u) (g₁ u)
          have h1 : dist (g' u) (g u) < ε₂_tot / (2 * ((m₂ : ℝ) + 1)) :=
            lt_of_lt_of_le (hc0_step u (Or.inl hu)) (min_le_left _ _)
          have h2 := hg_c0 u hu; push_cast; linarith
        · rcases hg_chart j with hc_in | hc_disj
          · left
            have h1 := hopen_next ⟨j.1, by omega⟩
            have h2 := hopen_next ⟨j.1 + m₂, by omega⟩
            have hj1 : (⟨j.1, by omega⟩ : Fin (2 * m₂)).1 < m₂ := j.2
            have hj2 : ¬ (⟨j.1 + m₂, by omega⟩ : Fin (2 * m₂)).1 < m₂ := by dsimp; omega
            have hsub2 : j.1 + m₂ - m₂ = j.1 := Nat.add_sub_cancel j.1 m₂
            dsimp only [Ko, Wo] at h1 h2
            simp only [hj1, hj2, ↓reduceDIte, ↓reduceIte, hsub2, hc_in, and_self] at h1 h2
            exact ⟨h1, h2⟩
          · right
            rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq_xy⟩
            have hd := hd_disj_le j hc_disj x hx y hy
            have h1 : dist (g' x) (g x) < d_disj' / 3 :=
              lt_of_lt_of_le (hc0_step x (Or.inr (mem_iUnion.mpr ⟨j, Or.inl hx⟩))) (min_le_right _ _)
            have h2 : dist (g' y) (g y) < d_disj' / 3 :=
              lt_of_lt_of_le (hc0_step y (Or.inr (mem_iUnion.mpr ⟨j, Or.inr hy⟩))) (min_le_right _ _)
            have htri : dist (g x) (g y) ≤ dist (g x) (g' x) + dist (g' y) (g y) := by
              rw [hEq_xy]; exact dist_triangle _ _ _
            rw [dist_comm (g x) (g' x)] at htri; linarith
        · by_cases hjk : j.1 < k
          · exact htr_prev ⟨j.1, hjk⟩ x hx y hy
          · have hj_eq : j = idx := Fin.ext (by change j.1 = k; omega)
            subst hj_eq
            have hx_in : x ∈ Metric.ball (a₂ idx) (5 * ρ₂ idx / 4) := Metric.closedBall_subset_ball (by linarith [hρ₂_pos (q₂ idx)]) hx
            have hy_in : y ∈ Metric.ball (b₂ idx) (5 * ρ₂ idx / 4) := Metric.closedBall_subset_ball (by linarith [hρ₂_pos (q₂ idx)]) hy
            have hevA : ((e₂ idx) ∘ g') =ᶠ[𝓝 x] fun z => e₂ idx (g z) + v := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hx_in] with z hz
              exact (hg'_core z (Metric.ball_subset_closedBall hz)).2
            have hevB : ((e₂ idx) ∘ g') =ᶠ[𝓝 y] ((e₂ idx) ∘ g) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds hy_in] with z hz
              have hz_out : z ∉ Metric.closedBall (a₂ idx) (7 * ρ₂ idx / 4) := fun hmem =>
                Set.disjoint_left.mp (hab₂_disj idx) (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hmem)
                  (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) (Metric.ball_subset_closedBall hz))
              exact congrArg (e₂ idx) (hg'_out z hz_out)
            have hy_src : g' y ∈ (e₂ idx).source := by
              have hy_out : y ∉ Metric.closedBall (a₂ idx) (7 * ρ₂ idx / 4) := fun hmem =>
                Set.disjoint_left.mp (hab₂_disj idx) (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hmem)
                  (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hy)
              have hgy : g' y = g y := hg'_out y hy_out
              rw [hgy]; exact hsrcB ⟨y, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hy, rfl⟩
            refine (isManifoldTransverseAt_iff_chart
              (hg'_sm.contMDiffAt (hV.mem_nhds (ha₂_V idx (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hx))))
              (hg'_sm.contMDiffAt (hV.mem_nhds (hb₂_V idx (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hy))))
              he_idx (hg'_core x (Metric.ball_subset_closedBall hx_in)).1 hy_src).mpr ?_
            intro hEq_chart
            have htr_v := hv_tr y hy_in x hx_in (by
              have h1 : e₂ idx (g' x) = e₂ idx (g x) + v := hevA.self_of_nhds
              have h2 : e₂ idx (g' y) = e₂ idx (g y) := hevB.self_of_nhds
              change e₂ idx (g y) = e₂ idx (g x) + v; rw [← h1, ← h2]; exact hEq_chart.symm)
            change LinearMap.range (fderiv ℝ ((e₂ idx) ∘ g') x).toLinearMap ⊔
              LinearMap.range (fderiv ℝ ((e₂ idx) ∘ g') y).toLinearMap = ⊤
            rw [hevA.fderiv_eq, hevB.fderiv_eq, sup_comm]; exact htr_v
      · -- Case 2: Images are already disjoint — NO perturbation needed!
        refine ⟨g, hg_sm, hg_fix, fun u hu => lt_of_lt_of_le (hg_c0 u hu) (by push_cast; linarith [show (0 : ℝ) ≤ ε₂_tot / (2 * ((m₂ : ℝ) + 1)) by positivity]),
          hg_imm, hg_loc, hg_chart, fun j hj x hx y hy => ?_⟩
        by_cases hjk : j.1 < k
        · exact hg_tr j hjk x hx y hy
        · have hj_eq : j = idx := Fin.ext (by change j.1 = k; omega)
          subst hj_eq
          intro hEq_xy
          exact False.elim (Set.disjoint_left.mp hdisjAB
            ⟨x, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hx, rfl⟩
            ⟨y, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ idx)]) hy, hEq_xy.symm⟩)
  obtain ⟨g, hg_sm, hg_fix, hg_c0_raw, hg_imm, hg_loc, hg_chart, hg_tr_all⟩ := hstep2 m₂ le_rfl
  have hg_c0_g1 : ∀ u ∈ ClosedD2, dist (g u) (g₁ u) < ε₂_tot := fun u hu => by
    have h := hg_c0_raw u hu
    have hm_pos : (0 : ℝ) < (m₂ : ℝ) + 1 := by positivity
    have : (m₂ : ℝ) / ((m₂ : ℝ) + 1) ≤ 1 := (div_le_one hm_pos).mpr (by linarith)
    have : 1 / ((m₂ : ℝ) + 1) ≤ 1 := (div_le_one hm_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) m₂])
    have h1 : (m₂ : ℝ) * (ε₂_tot / (2 * ((m₂ : ℝ) + 1))) = (ε₂_tot / 2) * ((m₂ : ℝ) / ((m₂ : ℝ) + 1)) := by
      field_simp [hm_pos.ne']
    have h2 : ε₂_tot / (4 * ((m₂ : ℝ) + 1)) = (ε₂_tot / 4) * (1 / ((m₂ : ℝ) + 1)) := by
      field_simp [hm_pos.ne']
    rw [h1, h2] at h; nlinarith
  have hg_c0_f0 : ∀ u ∈ ClosedD2, dist (g u) (f₀ u) < ε₀ := fun u hu => by
    have htr := dist_triangle (g u) (g₁ u) (f₀ u)
    have h1 : dist (g u) (g₁ u) < ε₀ / 2 := lt_of_lt_of_le (hg_c0_g1 u hu) (min_le_left _ _)
    have h2 := hg₁_c0 u hu; linarith
  -- Injectivity of `g` on `A_mid` (from `hg_loc` for `dist ≤ R_loc` and `d_sep` for `dist ≥ R_loc`!)
  have hg_inj_mid : Set.InjOn g A_mid := fun x hx y hy hEq => by
    by_cases hle : dist x y ≤ R_loc
    · exact hg_loc x (mem_closedBall_zero_iff.mpr hx.2) y (mem_closedBall_zero_iff.mpr hy.2) hle hEq
    · push Not at hle; exfalso
      have hd := hdsep_le (x, y) ⟨⟨hx, hy⟩, hle.le⟩
      have h1 : dist (g x) (g₁ x) < d_sep / 3 := lt_of_lt_of_le (hg_c0_g1 x (mem_closedBall_zero_iff.mpr hx.2)) (min_le_right _ _)
      have h2 : dist (g y) (g₁ y) < d_sep / 3 := lt_of_lt_of_le (hg_c0_g1 y (mem_closedBall_zero_iff.mpr hy.2)) (min_le_right _ _)
      have htri : dist (g₁ x) (g₁ y) ≤ dist (g₁ x) (g x) + dist (g y) (g₁ y) := by
        rw [hEq]; exact dist_triangle _ _ _
      rw [dist_comm (g₁ x) (g x)] at htri; linarith
  -- Open neighborhood `U₁ ⊇ ClosedD2` on which `g` is an immersion!
  have hU₁_ex : ∃ U₁ : Set (Euc 2), IsOpen U₁ ∧ ClosedD2 ⊆ U₁ ∧ U₁ ⊆ V ∧ ∀ u ∈ U₁, IsManifoldImmersionAt 2 4 g u := by
    have hloc : ∀ x : Euc 2, ∃ r > 0, (x ∈ ClosedD2 → Metric.ball x r ⊆ V ∧ ∀ z ∈ Metric.ball x r, IsManifoldImmersionAt 2 4 g z) := fun x => by
      by_cases hx : x ∈ ClosedD2
      · let ex := chartAt Euc4 (g x)
        have hex := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g x)
        have hopen : IsOpen (V ∩ g ⁻¹' ex.source) := hg_sm.continuousOn.isOpen_inter_preimage hV ex.open_source
        obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen x ⟨hD2_V hx, mem_chart_source Euc4 (g x)⟩
        have hcd : ContDiffOn ℝ ∞ (ex ∘ g) (Metric.ball x r₁) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas hex).comp
            (hg_sm.mono (hr₁_sub.trans Set.inter_subset_left)) (fun z hz => (hr₁_sub hz).2))
        have hfd_c : ContinuousOn (fderiv ℝ (ex ∘ g)) (Metric.ball x r₁) :=
          (hcd.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)).continuousOn
        have hpre : IsOpen (Metric.ball x r₁ ∩ fderiv ℝ (ex ∘ g) ⁻¹' {L | Function.Injective L}) :=
          hfd_c.isOpen_inter_preimage Metric.isOpen_ball isOpen_injective_clm_2_4
        have hinj_x : Function.Injective (fderiv ℝ (ex ∘ g) x) :=
          (isManifoldImmersionAt_iff_chart (hg_sm.contMDiffAt (hV.mem_nhds (hD2_V hx))) hex (mem_chart_source Euc4 (g x))).mp (hg_imm x hx)
        obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hpre x ⟨Metric.mem_ball_self hr₁_pos, hinj_x⟩
        exact ⟨r₂, hr₂_pos, fun _ => ⟨fun z hz => (hr₁_sub (hr₂_sub hz).1).1, fun z hz =>
          (isManifoldImmersionAt_iff_chart (hg_sm.contMDiffAt (hV.mem_nhds (hr₁_sub (hr₂_sub hz).1).1))
            hex (hr₁_sub (hr₂_sub hz).1).2).mpr (hr₂_sub hz).2⟩⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose r hr_pos hr_spec using hloc
    refine ⟨⋃ x ∈ ClosedD2, Metric.ball x (r x), isOpen_biUnion fun _ _ => Metric.isOpen_ball,
      fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩,
      iUnion₂_subset fun x hx => (hr_spec x hx).1, fun z hz => ?_⟩
    rcases mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩; exact (hr_spec x hx).2 z hzx
  obtain ⟨U₁, hU₁_open, hD2_U₁, hU₁_V, hU₁_imm⟩ := hU₁_ex
  -- Global self-transversality on `ClosedD2 × ClosedD2` and finiteness of double points!
  have htr_Doff : ∀ u v : Euc 2, (u, v) ∈ D_off → IsManifoldTransverseAt 4 g g u v := fun u v huv => by
    rcases mem_iUnion₂.mp (hs₂_cov huv) with ⟨q, hqs, hball⟩
    rcases List.mem_iff_get.mp (Finset.mem_toList.mpr (hs₂_fin.mem_toFinset.mpr hqs)) with ⟨j, rfl⟩
    have hu : u ∈ Metric.closedBall (a₂ j) (ρ₂ j) :=
      Metric.mem_closedBall.mpr (by have := lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hball); linarith [hρ₂_pos (q₂ j)])
    have hv : v ∈ Metric.closedBall (b₂ j) (ρ₂ j) :=
      Metric.mem_closedBall.mpr (by have := lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hball); linarith [hρ₂_pos (q₂ j)])
    exact hg_tr_all j j.2 u hu v hv
  have htr_all : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → IsManifoldTransverseAt 4 g g u v := fun u hu v hv hne hEq => by
    have hgt : R_loc < dist u v := by
      by_contra hle; push Not at hle; exact hne (hg_loc u hu v hv hle hEq)
    by_cases hu_mid : ‖u‖ ≤ r_mid
    · exact htr_Doff u v ⟨⟨mem_closedBall_zero_iff.mpr hu_mid, hv⟩, hgt.le⟩ hEq
    · by_cases hv_mid : ‖v‖ ≤ r_mid
      · have hsym := htr_Doff v u ⟨⟨mem_closedBall_zero_iff.mpr hv_mid, hu⟩, by rw [dist_comm]; exact hgt.le⟩ hEq.symm
        dsimp only at hsym ⊢; rw [hEq, sup_comm]; exact hsym
      · push Not at hu_mid hv_mid
        exact False.elim (hne (hg_inj_mid ⟨hu_mid.le, mem_closedBall_zero_iff.mp hu⟩ ⟨hv_mid.le, mem_closedBall_zero_iff.mp hv⟩ hEq))
  have hfin_dp : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ g p.1.1 = g p.2.1}.Finite := by
    have hfin_j : ∀ j : Fin m₂, {q : Euc 2 × Euc 2 | q.1 ∈ Metric.closedBall (a₂ j) (ρ₂ j / 2) ∧
        q.2 ∈ Metric.closedBall (b₂ j) (ρ₂ j / 2) ∧ g q.1 = g q.2}.Finite := fun j => by
      rcases hg_chart j with ⟨hsrcA, hsrcB⟩ | hdisjAB
      · have he_j := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g₁ (a₂ j))
        have hcdA : ContDiffOn ℝ ∞ ((e₂ j) ∘ g) (Metric.ball (a₂ j) (ρ₂ j)) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_j).comp
            (hg_sm.mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
              (by linarith [hρ₂_pos (q₂ j)]))).trans (ha₂_V j)))
            (fun z hz => hsrcA ⟨z, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)])
              (Metric.ball_subset_closedBall hz), rfl⟩))
        have hcdB : ContDiffOn ℝ ∞ ((e₂ j) ∘ g) (Metric.ball (b₂ j) (ρ₂ j)) :=
          contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas he_j).comp
            (hg_sm.mono ((Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall
              (by linarith [hρ₂_pos (q₂ j)]))).trans (hb₂_V j)))
            (fun z hz => hsrcB ⟨z, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)])
              (Metric.ball_subset_closedBall hz), rfl⟩))
        have hfin_e := finite_transverse_intersections (rfl : 2 + 2 = 4)
          Metric.isOpen_ball Metric.isOpen_ball (hcdA.of_le (by simp)) (hcdB.of_le (by simp))
          (isCompact_closedBall (a₂ j) (ρ₂ j / 2)) (isCompact_closedBall (b₂ j) (ρ₂ j / 2))
          (Metric.closedBall_subset_ball (by linarith [hρ₂_pos (q₂ j)]))
          (Metric.closedBall_subset_ball (by linarith [hρ₂_pos (q₂ j)]))
          (fun x hx y hy => (isManifoldTransverseAt_iff_chart
            (hg_sm.contMDiffAt (hV.mem_nhds (ha₂_V j (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)]) (Metric.ball_subset_closedBall hx)))))
            (hg_sm.contMDiffAt (hV.mem_nhds (hb₂_V j (Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)]) (Metric.ball_subset_closedBall hy)))))
            he_j (hsrcA ⟨x, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)]) (Metric.ball_subset_closedBall hx), rfl⟩)
            (hsrcB ⟨y, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)]) (Metric.ball_subset_closedBall hy), rfl⟩)).mp
            (hg_tr_all j j.2 x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy)))
        exact hfin_e.subset fun q ⟨h1, h2, h3⟩ => ⟨h1, h2, congrArg (e₂ j) h3⟩
      · refine Set.finite_empty.subset fun q ⟨h1, h2, h3⟩ => False.elim (Set.disjoint_left.mp hdisjAB
          ⟨q.1, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)]) h1, rfl⟩
          ⟨q.2, Metric.closedBall_subset_closedBall (by linarith [hρ₂_pos (q₂ j)]) h2, h3.symm⟩)
    have hfin_off : {q : Euc 2 × Euc 2 | q ∈ D_off ∧ g q.1 = g q.2}.Finite := by
      refine (Set.finite_iUnion hfin_j).subset fun q ⟨hq, hEq⟩ => ?_
      rcases mem_iUnion₂.mp (hs₂_cov hq) with ⟨p₀, hps, hball⟩
      rcases List.mem_iff_get.mp (Finset.mem_toList.mpr (hs₂_fin.mem_toFinset.mpr hps)) with ⟨j, rfl⟩
      exact mem_iUnion.mpr ⟨j,
        Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt (le_max_left _ _) (Metric.mem_ball.mp hball))),
        Metric.mem_closedBall.mpr (le_of_lt (lt_of_le_of_lt (le_max_right _ _) (Metric.mem_ball.mp hball))), hEq⟩
    let emb : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
    have hemb_inj : Function.Injective emb := fun p₁ p₂ h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    refine (hfin_off.union (hfin_off.image Prod.swap)).preimage hemb_inj.injOn |>.subset fun p ⟨hne, hEq⟩ => ?_
    have hne' : p.1.1 ≠ p.2.1 := fun h => hne (Subtype.ext h)
    have hgt : R_loc < dist p.1.1 p.2.1 := by
      by_contra hle; push Not at hle; exact hne' (hg_loc p.1.1 p.1.2 p.2.1 p.2.2 hle hEq)
    by_cases h1 : ‖p.1.1‖ ≤ r_mid
    · exact Or.inl ⟨⟨⟨mem_closedBall_zero_iff.mpr h1, p.2.2⟩, hgt.le⟩, hEq⟩
    · by_cases h2 : ‖p.2.1‖ ≤ r_mid
      · exact Or.inr ⟨(p.2.1, p.1.1), ⟨⟨⟨mem_closedBall_zero_iff.mpr h2, p.1.2⟩, by rw [dist_comm]; exact hgt.le⟩, hEq.symm⟩, rfl⟩
      · push Not at h1 h2
        exact False.elim (hne' (hg_inj_mid ⟨h1.le, mem_closedBall_zero_iff.mp p.1.2⟩ ⟨h2.le, mem_closedBall_zero_iff.mp p.2.2⟩ hEq))
  refine ⟨g, U₁, hU₁_open, hD2_U₁, hU₁_V, hg_sm, hg_fix,
    fun u hu => hε₀_avoid u hu (hg_c0_f0 u (Metric.closedBall_subset_closedBall hr_out_lt1.le hu)),
    hε₀_ctrl g hg_c0_f0, hU₁_imm, htr_all, hfin_dp⟩

end RelChartPert

end Part2KinkFramingAndInnerDiscs

end Poincare4DModern.Outer
