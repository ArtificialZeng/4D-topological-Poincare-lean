import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_Sub1Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1A — Sublemma 1A.1: Height-2 Initialization & Shared Helpers
(`OAI_SwarmP1BDirect_Step1_Sub1Init4D`)

Unconditionally proves 2nd-level Sublemma 1A.1 (`Step1A_Sub1_InitHeight2`) from
`OAI_SwarmP1BDirect_Step1_Sub1Reduction4D.lean`:
- **`step1A_sub1_initHeight2_uncond : Poincare4DModern.Core.Step1A_Sub1_InitHeight2`**,
  wrapping `(D.G_W k).toSmoothModelGrope2` into `Step1ABipGropeFamily D 1 1 false 0 0`.

Also exports shared lightweight utilities for the Step 1A sublemma modules:
- **`step1_isClosed_dualUnion`**: closedness of `step1DualUnion D`.
- **`step1_countable_kappa`**: countability of `OG.κ` (from `SecondCountableTopology M` + `D.hNlf`).
- **`step1_unswapAsymGrope`**, **`step1A_unswap_true`**, **`step1A_swap_any`**: exact unswap restoring
  literal `stage := S` without shrinking `torusOpenDom`.
- **`step1_n0_sdiff_bdy_sub_baseRoom`**, **`step1_stage1_sdiff_bdy_sub_baseRoom`**,
  **`step1_stage_sdiff_bdy_sub_baseRoom`**: exact containment of `interior (D.N₀ k) \ range (OG.b_W k).map`
  and Stage-1 surfaces in `step1BaseRoom D k`.
- **`step1_isCompact_gropeCarrier`**, **`step1_isCompact_asymBodyCarrier`**,
  **`step1_sublevel_isCompact`**, **`step1_finite_hits_of_hasControlDiameter`**.

Zero `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology BigOperators
open Poincare4DModern.DiffTop

/-! ## Section 1 — Unswapping `SmoothModelAsymGrope4D` & Compactness Utilities -/

section GeneralUtils

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Exact unswap of an asymmetric grope whose stage equals `S.swapBasis`, restoring **literal**
`stage := S` (using definitional `S.swapBasis.toThickened.basisA = S.toThickened.basisB` and
`basisB = basisA`, avoiding `swapBasis.swapBasis` `torusOpenDom` shrinkage). -/
def step1_unswapAsymGrope
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {S : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a b')
    (hstage : G.stage = S.swapBasis) :
    SmoothModelAsymGrope4D b b' a := by
  rcases G with ⟨stage, childA, childB, hA, hB, hpw, hopen⟩
  dsimp only at hstage
  subst hstage
  exact
    { stage := S
      childA := childB
      childB := childA
      childA_inter_stage := hB
      childB_inter_stage := hA
      child_body_pw := fun x y hne => by
        rcases x with j₁ | j₁ <;> rcases y with j₂ | j₂
        · exact hpw (i := Sum.inr j₁) (j := Sum.inr j₂) (fun h => hne (by cases h; rfl))
        · exact hpw (i := Sum.inr j₁) (j := Sum.inl j₂) Sum.inr_ne_inl
        · exact hpw (i := Sum.inl j₁) (j := Sum.inr j₂) Sum.inl_ne_inr
        · exact hpw (i := Sum.inl j₁) (j := Sum.inl j₂) (fun h => hne (by cases h; rfl))
      child_openCaps_disj_body := fun x => by
        have hsub : S.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (childB j)) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (childA j)) ⊆
            S.toThickened.thickening ∪ (⋃ j, SmoothModelGrope4D.bodyCarrier (childA j)) ∪
            (⋃ j, SmoothModelGrope4D.bodyCarrier (childB j)) := by
          rintro y ((hy | hy) | hy)
          · exact Or.inl (Or.inl hy)
          · exact Or.inr hy
          · exact Or.inl (Or.inr hy)
        rcases x with j | j
        · exact (hopen (Sum.inr j)).mono_right hsub
        · exact (hopen (Sum.inl j)).mono_right hsub }

lemma step1_unswapAsymGrope_stage
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {S : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a b')
    (hstage : G.stage = S.swapBasis) :
    (step1_unswapAsymGrope G hstage).stage = S := by
  rcases G with ⟨stage, childA, childB, hA, hB, hpw, hopen⟩
  dsimp only at hstage
  subst hstage
  rfl

lemma step1_unswapAsymGrope_bodyCarrier
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {S : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a b')
    (hstage : G.stage = S.swapBasis) :
    (step1_unswapAsymGrope G hstage).bodyCarrier = G.bodyCarrier := by
  rcases G with ⟨stage, childA, childB, hA, hB, hpw, hopen⟩
  dsimp only at hstage
  subst hstage
  ext y
  change (y ∈ S.toThickened.thickening ∨ y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (childB j)) ∨
      y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (childA j) ↔
    (y ∈ S.toThickened.thickening ∨ y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (childA j)) ∨
      y ∈ ⋃ j, SmoothModelGrope4D.bodyCarrier (childB j)
  tauto

lemma step1_unswapAsymGrope_openCapsACarrier
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {S : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a b')
    (hstage : G.stage = S.swapBasis) :
    (step1_unswapAsymGrope G hstage).openCapsACarrier = G.openCapsBCarrier := by
  rcases G with ⟨stage, childA, childB, hA, hB, hpw, hopen⟩
  dsimp only at hstage
  subst hstage
  rfl

lemma step1_unswapAsymGrope_openCapsBCarrier
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {S : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a b')
    (hstage : G.stage = S.swapBasis) :
    (step1_unswapAsymGrope G hstage).openCapsBCarrier = G.openCapsACarrier := by
  rcases G with ⟨stage, childA, childB, hA, hB, hpw, hopen⟩
  dsimp only at hstage
  subst hstage
  rfl

lemma step1_unswapAsymGrope_childA_carrier
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {S : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a b')
    (hstage : G.stage = S.swapBasis)
    (j : Fin (step1_unswapAsymGrope G hstage).stage.toThickened.genus) :
    ∃ j' : Fin G.stage.toThickened.genus,
      SmoothModelGrope4D.carrier ((step1_unswapAsymGrope G hstage).childA j) =
        SmoothModelGrope4D.carrier (G.childB j') := by
  rcases G with ⟨stage, childA, childB, hA, hB, hpw, hopen⟩
  dsimp only at hstage
  subst hstage
  exact ⟨j, rfl⟩

lemma step1_unswapAsymGrope_childB_carrier
    {K : Set M} {b : FramedDiskBoundary M K} {a b' : ℕ}
    {S : SmoothModelSurfaceStage4D b}
    (G : SmoothModelAsymGrope4D b a b')
    (hstage : G.stage = S.swapBasis)
    (j : Fin (step1_unswapAsymGrope G hstage).stage.toThickened.genus) :
    ∃ j' : Fin G.stage.toThickened.genus,
      SmoothModelGrope4D.carrier ((step1_unswapAsymGrope G hstage).childB j) =
        SmoothModelGrope4D.carrier (G.childA j') := by
  rcases G with ⟨stage, childA, childB, hA, hB, hpw, hopen⟩
  dsimp only at hstage
  subst hstage
  exact ⟨j, rfl⟩

lemma step1_isCompact_gropeCarrier {K : Set M} {h : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelGrope4D b h) :
    IsCompact (SmoothModelGrope4D.carrier G) :=
  (step1_isCompact_gropeBody G).union (step1_isCompact_gropeCaps G)

lemma step1_isCompact_asymBodyCarrier {K : Set M} {a b' : ℕ} {b : FramedDiskBoundary M K}
    (G : SmoothModelAsymGrope4D b a b') :
    IsCompact G.bodyCarrier :=
  ((step1_isCompact_surfaceThickening G.stage).union
    (isCompact_iUnion fun j => step1_isCompact_gropeBody (G.childA j))).union
    (isCompact_iUnion fun j => step1_isCompact_gropeBody (G.childB j))

end GeneralUtils

/-! ## Section 2 — Prepared-Data Closedness, Countability, Unswap & Base-Room Containment -/

section PreparedUtils

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- `step1DualUnion D` is closed in `M` (from `D.hNlf` + `D.Q.dual_sub`). -/
lemma step1_isClosed_dualUnion (D : P1BDirectPreparedData ε P OG) :
    IsClosed (step1DualUnion D) :=
  p1bStep1B_isClosed_dualAll D

/-- Canonical anchor point on the attaching boundary `OG.b_W k`. -/
def step1BdyAnchor (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)) (k : OG.κ) : M :=
  (OG.b_W k).map ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr (by rw [norm_torusBaseE0])⟩,
    ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩

lemma step1BdyAnchor_mem_range (k : OG.κ) :
    step1BdyAnchor OG k ∈ Set.range (OG.b_W k).map :=
  ⟨_, rfl⟩

lemma step1BdyAnchor_mem_N0 (D : P1BDirectPreparedData ε P OG) (k : OG.κ) :
    step1BdyAnchor OG k ∈ D.N₀ k :=
  D.hGW_sub k ((D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
    (Or.inl (Or.inl ((D.G_W k).stage1.toThickened.bdry_subset (step1BdyAnchor_mem_range k)))))

/-- Countability of the Whitney index type `OG.κ` (from `SecondCountableTopology M` + `D.hNlf`). -/
lemma step1_countable_kappa (D : P1BDirectPreparedData ε P OG) :
    Countable OG.κ := by
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := TopologicalSpace.exists_countable_basis M
  let ℬ' : Set (Set M) := {U ∈ ℬ | {l : OG.κ | (D.N₀ l ∩ U).Nonempty}.Finite}
  have hℬ'_cnt : ℬ'.Countable := hℬ_cnt.mono fun _ h => h.1
  have hcov : (Set.univ : Set OG.κ) ⊆ ⋃ U ∈ ℬ', {l : OG.κ | (D.N₀ l ∩ U).Nonempty} := by
    intro k _
    obtain ⟨V, hV_nhds, hV_fin⟩ := D.hNlf (step1BdyAnchor OG k)
    obtain ⟨U, hUℬ, hxkU, hUV⟩ := hℬ_basis.mem_nhds_iff.mp hV_nhds
    have hU_fin : {l : OG.κ | (D.N₀ l ∩ U).Nonempty}.Finite :=
      hV_fin.subset fun l ⟨y, hyl, hyU⟩ => ⟨y, hyl, hUV hyU⟩
    exact mem_iUnion₂.mpr ⟨U, ⟨hUℬ, hU_fin⟩, step1BdyAnchor OG k, step1BdyAnchor_mem_N0 D k, hxkU⟩
  exact Set.countable_univ_iff.mp ((hℬ'_cnt.biUnion fun U hU => hU.2.countable).mono hcov)

/-- Compactness of every sublevel set `{x : M | (r x).1 ≤ R}` from `P.proper_r`. -/
lemma step1_sublevel_isCompact (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι) (R : ℝ) :
    IsCompact (r ⁻¹' {z : HalfLine | z.1 ≤ R}) := by
  have hH_cpt : IsCompact {z : HalfLine | z.1 ≤ R} := by
    have heq : {z : HalfLine | z.1 ≤ R} = Subtype.val ⁻¹' Set.Icc (0 : ℝ) R := by
      ext z; simp [z.2]
    rw [heq]
    exact (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  obtain ⟨C, hC_cpt, hC_sub⟩ := Filter.mem_cocompact.mp
    (P.proper_r (Filter.mem_cocompact.mpr ⟨{z : HalfLine | z.1 ≤ R}, hH_cpt, Subset.rfl⟩))
  exact hC_cpt.of_isClosed_subset
    (hH_cpt.isClosed.preimage P.continuous_r)
    (fun y hy => by_contra fun hyC => hC_sub hyC hy)

/-- Any set of bounded `r`-control diameter intersects only finitely many members of any
locally finite family `W`. -/
lemma step1_finite_hits_of_hasControlDiameter
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    {δ : ControlRadius} {S : Set M} (hS : HasControlDiameter r δ S)
    {α : Type*} {W : α → Set M} (hW_lf : LocallyFinite W) :
    {l : α | (S ∩ W l).Nonempty}.Finite := by
  by_cases hne : S.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hK_cpt := step1_sublevel_isCompact P ((r x₀).1 + δ (r x₀))
    refine (step1_locallyFinite_finite_hits hW_lf hK_cpt).subset ?_
    rintro l ⟨y, hyS, hyW⟩
    refine ⟨y, hyW, ?_⟩
    have hd : |(r x₀).1 - (r y).1| < δ (r x₀) := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hS x₀ hx₀ y hyS
    change (r y).1 ≤ (r x₀).1 + δ (r x₀)
    linarith [(abs_lt.mp hd).1]
  · exact Set.finite_empty.subset fun l ⟨y, hyS, _⟩ => hne ⟨y, hyS⟩

/-- Exact unswap of a `flipped = true` `Step1ABipGropeFamily` back to `flipped = false`
with **literal** `(D.G_W k).stage1`. -/
def step1A_unswap_true {D : P1BDirectPreparedData ε P OG} {a b' rA rB : ℕ}
    (F : Step1ABipGropeFamily D a b' true rA rB) :
    Step1ABipGropeFamily D b' a false rB rA :=
  let hs : ∀ k, (F.G k).stage = (D.G_W k).stage1.swapBasis := F.stage_eq
  { G := fun k => step1_unswapAsymGrope (F.G k) (hs k)
    stage_eq := fun k => step1_unswapAsymGrope_stage (F.G k) (hs k)
    body_pw := fun k₁ k₂ hne => by
      dsimp only
      rw [step1_unswapAsymGrope_bodyCarrier (F.G k₁) (hs k₁),
        step1_unswapAsymGrope_bodyCarrier (F.G k₂) (hs k₂)]
      exact F.body_pw hne
    openCaps_disj_body := fun k₁ k₂ => by
      rw [step1_unswapAsymGrope_openCapsACarrier (F.G k₁) (hs k₁),
        step1_unswapAsymGrope_openCapsBCarrier (F.G k₁) (hs k₁),
        step1_unswapAsymGrope_bodyCarrier (F.G k₂) (hs k₂), Set.union_comm]
      exact F.openCaps_disj_body k₁ k₂
    dual_higherA_clear := fun k j => by
      obtain ⟨j', hj'⟩ := step1_unswapAsymGrope_childA_carrier (F.G k) (hs k) j
      rw [hj']
      exact F.dual_higherB_clear k j'
    dual_higherB_clear := fun k j => by
      obtain ⟨j', hj'⟩ := step1_unswapAsymGrope_childB_carrier (F.G k) (hs k) j
      rw [hj']
      exact F.dual_higherA_clear k j'
    childA_sub := fun k j => by
      obtain ⟨j', hj'⟩ := step1_unswapAsymGrope_childA_carrier (F.G k) (hs k) j
      rw [hj']
      exact F.childB_sub k j'
    childB_sub := fun k j => by
      obtain ⟨j', hj'⟩ := step1_unswapAsymGrope_childB_carrier (F.G k) (hs k) j
      rw [hj']
      exact F.childA_sub k j' }

/-- Exact swap `flipped → !flipped` preserving literal `(D.G_W k).stage1` on `false`
and literal `(D.G_W k).stage1.swapBasis` on `true`. -/
def step1A_swap_any {D : P1BDirectPreparedData ε P OG} {a b' rA rB : ℕ} :
    ∀ {flipped : Bool}, Step1ABipGropeFamily D a b' flipped rA rB →
      Step1ABipGropeFamily D b' a (!flipped) rB rA
  | false, F => step1A_swap_false F
  | true, F => step1A_unswap_true F

/-- Every point of `interior (D.N₀ k) \ range (OG.b_W k).map` avoids `OG.obstacleWExt`
and therefore lies in `step1BaseRoom D k`. -/
lemma step1_n0_sdiff_bdy_sub_baseRoom (D : P1BDirectPreparedData ε P OG) (k : OG.κ) :
    interior (D.N₀ k) \ Set.range (OG.b_W k).map ⊆ step1BaseRoom D k := by
  rintro y ⟨hy_int, hy_nb⟩
  refine ⟨hy_int, ?_⟩
  have hy_N : y ∈ D.N₀ k := interior_subset hy_int
  rintro (hyW | hyAnn)
  · exact Set.disjoint_left.mp (D.hN₀_disj k) hy_N hyW
  · rcases mem_iUnion.mp hyAnn with ⟨l, p, hp_ge, rfl⟩
    by_cases hlk : l = k
    · subst hlk
      rcases lt_or_eq_of_le (show (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc2)‖ from hp_ge) with hp_gt | hp_eq
      · exact Set.disjoint_left.mp (D.hN₀_outer l l) hy_N ⟨p, hp_gt, rfl⟩
      · have hnorm_u : ‖(p.1.1 : Euc2)‖ = 1 / 2 := hp_eq.symm
        let u2 : Euc2 := (2 : ℝ) • (p.1.1 : Euc2)
        have hu2_norm : ‖u2‖ = 1 := by
          change ‖(2 : ℝ) • (p.1.1 : Euc2)‖ = 1
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hnorm_u]; norm_num
        let q : attachingRegion :=
          ⟨(⟨u2, mem_closedBall_zero_iff.mpr hu2_norm.le⟩, p.1.2),
            mem_sphere_zero_iff_norm.mpr hu2_norm⟩
        have hp_eq_q : (⟨(⟨(1 / 2 : ℝ) • (q.1.1 : Euc2), by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
                mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩, q.1.2), by
              change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (q.1.1 : Euc2)‖
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
                mem_sphere_zero_iff_norm.mp q.2]; norm_num⟩ : outerCollarAnnulus) = p := by
          apply Subtype.ext
          apply Prod.ext
          · apply Subtype.ext
            change (1 / 2 : ℝ) • ((2 : ℝ) • (p.1.1 : Euc2)) = (p.1.1 : Euc2)
            rw [smul_smul]; norm_num
          · rfl
        apply hy_nb
        refine ⟨q, ?_⟩
        rw [← (OG.outerCollar l).seam_eq q, hp_eq_q]
    · exact Set.disjoint_left.mp (D.hN₀_other k l (Ne.symm hlk)) hy_N ⟨p, rfl⟩

/-- Stage-1 thickening minus its attaching boundary lies in `step1BaseRoom D k`. -/
lemma step1_stage1_sdiff_bdy_sub_baseRoom (D : P1BDirectPreparedData ε P OG) (k : OG.κ) :
    (D.G_W k).stage1.toThickened.thickening \ Set.range (OG.b_W k).map ⊆ step1BaseRoom D k := by
  intro y ⟨hyS, hynb⟩
  have hy_car : y ∈ (D.G_W k).toEmbeddedCappedGrope4D.carrier :=
    (D.G_W k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier (Or.inl (Or.inl hyS))
  exact step1_n0_sdiff_bdy_sub_baseRoom D k ⟨D.hGW_int k ⟨hy_car, hynb⟩, hynb⟩

/-- `step1StageFor D flipped k` thickening equals `(D.G_W k).stage1.toThickened.thickening`. -/
lemma step1StageFor_thickening_eq (D : P1BDirectPreparedData ε P OG) (flipped : Bool) (k : OG.κ) :
    (step1StageFor D flipped k).toThickened.thickening =
      (D.G_W k).stage1.toThickened.thickening := by
  cases flipped <;> rfl

lemma step1_stage_sdiff_bdy_sub_baseRoom (D : P1BDirectPreparedData ε P OG)
    (flipped : Bool) (k : OG.κ) :
    (step1StageFor D flipped k).toThickened.thickening \ Set.range (OG.b_W k).map ⊆
      step1BaseRoom D k := by
  rw [step1StageFor_thickening_eq]
  exact step1_stage1_sdiff_bdy_sub_baseRoom D k

end PreparedUtils

/-! ## Section 3 — Unconditional Proof of Sublemma 1A.1 (`Step1A_Sub1_InitHeight2`) -/

section Sub1InitProof

private lemma toSmoothModelGrope2_childA_body
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) :
    SmoothModelGrope4D.bodyCarrier (G.toSmoothModelGrope2.childA j) =
      (G.stage2A j).toThickened.thickening :=
  step1_height1_bodyCarrier_eq_thickening (G.toSmoothModelGrope2.childA j)

private lemma toSmoothModelGrope2_childB_body
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) :
    SmoothModelGrope4D.bodyCarrier (G.toSmoothModelGrope2.childB j) =
      (G.stage2B j).toThickened.thickening :=
  step1_height1_bodyCarrier_eq_thickening (G.toSmoothModelGrope2.childB j)

private lemma toSmoothModelGrope2_bodyCarrier_eq
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    SmoothModelAsymGrope4D.bodyCarrier (a := 1) (b' := 1) G.toSmoothModelGrope2 =
      G.toEmbeddedCappedGrope4D.bodyCarrier := by
  change G.stage1.toThickened.thickening ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (G.toSmoothModelGrope2.childA j)) ∪
      (⋃ j, SmoothModelGrope4D.bodyCarrier (G.toSmoothModelGrope2.childB j)) =
    G.stage1.toThickened.thickening ∪
      (⋃ j, (G.stage2A j).toThickened.thickening) ∪
      (⋃ j, (G.stage2B j).toThickened.thickening)
  have hA : (⋃ j, SmoothModelGrope4D.bodyCarrier (G.toSmoothModelGrope2.childA j)) =
      ⋃ j, (G.stage2A j).toThickened.thickening :=
    iUnion_congr fun j => toSmoothModelGrope2_childA_body G j
  have hB : (⋃ j, SmoothModelGrope4D.bodyCarrier (G.toSmoothModelGrope2.childB j)) =
      ⋃ j, (G.stage2B j).toThickened.thickening :=
    iUnion_congr fun j => toSmoothModelGrope2_childB_body G j
  rw [hA, hB]

private lemma toSmoothModelGrope2_capsA_sub
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) :
    SmoothModelGrope4D.capsCarrier (G.toSmoothModelGrope2.childA j) ⊆
      G.toEmbeddedCappedGrope4D.capsCarrier :=
  (subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.toSmoothModelGrope2.childA l)) j).trans
    subset_union_left

private lemma toSmoothModelGrope2_capsB_sub
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) :
    SmoothModelGrope4D.capsCarrier (G.toSmoothModelGrope2.childB j) ⊆
      G.toEmbeddedCappedGrope4D.capsCarrier :=
  (subset_iUnion (fun l => SmoothModelGrope4D.capsCarrier (G.toSmoothModelGrope2.childB l)) j).trans
    subset_union_right

private lemma toSmoothModelGrope2_openCaps_sub_caps
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b) :
    SmoothModelAsymGrope4D.openCapsACarrier (a := 1) (b' := 1) G.toSmoothModelGrope2 ∪
      SmoothModelAsymGrope4D.openCapsBCarrier (a := 1) (b' := 1) G.toSmoothModelGrope2 ⊆
      G.toEmbeddedCappedGrope4D.capsCarrier := by
  refine union_subset (iUnion_subset fun j => ?_) (iUnion_subset fun j => ?_)
  · refine (union_subset
      (iUnion_subset fun i => (image_subset_range _ _).trans
        ((subset_iUnion (fun l => Set.range (G.capAA j l).framing) i).trans subset_union_left))
      (iUnion_subset fun i => (image_subset_range _ _).trans
        ((subset_iUnion (fun l => Set.range (G.capAB j l).framing) i).trans subset_union_right))).trans ?_
    exact toSmoothModelGrope2_capsA_sub G j
  · refine (union_subset
      (iUnion_subset fun i => (image_subset_range _ _).trans
        ((subset_iUnion (fun l => Set.range (G.capBA j l).framing) i).trans subset_union_left))
      (iUnion_subset fun i => (image_subset_range _ _).trans
        ((subset_iUnion (fun l => Set.range (G.capBB j l).framing) i).trans subset_union_right))).trans ?_
    exact toSmoothModelGrope2_capsB_sub G j

/-- **UNCONDITIONAL**: 2nd-level Sublemma 1A.1 (`Poincare4DModern.Core.Step1A_Sub1_InitHeight2`). -/
theorem step1A_sub1_initHeight2_uncond : Poincare4DModern.Core.Step1A_Sub1_InitHeight2 := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D
  let G : ∀ k : OG.κ, SmoothModelAsymGrope4D (OG.b_W k) 1 1 :=
    fun k => (D.G_W k).toSmoothModelGrope2
  refine ⟨{
    G := G
    stage_eq := fun _ => rfl
    body_pw := fun k₁ k₂ hne => by
      dsimp only [G]
      rw [toSmoothModelGrope2_bodyCarrier_eq, toSmoothModelGrope2_bodyCarrier_eq]
      exact D.hBody_pw hne
    openCaps_disj_body := fun k₁ k₂ => by
      by_cases h : k₁ = k₂
      · subst h
        exact Disjoint.union_left
          (disjoint_iUnion_left.mpr fun j => (G k₁).child_openCaps_disj_body (Sum.inl j))
          (disjoint_iUnion_left.mpr fun j => (G k₁).child_openCaps_disj_body (Sum.inr j))
      · dsimp only [G]
        rw [toSmoothModelGrope2_bodyCarrier_eq]
        exact (D.hCapBody_cross k₁ k₂ h).mono_left (toSmoothModelGrope2_openCaps_sub_caps (D.G_W k₁))
    dual_higherA_clear := fun k j => by
      refine disjoint_iUnion_left.mpr fun l => Disjoint.union_right ?_ ?_
      · rw [show SmoothModelGrope4D.bodyCarrier ((G k).childA j) =
            ((D.G_W k).stage2A j).toThickened.thickening from toSmoothModelGrope2_childA_body (D.G_W k) j]
        by_cases hlk : l = k
        · subst hlk; exact D.Q.dual_higherA_clear l j
        · exact (D.Q.dual_foreign_body_clear l k hlk).mono_right
            ((subset_iUnion (fun i => ((D.G_W k).stage2A i).toThickened.thickening) j).trans
              (subset_union_right.trans subset_union_left))
      · exact (D.Q.dual_caps_clear l k).mono_right (toSmoothModelGrope2_capsA_sub (D.G_W k) j)
    dual_higherB_clear := fun k j => by
      refine disjoint_iUnion_left.mpr fun l => Disjoint.union_right ?_ ?_
      · rw [show SmoothModelGrope4D.bodyCarrier ((G k).childB j) =
            ((D.G_W k).stage2B j).toThickened.thickening from toSmoothModelGrope2_childB_body (D.G_W k) j]
        by_cases hlk : l = k
        · subst hlk; exact D.Q.dual_higherB_clear l j
        · exact (D.Q.dual_foreign_body_clear l k hlk).mono_right
            ((subset_iUnion (fun i => ((D.G_W k).stage2B i).toThickened.thickening) j).trans
              subset_union_right)
      · exact (D.Q.dual_caps_clear l k).mono_right (toSmoothModelGrope2_capsB_sub (D.G_W k) j)
    childA_sub := fun k j y hy => by
      have hy_car : y ∈ (D.G_W k).toEmbeddedCappedGrope4D.carrier := by
        rcases hy with hyB | hyC
        · rw [show SmoothModelGrope4D.bodyCarrier ((G k).childA j) =
              ((D.G_W k).stage2A j).toThickened.thickening from toSmoothModelGrope2_childA_body (D.G_W k) j] at hyB
          exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hyB)⟩))
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, by
            rcases hyC with hAA | hAB
            · exact Or.inl (Or.inr hAA)
            · exact Or.inr hAB⟩))
      have hy_nb : y ∉ Set.range (OG.b_W k).map :=
        Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (D.G_W k).toSmoothModelGrope2 j).1 hy
      exact step1BaseRoom_subset_hopRoom D 0 k
        (step1_n0_sdiff_bdy_sub_baseRoom D k ⟨D.hGW_int k ⟨hy_car, hy_nb⟩, hy_nb⟩)
    childB_sub := fun k j y hy => by
      have hy_car : y ∈ (D.G_W k).toEmbeddedCappedGrope4D.carrier := by
        rcases hy with hyB | hyC
        · rw [show SmoothModelGrope4D.bodyCarrier ((G k).childB j) =
              ((D.G_W k).stage2B j).toThickened.thickening from toSmoothModelGrope2_childB_body (D.G_W k) j] at hyB
          exact Or.inr (mem_iUnion.mpr ⟨j, Or.inl (Or.inl hyB)⟩)
        · exact Or.inr (mem_iUnion.mpr ⟨j, by
            rcases hyC with hBA | hBB
            · exact Or.inl (Or.inr hBA)
            · exact Or.inr hBB⟩)
      have hy_nb : y ∉ Set.range (OG.b_W k).map :=
        Set.disjoint_left.mp (p1bStep1B_child_carrier_disj_bdy (D.G_W k).toSmoothModelGrope2 j).2 hy
      exact step1BaseRoom_subset_hopRoom D 0 k
        (step1_n0_sdiff_bdy_sub_baseRoom D k ⟨D.hGW_int k ⟨hy_car, hy_nb⟩, hy_nb⟩) }⟩

end Sub1InitProof

end Poincare4DModern.Core
