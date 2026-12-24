import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_01_Pi1AndSmoothCap4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — BKKPR Prop. 18.1 Step 0 Part A: Clean `(-)`-Side Rooms & `π₁`-Nullity
(`OAI_SwarmP1BDirect_Step3A_RouteB_04A_Prop181Step0_CleanRooms4D`)

Given any collar+`L`-shrunk `C1 : P1BDirectOneStoreyCappedTowerV2 D H5`, `S0 : P1BStep3Stage0Data C1`,
and any family of Stage-2 dual 2-spheres `S_raw : ∀ k i₁, P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁`
at mixed-chain radius `(1, 4)` avoiding foreign `baseCarrier`, `cap7_gp`/`h₂` on `mvfClosedCarrier`, and
all `(-)`-side Stage-2 children `(dec.h₂ l j₁ i₂⁻).support`, constructs:
- pairwise-disjoint open `(-)`-side rooms `U_clean k i₁` (`closure (U_clean k i₁) ⊆ H5.U k`),
- `r₁`-free and foreign-clear open `π₁`-nullity rooms `W_pi1_clean k` at `(1, 4)` with
  `InessentialIn (W_pi1_clean k) (U_clean k i₁)`,
packaging the complete **`P1BStep3Prop181Step0Data C1 S0`** packet!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Prop181Step0CleanRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- A finite or arbitrary pairwise-disjoint union of open sets that are each `InessentialIn W`
is itself `InessentialIn W` (since `timeParameter = I` is connected). -/
lemma routeB_inessentialIn_disjoint_open_iUnion
    {α : Type*} {W : Set M} {U : α → Set M}
    (hUo : ∀ i, IsOpen (U i))
    (hUpw : Pairwise fun i j => Disjoint (U i) (U j))
    (hIness : ∀ i, InessentialIn W (U i)) :
    InessentialIn W (⋃ i, U i) := by
  intro G _ H hH p hp h01
  obtain ⟨i, hi0⟩ := mem_iUnion.mp (hp.2 (0 : timeParameter))
  let A : Set timeParameter := p ⁻¹' U i
  let B : Set timeParameter := p ⁻¹' (⋃ (j : α) (_ : j ≠ i), U j)
  have hAo : IsOpen A := (hUo i).preimage hp.1
  have hBo : IsOpen B := (isOpen_iUnion fun j => isOpen_iUnion fun _ => hUo j).preimage hp.1
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro t htA htB
    rcases mem_iUnion₂.mp htB with ⟨j, hji, htj⟩
    exact Set.disjoint_left.mp (hUpw hji.symm) htA htj
  have hAB_cov : (univ : Set timeParameter) ⊆ A ∪ B := by
    intro t _
    rcases mem_iUnion.mp (hp.2 t) with ⟨j, htj⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl htj
    · exact Or.inr (mem_iUnion₂.mpr ⟨j, hji, htj⟩)
  have hclopen : IsClopen A := by
    refine ⟨?_, hAo⟩
    have hEq : A = Bᶜ := by
      ext t; constructor
      · intro htA htB; exact Set.disjoint_left.mp hAB_disj htA htB
      · intro hntB
        rcases hAB_cov (mem_univ t) with htA | htB
        · exact htA
        · exact (hntB htB).elim
    rw [hEq]; exact hBo.isClosed_compl
  have hA_univ : A = univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, hi0⟩)
  have hp_Ui : ContinuousInto p (U i) := ⟨hp.1, fun t => by
    have : t ∈ A := hA_univ ▸ mem_univ t
    exact this⟩
  exact hIness i H hH hp_Ui h01

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Shrink an open neighborhood `O` of a compact set `K_cpt` in a 4-manifold to an open `V`
with `K_cpt ⊆ V` and `closure V ⊆ O` (with compact closure!). -/
lemma routeB_exists_open_closure_subset
    {K_cpt O : Set M} (hKcpt : IsCompact K_cpt) (hOo : IsOpen O) (hKO : K_cpt ⊆ O) :
    ∃ V : Set M, IsOpen V ∧ K_cpt ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ O := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hpt : ∀ x ∈ K_cpt, ∃ Kx : Set M, IsCompact Kx ∧ x ∈ interior Kx ∧ Kx ⊆ O :=
    fun x hx => exists_compact_subset hOo (hKO hx)
  choose Kx hKx_cpt hKx_int hKx_sub using hpt
  obtain ⟨F, hF_cov⟩ := hKcpt.elim_finite_subcover
    (fun x : K_cpt => interior (Kx x.1 x.2)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hKx_int x hx⟩)
  let K_tot : Set M := ⋃ x ∈ F, Kx x.1 x.2
  have hKtot_cpt : IsCompact K_tot := F.isCompact_biUnion fun x _ => hKx_cpt x.1 x.2
  have hKtot_O : K_tot ⊆ O := iUnion₂_subset fun x _ => hKx_sub x.1 x.2
  let V : Set M := interior K_tot
  have hKV : K_cpt ⊆ V := fun y hy => by
    obtain ⟨x, hxF, hyx⟩ := mem_iUnion₂.mp (hF_cov hy)
    exact interior_mono (subset_biUnion_of_mem hxF) hyx
  have hcl_sub : closure V ⊆ K_tot :=
    hKtot_cpt.isClosed.closure_subset_iff.mpr interior_subset
  exact ⟨V, isOpen_interior, hKV, hKtot_cpt.of_isClosed_subset isClosed_closure hcl_sub,
    hcl_sub.trans hKtot_O⟩

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- For any compact pairwise-disjoint finite family `K_i` inside open sets `O_i`, produces open
sets `V_i` with `K_i ⊆ V_i`, `closure (V_i) ⊆ O_i`, and pairwise-disjoint closures! -/
lemma routeB_finite_compact_disjoint_open_closures
    {α : Type*} [Finite α]
    (K_f : α → Set M) (O_f : α → Set M)
    (hKcpt : ∀ i, IsCompact (K_f i))
    (hKpw : Pairwise fun i j => Disjoint (K_f i) (K_f j))
    (hOo : ∀ i, IsOpen (O_f i))
    (hKO : ∀ i, K_f i ⊆ O_f i) :
    ∃ V : α → Set M,
      (∀ i, IsOpen (V i)) ∧
      (∀ i, K_f i ⊆ V i) ∧
      (∀ i, closure (V i) ⊆ O_f i) ∧
      Pairwise fun i j => Disjoint (closure (V i)) (closure (V j)) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨U₀, hU₀_o, hK_U₀, hU₀_pw⟩ :=
    p1bStep3_lf_compact_disjoint_open_nbhds K_f hKcpt hKpw (locallyFinite_of_finite _)
  have hEach : ∀ i : α, ∃ V : Set M, IsOpen V ∧ K_f i ⊆ V ∧ closure V ⊆ O_f i ∩ U₀ i := fun i => by
    obtain ⟨V, hVo, hKV, _, hVcl⟩ :=
      routeB_exists_open_closure_subset (hKcpt i) ((hOo i).inter (hU₀_o i))
        (subset_inter (hKO i) (hK_U₀ i))
    exact ⟨V, hVo, hKV, hVcl⟩
  choose V hVo hKV hVcl using hEach
  exact ⟨V, hVo, hKV, fun i => (hVcl i).trans inter_subset_left,
    fun i j hne => (hU₀_pw hne).mono ((hVcl i).trans inter_subset_right)
      ((hVcl j).trans inter_subset_right)⟩

/-- Any two Stage-2 children `(dec.h₂ i₁ i₂).support` and `(dec.h₂ i₁' i₂').support` with
`(i₁, i₂) ≠ (i₁', i₂')` and SAME factor `i₂.1.2 = i₂'.1.2` are disjoint. -/
lemma routeB_h2_support_disjoint_sameFactor
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    {i₁ i₁' : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} {i₂' : (dec.r₂ i₁').Outlet}
    (hne : (⟨i₁, i₂⟩ : Σ j₁, (dec.r₂ j₁).Outlet) ≠ ⟨i₁', i₂'⟩)
    (hfac : i₂.1.2 = i₂'.1.2) :
    Disjoint (dec.h₂ i₁ i₂).support (dec.h₂ i₁' i₂').support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  by_cases hi₁ : i₁ = i₁'
  · subst hi₁
    have hi₂ : i₂ ≠ i₂' := fun h => hne (by subst h; rfl)
    have hsite_ne : i₂.1.1 ≠ i₂'.1.1 := fun hs =>
      hi₂ (Subtype.ext (Prod.ext hs hfac))
    have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hsub := ha₂.sibling_inter_subset hi₂ ⟨hx1, hx2⟩
    have hb1 : x ∈ ((dec.r₂ i₁).outletCircle i₂).support :=
      (ha₂.entry i₂).framedCircle_image_eq ▸ (ha₂.contact i₂ ▸ ⟨hsub, hx1⟩)
    have hb2 : x ∈ ((dec.r₂ i₁).outletCircle i₂').support :=
      (ha₂.entry i₂').framedCircle_image_eq ▸ (ha₂.contact i₂' ▸ ⟨hsub, hx2⟩)
    rw [TowerStage.outletCircle, FramedCircle.image_eq_range_circle] at hb1 hb2
    rcases hb1 with ⟨θ₁, rfl⟩; rcases hb2 with ⟨θ₂, hEq⟩
    rw [FramedSurface.circle_outgoingBoundary, FramedSurface.circle_outgoingBoundary] at hEq
    have hpl := (dec.r₂ i₁).surface.embeddingOn_parametrization.injOn
      ((dec.r₂ i₁).surface.sites.axisCircles_subset_interior
        ((dec.r₂ i₁).surface.sites.generatingCircle_axisCircles i₂'.1.1.2 i₂'.1.2 θ₂)).1
      ((dec.r₂ i₁).surface.sites.axisCircles_subset_interior
        ((dec.r₂ i₁).surface.sites.generatingCircle_axisCircles i₂.1.1.2 i₂.1.2 θ₁)).1 hEq
    have hpeq := ((dec.r₂ i₁).surface.sites.torusInclusion_eq i₂'.1.1.2 i₂.1.1.2
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₂'.1.2 θ₂)))
      (puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes i₂.1.2 θ₁))) hpl).1
    exact hsite_ne (Subtype.ext hpeq.symm)
  · have hsub1 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).interiorSupport := by
      intro x hx
      refine ⟨dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂ hx, fun hb => ?_⟩
      have hxr1 : x ∈ dec.r₁.support :=
        (ha₁.contact i₁ ▸ hb : x ∈ dec.r₁.support ∩ (dec.h₁ i₁).support).1
      exact Set.disjoint_left.mp (ft01_h2_disj_r1 dec hAdm i₁ i₂) hx hxr1
    have hsub2 : (dec.h₂ i₁' i₂').support ⊆ (dec.h₁ i₁').support := fun x hx =>
      dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂' hx
    exact (ha₁.sibling_interior_disjoint hi₁).mono hsub1 hsub2

/-- Any Stage-6 support `(dec.stage6 j).support` with `isPlus5 j = true` is disjoint from every
`(-)`-side Stage-2 child `(dec.h₂ i₁ i₂).support` (`isPlus2 i₂ = false`). -/
lemma routeB_h2_minus_disj_plus_stage6
    {T : Tower} (dec : SixLevelTowerDecomp T) (hAdm : T.Admissible)
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet} (hi₂m : dec.isPlus2 i₂ = false)
    {j : dec.Stage5Idx} (hjp : dec.isPlus5 j = true) :
    Disjoint (dec.h₂ i₁ i₂).support (dec.stage6 j).support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  let i₁' := j.1
  let i₂' := j.2.1
  let i₃ := j.2.2.1
  let i₄ := j.2.2.2.1
  let i₅ := j.2.2.2.2
  have hst6_sub_int : (dec.stage6 j).support ⊆ (dec.h₂ i₁' i₂').interiorSupport := by
    have ha₂' : (Tower.attach (dec.r₂ i₁') (dec.h₂ i₁')).Admissible := dec.eq₂ i₁' ▸ ha₁.sub i₁'
    have ha₃' : (Tower.attach (dec.r₃ i₁' i₂') (dec.h₃ i₁' i₂')).Admissible := dec.eq₃ i₁' i₂' ▸ ha₂'.sub i₂'
    have hst6_h3 : (dec.stage6 j).support ⊆ (dec.h₃ i₁' i₂' i₃).support := by
      have h56 : (dec.stage6 j).support ⊆ (dec.h₅ i₁' i₂' i₃ i₄ i₅).support :=
        dec.eq₆ i₁' i₂' i₃ i₄ i₅ ▸ Tower.stage (dec.h₆ i₁' i₂' i₃ i₄ i₅)
      have h45 : (dec.h₅ i₁' i₂' i₃ i₄ i₅).support ⊆ (dec.h₄ i₁' i₂' i₃ i₄).support :=
        dec.eq₅ i₁' i₂' i₃ i₄ ▸ Tower.child_subset (dec.h₅ i₁' i₂' i₃ i₄) i₅
      have h34 : (dec.h₄ i₁' i₂' i₃ i₄).support ⊆ (dec.h₃ i₁' i₂' i₃).support :=
        dec.eq₄ i₁' i₂' i₃ ▸ Tower.child_subset (dec.h₄ i₁' i₂' i₃) i₄
      exact (h56.trans h45).trans h34
    intro x hx
    have hx_h2 : x ∈ (dec.h₂ i₁' i₂').support :=
      dec.eq₃ i₁' i₂' ▸ Tower.child_subset (dec.h₃ i₁' i₂') i₃ (hst6_h3 hx)
    refine ⟨hx_h2, fun hb => ?_⟩
    rw [dec.eq₃ i₁' i₂'] at hb
    have hxr3 : x ∈ (dec.r₃ i₁' i₂').support :=
      subset_union_left ((dec.r₃ i₁' i₂').surface.attachingBoundary_subset_image hb)
    have hcont : x ∈ (dec.h₃ i₁' i₂' i₃).attachingBoundary.support :=
      ha₃'.contact i₃ ▸ ⟨hxr3, hst6_h3 hx⟩
    rw [(ha₃'.entry i₃).framedCircle_image_eq] at hcont
    exact ((dec.r₃ i₁' i₂').surface.outgoingBoundary_subset_interior i₃.1 hcont).2 hb
  by_cases hi₁ : i₁ = i₁'
  · subst hi₁
    have hne₂ : i₂' ≠ i₂ := by
      intro hEq
      have h1 : dec.isPlus2 i₂' = true := hjp
      rw [hEq, hi₂m] at h1; cases h1
    have ha₂ : (Tower.attach (dec.r₂ i₁') (dec.h₂ i₁')).Admissible := dec.eq₂ i₁' ▸ ha₁.sub i₁'
    exact (ha₂.sibling_interior_disjoint hne₂).symm.mono_right hst6_sub_int
  · have hsub1 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).interiorSupport := by
      intro x hx
      refine ⟨dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂ hx, fun hb => ?_⟩
      exact Set.disjoint_left.mp (ft01_h2_disj_r1 dec hAdm i₁ i₂) hx
        (ha₁.contact i₁ ▸ hb : x ∈ dec.r₁.support ∩ (dec.h₁ i₁).support).1
    have hsub2 : (dec.stage6 j).support ⊆ (dec.h₁ i₁').support :=
      (hst6_sub_int.trans (dec.h₂ i₁' i₂').nostrict).trans
        (fun x hx => dec.eq₂ i₁' ▸ Tower.child_subset (dec.h₂ i₁') i₂' hx)
    exact (ha₁.sibling_interior_disjoint hi₁).mono hsub1 hsub2

/-- Every point of `range (S0.cap7_gp k t).disc.disc.core` lies within mixed-chain radius `(1, 1)`
of `anchor k := (C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt`. -/
lemma routeB_cap7_gp_mixedChain_1_1
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ) (t : (C1.T6 k).tower.Terminal)
    {x : M} (hx : x ∈ range (S0.cap7_gp k t).disc.disc.core) :
    P1BStep3MixedChain r ε 1 1 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
  let z1 : BoundaryS1 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]; simp⟩
  let p1 : complexTwoSpace := (complexToEuc2CLE_A8.symm z1.1, 0)
  have hp1_att : p1 ∈ attachingCircle := attachingCircle_iff.mpr
    ⟨by simp [p1, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z1.2], rfl⟩
  have hp1_euc : complexTwoToEuc4CLE_A8 p1 =
      handleToEuc4 (boundaryS1ToD2 z1, ⟨0, mem_closedBall_self zero_le_one⟩) := by
    simp [p1, boundaryS1ToD2, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
  let y_bdy : M := (S0.cap7_gp k t).disc.disc.core (boundaryS1ToD2 z1)
  have hyb_fr : y_bdy ∈ range (S0.cap7_gp k t).disc.disc.framing :=
    (S0.cap7_gp k t).disc.disc.range_core_subset (mem_range_self _)
  have hx_fr : x ∈ range (S0.cap7_gp k t).disc.disc.framing :=
    (S0.cap7_gp k t).disc.disc.range_core_subset hx
  have hyb_U : y_bdy ∈ H5.U k := by
    have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp1_att
    change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) =
      (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p1) at hcol
    rw [hp1_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
    rw [show y_bdy = (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p1) from hcol.symm]
    exact (C1.T6 k).image_sub
      ⟨_, (C1.T6 k).base_sub (Or.inl ((C1.T6 k).tower.outlet_subset t ⟨p1, hp1_att, rfl⟩)), rfl⟩
  have h1 : P1BStep3MixedChain r ε 1 0 x y_bdy :=
    p1bStep3_mixedChain_singleEps
      (S0.cap7_small k t x hx_fr y_bdy hyb_fr)
      (S0.cap7_small k t y_bdy hyb_fr x hx_fr)
  have h2 : P1BStep3MixedChain r ε 0 1 y_bdy ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
    p1bStep3_mixedChain_of_mem_H5U (C1.T6 k) hyb_U
  exact p1bStep3_mixedChain_trans h1 h2

set_option maxHeartbeats 800000 in
/-- **BKKPR Prop. 18.1 Step 0 — Complete Room & `π₁`-Nullity Builder (`routeB_prop181_step0_of_Sraw`)**:
Given ANY Stage-2 dual-sphere family `S_raw` at `(1, 4)` avoiding foreign `baseCarrier`,
`cap7_gp`/`h₂` on `mvfClosedCarrier`, and all `(-)`-side Stage-2 children `(dec.h₂ l j₁ i₂⁻).support`,
constructs `U_clean` and `W_pi1_clean` and emits **`Nonempty (P1BStep3Prop181Step0Data C1 S0)`**! -/
theorem routeB_prop181_step0_of_Sraw
    (C1 : P1BDirectOneStoreyCappedTowerV2 D H5)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1)
    (S_raw : ∀ k (i₁ : (S0.dec k).r₁.Outlet), P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁)
    (hSraw_for : ∀ k i₁ l, k ≠ l →
      Disjoint (S_raw k i₁).closedCarrier (C1.T6 l).baseCarrier)
    (hSraw_MVF_cap7 : ∀ k i₁ l t,
      Disjoint (S_raw k i₁).mvfClosedCarrier (range (S0.cap7_gp l t).disc.disc.core))
    (hSraw_MVF_h2 : ∀ k i₁ i₁' i₂,
      Disjoint (S_raw k i₁).mvfClosedCarrier ((C1.T6 k).Φ '' ((S0.dec k).h₂ i₁' i₂).support))
    (hSraw_mixed : ∀ k i₁, ∀ x ∈ (S_raw k i₁).closedCarrier,
      P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt))
    (hSraw_disj_minus : ∀ k i₁ l j₁ i₂, (S0.dec l).isPlus2 i₂ = false →
      Disjoint (S_raw k i₁).closedCarrier ((C1.T6 l).Φ '' ((S0.dec l).h₂ j₁ i₂).support)) :
    Nonempty (P1BStep3Prop181Step0Data C1 S0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc3) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hBase_cpt (l : OG.κ) : IsCompact (C1.T6 l).baseCarrier :=
    (((C1.T6 l).tower.compact_support.union (C1.T6 l).compactL).image_of_continuousOn
      ((C1.T6 l).smooth.continuousOn.mono (C1.T6 l).base_sub)).union
      (isCompact_range (C1.T6 l).collar.isEmbedding.continuous)
  -- Step 1: Closedness of global obstacles (`Z_Sraw`, `Z_Qdual`, `Z_cap7 k`, `Z_forBase k`).
  let Z_Sraw : Set M := ⋃ a : Σ l : OG.κ, (S0.dec l).r₁.Outlet, (S_raw a.1 a.2).closedCarrier
  have hZSraw_cl : IsClosed Z_Sraw := by
    have hlf : LocallyFinite (fun a : Σ l : OG.κ, (S0.dec l).r₁.Outlet => (S_raw a.1 a.2).closedCarrier) :=
      p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (m_eps := 1) (m_del := 4) (by omega) (by omega)
        (fun l j₁ => (S_raw l j₁).closedCarrier) hSraw_mixed
    exact hlf.isClosed_iUnion fun a => (S_raw a.1 a.2).isCompact_closedCarrier.isClosed
  let Z_Qdual : Set M := ⋃ l : OG.κ, range (D.Q.dual l).framing
  have hZQ_cl : IsClosed Z_Qdual := by
    have hlf : LocallyFinite (fun l : OG.κ => range (D.Q.dual l).framing) :=
      D.hNlf.subset fun l => (D.Q.dual_sub l).trans interior_subset
    exact hlf.isClosed_iUnion fun l => (isCompact_range (D.Q.dual l).framing.continuous).isClosed
  have hCap_lf : LocallyFinite (fun a : Σ l : OG.κ, (C1.T6 l).tower.Terminal =>
      range (S0.cap7_gp a.1 a.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite C1.T6 (m_eps := 1) (m_del := 1) (by omega) (by omega)
      (fun l t => range (S0.cap7_gp l t).disc.disc.core)
      (fun l t _ hx => routeB_cap7_gp_mixedChain_1_1 S0 l t hx)
  let Z_cap7 (k : OG.κ) : Set M :=
    ⋃ a : {a : Σ l : OG.κ, (C1.T6 l).tower.Terminal //
        a.1 ≠ k ∨ (S0.dec a.1).isPlusTerminal a.2 = true},
      range (S0.cap7_gp a.1.1 a.1.2).disc.disc.core
  have hZcap7_cl (k : OG.κ) : IsClosed (Z_cap7 k) :=
    (hCap_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun a =>
      (isCompact_range (S0.cap7_gp a.1.1 a.1.2).disc.disc.core.continuous).isClosed
  let Z_forBase (k : OG.κ) : Set M :=
    ⋃ l : {l : OG.κ // l ≠ k}, (C1.T6 l.1).baseCarrier
  have hZforBase_cl (k : OG.κ) : IsClosed (Z_forBase k) :=
    ((p1bStep3_t6_baseCarrier_locallyFinite C1.T6).comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
      (hBase_cpt l.1).isClosed
  let Z_r1Lcol (k : OG.κ) : Set M :=
    (C1.T6 k).Φ '' ((S0.dec k).r₁.support ∪ (C1.T6 k).L) ∪ range (C1.T6 k).collar.collarMap
  have hZr1_cl (k : OG.κ) : IsClosed (Z_r1Lcol k) := by
    have hr1_tow : (S0.dec k).r₁.support ⊆ (C1.T6 k).tower.support := fun x hx => by
      rw [(S0.dec k).eq₁]; exact Tower.stage (S0.dec k).h₁ hx
    have hr1L : (S0.dec k).r₁.support ∪ (C1.T6 k).L ⊆ (C1.T6 k).W :=
      union_subset (hr1_tow.trans (subset_union_left.trans (C1.T6 k).base_sub))
        (subset_union_right.trans (C1.T6 k).base_sub)
    have hc1 : IsCompact ((C1.T6 k).Φ '' ((S0.dec k).r₁.support ∪ (C1.T6 k).L)) :=
      ((S0.dec k).r₁.compact_support.union (C1.T6 k).compactL).image_of_continuousOn
        ((C1.T6 k).smooth.continuousOn.mono hr1L)
    exact (hc1.union (isCompact_range (C1.T6 k).collar.isEmbedding.continuous)).isClosed
  let Z_plus6 (k : OG.κ) : Set M :=
    ⋃ jP : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = true},
      (C1.T6 k).Φ '' ((S0.dec k).stage6 jP.1).support
  have hZplus6_cl (k : OG.κ) : IsClosed (Z_plus6 k) := by
    have : Finite {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = true} := by
      have := (S0.dec k).finite_stage5Idx; infer_instance
    refine (locallyFinite_of_finite _).isClosed_iUnion fun jP => ?_
    have hsubW : ((S0.dec k).stage6 jP.1).support ⊆ (C1.T6 k).W := by
      let dec := S0.dec k
      let i₁ := jP.1.1; let i₂ := jP.1.2.1; let i₃ := jP.1.2.2.1
      let i₄ := jP.1.2.2.2.1; let i₅ := jP.1.2.2.2.2
      have h1 : (dec.stage6 jP.1).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := fun x hx => by
        rw [dec.eq₆ i₁ i₂ i₃ i₄ i₅]; exact Tower.stage (dec.h₆ i₁ i₂ i₃ i₄ i₅) hx
      have h2 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := fun x hx => by
        rw [dec.eq₅ i₁ i₂ i₃ i₄]; exact Tower.child_subset (dec.h₅ i₁ i₂ i₃ i₄) i₅ hx
      have h3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := fun x hx => by
        rw [dec.eq₄ i₁ i₂ i₃]; exact Tower.child_subset (dec.h₄ i₁ i₂ i₃) i₄ hx
      have h4 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := fun x hx => by
        rw [dec.eq₃ i₁ i₂]; exact Tower.child_subset (dec.h₃ i₁ i₂) i₃ hx
      have h5 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := fun x hx => by
        rw [dec.eq₂ i₁]; exact Tower.child_subset (dec.h₂ i₁) i₂ hx
      have h6 : (dec.h₁ i₁).support ⊆ (C1.T6 k).tower.support := fun x hx => by
        rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
      exact (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans
        (subset_union_left.trans (C1.T6 k).base_sub)
    exact (((S0.dec k).stage6 jP.1).compact_support.image_of_continuousOn
      ((C1.T6 k).smooth.continuousOn.mono hsubW)).isClosed
  -- Step 2: Build pairwise-disjoint outer envelopes `V₀ k i₁` around every `K_minus k i₁`.
  let MinusIdx (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :=
    {i₂ : ((S0.dec k).r₂ i₁).Outlet // (S0.dec k).isPlus2 i₂ = false}
  let K_h2 (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : MinusIdx k i₁) : Set M :=
    (C1.T6 k).Φ '' ((S0.dec k).h₂ i₁ i₂.1).support
  have hh2_sub_h1 (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet) :
      ((S0.dec k).h₂ i₁ i₂).support ⊆ ((S0.dec k).h₁ i₁).support := fun x hx => by
    rw [(S0.dec k).eq₂ i₁]; exact Tower.child_subset ((S0.dec k).h₂ i₁) i₂ hx
  have hh2_sub_tow (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet) :
      ((S0.dec k).h₂ i₁ i₂).support ⊆ (C1.T6 k).tower.support := fun x hx => by
    rw [(S0.dec k).eq₁]; exact Tower.child_subset (S0.dec k).h₁ i₁ (hh2_sub_h1 k i₁ i₂ hx)
  have hh2_sub_W (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet) :
      ((S0.dec k).h₂ i₁ i₂).support ⊆ (C1.T6 k).W :=
    (hh2_sub_tow k i₁ i₂).trans (subset_union_left.trans (C1.T6 k).base_sub)
  have hKh2_cpt (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : MinusIdx k i₁) :
      IsCompact (K_h2 k i₁ i₂) :=
    ((S0.dec k).h₂ i₁ i₂.1).compact_support.image_of_continuousOn
      ((C1.T6 k).smooth.continuousOn.mono (hh2_sub_W k i₁ i₂.1))
  let K_minus (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : Set M := ⋃ i₂ : MinusIdx k i₁, K_h2 k i₁ i₂
  have hKminus_cpt (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : IsCompact (K_minus k i₁) :=
    isCompact_iUnion fun i₂ => hKh2_cpt k i₁ i₂
  have hfac_eq_second : ∀ (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : MinusIdx k i₁),
      i₂.1.1.2 = .second := fun k i₁ i₂ => by
    have h1 := i₂.2
    unfold SixLevelTowerDecomp.isPlus2 at h1
    cases hf : i₂.1.1.2
    · simp [hf] at h1
    · rfl
  have hKminus_pw (k : OG.κ) : Pairwise fun i₁ i₁' => Disjoint (K_minus k i₁) (K_minus k i₁') := by
    intro i₁ i₁' hne
    refine disjoint_iUnion_left.mpr fun i₂ => disjoint_iUnion_right.mpr fun i₂' => ?_
    have hdisj := routeB_h2_support_disjoint_sameFactor (S0.dec k) (C1.T6 k).admissible
      (i₁ := i₁) (i₁' := i₁') (i₂ := i₂.1) (i₂' := i₂'.1)
      (fun h => hne (congrArg Sigma.fst h))
      ((hfac_eq_second k i₁ i₂).trans (hfac_eq_second k i₁' i₂').symm)
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
    exact Set.disjoint_left.mp hdisj hx ((C1.T6 k).injective (hh2_sub_W k i₁' i₂'.1 hy)
      (hh2_sub_W k i₁ i₂.1 hx) hEq ▸ hy)
  let O_allow (k : OG.κ) : Set M :=
    H5.U k \ (Z_Sraw ∪ Z_Qdual ∪ Z_cap7 k ∪ Z_forBase k ∪ Z_r1Lcol k ∪ Z_plus6 k)
  have hOallow_o (k : OG.κ) : IsOpen (O_allow k) :=
    (H5.U_open k).sdiff (((((hZSraw_cl.union hZQ_cl).union (hZcap7_cl k)).union
      (hZforBase_cl k)).union (hZr1_cl k)).union (hZplus6_cl k))
  have hKminus_sub_Oallow (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : K_minus k i₁ ⊆ O_allow k := by
    intro y hy
    rcases mem_iUnion.mp hy with ⟨i₂, ⟨x, hx, rfl⟩⟩
    have hxU : (C1.T6 k).Φ x ∈ H5.U k := (C1.T6 k).image_sub ⟨x, hh2_sub_W k i₁ i₂.1 hx, rfl⟩
    refine ⟨hxU, ?_⟩
    rintro (((((hS | hQ) | hC) | hF) | hR) | hP)
    · rcases mem_iUnion.mp hS with ⟨⟨l, j₁⟩, hyl⟩
      exact Set.disjoint_left.mp (hSraw_disj_minus l j₁ k i₁ i₂.1 i₂.2) hyl ⟨x, hx, rfl⟩
    · rcases mem_iUnion.mp hQ with ⟨l, hyl⟩
      by_cases hlk : l = k
      · subst hlk
        exact Set.disjoint_left.mp
          (C1.T6_dual_higher_clear l (S0.dec l).r₁ (S0.dec l).h₁ (S0.dec l).eq₁ i₁)
          hyl ⟨x, hh2_sub_h1 l i₁ i₂.1 hx, rfl⟩
      · exact Set.disjoint_left.mp (C1.T6_dual_foreign_clear l k hlk) hyl
          (Or.inl ⟨x, Or.inl (hh2_sub_tow k i₁ i₂.1 hx), rfl⟩)
    · rcases mem_iUnion.mp hC with ⟨⟨⟨l, t⟩, hlt⟩, hyC⟩
      rcases hlt with hlk | htp
      · exact Set.disjoint_left.mp (S0.cap7_foreign_base l t k hlk)
          ((S0.cap7_gp l t).disc.disc.range_core_subset hyC)
          (Or.inl ⟨x, Or.inl (hh2_sub_tow k i₁ i₂.1 hx), rfl⟩)
      · by_cases hlk : l = k
        · subst hlk
          rcases hyC with ⟨u, huEq⟩
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp u.2) with hlt1 | heq1
          · exact Set.disjoint_left.mp (S0.cap7_open_base l t l)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt1, huEq⟩
              (Or.inl ⟨x, Or.inl (hh2_sub_tow l i₁ i₂.1 hx), rfl⟩)
          · let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u.1, 0)
            have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
              ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, heq1], rfl⟩
            have hcol := (S0.cap7_gp l t).collar.self_of_nhdsSet hp_att
            change (C1.T6 l).Φ (((C1.T6 l).tower.terminalBoundary t).chart p) =
              (S0.cap7_gp l t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
            have hp_euc : complexTwoToEuc4CLE_A8 p =
                handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
              simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
            rw [hp_euc, (S0.cap7_gp l t).disc.disc.extMap_eq] at hcol
            have hx_eq : ((C1.T6 l).tower.terminalBoundary t).chart p = x :=
              (C1.T6 l).injective
                ((C1.T6 l).base_sub (Or.inl ((C1.T6 l).tower.outlet_subset t ⟨p, hp_att, rfl⟩)))
                (hh2_sub_W l i₁ i₂.1 hx) (hcol.trans huEq)
            let dec := S0.dec l
            let j_t := (dec.terminalToSigma t).1
            let o_t := (dec.terminalToSigma t).2
            have ht_eq : dec.terminalToSigma.symm ⟨j_t, o_t⟩ = t := dec.terminalToSigma.symm_apply_apply t
            have hbdy_eq : (C1.T6 l).tower.terminalBoundary t =
                (dec.h₆ j_t.1 j_t.2.1 j_t.2.2.1 j_t.2.2.2.1 j_t.2.2.2.2 o_t).attachingBoundary := by
              rw [← ht_eq]; exact dec.terminalBoundary_symm j_t o_t
            have ha₁' : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ (C1.T6 l).admissible
            have ha₂' : (Tower.attach (dec.r₂ j_t.1) (dec.h₂ j_t.1)).Admissible := dec.eq₂ _ ▸ ha₁'.sub _
            have ha₃' : (Tower.attach (dec.r₃ j_t.1 j_t.2.1) (dec.h₃ j_t.1 j_t.2.1)).Admissible :=
              dec.eq₃ _ _ ▸ ha₂'.sub _
            have ha₄' : (Tower.attach (dec.r₄ j_t.1 j_t.2.1 j_t.2.2.1) (dec.h₄ j_t.1 j_t.2.1 j_t.2.2.1)).Admissible :=
              dec.eq₄ _ _ _ ▸ ha₃'.sub _
            have ha₅' : (Tower.attach (dec.r₅ j_t.1 j_t.2.1 j_t.2.2.1 j_t.2.2.2.1)
                (dec.h₅ j_t.1 j_t.2.1 j_t.2.2.1 j_t.2.2.2.1)).Admissible := dec.eq₅ _ _ _ _ ▸ ha₄'.sub _
            have ha₆' : (Tower.attach (dec.stage6 j_t)
                (dec.h₆ j_t.1 j_t.2.1 j_t.2.2.1 j_t.2.2.2.1 j_t.2.2.2.2)).Admissible :=
              dec.eq₆ _ _ _ _ _ ▸ ha₅'.sub _
            have hx_st6 : x ∈ (dec.stage6 j_t).support := by
              have hmem : x ∈ (dec.h₆ j_t.1 j_t.2.1 j_t.2.2.1 j_t.2.2.2.1 j_t.2.2.2.2 o_t).attachingBoundary.support :=
                hbdy_eq ▸ ⟨p, hp_att, hx_eq⟩
              rw [(ha₆'.entry o_t).framedCircle_image_eq] at hmem
              exact subset_union_left (((dec.stage6 j_t).surface.outgoingBoundary_subset_interior o_t.1 hmem).1)
            exact Set.disjoint_left.mp
              (routeB_h2_minus_disj_plus_stage6 dec (C1.T6 l).admissible i₂.2 htp) hx hx_st6
        · exact Set.disjoint_left.mp (S0.cap7_foreign_base l t k hlk)
            ((S0.cap7_gp l t).disc.disc.range_core_subset hyC)
            (Or.inl ⟨x, Or.inl (hh2_sub_tow k i₁ i₂.1 hx), rfl⟩)
    · rcases mem_iUnion.mp hF with ⟨⟨l, hlk⟩, hyl⟩
      exact Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hlk)
        hyl (Or.inl ⟨x, Or.inl (hh2_sub_tow k i₁ i₂.1 hx), rfl⟩)
    · rcases hR with ⟨z, hz, hzEq⟩ | hcolM
      · rcases hz with hzr1 | hzL
        · have hzx := (C1.T6 k).injective
            ((C1.T6 k).base_sub (Or.inl ((S0.dec k).eq₁ ▸ Tower.stage (S0.dec k).h₁ hzr1)))
            (hh2_sub_W k i₁ i₂.1 hx) hzEq
          exact Set.disjoint_left.mp (ft01_h2_disj_r1 (S0.dec k) (C1.T6 k).admissible i₁ i₂.1)
            hx (hzx ▸ hzr1)
        · exact Set.disjoint_left.mp (hCol k (S0.dec k) i₁)
            (Or.inr ⟨z, hzL, hzEq⟩) ⟨x, hh2_sub_h1 k i₁ i₂.1 hx, rfl⟩
      · exact Set.disjoint_left.mp (hCol k (S0.dec k) i₁)
          (Or.inl hcolM) ⟨x, hh2_sub_h1 k i₁ i₂.1 hx, rfl⟩
    · rcases mem_iUnion.mp hP with ⟨jP, ⟨z, hz, hzEq⟩⟩
      have hzW : z ∈ (C1.T6 k).W := by
        let dec := S0.dec k
        let i₁' := jP.1.1; let i₂' := jP.1.2.1; let i₃ := jP.1.2.2.1
        let i₄ := jP.1.2.2.2.1; let i₅ := jP.1.2.2.2.2
        have h1 : (dec.stage6 jP.1).support ⊆ (dec.h₅ i₁' i₂' i₃ i₄ i₅).support :=
          dec.eq₆ i₁' i₂' i₃ i₄ i₅ ▸ Tower.stage (dec.h₆ i₁' i₂' i₃ i₄ i₅)
        have h2 : (dec.h₅ i₁' i₂' i₃ i₄ i₅).support ⊆ (dec.h₄ i₁' i₂' i₃ i₄).support :=
          dec.eq₅ i₁' i₂' i₃ i₄ ▸ Tower.child_subset (dec.h₅ i₁' i₂' i₃ i₄) i₅
        have h3 : (dec.h₄ i₁' i₂' i₃ i₄).support ⊆ (dec.h₃ i₁' i₂' i₃).support :=
          dec.eq₄ i₁' i₂' i₃ ▸ Tower.child_subset (dec.h₄ i₁' i₂' i₃) i₄
        have h4 : (dec.h₃ i₁' i₂' i₃).support ⊆ (dec.h₂ i₁' i₂').support :=
          dec.eq₃ i₁' i₂' ▸ Tower.child_subset (dec.h₃ i₁' i₂') i₃
        exact (hh2_sub_W k i₁' i₂') (((h1.trans h2).trans h3).trans h4 hz)
      have hzx := (C1.T6 k).injective hzW (hh2_sub_W k i₁ i₂.1 hx) hzEq
      exact Set.disjoint_left.mp
        (routeB_h2_minus_disj_plus_stage6 (S0.dec k) (C1.T6 k).admissible i₂.2 jP.2) hx (hzx ▸ hz)
  have hV0_ex (k : OG.κ) :=
    routeB_finite_compact_disjoint_open_closures (K_minus k) (fun _ => O_allow k)
      (hKminus_cpt k) (hKminus_pw k) (fun _ => hOallow_o k) (hKminus_sub_Oallow k)
  choose V₀ hV0_o hK_V0 hV0_cl_O hV0_pw using hV0_ex
  -- Step 3: Build `W_pi1_clean k` at `(1, 4)` avoiding `OG.obstacleWExt`, `Z_r1Lcol k`, and foreign `baseCarrier ∪ closure V₀`.
  let Z_forV0 (k : OG.κ) : Set M :=
    ⋃ l : {l : OG.κ // l ≠ k}, ((C1.T6 l.1).baseCarrier ∪ ⋃ j₁, closure (V₀ l.1 j₁))
  have hZforV0_cl (k : OG.κ) : IsClosed (Z_forV0 k) := by
    have hlf : LocallyFinite (fun l : OG.κ => (C1.T6 l).baseCarrier ∪ ⋃ j₁, closure (V₀ l j₁)) :=
      p1bStep3_mixedRad_locallyFinite C1.T6 (m_eps := 0) (m_del := 1) (by omega) (by omega)
        (fun l => (C1.T6 l).baseCarrier ∪ ⋃ j₁, closure (V₀ l j₁)) fun l x hx => by
          rcases hx with hb | hV
          · exact p1bStep3_mixedChain_of_mem_baseCarrier (C1.T6 l) hb
          · rcases mem_iUnion.mp hV with ⟨j₁, hj₁⟩
            exact p1bStep3_mixedChain_of_mem_H5U (C1.T6 l) (hV0_cl_O l j₁ hj₁).1
    refine (hlf.comp_injective Subtype.val_injective).isClosed_iUnion fun l => ?_
    exact (hBase_cpt l.1).isClosed.union
      (isClosed_iUnion_of_finite fun j₁ => isClosed_closure)
  let B_1_4 (k : OG.κ) : Set M :=
    {x : M | P1BStep3MixedChain r ε 1 4 x ((C1.T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  have hB14_o (k : OG.κ) : IsOpen (B_1_4 k) :=
    p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl le_rfl) _
  let Z_pi1_excl (k : OG.κ) : Set M := OG.obstacleWExt ∪ Z_r1Lcol k ∪ Z_forV0 k
  have hZpi1_cl (k : OG.κ) : IsClosed (Z_pi1_excl k) :=
    (OG.isClosed_obstacleWExt.union (hZr1_cl k)).union (hZforV0_cl k)
  let W_pi1_clean (k : OG.κ) : Set M := B_1_4 k \ Z_pi1_excl k
  -- Step 4: On each `(k, i₁, i₂⁻)`, build open `U_h2 ⊆ V₀ k i₁ ∩ W_pi1_clean k` with `InessentialIn (W_pi1_clean k)`.
  have hUclean_ex (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) :
      ∃ U : Set M, IsOpen U ∧ K_minus k i₁ ⊆ U ∧ U ⊆ V₀ k i₁ ∧ U ⊆ W_pi1_clean k ∧
        InessentialIn (W_pi1_clean k) U := by
    have hKh2_pw : Pairwise fun a b : MinusIdx k i₁ => Disjoint (K_h2 k i₁ a) (K_h2 k i₁ b) := by
      intro a b hne
      have hdisj := routeB_h2_support_disjoint_sameFactor (S0.dec k) (C1.T6 k).admissible
        (i₁ := i₁) (i₁' := i₁) (i₂ := a.1) (i₂' := b.1)
        (fun h => hne (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2)))
        ((hfac_eq_second k i₁ a).trans (hfac_eq_second k i₁ b).symm)
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      exact Set.disjoint_left.mp hdisj hx ((C1.T6 k).injective (hh2_sub_W k i₁ b.1 hy)
        (hh2_sub_W k i₁ a.1 hx) hEq ▸ hy)
    obtain ⟨O_sep, hOsep_o, hKh2_Osep, hOsep_cl, hOsep_pw⟩ :=
      routeB_finite_compact_disjoint_open_closures (K_h2 k i₁) (fun _ => V₀ k i₁)
        (hKh2_cpt k i₁) hKh2_pw (fun _ => hV0_o k i₁)
        (fun a => (subset_iUnion (K_h2 k i₁) a).trans (hK_V0 k i₁))
    have hEach2 : ∀ a : MinusIdx k i₁, ∃ U_a : Set M,
        IsOpen U_a ∧ K_h2 k i₁ a ⊆ U_a ∧ U_a ⊆ W_pi1_clean k ∧ InessentialIn (W_pi1_clean k) U_a := by
      intro a
      have ha₁ : (Tower.attach (S0.dec k).r₁ (S0.dec k).h₁).Admissible :=
        (S0.dec k).eq₁ ▸ (C1.T6 k).admissible
      have ha₂ : (Tower.attach ((S0.dec k).r₂ i₁) ((S0.dec k).h₂ i₁)).Admissible :=
        (S0.dec k).eq₂ i₁ ▸ ha₁.sub i₁
      have hW_sub_B : (C1.T6 k).Φ '' (C1.T6 k).W ⊆ B_1_4 k := fun y hy =>
        p1bStep3_mixedChain_mono (Nat.zero_le 1) (by omega)
          (p1bStep3_mixedChain_of_mem_H5U (C1.T6 k) ((C1.T6 k).image_sub hy))
      have hSub_disj : Disjoint (K_h2 k i₁ a) (Z_pi1_excl k) := by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ ((hObs | hR1) | hFor)
        · exact H5.U_sub_ext k ((C1.T6 k).image_sub ⟨x, hh2_sub_W k i₁ a.1 hx, rfl⟩) hObs
        · have hO := hKminus_sub_Oallow k i₁ (mem_iUnion.mpr ⟨a, ⟨x, hx, rfl⟩⟩)
          exact hO.2 (Or.inl (Or.inr hR1))
        · rcases mem_iUnion.mp hFor with ⟨⟨l, hlk⟩, hb | hV⟩
          · exact Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hlk)
              hb (Or.inl ⟨x, Or.inl (hh2_sub_tow k i₁ a.1 hx), rfl⟩)
          · rcases mem_iUnion.mp hV with ⟨j₁, hj₁⟩
            exact (hV0_cl_O l j₁ hj₁).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr
              ⟨⟨k, hlk.symm⟩, Or.inl ⟨x, Or.inl (hh2_sub_tow k i₁ a.1 hx), rfl⟩⟩))))
      have hTerm : ∀ u : ((S0.dec k).h₂ i₁ a.1).Terminal, ∃ F : C(ClosedD2, M),
          range F ⊆ W_pi1_clean k ∧
          ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
            (C1.T6 k).Φ ((((S0.dec k).h₂ i₁ a.1).terminalBoundary u).chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
        intro u
        let t₁ : ((S0.dec k).h₁ i₁).Terminal :=
          (Equiv.cast (congrArg Tower.Terminal ((S0.dec k).eq₂ i₁))).symm ⟨a.1, u⟩
        let t : (C1.T6 k).tower.Terminal :=
          (Equiv.cast (congrArg Tower.Terminal (S0.dec k).eq₁)).symm ⟨i₁, t₁⟩
        have hbdy_eq : (C1.T6 k).tower.terminalBoundary t = ((S0.dec k).h₂ i₁ a.1).terminalBoundary u := by
          have e1 : ∀ {T₁ T₂ : Tower} (e : T₁ = T₂) (x : T₂.Terminal),
              T₁.terminalBoundary ((Equiv.cast (congrArg Tower.Terminal e)).symm x) = T₂.terminalBoundary x := by
            intro _ _ e _; cases e; rfl
          exact (e1 (S0.dec k).eq₁ ⟨i₁, t₁⟩).trans (e1 ((S0.dec k).eq₂ i₁) ⟨a.1, u⟩)
        refine ⟨(S0.cap7_gp k t).disc.disc.core, ?_, fun z => ?_⟩
        · intro y hy
          refine ⟨p1bStep3_mixedChain_mono le_rfl (by omega) (routeB_cap7_gp_mixedChain_1_1 S0 k t hy), ?_⟩
          rintro ((hObs | hR1) | hFor)
          · exact Set.disjoint_left.mp (S0.cap7_obs k t)
              ((S0.cap7_gp k t).disc.disc.range_core_subset hy) hObs
          · rcases hy with ⟨v, rfl⟩
            rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp v.2) with hlt1 | heq1
            · have hbase : (S0.cap7_gp k t).disc.disc.core v ∈ (C1.T6 k).baseCarrier := by
                rcases hR1 with ⟨z, hz, hzEq⟩ | hcol
                · exact Or.inl ⟨z, hz.imp (fun hr1 => (S0.dec k).eq₁ ▸ Tower.stage (S0.dec k).h₁ hr1) id, hzEq⟩
                · exact Or.inr hcol
              exact Set.disjoint_left.mp (S0.cap7_open_base k t k)
                ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt1, rfl⟩ hbase
            · let p : complexTwoSpace := (complexToEuc2CLE_A8.symm v.1, 0)
              have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
                ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, heq1], rfl⟩
              have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp_att
              change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) =
                (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
              have hp_euc : complexTwoToEuc4CLE_A8 p =
                  handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩) := by
                simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
              rw [hp_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
              have hsupp : ((C1.T6 k).tower.terminalBoundary t).chart p ∈ ((S0.dec k).h₂ i₁ a.1).support :=
                ((S0.dec k).h₂ i₁ a.1).outlet_subset u (hbdy_eq ▸ ⟨p, hp_att, rfl⟩)
              exact Set.disjoint_left.mp hSub_disj ⟨_, hsupp, hcol⟩ (Or.inl (Or.inr hR1))
          · rcases mem_iUnion.mp hFor with ⟨⟨l, hlk⟩, hb | hV⟩
            · exact Set.disjoint_left.mp (S0.cap7_foreign_base k t l hlk.symm)
                ((S0.cap7_gp k t).disc.disc.range_core_subset hy) hb
            · rcases mem_iUnion.mp hV with ⟨j₁, hj₁⟩
              exact (hV0_cl_O l j₁ hj₁).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr
                ⟨⟨⟨k, t⟩, Or.inl hlk.symm⟩, hy⟩)))))
        · let p : complexTwoSpace := (complexToEuc2CLE_A8.symm z.1, 0)
          have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
            ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z.2], rfl⟩
          have hcol := (S0.cap7_gp k t).collar.self_of_nhdsSet hp_att
          change (C1.T6 k).Φ (((C1.T6 k).tower.terminalBoundary t).chart p) =
            (S0.cap7_gp k t).disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
          have hp_euc : complexTwoToEuc4CLE_A8 p =
              handleToEuc4 (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
            simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4, boundaryS1ToD2]
          rw [hp_euc, (S0.cap7_gp k t).disc.disc.extMap_eq] at hcol
          exact hcol.symm.trans (by rw [hbdy_eq])
      obtain ⟨⟨U_a, hUa_o, hsub_a, hUa_W, hUa_iness⟩, _⟩ :=
        p1bStep3_subtower_inessential_avoiding (C1.T6 k) (hB14_o k) (hZpi1_cl k) hW_sub_B
          (ha₂.sub a.1) (hh2_sub_W k i₁ a.1) hSub_disj hTerm
      exact ⟨U_a, hUa_o, hsub_a, hUa_W, hUa_iness⟩
    choose U_a hUa_o hKa_Ua hUa_W hUa_iness using hEach2
    let U_f (a : MinusIdx k i₁) : Set M := U_a a ∩ O_sep a
    refine ⟨⋃ a, U_f a, isOpen_iUnion fun a => (hUa_o a).inter (hOsep_o a),
      iUnion_mono fun a => subset_inter (hKa_Ua a) (hKh2_Osep a),
      iUnion_subset fun a => inter_subset_right.trans (subset_closure.trans (hOsep_cl a)),
      iUnion_subset fun a => inter_subset_left.trans (hUa_W a),
      routeB_inessentialIn_disjoint_open_iUnion
        (fun a => (hUa_o a).inter (hOsep_o a))
        (fun a b hne => (hOsep_pw hne).mono (inter_subset_right.trans subset_closure)
          (inter_subset_right.trans subset_closure))
        (fun a => InessentialIn.restrict (hUa_iness a) Subset.rfl inter_subset_left)⟩
  choose U_clean hUc_o hUc_K hUc_V0 hUc_W hUc_iness using hUclean_ex
  have hUc_cl_V0 (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : closure (U_clean k i₁) ⊆ closure (V₀ k i₁) :=
    closure_mono (hUc_V0 k i₁)
  have hUc_cl_O (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) : closure (U_clean k i₁) ⊆ O_allow k :=
    (hUc_cl_V0 k i₁).trans (hV0_cl_O k i₁)
  refine ⟨{
    S_raw := S_raw
    S_raw_foreign_base := hSraw_for
    S_raw_MVF_disj_cap7 := hSraw_MVF_cap7
    S_raw_MVF_disj_h2 := hSraw_MVF_h2
    S_raw_mixed := hSraw_mixed
    U_clean := U_clean
    U_clean_open := hUc_o
    U_clean_cl_sub_H5U := fun k i₁ => (hUc_cl_O k i₁).trans sdiff_subset
    U_clean_contains_minus := fun k i₁ i₂ hm =>
      (subset_iUnion (K_h2 k i₁) ⟨i₂, hm⟩).trans (hUc_K k i₁)
    U_clean_pw := fun k i₁ i₁' hne =>
      (hV0_pw k hne).mono (hUc_cl_V0 k i₁) (hUc_cl_V0 k i₁')
    U_clean_disj_Sraw := fun k i₁ l j₁ => Set.disjoint_left.mpr fun _ hx hS =>
      (hUc_cl_O k i₁ hx).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨l, j₁⟩, hS⟩))))))
    U_clean_disj_for_cap7 := fun k i₁ l hkl t => Set.disjoint_left.mpr fun _ hx hC =>
      (hUc_cl_O k i₁ hx).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨⟨l, t⟩, Or.inl hkl.symm⟩, hC⟩)))))
    U_clean_disj_own_plus_cap7 := fun k i₁ t htp => Set.disjoint_left.mpr fun _ hx hC =>
      (hUc_cl_O k i₁ hx).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨⟨k, t⟩, Or.inr htp⟩, hC⟩)))))
    U_clean_disj_r1_L_col := fun k i₁ => Set.disjoint_left.mpr fun _ hx hR =>
      (hUc_cl_O k i₁ hx).2 (Or.inl (Or.inr hR))
    U_clean_disj_plus_stage6 := fun k i₁ jP => Set.disjoint_left.mpr fun _ hx hP =>
      (hUc_cl_O k i₁ hx).2 (Or.inr (mem_iUnion.mpr ⟨jP, hP⟩))
    U_clean_disj_Qdual := fun k i₁ l => Set.disjoint_left.mpr fun _ hx hQ =>
      (hUc_cl_O k i₁ hx).2 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, hQ⟩))))))
    W_pi1_clean := W_pi1_clean
    W_pi1_clean_open := fun k => (hB14_o k).sdiff (hZpi1_cl k)
    W_pi1_clean_obs := fun k => Set.disjoint_left.mpr fun _ hx hObs => hx.2 (Or.inl (Or.inl hObs))
    W_pi1_clean_disj_r1 := fun k => Set.disjoint_left.mpr fun _ hx hR => hx.2 (Or.inl (Or.inr hR))
    W_pi1_clean_disj_foreign := fun k l hkl => Set.disjoint_left.mpr fun _ hx hFor =>
      hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hFor.imp id (fun hU => by
        rcases mem_iUnion.mp hU with ⟨j₁, hj₁⟩
        exact mem_iUnion.mpr ⟨j₁, hUc_cl_V0 l j₁ hj₁⟩)⟩))
    W_pi1_clean_mixed := fun k _ hx => hx.1
    U_clean_sub_W_pi1 := hUc_W
    U_clean_iness := hUc_iness
  }⟩

end Prop181Step0CleanRooms

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.routeB_inessentialIn_disjoint_open_iUnion
#print axioms Poincare4DModern.Core.routeB_prop181_step0_of_Sraw
