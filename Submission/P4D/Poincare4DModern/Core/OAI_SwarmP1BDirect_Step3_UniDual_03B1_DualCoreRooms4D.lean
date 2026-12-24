import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_01_ChainAndGenPos4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_01A_DetourAndHorizSlice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 3B1: Globally Pairwise-Disjoint `(-)`-Side Dual Rooms
(`OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D`)

Constructs the globally pairwise-disjoint open dual rooms `U_dual s` (indexed by every `(-)`-side
Stage-3 branch `s = ⟨l, i₁, i₂⟩` with `isPlus2 i₂ = false`) and per-`(+)`-side collar parameters
`ε_col k t, α₁ k t, ρ₁ k t` from `P2 : P1BStep3Prop181Step2Data D H5`:
1. **`p1bStep3_uniDual_dualCoreCompact`**: for each `(-)`-side `s = ⟨l, i₁, i₂⟩` (with dual `(+)`-side
   outlet `i₂d = p1bStep3_dualStage2Outlet (P2.dec₂ l) i₂.1`), defines the compact core
   `K_dual_core s := Φ '' (r₃(i₁, i₂).surface.image ∪ h₂(i₁, i₂d).support ∪ handleTorus(r₂ i₁, i₂.1.1))`,
   proving global pairwise disjointness across all `s₁ ≠ s₂` and disjointness from `OG.obstacleWExt`,
   all foreign `(P2.T6₂ m).baseCarrier`, and all `range (P2.G7_neg m u).disc.disc.core`.
2. **`uniDual_03B1_plusTerm_collar_clear`**: for every `(+)`-side terminal `(k, t)` (lying under
   `s(k, t)`), constructs `ε_col k t > 0` such that on `Metric.thickening (2 * ε_col k t) attachingCircle`:
   - `g.chart w ∈ T6.W`,
   - `T6.Φ (g.chart w) ∈ W_core₀ (s(k, t))`,
   - `T6.Φ (g.chart w) = (P2.G7_pos₂ k t).grope.stage.baseMap (complexTwoToEuc4CLE_A8 w)`,
   - **`w.2.im ≠ 0 → T6.Φ (g.chart w) ∉ (P2.T6₂ k).baseCarrier`** (avoiding `r₆.surface`, all `.first`
     caps `r₆.cap p`, all ancestor/sibling stages, `L`, and `collar`!).
3. **`p1bStep3_uniDual_half2_dualRooms`**: separates the compact grouped sets
   `K_grp s := K_dual_core s ∪ ⋃_{s(k, t) = s} (K_G_thin k t ∪ K_col k t)` into globally
   pairwise-disjoint open rooms `U_dual s ⊆ B_{3, 10}(anchor s.1)` avoiding `OG.obstacleWExt`,
   all foreign `(P2.T6₂ m).baseCarrier`, and all `range (P2.G7_neg m u).disc.disc.core`!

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

section DualCoreRooms

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Index type of all `(-)`-side Stage-3 branches `(l, i₁, i₂)` (`isPlus2 i₂ = false`). -/
abbrev P1BStep3UniDualMinusStage3Idx (P2 : P1BStep3Prop181Step2Data D H5) :=
  Σ l : OG.κ, Σ i₁ : (P2.dec₂ l).r₁.Outlet,
    {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}

/-- Map each `(+)`-side terminal `(k, t)` to its unique dual `(-)`-side Stage-3 branch on the same Stage-2 handle. -/
def p1bStep3_uniDual_plusTerm_to_minusStage3 (P2 : P1BStep3Prop181Step2Data D H5)
    (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}) :
    P1BStep3UniDualMinusStage3Idx P2 :=
  let j := ((P2.dec₂ k).terminalToSigma t.1).1
  ⟨k, j.1, ⟨p1bStep3_dualStage2Outlet (P2.dec₂ k) j.2.1, by
    have hp : (P2.dec₂ k).isPlus2 j.2.1 = true := t.2
    dsimp only [SixLevelTowerDecomp.isPlus2, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor] at hp ⊢
    cases h : j.2.1.1.2 <;> simp [h] at hp ⊢⟩⟩

lemma p1bStep3_uniDual_dualStage2Outlet_invol {T : Tower} (dec : SixLevelTowerDecomp T)
    {i₁ : dec.r₁.Outlet} (i₂ : (dec.r₂ i₁).Outlet) :
    p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec i₂) = i₂ := by
  apply Subtype.ext
  exact Prod.ext rfl (by cases h : i₂.1.2 <;> simp [p1bStep3_dualStage2Outlet, p1bStep3_swapFactor, h])

/-- Compact core of the dual sphere construction for `(-)`-side Stage-3 branch `s = ⟨l, i₁, i₂⟩`. -/
def p1bStep3_uniDual_dualCoreCompact (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2) : Set M :=
  let T6 := P2.T6₂ s.1
  let dec := P2.dec₂ s.1
  let i₁ := s.2.1
  let i₂ := s.2.2.1
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  T6.Φ '' (
    (dec.r₃ i₁ i₂).surface.image ∪
    (dec.h₂ i₁ i₂d).support ∪
    ((dec.r₂ i₁).surface.chart ''
      (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))))

private lemma uniDual_03B1_child_int_sub {m : StageType} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower}
    (ha : (Tower.attach r_p h_p).Admissible) (o : r_p.Outlet) :
    (h_p o).interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := fun x hx => by
  refine ⟨Tower.child_subset h_p o hx.1, fun hb => ?_⟩
  exact hx.2 ((ha.contact o) ▸ ⟨subset_union_left (r_p.surface.attachingBoundary_subset_image hb), hx.1⟩)

private lemma uniDual_03B1_dualCore_pre_sub_h1_int
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    ((dec.r₃ i₁ i₂).surface.image ∪ (dec.h₂ i₁ i₂d).support ∪
      ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) ⊆
      (dec.h₁ i₁).interiorSupport := by
  intro i₂d
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hChild_sub (o : (dec.r₂ i₁).Outlet) : (dec.h₂ i₁ o).support ⊆ (dec.h₁ i₁).interiorSupport := fun x hx => by
    rw [dec.eq₂ i₁]
    refine ⟨Tower.child_subset (dec.h₂ i₁) o hx, fun hb => ?_⟩
    have hc : x ∈ (dec.h₂ i₁ o).attachingBoundary.support :=
      (ha₂.contact o) ▸ ⟨subset_union_left ((dec.r₂ i₁).surface.attachingBoundary_subset_image hb), hx⟩
    rw [(ha₂.entry o).framedCircle_image_eq] at hc
    exact ((dec.r₂ i₁).surface.outgoingBoundary_subset_interior o.1 hc).2 hb
  refine union_subset (union_subset ?_ (hChild_sub i₂d)) ?_
  · exact ((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage (dec.h₃ i₁ i₂))).trans (hChild_sub i₂)
  · rintro _ ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    rw [dec.eq₂ i₁]
    refine ⟨Tower.stage _ ((dec.r₂ i₁).body ⟨_, (dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t ht, rfl⟩), ?_⟩
    rintro ⟨u, hu, hEq⟩
    rcases attachingCircle_iff.mp hu with ⟨hu1, hu2⟩
    have hEq' : (dec.r₂ i₁).surface.parametrization ((dec.r₂ i₁).surface.sites.planeInclusion u.1) =
        (dec.r₂ i₁).surface.parametrization ((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 t) := by
      have h0 : (dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.planeInclusion u.1, u.2) = _ := hEq
      rwa [hu2] at h0
    have hu_pd : u.1 ∈ (dec.r₂ i₁).surface.sites.puncturedDisk :=
      ⟨mem_closedUnitDisk_iff.mpr hu1.le, by
        rw [HandleSites.puncturedPlane, (dec.r₂ i₁).surface.sites.remainingPlane_iff]
        intro q hq hmem
        have hdd : u.1 ∈ q.doubleDisk :=
          ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [mem_ball_zero_iff.mp hmem]))
        have hlt := (dec.r₂ i₁).surface.sites.norm_lt_one_on_doubleDisk hq hdd
        linarith⟩
    have hpl := (dec.r₂ i₁).surface.embeddingOn_parametrization.injOn
      ((dec.r₂ i₁).surface.sites.plane_mem_surface hu_pd)
      ((dec.r₂ i₁).surface.sites.torus_mem_surface i₂.1.1.2 t ht) hEq'
    obtain ⟨x_c, hxc_c, hxc_eq, _⟩ :=
      (dec.r₂ i₁).surface.sites.exists_circle_coordinates i₂.1.1.2 hu_pd.2 ht hpl
    have hdd : u.1 ∈ i₂.1.1.1.doubleDisk :=
      ⟨x_c, closedDisk_mem.mpr (by rw [mem_sphere_zero_iff_norm.mp hxc_c]; norm_num), hxc_eq.symm⟩
    have hlt := (dec.r₂ i₁).surface.sites.norm_lt_one_on_doubleDisk i₂.1.1.2 hdd
    linarith

private lemma uniDual_03B1_dualCore_pre_disj_same_r2
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) {i₂ i₂' : (dec.r₂ i₁).Outlet}
    (hp_ne : i₂.1.1 ≠ i₂'.1.1) :
    let i₂d := p1bStep3_dualStage2Outlet dec i₂
    let i₂'d := p1bStep3_dualStage2Outlet dec i₂'
    Disjoint
      ((dec.r₃ i₁ i₂).surface.image ∪ (dec.h₂ i₁ i₂d).support ∪
        ((dec.r₂ i₁).surface.chart ''
          (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))))
      ((dec.r₃ i₁ i₂').surface.image ∪ (dec.h₂ i₁ i₂'d).support ∪
        ((dec.r₂ i₁).surface.chart ''
          (((dec.r₂ i₁).surface.sites.torusInclusion i₂'.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) := by
  intro i₂d i₂'d
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  let r₂ := dec.r₂ i₁
  let T_tor (p : r₂.surface.sites.sites) : Set complexTwoSpace :=
    r₂.surface.chart '' ((r₂.surface.sites.torusInclusion p.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))
  have hTor_disj : Disjoint (T_tor i₂.1.1) (T_tor i₂'.1.1) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨s₁, w₁⟩, ⟨⟨t₁, ht₁, rfl⟩, hw₁⟩, rfl⟩ ⟨⟨s₂, w₂⟩, ⟨⟨t₂, ht₂, rfl⟩, hw₂⟩, hEq⟩
    have h1 : w₁ = 0 := hw₁; have h2 : w₂ = 0 := hw₂; subst h1; subst h2
    have hpl := r₂.surface.embeddingOn_parametrization.injOn
      (r₂.surface.sites.torus_mem_surface i₂'.1.1.2 t₂ ht₂)
      (r₂.surface.sites.torus_mem_surface i₂.1.1.2 t₁ ht₁) hEq
    exact hp_ne (Subtype.ext ((r₂.surface.sites.torusInclusion_eq i₂'.1.1.2 i₂.1.1.2
      (puncturedTorus_subset_chart ht₂) (puncturedTorus_subset_chart ht₁) hpl).1.symm))
  have hOut_sub_tor (o : r₂.Outlet) : (dec.h₂ i₁ o).attachingBoundary.support ⊆ T_tor o.1.1 := by
    rw [(ha₂.entry o).framedCircle_image_eq]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw1, hw2⟩ := attachingCircle_iff.mp hw
    rw [TowerStage.outletCircle, r₂.surface.outgoingBoundary_eq, r₂.freeFactorUntwisted o.1 o.2]
    simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq]
    refine ⟨(r₂.surface.sites.torusInclusion o.1.1.1 (o.1.2.coordinateCircle (radialDirection w.1)), 0),
      ⟨⟨_, axes_subset_puncturedTorus (coordinateCircle_axes _ _), rfl⟩, rfl⟩, ?_⟩
    congr 1; apply Prod.ext
    · simp only [Prod.map_apply, TorusFactor.outletCoordinates, TorusFactor.coordinateCircle,
        TorusFactor.permute, hw2, Complex.zero_re, circleParam_zero]
    · simp only [Prod.map_apply, id_eq, TorusFactor.outletCoordinates, hw2, Complex.zero_im, hw1, sub_self]
      cases o.1.2 <;> simp [TorusFactor.signedDistance, toComplex] <;> exact (map_zero Complex.equivRealProdCLM.symm).symm
  have hChild_split (o : r₂.Outlet) : (dec.h₂ i₁ o).support ⊆ (dec.h₂ i₁ o).interiorSupport ∪ T_tor o.1.1 :=
    fun x hx => by
      by_cases hb : x ∈ (dec.h₂ i₁ o).attachingBoundary.support
      · exact Or.inr (hOut_sub_tor o hb)
      · exact Or.inl ⟨hx, hb⟩
  have hR3_sub (o : r₂.Outlet) : (dec.r₃ i₁ o).surface.image ⊆ (dec.h₂ i₁ o).support :=
    (dec.r₃ i₁ o).body.trans (dec.eq₃ i₁ o ▸ Tower.stage (dec.h₃ i₁ o))
  have hInt_disj_tor (o : r₂.Outlet) (p : r₂.surface.sites.sites) :
      Disjoint (dec.h₂ i₁ o).interiorSupport (T_tor p) :=
    (ha₂.interior_disjoint o).mono_right fun _ ⟨⟨s, w⟩, ⟨⟨t, ht, hs⟩, hw⟩, hxEq⟩ => by
      have hw0 : w = 0 := hw; subst hw0; subst hs; rw [← hxEq]
      exact r₂.body ⟨_, r₂.surface.sites.torus_mem_surface p.2 t ht, rfl⟩
  have hne_pair : ∀ (o₁ o₂ : r₂.Outlet), o₁.1.1 = i₂.1.1 → o₂.1.1 = i₂'.1.1 → o₁ ≠ o₂ :=
    fun o₁ o₂ h1 h2 hEq => hp_ne (h1.symm.trans ((congrArg (fun o : r₂.Outlet => o.1.1) hEq).trans h2))
  have hSub_L : ((dec.r₃ i₁ i₂).surface.image ∪ (dec.h₂ i₁ i₂d).support ∪ T_tor i₂.1.1) ⊆
      (dec.h₂ i₁ i₂).interiorSupport ∪ (dec.h₂ i₁ i₂d).interiorSupport ∪ T_tor i₂.1.1 := by
    refine union_subset (union_subset ?_ ?_) subset_union_right
    · exact ((hR3_sub i₂).trans (hChild_split i₂)).trans (fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    · exact (hChild_split i₂d).trans (fun x hx => hx.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  have hSub_R : ((dec.r₃ i₁ i₂').surface.image ∪ (dec.h₂ i₁ i₂'d).support ∪ T_tor i₂'.1.1) ⊆
      (dec.h₂ i₁ i₂').interiorSupport ∪ (dec.h₂ i₁ i₂'d).interiorSupport ∪ T_tor i₂'.1.1 := by
    refine union_subset (union_subset ?_ ?_) subset_union_right
    · exact ((hR3_sub i₂').trans (hChild_split i₂')).trans (fun x hx => hx.elim (fun h => Or.inl (Or.inl h)) Or.inr)
    · exact (hChild_split i₂'d).trans (fun x hx => hx.elim (fun h => Or.inl (Or.inr h)) Or.inr)
  refine Disjoint.mono hSub_L hSub_R ?_
  refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
  · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) (hInt_disj_tor i₂ i₂'.1.1)
    · exact ha₂.2.2.2 (hne_pair i₂ i₂' rfl rfl)
    · exact ha₂.2.2.2 (hne_pair i₂ i₂'d rfl rfl)
  · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) (hInt_disj_tor i₂d i₂'.1.1)
    · exact ha₂.2.2.2 (hne_pair i₂d i₂' rfl rfl)
    · exact ha₂.2.2.2 (hne_pair i₂d i₂'d rfl rfl)
  · exact Disjoint.union_right (Disjoint.union_right (hInt_disj_tor i₂' i₂.1.1).symm
      (hInt_disj_tor i₂'d i₂.1.1).symm) hTor_disj

private lemma uniDual_03B1_dualCore_props (P2 : P1BStep3Prop181Step2Data D H5) :
    (∀ s, IsCompact (p1bStep3_uniDual_dualCoreCompact P2 s)) ∧
    (∀ s, p1bStep3_uniDual_dualCoreCompact P2 s ⊆ (P2.T6₂ s.1).Φ '' (P2.T6₂ s.1).W) ∧
    (∀ s, p1bStep3_uniDual_dualCoreCompact P2 s ⊆ (P2.T6₂ s.1).baseCarrier) ∧
    (∀ s, ∀ x ∈ p1bStep3_uniDual_dualCoreCompact P2 s,
      P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ s.1).collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
    (∀ s, Disjoint (p1bStep3_uniDual_dualCoreCompact P2 s) OG.obstacleWExt) ∧
    (∀ s m u, Disjoint (p1bStep3_uniDual_dualCoreCompact P2 s) (Set.range (P2.G7_neg m u).disc.disc.core)) ∧
    Pairwise (fun s₁ s₂ : P1BStep3UniDualMinusStage3Idx P2 =>
      Disjoint (p1bStep3_uniDual_dualCoreCompact P2 s₁) (p1bStep3_uniDual_dualCoreCompact P2 s₂)) := by
  classical
  have hSub_tow : ∀ s : P1BStep3UniDualMinusStage3Idx P2,
      let dec := P2.dec₂ s.1
      ((dec.r₃ s.2.1 s.2.2.1).surface.image ∪ (dec.h₂ s.2.1 (p1bStep3_dualStage2Outlet dec s.2.2.1)).support ∪
        ((dec.r₂ s.2.1).surface.chart ''
          (((dec.r₂ s.2.1).surface.sites.torusInclusion s.2.2.1.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ)))) ⊆
        (P2.T6₂ s.1).tower.support := fun s => by
    have h1 := uniDual_03B1_dualCore_pre_sub_h1_int (P2.T6₂ s.1) (P2.dec₂ s.1) s.2.1 s.2.2.1
    exact h1.trans (fun x hx => ((P2.dec₂ s.1).eq₁.symm ▸ Tower.child_subset (P2.dec₂ s.1).h₁ s.2.1) hx.1)
  have hSub_W : ∀ s, p1bStep3_uniDual_dualCoreCompact P2 s ⊆ (P2.T6₂ s.1).Φ '' (P2.T6₂ s.1).W := fun s =>
    image_mono ((hSub_tow s).trans (subset_union_left.trans (P2.T6₂ s.1).base_sub))
  have hSub_base : ∀ s, p1bStep3_uniDual_dualCoreCompact P2 s ⊆ (P2.T6₂ s.1).baseCarrier := fun s =>
    (image_mono ((hSub_tow s).trans subset_union_left)).trans subset_union_left
  refine ⟨fun s => ?_, hSub_W, hSub_base, fun s x hx => ?_, fun s => ?_, fun s m u => ?_, fun s₁ s₂ hne => ?_⟩
  · let dec := P2.dec₂ s.1
    let r₂ := dec.r₂ s.2.1
    have hKtor : IsCompact (r₂.surface.chart ''
        ((r₂.surface.sites.torusInclusion s.2.2.1.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
      have h1 : IsCompact (r₂.surface.sites.torusInclusion s.2.2.1.1.1.1 '' puncturedTorus) :=
        isCompact_puncturedTorus.image_of_continuousOn
          ((r₂.surface.sites.diffeoOn_torusInclusion s.2.2.1.1.1.2).cont.mono puncturedTorus_subset_chart)
      exact (h1.prod isCompact_singleton).image_of_continuousOn
        (r₂.surface.diffeoOn.cont.mono fun ⟨a, w⟩ ⟨⟨t, ht, ha⟩, hw⟩ =>
          ⟨ha ▸ r₂.surface.sites.torus_mem_surface s.2.2.1.1.1.2 t ht, hw⟩)
    have hCpt := (((dec.r₃ s.2.1 s.2.2.1).surface.isCompact_image).union
      (dec.h₂ s.2.1 (p1bStep3_dualStage2Outlet dec s.2.2.1)).compact_support).union hKtor
    exact hCpt.image_of_continuousOn ((P2.T6₂ s.1).smooth.continuousOn.mono
      ((hSub_tow s).trans (subset_union_left.trans (P2.T6₂ s.1).base_sub)))
  · exact p1bStep3_mixedChain_mono (by norm_num) (by norm_num)
      (p1bStep3_mixedChain_of_mem_H5U (P2.T6₂ s.1) ((P2.T6₂ s.1).image_sub (hSub_W s hx)))
  · exact Set.disjoint_left.mpr fun _ hx => H5.U_sub_ext s.1 ((P2.T6₂ s.1).image_sub (hSub_W s hx))
  · by_cases hsm : s.1 = m
    · rcases s with ⟨l, i₁, i₂⟩; dsimp only at hsm; subst hsm
      rw [Set.disjoint_right]; rintro _ ⟨v, rfl⟩ hK
      by_cases hv : ‖(v : Euc2)‖ < 1
      · have hEq : (P2.G7_neg l u).disc.disc.core v =
            (P2.G7_neg l u).disc.disc.extMap (euc2ProdToEuc4 (v.1, 0)) :=
          ((P2.G7_neg l u).disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
        exact P2.G7_neg_open_own l u v.1 hv (hEq ▸ hSub_base ⟨l, i₁, i₂⟩ hK)
      · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
        let zc : ℂ := complexToEuc2CLE_A8.symm v.1
        have hzc_att : (zc, (0 : ℂ)) ∈ attachingCircle :=
          attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hv1, rfl⟩
        have hcol := (P2.G7_neg l u).collar.self_of_nhdsSet hzc_att
        have h4 : complexTwoToEuc4CLE_A8 (zc, 0) = euc2ProdToEuc4 (v.1, 0) := by
          rw [complexTwoToEuc4CLE_A8_apply, map_zero]
          exact congrArg euc2ProdToEuc4 (Prod.ext (complexToEuc2CLE_A8.apply_symm_apply v.1) rfl)
        change (P2.T6₂ l).Φ (((P2.T6₂ l).tower.terminalBoundary u.1).chart (zc, 0)) =
            (P2.G7_neg l u).disc.disc.extMap (complexTwoToEuc4CLE_A8 (zc, 0)) at hcol
        rw [h4] at hcol
        have hcol' : (P2.T6₂ l).Φ (((P2.T6₂ l).tower.terminalBoundary u.1).chart (zc, 0)) =
            (P2.G7_neg l u).disc.disc.core v :=
          hcol.trans ((P2.G7_neg l u).disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩))
        -- `((P2.T6₂ l).tower.terminalBoundary u.1).chart (zc, 0)` lies in a Stage-6 `(-)`-side interior!
        let dec := P2.dec₂ l
        let sg := dec.terminalToSigma u.1
        have hu_eq : dec.terminalToSigma.symm sg = u.1 := dec.terminalToSigma.symm_apply_apply u.1
        have htb_eq : (P2.T6₂ l).tower.terminalBoundary u.1 =
            (dec.h₆ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1 sg.1.2.2.2.2 sg.2).attachingBoundary := by
          rw [← hu_eq, dec.terminalBoundary_symm]
        have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ (P2.T6₂ l).admissible
        have ha₂ : (Tower.attach (dec.r₂ sg.1.1) (dec.h₂ sg.1.1)).Admissible := dec.eq₂ sg.1.1 ▸ ha₁.sub sg.1.1
        have ha₃ : (Tower.attach (dec.r₃ sg.1.1 sg.1.2.1) (dec.h₃ sg.1.1 sg.1.2.1)).Admissible :=
          dec.eq₃ sg.1.1 sg.1.2.1 ▸ ha₂.sub sg.1.2.1
        have ha₄ : (Tower.attach (dec.r₄ sg.1.1 sg.1.2.1 sg.1.2.2.1) (dec.h₄ sg.1.1 sg.1.2.1 sg.1.2.2.1)).Admissible :=
          dec.eq₄ sg.1.1 sg.1.2.1 sg.1.2.2.1 ▸ ha₃.sub sg.1.2.2.1
        have ha₅ : (Tower.attach (dec.r₅ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1)
            (dec.h₅ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1)).Admissible :=
          dec.eq₅ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1 ▸ ha₄.sub sg.1.2.2.2.1
        have ha₆ : (Tower.attach (dec.stage6 sg.1)
            (dec.h₆ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1 sg.1.2.2.2.2)).Admissible :=
          dec.eq₆ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1 sg.1.2.2.2.2 ▸ ha₅.sub sg.1.2.2.2.2
        let x₀ : complexTwoSpace := ((P2.T6₂ l).tower.terminalBoundary u.1).chart (zc, 0)
        have hx₀_supp6 : x₀ ∈ (dec.stage6 sg.1).interiorSupport := by
          have hmem : x₀ ∈ ((dec.stage6 sg.1).outletCircle sg.2).support := by
            rw [← (ha₆.entry sg.2).framedCircle_image_eq]
            exact ⟨(zc, 0), hzc_att, by simp [x₀, htb_eq]⟩
          exact Or.inl ((dec.stage6 sg.1).surface.outgoingBoundary_subset_interior sg.2.1 hmem)
        have hx₀_int5 : x₀ ∈ (dec.h₅ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1 sg.1.2.2.2.2).interiorSupport := by
          rw [dec.eq₆]; exact Tower.stageInterior_subset _ hx₀_supp6
        have hx₀_int4 : x₀ ∈ (dec.h₄ sg.1.1 sg.1.2.1 sg.1.2.2.1 sg.1.2.2.2.1).interiorSupport := by
          rw [dec.eq₅]; exact uniDual_03B1_child_int_sub ha₅ _ hx₀_int5
        have hx₀_int3 : x₀ ∈ (dec.h₃ sg.1.1 sg.1.2.1 sg.1.2.2.1).interiorSupport := by
          rw [dec.eq₄]; exact uniDual_03B1_child_int_sub ha₄ _ hx₀_int4
        have hx₀_int2 : x₀ ∈ (dec.h₂ sg.1.1 sg.1.2.1).interiorSupport := by
          rw [dec.eq₃]; exact uniDual_03B1_child_int_sub ha₃ _ hx₀_int3
        have hx₀_int1 : x₀ ∈ (dec.h₁ sg.1.1).interiorSupport := by
          rw [dec.eq₂]; exact uniDual_03B1_child_int_sub ha₂ _ hx₀_int2
        have hx₀_W : x₀ ∈ (P2.T6₂ l).W :=
          ((dec.eq₁.symm ▸ Tower.child_subset dec.h₁ sg.1.1) hx₀_int1.1) |>
            (subset_union_left.trans (P2.T6₂ l).base_sub)
        rcases hK with ⟨y, hy, hyEq⟩
        have hy_W : y ∈ (P2.T6₂ l).W :=
          (hSub_tow ⟨l, i₁, i₂⟩ hy) |> (subset_union_left.trans (P2.T6₂ l).base_sub)
        have hxy : y = x₀ := (P2.T6₂ l).injective hy_W hx₀_W (hyEq.trans hcol'.symm)
        rw [hxy] at hy
        by_cases h1 : sg.1.1 = i₁
        · have hy' : x₀ ∈ (dec.r₃ sg.1.1 (h1 ▸ i₂.1)).surface.image ∪
              (dec.h₂ sg.1.1 (p1bStep3_dualStage2Outlet dec (h1 ▸ i₂.1))).support ∪
              ((dec.r₂ sg.1.1).surface.chart ''
                (((dec.r₂ sg.1.1).surface.sites.torusInclusion (h1 ▸ i₂.1).1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))) := by
            subst h1; exact hy
          let i₂' : (dec.r₂ sg.1.1).Outlet := h1 ▸ i₂.1
          have hi₂'_f : dec.isPlus2 i₂' = false := by dsimp [i₂']; subst h1; exact i₂.2
          have hne_i2d : sg.1.2.1 ≠ p1bStep3_dualStage2Outlet dec i₂' := by
            intro hEq
            have hpl : dec.isPlus2 sg.1.2.1 = false := u.2
            have hpd : dec.isPlus2 (p1bStep3_dualStage2Outlet dec i₂') = true := by
              have h2 := hi₂'_f
              dsimp only [SixLevelTowerDecomp.isPlus2, p1bStep3_dualStage2Outlet, p1bStep3_swapFactor] at h2 ⊢
              cases hf : i₂'.1.2 <;> simp [hf] at h2 ⊢
            rw [hEq, hpd] at hpl; cases hpl
          rcases hy' with (hR3 | hH2d) | hTor
          · rcases eq_or_ne sg.1.2.1 i₂' with h2 | h2
            · have hR3' : x₀ ∈ (dec.r₃ sg.1.1 sg.1.2.1).surface.image := h2 ▸ hR3
              exact Set.disjoint_left.mp (ha₃.interior_disjoint sg.1.2.2.1) hx₀_int3 ((dec.r₃ sg.1.1 sg.1.2.1).body hR3')
            · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2) hx₀_int2
                ((dec.r₃ sg.1.1 i₂').body.trans (dec.eq₃ sg.1.1 i₂' ▸ Tower.stage _) hR3)
          · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hne_i2d) hx₀_int2 hH2d
          · rcases hTor with ⟨⟨s, w⟩, ⟨⟨t, ht, hs⟩, hw⟩, hxEq⟩
            have hw0 : w = 0 := hw; subst hw0; subst hs; rw [← hxEq] at hx₀_int2
            exact Set.disjoint_left.mp (ha₂.interior_disjoint sg.1.2.1) hx₀_int2
              ((dec.r₂ sg.1.1).body ⟨_, (dec.r₂ sg.1.1).surface.sites.torus_mem_surface i₂'.1.1.2 t ht, rfl⟩)
        · have hy1 : x₀ ∈ (dec.h₁ i₁).interiorSupport :=
            uniDual_03B1_dualCore_pre_sub_h1_int (P2.T6₂ l) dec i₁ i₂.1 hy
          exact Set.disjoint_left.mp (ha₁.2.2.2 h1) hx₀_int1 hy1
    · exact (P2.G7_neg_foreign_base m u s.1 (Ne.symm hsm)).symm.mono_left (hSub_base s)
  · by_cases hl : s₁.1 = s₂.1
    · rcases s₁ with ⟨l₁, i₁, i₂⟩; rcases s₂ with ⟨l₂, j₁, j₂⟩
      dsimp only at hl; subst hl
      have hT6_inj := (P2.T6₂ l₁).injective
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      have hxEq : x₁ = x₂ := hT6_inj
        ((hSub_tow ⟨l₁, i₁, i₂⟩ hx₁) |> (subset_union_left.trans (P2.T6₂ l₁).base_sub))
        ((hSub_tow ⟨l₁, j₁, j₂⟩ hx₂) |> (subset_union_left.trans (P2.T6₂ l₁).base_sub)) hEq.symm
      subst hxEq
      by_cases hi1 : i₁ = j₁
      · subst hi1
        have hi2_ne : i₂.1 ≠ j₂.1 := fun h => hne (by congr 1; congr 1; exact Subtype.ext h)
        have hfac : i₂.1.1.2 = j₂.1.1.2 := by
          have h1 := i₂.2; have h2 := j₂.2
          dsimp only [SixLevelTowerDecomp.isPlus2] at h1 h2
          cases hf1 : i₂.1.1.2 <;> cases hf2 : j₂.1.1.2 <;> simp [hf1, hf2] at h1 h2 ⊢
        have hp_ne : i₂.1.1.1 ≠ j₂.1.1.1 := fun hp =>
          hi2_ne (Subtype.ext (Prod.ext hp hfac))
        exact Set.disjoint_left.mp (uniDual_03B1_dualCore_pre_disj_same_r2 (P2.T6₂ l₁) (P2.dec₂ l₁) i₁ hp_ne) hx₁ hx₂
      · have ha₁ : (Tower.attach (P2.dec₂ l₁).r₁ (P2.dec₂ l₁).h₁).Admissible :=
          (P2.dec₂ l₁).eq₁ ▸ (P2.T6₂ l₁).admissible
        exact Set.disjoint_left.mp (ha₁.2.2.2 hi1)
          (uniDual_03B1_dualCore_pre_sub_h1_int (P2.T6₂ l₁) (P2.dec₂ l₁) i₁ i₂.1 hx₁)
          (uniDual_03B1_dualCore_pre_sub_h1_int (P2.T6₂ l₁) (P2.dec₂ l₁) j₁ j₂.1 hx₂)
    · exact (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ hl).mono (hSub_base s₁) (hSub_base s₂)

set_option maxHeartbeats 1200000 in
private lemma uniDual_03B1_plusTerm_collar_clear
    (P2 : P1BStep3Prop181Step2Data D H5)
    (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true})
    {W₀ : Set M} (hW₀_o : IsOpen W₀)
    (hW₀_sub : p1bStep3_uniDual_dualCoreCompact P2 (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) ⊆ W₀) :
    ∃ ε_col : ℝ, 0 < ε_col ∧ ε_col ≤ 1 / 4 ∧
      ∀ w ∈ Metric.thickening (2 * ε_col) attachingCircle,
        ((P2.T6₂ k).tower.terminalBoundary t.1).chart w ∈ (P2.T6₂ k).W ∧
        (P2.T6₂ k).Φ (((P2.T6₂ k).tower.terminalBoundary t.1).chart w) ∈ W₀ ∧
        (P2.T6₂ k).Φ (((P2.T6₂ k).tower.terminalBoundary t.1).chart w) =
          (P2.G7_pos₂ k t).grope.stage.baseMap (complexTwoToEuc4CLE_A8 w) ∧
        (w.2.im ≠ 0 →
          (P2.T6₂ k).Φ (((P2.T6₂ k).tower.terminalBoundary t.1).chart w) ∉ (P2.T6₂ k).baseCarrier) := by
  classical
  let T6 := P2.T6₂ k
  let dec := P2.dec₂ k
  let sg := dec.terminalToSigma t.1
  let i₁ := sg.1.1
  let i₂d := sg.1.2.1
  let i₃ := sg.1.2.2.1
  let i₄ := sg.1.2.2.2.1
  let i₅ := sg.1.2.2.2.2
  let o := sg.2
  let r₆ := dec.stage6 sg.1
  let g := T6.tower.terminalBoundary t.1
  have ht_eq : dec.terminalToSigma.symm sg = t.1 := dec.terminalToSigma.symm_apply_apply t.1
  have hg_eq_h6 : g = (dec.h₆ i₁ i₂d i₃ i₄ i₅ o).attachingBoundary := by
    change T6.tower.terminalBoundary t.1 = _; rw [← ht_eq, dec.terminalBoundary_symm]
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
  have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d i₃) (dec.h₄ i₁ i₂d i₃)).Admissible := dec.eq₄ i₁ i₂d i₃ ▸ ha₃.sub i₃
  have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d i₃ i₄) (dec.h₅ i₁ i₂d i₃ i₄)).Admissible := dec.eq₅ i₁ i₂d i₃ i₄ ▸ ha₄.sub i₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ i₁ i₂d i₃ i₄ i₅)).Admissible := dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ ha₅.sub i₅
  have hgerm_o : SameBoundaryGerm g.chart (r₆.outletCircle o).chart := by
    rw [hg_eq_h6]; exact ha₆.entry o
  have hg_supp_eq : g.support = (r₆.outletCircle o).support := hgerm_o.framedCircle_image_eq
  have hr6_sub_h5 : r₆.support ⊆ (dec.h₅ i₁ i₂d i₃ i₄ i₅).support := dec.eq₆ i₁ i₂d i₃ i₄ i₅ ▸ Tower.stage _
  have hh5_sub_h4 : (dec.h₅ i₁ i₂d i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂d i₃ i₄).support :=
    dec.eq₅ i₁ i₂d i₃ i₄ ▸ Tower.child_subset _ i₅
  have hh4_sub_h3 : (dec.h₄ i₁ i₂d i₃ i₄).support ⊆ (dec.h₃ i₁ i₂d i₃).support :=
    dec.eq₄ i₁ i₂d i₃ ▸ Tower.child_subset _ i₄
  have hh3_sub_h2 : (dec.h₃ i₁ i₂d i₃).support ⊆ (dec.h₂ i₁ i₂d).support :=
    dec.eq₃ i₁ i₂d ▸ Tower.child_subset _ i₃
  have hh2_sub_h1 : (dec.h₂ i₁ i₂d).support ⊆ (dec.h₁ i₁).support := dec.eq₂ i₁ ▸ Tower.child_subset _ i₂d
  have hh1_sub_T : (dec.h₁ i₁).support ⊆ T6.tower.support := by
    have hEq := congrArg Tower.support dec.eq₁
    rw [hEq]; exact Tower.child_subset _ i₁
  have hr₆_W : r₆.support ⊆ T6.W :=
    (hr6_sub_h5.trans (hh5_sub_h4.trans (hh4_sub_h3.trans (hh3_sub_h2.trans (hh2_sub_h1.trans hh1_sub_T))))).trans
      (subset_union_left.trans T6.base_sub)
  have hg_sub_r6int : g.support ⊆ r₆.interiorSupport := by
    rw [hg_supp_eq]; exact fun _ hx => Or.inl (r₆.surface.outgoingBoundary_subset_interior o.1 hx)
  have hg_sub_h2 : g.support ⊆ (dec.h₂ i₁ i₂d).support :=
    hg_sub_r6int.trans (r₆.nostrict.trans (hr6_sub_h5.trans (hh5_sub_h4.trans (hh4_sub_h3.trans hh3_sub_h2))))
  have hg_sub_core : T6.Φ '' g.support ⊆
      p1bStep3_uniDual_dualCoreCompact P2 (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) := by
    refine image_mono ?_
    have hinv : p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec i₂d) = i₂d :=
      p1bStep3_uniDual_dualStage2Outlet_invol dec i₂d
    change g.support ⊆ _ ∪ (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec (p1bStep3_dualStage2Outlet dec i₂d))).support ∪ _
    rw [hinv]
    exact hg_sub_h2.trans (subset_union_right.trans subset_union_left)
  -- Compact complement `K_non_r6` of `r₆.support` inside `T6.tower.support`, disjoint from `g.support`!
  let _ : Finite dec.r₁.Outlet := inferInstance
  let _ : Finite (dec.r₂ i₁).Outlet := inferInstance
  let _ : Finite (dec.r₃ i₁ i₂d).Outlet := inferInstance
  let _ : Finite (dec.r₄ i₁ i₂d i₃).Outlet := inferInstance
  let _ : Finite (dec.r₅ i₁ i₂d i₃ i₄).Outlet := inferInstance
  let K_non_r6 : Set complexTwoSpace :=
    (dec.r₁.support ∪ ⋃ j₁ : {x : dec.r₁.Outlet // x ≠ i₁}, (dec.h₁ j₁.1).support) ∪
    ((dec.r₂ i₁).support ∪ ⋃ j₂ : {x : (dec.r₂ i₁).Outlet // x ≠ i₂d}, (dec.h₂ i₁ j₂.1).support) ∪
    ((dec.r₃ i₁ i₂d).support ∪ ⋃ j₃ : {x : (dec.r₃ i₁ i₂d).Outlet // x ≠ i₃}, (dec.h₃ i₁ i₂d j₃.1).support) ∪
    ((dec.r₄ i₁ i₂d i₃).support ∪ ⋃ j₄ : {x : (dec.r₄ i₁ i₂d i₃).Outlet // x ≠ i₄}, (dec.h₄ i₁ i₂d i₃ j₄.1).support) ∪
    ((dec.r₅ i₁ i₂d i₃ i₄).support ∪ ⋃ j₅ : {x : (dec.r₅ i₁ i₂d i₃ i₄).Outlet // x ≠ i₅}, (dec.h₅ i₁ i₂d i₃ i₄ j₅.1).support)
  have hKnon_cl : IsClosed K_non_r6 :=
    ((((dec.r₁.compact_support.union (isCompact_iUnion fun j : {x : dec.r₁.Outlet // x ≠ i₁} => (dec.h₁ j.1).compact_support)).union
      ((dec.r₂ i₁).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₂ i₁).Outlet // x ≠ i₂d} => (dec.h₂ i₁ j.1).compact_support))).union
      ((dec.r₃ i₁ i₂d).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₃ i₁ i₂d).Outlet // x ≠ i₃} => (dec.h₃ i₁ i₂d j.1).compact_support))).union
      ((dec.r₄ i₁ i₂d i₃).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₄ i₁ i₂d i₃).Outlet // x ≠ i₄} => (dec.h₄ i₁ i₂d i₃ j.1).compact_support))).union
      ((dec.r₅ i₁ i₂d i₃ i₄).compact_support.union (isCompact_iUnion fun j : {x : (dec.r₅ i₁ i₂d i₃ i₄).Outlet // x ≠ i₅} => (dec.h₅ i₁ i₂d i₃ i₄ j.1).compact_support))
    |>.isClosed
  have hTow_cover : T6.tower.support ⊆ K_non_r6 ∪ r₆.support := by
    intro x hx
    rw [dec.eq₁] at hx
    rcases hx with h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1)))))
    · rcases mem_iUnion.mp h1 with ⟨j₁, hj₁⟩
      by_cases e1 : j₁ = i₁
      · subst e1; rw [dec.eq₂] at hj₁; rcases hj₁ with h2 | h2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h2)))))
        · rcases mem_iUnion.mp h2 with ⟨j₂, hj₂⟩
          by_cases e2 : j₂ = i₂d
          · subst e2; rw [dec.eq₃] at hj₂; rcases hj₂ with h3 | h3
            · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h3))))
            · rcases mem_iUnion.mp h3 with ⟨j₃, hj₃⟩
              by_cases e3 : j₃ = i₃
              · subst e3; rw [dec.eq₄] at hj₃; rcases hj₃ with h4 | h4
                · exact Or.inl (Or.inl (Or.inr (Or.inl h4)))
                · rcases mem_iUnion.mp h4 with ⟨j₄, hj₄⟩
                  by_cases e4 : j₄ = i₄
                  · subst e4; rw [dec.eq₅] at hj₄; rcases hj₄ with h5 | h5
                    · exact Or.inl (Or.inr (Or.inl h5))
                    · rcases mem_iUnion.mp h5 with ⟨j₅, hj₅⟩
                      by_cases e5 : j₅ = i₅
                      · subst e5; rw [dec.eq₆] at hj₅; rcases hj₅ with h6 | h6
                        · exact Or.inr h6
                        · rcases mem_iUnion.mp h6 with ⟨o', ho'⟩
                          have h1' : x ∈ (dec.h₆ i₁ i₂d i₃ i₄ i₅ o').attachingBoundary.support := by
                            have hl := dec.leaf₆ i₁ i₂d i₃ i₄ i₅ o'
                            rw [hl] at ho' ⊢; exact ho'
                          rw [(ha₆.entry o').framedCircle_image_eq] at h1'
                          exact Or.inr (r₆.body ((r₆.surface.outgoingBoundary_subset_interior o'.1 h1').1))
                      · exact Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₅, e5⟩, hj₅⟩)))
                  · exact Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₄, e4⟩, hj₄⟩))))
              · exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₃, e3⟩, hj₃⟩)))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨j₂, e2⟩, hj₂⟩))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j₁, e1⟩, hj₁⟩))))))
  have hg_disj_Knon : Disjoint g.support K_non_r6 := by
    have h5 : g.support ⊆ (dec.h₅ i₁ i₂d i₃ i₄ i₅).interiorSupport := by
      rw [dec.eq₆]; exact hg_sub_r6int.trans (Tower.stageInterior_subset _)
    have h4 : g.support ⊆ (dec.h₄ i₁ i₂d i₃ i₄).interiorSupport := by
      rw [dec.eq₅]; exact h5.trans (uniDual_03B1_child_int_sub ha₅ i₅)
    have h3 : g.support ⊆ (dec.h₃ i₁ i₂d i₃).interiorSupport := by
      rw [dec.eq₄]; exact h4.trans (uniDual_03B1_child_int_sub ha₄ i₄)
    have h2 : g.support ⊆ (dec.h₂ i₁ i₂d).interiorSupport := by
      rw [dec.eq₃]; exact h3.trans (uniDual_03B1_child_int_sub ha₃ i₃)
    have h1 : g.support ⊆ (dec.h₁ i₁).interiorSupport := by
      rw [dec.eq₂]; exact h2.trans (uniDual_03B1_child_int_sub ha₂ i₂d)
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_
    · exact Disjoint.union_right ((ha₁.interior_disjoint i₁).mono_left h1)
        (disjoint_iUnion_right.mpr fun j => (ha₁.sibling_interior_disjoint j.2.symm).mono_left h1)
    · exact Disjoint.union_right ((ha₂.interior_disjoint i₂d).mono_left h2)
        (disjoint_iUnion_right.mpr fun j => (ha₂.sibling_interior_disjoint j.2.symm).mono_left h2)
    · exact Disjoint.union_right ((ha₃.interior_disjoint i₃).mono_left h3)
        (disjoint_iUnion_right.mpr fun j => (ha₃.sibling_interior_disjoint j.2.symm).mono_left h3)
    · exact Disjoint.union_right ((ha₄.interior_disjoint i₄).mono_left h4)
        (disjoint_iUnion_right.mpr fun j => (ha₄.sibling_interior_disjoint j.2.symm).mono_left h4)
    · exact Disjoint.union_right ((ha₅.interior_disjoint i₅).mono_left h5)
        (disjoint_iUnion_right.mpr fun j => (ha₅.sibling_interior_disjoint j.2.symm).mono_left h5)
  -- Real-normal neighborhood `V_supp` of `r₆.surface.image` (avoiding `r₆.support` whenever `im ≠ 0`!):
  obtain ⟨e_r, U_surf, ρ_tube, V_supp, _, _, he_eq, hU_open, hU_sub, hρt_pos, htube_sub,
    hVsupp_open, hSurf_Vsupp, _, hVsupp_im0⟩ :=
    p1bStep3_p181_stage6_realNormal_nbhd_full r₆ T6.openW hr₆_W
  -- Closed `col_L := range T6.collar.collarMap ∪ T6.Φ '' T6.L` disjoint from `T6.Φ '' g.support`:
  have hColL_cl : IsClosed (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    have hL_cpt : IsCompact (T6.Φ '' T6.L) :=
      T6.compactL.image_of_continuousOn (T6.smooth.continuousOn.mono (subset_union_right.trans T6.base_sub))
    exact (isCompact_range T6.collar.isEmbedding.continuous).isClosed.union hL_cpt.isClosed
  have hColL_disj_g : Disjoint (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' g.support) :=
    (P2.collar_L_shrunk₂ k dec i₁).mono_right (image_mono (hg_sub_h2.trans hh2_sub_h1))
  -- Open neighborhood of `attachingCircle` combining all 5 germ/open conditions!
  obtain ⟨V_col, hVcol_nhds, hVcol_eq⟩ := Filter.eventually_iff_exists_mem.mp (P2.G7_pos₂ k t).collar
  obtain ⟨V_col', hVcol'_o, hAtt_Vcol', hVcol'_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hVcol_nhds
  obtain ⟨V_go, hVgo_nhds, hVgo_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm_o
  obtain ⟨V_go', hVgo'_o, hAtt_Vgo', hVgo'_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hVgo_nhds
  obtain ⟨e_g, hg_src, _, hg_eq⟩ := g.diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
  obtain ⟨δ_pt, hδpt_pos, hδpt⟩ := p1bStep3_exists_puncturedTorus_axis_width
  let V_target : Set complexTwoSpace :=
    (T6.W ∩ V_supp ∩ K_non_r6ᶜ) ∩ (T6.Φ ⁻¹' (W₀ ∩ (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L)ᶜ))
  have hVt_open : IsOpen V_target := by
    have h1 : IsOpen (T6.W ∩ V_supp ∩ K_non_r6ᶜ) := (T6.openW.inter hVsupp_open).inter hKnon_cl.isOpen_compl
    exact (T6.smooth.continuousOn.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage
      h1 (hW₀_o.inter hColL_cl.isOpen_compl)
  let V_pre : Set complexTwoSpace :=
    (e_g.source ∩ g.chart ⁻¹' V_target) ∩ V_col' ∩ V_go'
  have hVpre_o : IsOpen V_pre :=
    (((hg_eq ▸ e_g.continuousOn).isOpen_inter_preimage e_g.open_source hVt_open).inter hVcol'_o).inter hVgo'_o
  have hAtt_Vpre : attachingCircle ⊆ V_pre := fun w hw => by
    have hgw_supp : g.chart w ∈ g.support := ⟨w, hw, rfl⟩
    have hgw_surf : g.chart w ∈ r₆.surface.image := by
      rw [hg_supp_eq] at hgw_supp; exact (r₆.surface.outgoingBoundary_subset_interior o.1 hgw_supp).1
    refine ⟨⟨⟨hg_src hw, ⟨⟨⟨hr₆_W (r₆.body hgw_surf), hSurf_Vsupp hgw_surf⟩,
      Set.disjoint_left.mp hg_disj_Knon hgw_supp⟩,
      ⟨hW₀_sub (hg_sub_core ⟨_, hgw_supp, rfl⟩),
       Set.disjoint_right.mp hColL_disj_g ⟨_, hgw_supp, rfl⟩⟩⟩⟩, hAtt_Vcol' hw⟩, hAtt_Vgo' hw⟩
  obtain ⟨ε₀, hε₀_pos, hε₀_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hVpre_o hAtt_Vpre
  let ε_col : ℝ := min (min (ε₀ / 4) (1 / 4)) (min (δ_pt / 4) (ρ_tube / 8))
  have hε_pos : 0 < ε_col := lt_min (lt_min (by positivity) (by norm_num)) (lt_min (by positivity) (by positivity))
  have hε_4 : ε_col ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_ε0 : 2 * ε_col ≤ ε₀ := by
    have h1 : ε_col ≤ ε₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith
  have hε_dpt : 2 * ε_col < δ_pt := by
    have h1 : ε_col ≤ δ_pt / 4 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hε_rt : 4 * ε_col < ρ_tube := by
    have h1 : ε_col ≤ ρ_tube / 8 := (min_le_right _ _).trans (min_le_right _ _); linarith
  refine ⟨ε_col, hε_pos, hε_4, fun w hw => ?_⟩
  have hw_pre : w ∈ V_pre := hε₀_thick (Metric.thickening_mono hε_ε0 attachingCircle hw)
  have hgw_W : g.chart w ∈ T6.W := hw_pre.1.1.2.1.1.1
  have hgw_Vs : g.chart w ∈ V_supp := hw_pre.1.1.2.1.1.2
  have hgw_nK : g.chart w ∉ K_non_r6 := hw_pre.1.1.2.1.2
  have hgw_W₀ : T6.Φ (g.chart w) ∈ W₀ := hw_pre.1.1.2.2.1
  have hgw_nCL : T6.Φ (g.chart w) ∉ Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L := hw_pre.1.1.2.2.2
  have hgw_col : T6.Φ (g.chart w) = (P2.G7_pos₂ k t).grope.stage.baseMap (complexTwoToEuc4CLE_A8 w) :=
    hVcol_eq w (hVcol'_sub hw_pre.1.2)
  refine ⟨hgw_W, hgw_W₀, hgw_col, fun him hbase => ?_⟩
  rcases hbase with ⟨x, hx | hxL, hEq⟩ | hcolM
  · have hxW : x ∈ T6.W := (subset_union_left.trans T6.base_sub) hx
    have hxy : x = g.chart w := T6.injective hxW hgw_W hEq
    rw [hxy] at hx
    have hr6_mem : g.chart w ∈ r₆.support := (hTow_cover hx).resolve_left hgw_nK
    have him0 : (e_r.symm (g.chart w)).2.im = 0 := hVsupp_im0 _ hgw_Vs hr6_mem
    -- Compute `e_r.symm (g.chart w)` explicitly via `hgerm_o`!
    obtain ⟨u_a, hu_att, hdist⟩ := Metric.mem_thickening_iff.mp hw
    obtain ⟨hu1, hu2⟩ := attachingCircle_iff.mp hu_att
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm, hu2, sub_zero] at hdist
    have hw1_abs : |‖w.1‖ - 1| < 2 * ε_col := by
      have htri := abs_norm_sub_norm_le w.1 u_a.1
      rw [hu1] at htri; exact lt_of_le_of_lt htri hdist.1
    have hw2_lt : ‖w.2‖ < 2 * ε_col := hdist.2
    let out := o.1.2.outletCoordinates w
    have hout_pt : out.1 ∈ puncturedTorus :=
      hδpt o.1.2 (radialDirection w.1) w.2.re (lt_of_le_of_lt (Complex.abs_re_le_norm w.2) (hw2_lt.trans hε_dpt))
    have hout_norm : ‖out.2‖ < ρ_tube := by
      have hsq : ‖out.2‖ ^ 2 = (1 - ‖w.1‖) ^ 2 + w.2.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        cases hf : o.1.2 <;> simp [out, TorusFactor.outletCoordinates, TorusFactor.signedDistance, hf, toComplex] <;> ring
      have h1 : |1 - ‖w.1‖| < 2 * ε_col := by rw [abs_sub_comm]; exact hw1_abs
      have h2 : |w.2.im| < 2 * ε_col := lt_of_le_of_lt (Complex.abs_im_le_norm w.2) hw2_lt
      have hle : ‖out.2‖ ≤ |1 - ‖w.1‖| + |w.2.im| := by
        nlinarith [norm_nonneg out.2, hsq, sq_abs (1 - ‖w.1‖), sq_abs w.2.im, abs_nonneg (1 - ‖w.1‖), abs_nonneg w.2.im]
      linarith
    have hsrc : (r₆.surface.sites.torusInclusion o.1.1.1 out.1, out.2) ∈ e_r.source :=
      (htube_sub ⟨hU_sub (r₆.surface.sites.torus_mem_surface o.1.1.2 out.1 hout_pt),
        mem_ball_zero_iff.mpr hout_norm⟩).1
    have hgw_chart : g.chart w = e_r (r₆.surface.sites.torusInclusion o.1.1.1 out.1, out.2) := by
      rw [hVgo_eq w (hVgo'_sub hw_pre.2), TowerStage.outletCircle, r₆.surface.outgoingBoundary_eq,
        r₆.freeFactorUntwisted o.1 o.2, congrFun he_eq]
      simp only [Function.comp_apply, HandleSites.outletChart, rotateNormal_one, id_eq, out]; rfl
    rw [hgw_chart, e_r.left_inv hsrc] at him0
    have him_eq : out.2.im = w.2.im := by
      cases o.1.2 <;> simp [out, TorusFactor.outletCoordinates, toComplex]
    exact him (him_eq.symm.trans him0)
  · exact hgw_nCL (Or.inr ⟨x, hxL, hEq⟩)
  · exact hgw_nCL (Or.inl hcolM)

/-- Complete dual-room & per-`(+)`-side collar-parameter package built from `P2`. -/
structure P1BStep3UniDualDualRoomsPkg (P2 : P1BStep3Prop181Step2Data D H5) where
  U_dual : P1BStep3UniDualMinusStage3Idx P2 → Set M
  U_dual_open : ∀ s, IsOpen (U_dual s)
  U_dual_core : ∀ s, p1bStep3_uniDual_dualCoreCompact P2 s ⊆ U_dual s
  U_dual_obs : ∀ s, Disjoint (U_dual s) OG.obstacleWExt
  U_dual_foreign_base : ∀ s m, s.1 ≠ m → Disjoint (U_dual s) (P2.T6₂ m).baseCarrier
  U_dual_neg : ∀ s m u, Disjoint (U_dual s) (Set.range (P2.G7_neg m u).disc.disc.core)
  U_dual_pw : Pairwise fun s₁ s₂ => Disjoint (U_dual s₁) (U_dual s₂)
  U_dual_mixed : ∀ s, ∀ x ∈ U_dual s,
    P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ s.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
  ε_col : ∀ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} → ℝ
  α₁ : ∀ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} → ℝ
  ρ₁ : ∀ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true} → ℝ
  hε_pos : ∀ k t, 0 < ε_col k t
  hε_4 : ∀ k t, ε_col k t ≤ 1 / 4
  hα₁_pos : ∀ k t, 0 < α₁ k t
  hα₁_gb : ∀ k t, α₁ k t ≤ gropeShiftBound 2 / 2
  hα₁_col : ∀ k t, α₁ k t ≤ ε_col k t / 8
  hρ₁_pos : ∀ k t, 0 < ρ₁ k t
  hρ₁_sep : ∀ k t, 6 * ρ₁ k t ≤ α₁ k t
  hρ₁_32 : ∀ k t, ρ₁ k t ≤ 1 / 32
  hρ₁_sin : ∀ k t, ρ₁ k t ≤ Real.sin (α₁ k t) / 8
  hα₁_16 : ∀ k t (s : Bool), |(if s then α₁ k t else -α₁ k t)| ≤ 1 / 16
  hα₁_gb2 : ∀ k t (s : Bool), |(if s then α₁ k t else -α₁ k t)| ≤ gropeShiftBound 2
  hCol_W : ∀ k t w, w ∈ Metric.thickening (2 * ε_col k t) attachingCircle →
    ((P2.T6₂ k).tower.terminalBoundary t.1).chart w ∈ (P2.T6₂ k).W
  hCol_agree : ∀ k t w, w ∈ Metric.thickening (2 * ε_col k t) attachingCircle →
    (P2.T6₂ k).Φ (((P2.T6₂ k).tower.terminalBoundary t.1).chart w) =
      (P2.G7_pos₂ k t).grope.stage.baseMap (complexTwoToEuc4CLE_A8 w)
  hCol_base_clear : ∀ k t w, w ∈ Metric.thickening (2 * ε_col k t) attachingCircle → w.2.im ≠ 0 →
    (P2.T6₂ k).Φ (((P2.T6₂ k).tower.terminalBoundary t.1).chart w) ∉ (P2.T6₂ k).baseCarrier
  hCol_Udual : ∀ k t w, 1 - ε_col k t ≤ ‖w.1‖ → ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 2 * α₁ k t →
    (P2.T6₂ k).Φ (((P2.T6₂ k).tower.terminalBoundary t.1).chart w) ∈
      U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
  hG0_sub_Udual : ∀ k t (h0 : |(0 : ℝ)| ≤ gropeShiftBound 2),
    ((P2.G7_pos₂ k t).grope.subGrope h0 (hρ₁_pos k t) (hρ₁_32 k t)).1.carrier ⊆
      U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
  hGpar_sub_Udual : ∀ k t (s : Bool),
    ((P2.G7_pos₂ k t).grope.subGrope (hα₁_gb2 k t s) (hρ₁_pos k t) (hρ₁_32 k t)).1.carrier ⊆
      U_dual (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)

set_option maxHeartbeats 1600000 in
/-- **Globally Pairwise-Disjoint Dual Rooms (`p1bStep3_uniDual_half2_dualRooms`)**:
Builds `P1BStep3UniDualDualRoomsPkg P2` unconditionally from `P2 : P1BStep3Prop181Step2Data D H5`. -/
theorem p1bStep3_uniDual_half2_dualRooms
    (P2 : P1BStep3Prop181Step2Data D H5) :
    Nonempty (P1BStep3UniDualDualRoomsPkg P2) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let SIdx := P1BStep3UniDualMinusStage3Idx P2
  let PlusIdx := Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}
  let MinusIdx := Σ k, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}
  let K_core := p1bStep3_uniDual_dualCoreCompact P2
  obtain ⟨hKc_cpt, _, hKc_base, hKc_mix, hKc_obs, hKc_neg, hKc_pw⟩ := uniDual_03B1_dualCore_props P2
  have hKc_lf : LocallyFinite K_core := by
    let I (l : OG.κ) := Σ i₁ : (P2.dec₂ l).r₁.Outlet,
      {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}
    have : ∀ l, Finite (I l) := fun l => by
      have : Finite (P2.dec₂ l).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ l).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by norm_num) (by norm_num) (fun l j => K_core ⟨l, j.1, j.2⟩) (fun l j x hx => hKc_mix ⟨l, j.1, j.2⟩ x hx)
  obtain ⟨W₀, hW₀_o, hKc_W₀, hW₀_pw⟩ := p1bStep3_lf_compact_disjoint_open_nbhds K_core hKc_cpt hKc_pw hKc_lf
  -- Choose per-`(+)`-side `ε_col, α₁, ρ₁`:
  have hCol_ex := fun k t => uniDual_03B1_plusTerm_collar_clear P2 k t (hW₀_o _) (hKc_W₀ _)
  let ε_col (k) (t) : ℝ := (hCol_ex k t).choose
  have hε_pos (k) (t) : 0 < ε_col k t := (hCol_ex k t).choose_spec.1
  have hε_4 (k) (t) : ε_col k t ≤ 1 / 4 := (hCol_ex k t).choose_spec.2.1
  have hε_spec (k) (t) := (hCol_ex k t).choose_spec.2.2
  let α₁ (k) (t) : ℝ := min (gropeShiftBound 2 / 2) (ε_col k t / 8)
  have hα₁_pos (k) (t) : 0 < α₁ k t := lt_min (by dsimp [gropeShiftBound]; positivity) (by have := hε_pos k t; positivity)
  have hα₁_gb (k) (t) : α₁ k t ≤ gropeShiftBound 2 / 2 := min_le_left _ _
  have hα₁_col (k) (t) : α₁ k t ≤ ε_col k t / 8 := min_le_right _ _
  have hsin_pos (k) (t) : 0 < Real.sin (α₁ k t) := by
    have hlt : gropeShiftBound 2 / 2 < Real.pi := by
      have := gropeShiftBound_le_200 2; linarith [Real.two_le_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (hα₁_pos k t) (lt_of_le_of_lt (hα₁_gb k t) hlt)
  let ρ₁ (k) (t) : ℝ := min (Real.sin (α₁ k t) / 8) (min (α₁ k t / 6) (1 / 32))
  have hρ₁_pos (k) (t) : 0 < ρ₁ k t :=
    lt_min (by have := hsin_pos k t; positivity) (lt_min (by have := hα₁_pos k t; positivity) (by norm_num))
  have hρ₁_sin (k) (t) : ρ₁ k t ≤ Real.sin (α₁ k t) / 8 := min_le_left _ _
  have hρ₁_sep (k) (t) : 6 * ρ₁ k t ≤ α₁ k t := by
    have h1 : ρ₁ k t ≤ α₁ k t / 6 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hρ₁_32 (k) (t) : ρ₁ k t ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hα0_gb : |(0 : ℝ)| ≤ gropeShiftBound 2 := by rw [abs_zero]; dsimp [gropeShiftBound]; positivity
  have hα₁_gb2 (k) (t) (s : Bool) : |(if s then α₁ k t else -α₁ k t)| ≤ gropeShiftBound 2 := by
    have hp := hα₁_pos k t; have hgb := hα₁_gb k t
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_neg, abs_of_pos hp]; linarith
    · simp only [↓reduceIte, abs_of_pos hp]; linarith
  have hα₁_16 (k) (t) (s : Bool) : |(if s then α₁ k t else -α₁ k t)| ≤ 1 / 16 :=
    ((hα₁_gb2 k t s).trans (gropeShiftBound_le_200 2)).trans (by norm_num)
  -- Compact thin-grope + collar sets `K_G a` for each `(+)`-side `a = ⟨k, t⟩`:
  let K_col (k) (t) : Set M :=
    (P2.T6₂ k).Φ '' (((P2.T6₂ k).tower.terminalBoundary t.1).chart ''
      {w : complexTwoSpace | 1 - ε_col k t ≤ ‖w.1‖ ∧ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 2 * α₁ k t})
  let K_G (k) (t) : Set M :=
    ((P2.G7_pos₂ k t).grope.subGrope hα0_gb (hρ₁_pos k t) (hρ₁_32 k t)).1.carrier ∪
    ((P2.G7_pos₂ k t).grope.subGrope (hα₁_gb2 k t true) (hρ₁_pos k t) (hρ₁_32 k t)).1.carrier ∪
    ((P2.G7_pos₂ k t).grope.subGrope (hα₁_gb2 k t false) (hρ₁_pos k t) (hρ₁_32 k t)).1.carrier ∪
    K_col k t
  have hKcol_sub_thick : ∀ k t (w : complexTwoSpace), 1 - ε_col k t ≤ ‖w.1‖ → ‖w.1‖ ≤ 1 → ‖w.2‖ ≤ 2 * α₁ k t →
      w ∈ Metric.thickening (2 * ε_col k t) attachingCircle := fun k t w hlo hhi hw2 => by
    have hrad1 : ‖(radialDirection w.1).val‖ = 1 := unitSphere.unit _
    refine Metric.mem_thickening_iff.mpr ⟨((radialDirection w.1).val, 0), attachingCircle_iff.mpr ⟨hrad1, rfl⟩, ?_⟩
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_zero_right]
    have hsub : w.1 - (radialDirection w.1).val = (‖w.1‖ - 1) • (radialDirection w.1).val := by
      rw [sub_smul, one_smul, scale_radialDirection w.1]
    rw [hsub, norm_smul, Real.norm_eq_abs, hrad1, mul_one, abs_of_nonpos (by linarith)]
    exact ⟨by linarith [hε_pos k t], by linarith [hα₁_col k t, hε_pos k t]⟩
  have hKcol_sub_G : ∀ k t, K_col k t ⊆ (P2.G7_pos₂ k t).grope.carrier := by
    rintro k t _ ⟨_, ⟨w, ⟨hlo, hhi, hw2⟩, rfl⟩, rfl⟩
    have hth := hKcol_sub_thick k t w hlo hhi hw2
    rw [(hε_spec k t w hth).2.2.1]
    have hu_n : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖ = ‖w.1‖ := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact complexToEuc2CLE_A8_norm w.1
    have hv_n : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖ = ‖w.2‖ := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact complexToEuc2CLE_A8_norm w.2
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1, mem_closedBall_zero_iff.mpr (by rw [hu_n]; exact hhi)⟩,
       ⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2, mem_closedBall_zero_iff.mpr (by
          rw [hv_n]; linarith [hα₁_col k t, hε_4 k t])⟩)
    have hp_pb : p ∈ puncturedDiscBase (P2.G7_pos₂ k t).grope.stage.toThickened.genus
        (P2.G7_pos₂ k t).grope.stage.genus_pos :=
      p1bStep3_p181_norm_ge_half_in_puncturedDiscBase _ (by
        change (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖
        rw [hu_n]; linarith [hε_4 k t])
    have hp_eq : handleToEuc4 p = complexTwoToEuc4CLE_A8 w := by
      dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod _
    have hmem : (P2.G7_pos₂ k t).grope.stage.baseMap (complexTwoToEuc4CLE_A8 w) ∈
        (P2.G7_pos₂ k t).grope.stage.toThickened.thickening :=
      (P2.G7_pos₂ k t).grope.stage.thickening_eq ▸
        Or.inl ⟨handleToEuc4 p, ⟨p, hp_pb, rfl⟩, by rw [hp_eq]⟩
    exact Or.inl (Or.inl (Or.inl hmem))
  have hKcol_sub_W0 : ∀ k t, K_col k t ⊆ W₀ (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t) := by
    rintro k t _ ⟨_, ⟨w, ⟨hlo, hhi, hw2⟩, rfl⟩, rfl⟩
    exact (hε_spec k t w (hKcol_sub_thick k t w hlo hhi hw2)).2.1
  have hKcol_cpt : ∀ k t, IsCompact (K_col k t) := fun k t => by
    let C : Set complexTwoSpace := {w : complexTwoSpace | 1 - ε_col k t ≤ ‖w.1‖ ∧ ‖w.1‖ ≤ 1 ∧ ‖w.2‖ ≤ 2 * α₁ k t}
    have hC_cpt : IsCompact C := by
      have hcl : IsClosed C :=
        (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
          ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
            (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
      have hsub : C ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) (2 * α₁ k t) :=
        fun w hw => ⟨mem_closedBall_zero_iff.mpr hw.2.1, mem_closedBall_zero_iff.mpr hw.2.2⟩
      exact ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset hcl hsub
    have hEq : K_col k t = ((P2.G7_pos₂ k t).grope.stage.baseMap ∘ complexTwoToEuc4CLE_A8) '' C := by
      ext y; constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w, hw, (hε_spec k t w (hKcol_sub_thick k t w hw.1 hw.2.1 hw.2.2)).2.2.1.symm⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨_, ⟨w, hw, rfl⟩, (hε_spec k t w (hKcol_sub_thick k t w hw.1 hw.2.1 hw.2.2)).2.2.1⟩
    rw [hEq]
    refine hC_cpt.image_of_continuousOn (((P2.G7_pos₂ k t).grope.stage.contMDiffOn_baseMap.continuousOn.comp
      complexTwoToEuc4CLE_A8.continuous.continuousOn fun w hw => ?_))
    have hu_n : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖ = ‖w.1‖ := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact complexToEuc2CLE_A8_norm w.1
    have hv_n : ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2‖ = ‖w.2‖ := by
      rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; exact complexToEuc2CLE_A8_norm w.2
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1, mem_closedBall_zero_iff.mpr (by rw [hu_n]; exact hw.2.1)⟩,
       ⟨(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).2, mem_closedBall_zero_iff.mpr (by
          rw [hv_n]; linarith [hα₁_col k t, hε_4 k t, hw.2.2])⟩)
    exact (P2.G7_pos₂ k t).grope.stage.base_subset_dom
      ⟨p, p1bStep3_p181_norm_ge_half_in_puncturedDiscBase _ (by
        change (1 / 2 : ℝ) ≤ ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 w)).1‖
        rw [hu_n]; linarith [hε_4 k t, hw.1]), by dsimp [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  have hSub_sub_G : ∀ k t {α : ℝ} (hα : |α| ≤ gropeShiftBound 2),
      ((P2.G7_pos₂ k t).grope.subGrope hα (hρ₁_pos k t) (hρ₁_32 k t)).1.carrier ⊆ (P2.G7_pos₂ k t).grope.carrier :=
    fun k t {_} hα _ hy => hy.elim
      (fun hb => Or.inl (((P2.G7_pos₂ k t).grope.subGrope hα (hρ₁_pos k t) (hρ₁_32 k t)).2.1 hb))
      (fun hc => Or.inr (((P2.G7_pos₂ k t).grope.subGrope hα (hρ₁_pos k t) (hρ₁_32 k t)).2.2.1 hc))
  have hKG_sub_G : ∀ k t, K_G k t ⊆ (P2.G7_pos₂ k t).grope.carrier := fun k t =>
    union_subset (union_subset (union_subset (hSub_sub_G k t hα0_gb) (hSub_sub_G k t (hα₁_gb2 k t true)))
      (hSub_sub_G k t (hα₁_gb2 k t false))) (hKcol_sub_G k t)
  have hKG_cpt : ∀ k t, IsCompact (K_G k t) := fun k t =>
    ((((SmoothModelGrope4D.isCompact_bodyCarrier _).union (SmoothModelGrope4D.isCompact_capsCarrier _)).union
      ((SmoothModelGrope4D.isCompact_bodyCarrier _).union (SmoothModelGrope4D.isCompact_capsCarrier _))).union
      ((SmoothModelGrope4D.isCompact_bodyCarrier _).union (SmoothModelGrope4D.isCompact_capsCarrier _))).union
      (hKcol_cpt k t)
  have hSub_disj_otherCore : ∀ k t {α : ℝ} (hα : |α| ≤ gropeShiftBound 2) (hα_le : |α| ≤ α₁ k t) (s' : SIdx),
      s' ≠ p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t →
      Disjoint ((P2.G7_pos₂ k t).grope.subGrope hα (hρ₁_pos k t) (hρ₁_32 k t)).1.carrier (K_core s') := by
    intro k t α hα hα_le s' hsne
    rw [Set.disjoint_left]; intro y hyS hyC
    by_cases hkl : k = s'.1
    · rcases s' with ⟨l', i₁', i₂'⟩; dsimp only at hkl hsne ⊢; subst hkl
      by_cases hyb : y ∈ Set.range (P2.G7_pos₂ k t).b.map
      · have hy_sub_b : y ∈ Set.range ((P2.G7_pos₂ k t).b.subDisc ((hα.trans (gropeShiftBound_le_200 2)).trans (by norm_num))
            (hρ₁_pos k t) (hρ₁_32 k t)).map := by
          rcases hyS with hb | hc
          · exact ((P2.G7_pos₂ k t).grope.subGrope hα (hρ₁_pos k t) (hρ₁_32 k t)).2.2.2.2 ▸ ⟨hb, hyb⟩
          · -- `capsCarrier ⊆ openCapsCarrier ∪ bodyCarrier`, and `openCaps` avoids `G2.bodyCarrier ⊇ range b.map`:
            have hopen_b : Disjoint (P2.G7_pos₂ k t).grope.openCapsCarrier (P2.G7_pos₂ k t).grope.bodyCarrier := by
              rw [Set.disjoint_left]; intro z hzO hzB
              rcases hzO with hA | hB
              · rcases mem_iUnion.mp hA with ⟨j₁, hAA | hAB⟩
                · rcases mem_iUnion.mp hAA with ⟨j₂, hz⟩
                  exact Set.disjoint_left.mp ((P2.G7_pos₂ k t).leaf_open_body ⟨j₁, Sum.inl ⟨j₂, Sum.inl ()⟩⟩) hz hzB
                · rcases mem_iUnion.mp hAB with ⟨j₂, hz⟩
                  exact Set.disjoint_left.mp ((P2.G7_pos₂ k t).leaf_open_body ⟨j₁, Sum.inl ⟨j₂, Sum.inr ()⟩⟩) hz hzB
              · rcases mem_iUnion.mp hB with ⟨j₁, hBA | hBB⟩
                · rcases mem_iUnion.mp hBA with ⟨j₂, hz⟩
                  exact Set.disjoint_left.mp ((P2.G7_pos₂ k t).leaf_open_body ⟨j₁, Sum.inr ⟨j₂, Sum.inl ()⟩⟩) hz hzB
                · rcases mem_iUnion.mp hBB with ⟨j₂, hz⟩
                  exact Set.disjoint_left.mp ((P2.G7_pos₂ k t).leaf_open_body ⟨j₁, Sum.inr ⟨j₂, Sum.inr ()⟩⟩) hz hzB
            have hsub_bc : ∀ {h : ℕ} {b' : FramedDiskBoundary M OG.obstacleWExt} (G : SmoothModelGrope4D b' h),
                G.capsCarrier ⊆ G.openCapsCarrier ∪ G.bodyCarrier := by
              intro h; induction h with
              | zero =>
                  rintro _ C _ ⟨p, rfl⟩
                  by_cases hp : (p.1 : Euc2) ∈ OpenD2
                  · exact Or.inl ⟨p, hp, rfl⟩
                  · have hp1 : ‖(p.1 : Euc2)‖ = 1 :=
                      le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
                        (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using hp))
                    exact Or.inr ⟨⟨p, mem_sphere_zero_iff_norm.mpr hp1⟩, (C.disc.agrees_boundary _).symm⟩
              | succ h ih =>
                  intro _ G z hz
                  rcases hz with hA | hB
                  · rcases mem_iUnion.mp hA with ⟨j, hz⟩
                    rcases ih (G.childA j) hz with ho | hb
                    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨j, ho⟩))
                    · exact Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, hb⟩)))
                  · rcases mem_iUnion.mp hB with ⟨j, hz⟩
                    rcases ih (G.childB j) hz with ho | hb
                    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j, ho⟩))
                    · exact Or.inr (Or.inr (mem_iUnion.mpr ⟨j, hb⟩))
            rcases hsub_bc _ hc with ho | hb
            · exact (Set.disjoint_left.mp hopen_b
                (((P2.G7_pos₂ k t).grope.subGrope hα (hρ₁_pos k t) (hρ₁_32 k t)).2.2.2.1 ho)
                (SmoothModelGrope4D.bdry_subset_bodyCarrier _ hyb)).elim
            · exact ((P2.G7_pos₂ k t).grope.subGrope hα (hρ₁_pos k t) (hρ₁_32 k t)).2.2.2.2 ▸ ⟨hb, hyb⟩
        rcases hy_sub_b with ⟨q, rfl⟩
        let q' := subDiscAttachingCoord ((hα.trans (gropeShiftBound_le_200 2)).trans (by norm_num))
          (hρ₁_pos k t) (hρ₁_32 k t) q
        let w : complexTwoSpace := complexTwoToEuc4CLE_A8.symm (handleToEuc4 q'.1)
        have hw1 : ‖w.1‖ = 1 := by
          have := complexToEuc2CLE_A8_norm w.1
          have h4 := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).1‖) (complexTwoToEuc4CLE_A8.apply_symm_apply (handleToEuc4 q'.1))
          rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4] at h4
          have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
          simp [w, handleToEuc4, q', subDiscAttachingCoord, hq1]
        have hw2 : ‖w.2‖ ≤ 2 * α₁ k t := by
          have h4 := congrArg (fun z : Euc4 => ‖(euc4ToEuc2Prod z).2‖) (complexTwoToEuc4CLE_A8.apply_symm_apply (handleToEuc4 q'.1))
          rw [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm] at h4
          have hq2 : ‖(q'.1.2 : Euc2)‖ ≤ 2 * α₁ k t := by
            have hsq : ‖(q'.1.2 : Euc2)‖ ^ 2 = (ρ₁ k t * (q.1.2 : Euc2) 0) ^ 2 + (Real.sin α + ρ₁ k t * (q.1.2 : Euc2) 1) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              simp [q', subDiscAttachingCoord, Real.norm_eq_abs, sq_abs, mul_pow]
            have hv0 : |(q.1.2 : Euc2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
            have hv1 : |(q.1.2 : Euc2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
            have hsin_le : |Real.sin α| ≤ α₁ k t := Real.abs_sin_le_abs.trans hα_le
            have ha0 : |ρ₁ k t * (q.1.2 : Euc2) 0| ≤ ρ₁ k t := by rw [abs_mul, abs_of_pos (hρ₁_pos k t)]; nlinarith [hρ₁_pos k t]
            have ha1 : |Real.sin α + ρ₁ k t * (q.1.2 : Euc2) 1| ≤ α₁ k t + ρ₁ k t := by
              have h' : |ρ₁ k t * (q.1.2 : Euc2) 1| ≤ ρ₁ k t := by rw [abs_mul, abs_of_pos (hρ₁_pos k t)]; nlinarith [hρ₁_pos k t]
              linarith [abs_add_le (Real.sin α) (ρ₁ k t * (q.1.2 : Euc2) 1)]
            have hbound : (ρ₁ k t * (q.1.2 : Euc2) 0) ^ 2 + (Real.sin α + ρ₁ k t * (q.1.2 : Euc2) 1) ^ 2 ≤ (2 * α₁ k t) ^ 2 := by
              rw [← sq_abs (ρ₁ k t * _), ← sq_abs (Real.sin α + _)]
              nlinarith [ha0, ha1, hρ₁_sep k t, hρ₁_pos k t, hα₁_pos k t, abs_nonneg (ρ₁ k t * (q.1.2 : Euc2) 0),
                abs_nonneg (Real.sin α + ρ₁ k t * (q.1.2 : Euc2) 1)]
            nlinarith [norm_nonneg (q'.1.2 : Euc2), hα₁_pos k t, hsq, hbound]
          simpa [w, handleToEuc4] using h4.trans_le hq2
        have hth := hKcol_sub_thick k t w (by rw [hw1]; linarith [hε_pos k t]) hw1.le hw2
        have hEq_b : ((P2.G7_pos₂ k t).b.subDisc ((hα.trans (gropeShiftBound_le_200 2)).trans (by norm_num))
            (hρ₁_pos k t) (hρ₁_32 k t)).map q = (P2.T6₂ k).Φ (((P2.T6₂ k).tower.terminalBoundary t.1).chart w) := by
          rw [(hε_spec k t w hth).2.2.1, complexTwoToEuc4CLE_A8.apply_symm_apply]
          exact ((P2.G7_pos₂ k t).grope.stage.agrees_b q').symm
        exact Set.disjoint_left.mp (hW₀_pw hsne) (hKc_W₀ ⟨k, i₁', i₂'⟩ hyC) (hEq_b ▸ (hε_spec k t w hth).2.1)
      · exact Set.disjoint_left.mp (P2.G7_pos_open_own k t) ⟨hSub_sub_G k t hα hyS, hyb⟩ (hKc_base ⟨k, i₁', i₂'⟩ hyC)
    · exact Set.disjoint_left.mp (P2.G7_pos_foreign_base k t s'.1 hkl) (hSub_sub_G k t hα hyS) (hKc_base s' hyC)
  -- Grouped compact sets `K_grp s := K_core s ∪ ⋃_{s(a) = s} K_G a`:
  let K_grp (s : SIdx) : Set M :=
    K_core s ∪ ⋃ (t : {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = true})
      (_ : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 s.1 t = s), K_G s.1 t
  have hKgrp_cpt : ∀ s, IsCompact (K_grp s) := fun s => by
    have : Finite {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = true} := inferInstance
    refine (hKc_cpt s).union (isCompact_iUnion fun t => ?_)
    by_cases h : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 s.1 t = s
    · simpa [h] using hKG_cpt s.1 t
    · simp [h]
  have hKgrp_pw : Pairwise fun s₁ s₂ : SIdx => Disjoint (K_grp s₁) (K_grp s₂) := by
    intro s₁ s₂ hne
    have hKG_disj_Kc : ∀ (s : SIdx) (t : {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = true})
        (hs : p1bStep3_uniDual_plusTerm_to_minusStage3 P2 s.1 t = s) (s' : SIdx), s' ≠ s →
        Disjoint (K_G s.1 t) (K_core s') := fun s t hs s' hne' => by
      have hne'' : s' ≠ p1bStep3_uniDual_plusTerm_to_minusStage3 P2 s.1 t := hs.symm ▸ hne'
      refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
      · exact hSub_disj_otherCore s.1 t hα0_gb (by rw [abs_zero]; exact (hα₁_pos s.1 t).le) s' hne''
      · exact hSub_disj_otherCore s.1 t (hα₁_gb2 s.1 t true) (by simp [abs_of_pos (hα₁_pos s.1 t)]) s' hne''
      · exact hSub_disj_otherCore s.1 t (hα₁_gb2 s.1 t false) (by simp [abs_of_pos (hα₁_pos s.1 t)]) s' hne''
      · exact (hW₀_pw hne''.symm).mono (hKcol_sub_W0 s.1 t) (hKc_W₀ s')
    refine Disjoint.union_left (Disjoint.union_right (hKc_pw hne) ?_) (Disjoint.union_right ?_ ?_)
    · exact disjoint_iUnion₂_right.mpr fun t₂ ht₂ => (hKG_disj_Kc s₂ t₂ ht₂ s₁ hne).symm
    · exact disjoint_iUnion₂_left.mpr fun t₁ ht₁ => hKG_disj_Kc s₁ t₁ ht₁ s₂ hne.symm
    · refine disjoint_iUnion₂_left.mpr fun t₁ ht₁ => disjoint_iUnion₂_right.mpr fun t₂ ht₂ => ?_
      refine Disjoint.mono (hKG_sub_G s₁.1 t₁) (hKG_sub_G s₂.1 t₂) ?_
      by_cases hl : s₁.1 = s₂.1
      · rcases s₁ with ⟨l₁, i₁, i₂⟩; rcases s₂ with ⟨l₂, j₁, j₂⟩; dsimp only at hl; subst hl
        exact P2.G7_pos_pw_same l₁ fun hEq => hne (by rw [← ht₁, ← ht₂, hEq])
      · exact P2.G7_pos_pw_cross s₁.1 s₂.1 hl t₁ t₂
  have hKgrp_mix : ∀ s x, x ∈ K_grp s →
      P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ s.1).collar.collarMap p1bStep3_t6_anchorCollarPt) := by
    intro s x hx
    rcases hx with hC | hG
    · exact hKc_mix s x hC
    · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
      exact P2.G7_pos_mixed s.1 t x (hKG_sub_G s.1 t ht)
  have hKgrp_lf : LocallyFinite K_grp := by
    let I (l : OG.κ) := Σ i₁ : (P2.dec₂ l).r₁.Outlet,
      {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}
    have : ∀ l, Finite (I l) := fun l => by
      have : Finite (P2.dec₂ l).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ l).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by norm_num) (by norm_num) (fun l j => K_grp ⟨l, j.1, j.2⟩) (fun l j x hx => hKgrp_mix ⟨l, j.1, j.2⟩ x hx)
  obtain ⟨U₀, hU₀_o, hKgrp_U₀, hU₀_pw⟩ := p1bStep3_lf_compact_disjoint_open_nbhds K_grp hKgrp_cpt hKgrp_pw hKgrp_lf
  -- Intersect `U₀ s` with open `B_{3, 10}(s.1) \ (obs ∪ foreign_base ∪ ⋃ G7_neg)`:
  have hNeg_cl : IsClosed (⋃ a : MinusIdx, Set.range (P2.G7_neg a.1 a.2).disc.disc.core) :=
    (p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by norm_num) (by norm_num)
      (fun k t => Set.range (P2.G7_neg k t).disc.disc.core) P2.G7_neg_mixed).isClosed_iUnion
      fun a => (isCompact_range (P2.G7_neg a.1 a.2).disc.disc.core.continuous).isClosed
  have hFor_cl (l : OG.κ) : IsClosed (⋃ m : {m : OG.κ // m ≠ l}, (P2.T6₂ m.1).baseCarrier) :=
    ((p1bStep3_t6_baseCarrier_locallyFinite P2.T6₂).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (P2.T6₂ m.1).isCompact_baseCarrier.isClosed
  let B310 (l : OG.κ) : Set M :=
    {x : M | P1BStep3MixedChain r ε 3 10 x ((P2.T6₂ l).collar.collarMap p1bStep3_t6_anchorCollarPt)}
  let U_dual (s : SIdx) : Set M :=
    U₀ s ∩ B310 s.1 ∩
      (OG.obstacleWExt ∪ (⋃ m : {m : OG.κ // m ≠ s.1}, (P2.T6₂ m.1).baseCarrier) ∪
        (⋃ a : MinusIdx, Set.range (P2.G7_neg a.1 a.2).disc.disc.core))ᶜ
  have hKgrp_sub_U : ∀ s, K_grp s ⊆ U_dual s := fun s x hx => by
    refine ⟨⟨hKgrp_U₀ s hx, hKgrp_mix s x hx⟩, ?_⟩
    rintro ((hObs | hFor) | hNeg)
    · rcases hx with hC | hG
      · exact Set.disjoint_left.mp (hKc_obs s) hC hObs
      · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
        exact Set.disjoint_left.mp (P2.G7_pos₂ s.1 t).obs_clear (hKG_sub_G s.1 t ht) hObs
    · rcases mem_iUnion.mp hFor with ⟨⟨m, hm⟩, hxm⟩
      rcases hx with hC | hG
      · exact Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ hm.symm) (hKc_base s hC) hxm
      · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
        exact Set.disjoint_left.mp (P2.G7_pos_foreign_base s.1 t m hm.symm) (hKG_sub_G s.1 t ht) hxm
    · rcases mem_iUnion.mp hNeg with ⟨a, hxa⟩
      rcases hx with hC | hG
      · exact Set.disjoint_left.mp (hKc_neg s a.1 a.2) hC hxa
      · rcases mem_iUnion₂.mp hG with ⟨t, _, ht⟩
        exact Set.disjoint_left.mp (P2.G7_neg_disj_G7_pos a.1 a.2 s.1 t) hxa (hKG_sub_G s.1 t ht)
  exact ⟨{
    U_dual := U_dual
    U_dual_open := fun s =>
      ((hU₀_o s).inter (p1bStep3_mixedChain_isOpen_left P.continuous_r (Or.inl (by norm_num)) _)).inter
        ((OG.isClosed_obstacleWExt.union (hFor_cl s.1)).union hNeg_cl).isOpen_compl
    U_dual_core := fun s => subset_union_left.trans (hKgrp_sub_U s)
    U_dual_obs := fun s => Set.disjoint_left.mpr fun _ hx hO => hx.2 (Or.inl (Or.inl hO))
    U_dual_foreign_base := fun s m hsm =>
      Set.disjoint_left.mpr fun _ hx hB => hx.2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hsm.symm⟩, hB⟩)))
    U_dual_neg := fun s m u =>
      Set.disjoint_left.mpr fun _ hx hN => hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨m, u⟩, hN⟩))
    U_dual_pw := fun s₁ s₂ hne => (hU₀_pw hne).mono (inter_subset_left.trans inter_subset_left)
      (inter_subset_left.trans inter_subset_left)
    U_dual_mixed := fun s x hx => hx.1.2
    ε_col := ε_col, α₁ := α₁, ρ₁ := ρ₁
    hε_pos := hε_pos, hε_4 := hε_4, hα₁_pos := hα₁_pos, hα₁_gb := hα₁_gb, hα₁_col := hα₁_col
    hρ₁_pos := hρ₁_pos, hρ₁_sep := hρ₁_sep, hρ₁_32 := hρ₁_32, hρ₁_sin := hρ₁_sin
    hα₁_16 := hα₁_16, hα₁_gb2 := hα₁_gb2
    hCol_W := fun k t w hw => (hε_spec k t w hw).1
    hCol_agree := fun k t w hw => (hε_spec k t w hw).2.2.1
    hCol_base_clear := fun k t w hw => (hε_spec k t w hw).2.2.2
    hCol_Udual := fun k t w hlo hhi hw2 =>
      hKgrp_sub_U _ (Or.inr (mem_iUnion₂.mpr ⟨t, rfl, Or.inr ⟨_, ⟨w, ⟨hlo, hhi, hw2⟩, rfl⟩, rfl⟩⟩))
    hG0_sub_Udual := fun k t h0 y hy =>
      hKgrp_sub_U _ (Or.inr (mem_iUnion₂.mpr ⟨t, rfl, Or.inl (Or.inl (Or.inl hy))⟩))
    hGpar_sub_Udual := fun k t s y hy => by
      cases s
      · exact hKgrp_sub_U _ (Or.inr (mem_iUnion₂.mpr ⟨t, rfl, Or.inl (Or.inr hy)⟩))
      · exact hKgrp_sub_U _ (Or.inr (mem_iUnion₂.mpr ⟨t, rfl, Or.inl (Or.inl (Or.inr hy))⟩))
  }⟩

end DualCoreRooms

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_half2_dualRooms
