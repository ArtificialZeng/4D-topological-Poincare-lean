import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_02_GraftAndRetag4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1_Stage2ThinAndPolarCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Rich Piece 1: simultaneous Stage-2 normal thinning

Protect all Stage-2 handle torus cores, not merely the torus of the
sphere's own branch, and retain all the grafted-chart localization.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private uniDual_03B1_dualCore_pre_sub_h1_int from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D

section ThinRaw

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-- The core of a single handle torus on the original Stage-2 surface,
with the wider seam disk removed. -/
def cdxS1_stage2TorusCore (k : OG.κ) (i : (S0.dec k).r₁.Outlet)
    (o : ((S0.dec k).r₂ i).Outlet) : Set M :=
  (C1.T6 k).Φ '' (((S0.dec k).r₂ i).surface.chart ''
    (((S0.dec k).r₂ i).surface.sites.torusInclusion o.1.1.1 ''
      (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ))

private lemma cdxS1_torusCore_sub_punctured :
    (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ ⊆ puncturedTorus :=
  compl_subset_compl.mpr (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3)))

theorem cdxS1_stage2TorusCore_sub_surface (k : OG.κ)
    (i : (S0.dec k).r₁.Outlet) (o : ((S0.dec k).r₂ i).Outlet) :
    cdxS1_stage2TorusCore k i o ⊆ (C1.T6 k).Φ '' ((S0.dec k).r₂ i).surface.image := by
  apply image_mono
  rintro _ ⟨⟨s,w⟩, ⟨⟨t,ht,rfl⟩,hw⟩,rfl⟩
  have hw0 : w = 0 := hw
  subst w
  exact ⟨_, ((S0.dec k).r₂ i).surface.sites.torus_mem_surface o.1.1.2 t
    (cdxS1_torusCore_sub_punctured ht), rfl⟩

theorem cdxS1_stage2TorusCore_sub_base (k : OG.κ)
    (i : (S0.dec k).r₁.Outlet) (o : ((S0.dec k).r₂ i).Outlet) :
    cdxS1_stage2TorusCore k i o ⊆ (C1.T6 k).baseCarrier := by
  refine (cdxS1_stage2TorusCore_sub_surface k i o).trans ?_
  rintro _ ⟨x,hx,rfl⟩
  refine Or.inl ⟨x,Or.inl ?_,rfl⟩
  rw [(S0.dec k).eq₁]
  exact Tower.child_subset _ i ((S0.dec k).eq₂ i ▸ ((S0.dec k).r₂ i).body.trans (Tower.stage _) hx)

theorem cdxS1_stage2TorusCore_disj_other_surface (k : OG.κ)
    (i j : (S0.dec k).r₁.Outlet) (hne : i ≠ j)
    (o : ((S0.dec k).r₂ i).Outlet) :
    Disjoint (cdxS1_stage2TorusCore k i o)
      ((C1.T6 k).Φ '' ((S0.dec k).r₂ j).surface.image) := by
  let T6 := C1.T6 k
  let dec := S0.dec k
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hsub_int : ((dec.r₂ i).surface.chart ''
      (((dec.r₂ i).surface.sites.torusInclusion o.1.1.1 '' puncturedTorus) ×ˢ
        ({(0 : ℂ)} : Set ℂ))) ⊆ (dec.h₁ i).interiorSupport :=
    subset_union_right.trans (uniDual_03B1_dualCore_pre_sub_h1_int T6 dec i o)
  have hsub_W (q : dec.r₁.Outlet) : (dec.h₁ q).support ⊆ T6.W :=
    (dec.eq₁.symm ▸ Tower.child_subset dec.h₁ q).trans (subset_union_left.trans T6.base_sub)
  have hsj : (dec.r₂ j).surface.image ⊆ (dec.h₁ j).support := by
    rw [dec.eq₂ j]
    exact (dec.r₂ j).body.trans (Tower.stage _)
  rw [disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,hEq⟩
  have hxi : x ∈ (dec.h₁ i).interiorSupport :=
    hsub_int (image_mono (prod_mono_left (image_mono cdxS1_torusCore_sub_punctured)) hx)
  have hxy := T6.injective (hsub_W j (hsj hy)) (hsub_W i hxi.1) hEq
  exact disjoint_left.mp (ha₁.sibling_interior_disjoint hne) hxi (hxy ▸ hsj hy)

/-- Any Stage-2 dual sphere on a different branch already misses this
torus core. This uses the base-relative localization of the meridian and
patch, not an assumption that the full sphere family is mutually disjoint. -/
theorem cdxS1_stage2Sphere_disj_other_torus (k : OG.κ)
    (i j : (S0.dec k).r₁.Outlet) (hne : i ≠ j) (o : ((S0.dec k).r₂ j).Outlet)
    (S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i) :
    Disjoint S.closedCarrier (cdxS1_stage2TorusCore k j o) := by
  have hb := cdxS1_stage2TorusCore_sub_base k j o
  have hr := cdxS1_stage2TorusCore_disj_other_surface k j i hne.symm o
  have hK : cdxS1_stage2TorusCore k j o ⊆
      (C1.T6 k).baseCarrier \ (C1.T6 k).Φ '' ((S0.dec k).r₂ i).surface.image :=
    fun _ hx => ⟨hb hx, disjoint_left.mp hr hx⟩
  have hF : Disjoint (range S.F_patch.framing) (cdxS1_stage2TorusCore k j o) :=
    S.F_disj_other_base.mono_right hK
  have hM : Disjoint (range S.M0.disc.framing) (cdxS1_stage2TorusCore k j o) := by
    rw [disjoint_left]; rintro _ ⟨p,rfl⟩ hp
    obtain ⟨u,_,hu⟩ := S.M_base_loc p (hb hp)
    exact disjoint_left.mp hF (S.F_patch.range_core_subset ⟨u,hu⟩) hp
  exact (((S.Δ_clV_disj_base.mono_left subset_union_left).mono_right hb).union_left hM |>.union_left
    ((S.Δ_clV_disj_base.mono_left subset_union_right).mono_right hb)).union_left hF

/-- Global normal-thinned family for the (B) fields of rich Piece 1,
with explicit clearance from every original Stage-2 handle torus core. -/
theorem cdxS1_rich_thin_raw_family
    (P0 : P1BStep3Prop181Step0Data C1 S0)
    (B : ∀ k, CdxS1GraftedBase P0 k) :
    ∃ S_raw_thin : ∀ k (i : (S0.dec k).r₁.Outlet),
        P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i,
      (∀ k i, (S_raw_thin k i).closedCarrier ⊆ (P0.S_raw k i).closedCarrier) ∧
      (∀ k i, (S_raw_thin k i).mvfClosedCarrier ⊆ (P0.S_raw k i).mvfClosedCarrier) ∧
      (∀ k i, range (S_raw_thin k i).F_patch.framing ∪ range (S_raw_thin k i).M0.disc.framing ∪
        closure (S_raw_thin k i).V_seam ⊆ (B k).T6.Φ '' (B k).T6.W) ∧
      (∀ k i (l : OG.κ) (j : (S0.dec l).r₁.Outlet) (o : ((S0.dec l).r₂ j).Outlet),
        Disjoint (S_raw_thin k i).closedCarrier (cdxS1_stage2TorusCore (S0 := S0) l j o)) := by
  classical
  have hlocal : ∀ k (i : (S0.dec k).r₁.Outlet),
      ∃ S : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i,
        S.closedCarrier ⊆ (P0.S_raw k i).closedCarrier ∧
        S.mvfClosedCarrier ⊆ (P0.S_raw k i).mvfClosedCarrier ∧
        (∀ o : ((S0.dec k).r₂ i).Outlet, Disjoint S.closedCarrier (cdxS1_stage2TorusCore k i o)) := by
    intro k i
    obtain ⟨S,hS,hM,hTor,_⟩ := p1bStep3_uniEng_stage2DualSphere_avoid_r2Tori (P0.S_raw k i)
    refine ⟨S,hS,hM,fun o => hTor.mono_right ?_⟩
    exact subset_iUnion₂_of_subset o.1.1.1 o.1.1.2 Subset.rfl
  choose S hCar hMvf hTor using hlocal
  refine ⟨S,hCar,hMvf,?_,?_⟩
  · intro k i x hx
    apply (B k).hSR_in_W i
    have hx' : x ∈ (S k i).mvfClosedCarrier := by
      rcases hx with (hF | hM) | hV
      · exact Or.inr hF
      · exact Or.inl (Or.inl hM)
      · exact Or.inl (Or.inr hV)
    rcases hMvf k i hx' with (hM | hV) | hF
    · exact Or.inl (Or.inr hM)
    · exact Or.inr hV
    · exact Or.inl (Or.inl hF)
  · intro k i l j o
    by_cases hkl : k = l
    · subst l
      by_cases hij : i = j
      · subst j
        exact hTor k i o
      · exact cdxS1_stage2Sphere_disj_other_torus k i j hij o (S k i)
    · exact (P0.S_raw_foreign_base k i l hkl).mono (hCar k i)
        (cdxS1_stage2TorusCore_sub_base l j o)

end ThinRaw

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_stage2TorusCore_sub_surface
#print axioms Poincare4DModern.Core.cdxS1_stage2TorusCore_sub_base
#print axioms Poincare4DModern.Core.cdxS1_stage2TorusCore_disj_other_surface
#print axioms Poincare4DModern.Core.cdxS1_stage2Sphere_disj_other_torus
#print axioms Poincare4DModern.Core.cdxS1_rich_thin_raw_family
