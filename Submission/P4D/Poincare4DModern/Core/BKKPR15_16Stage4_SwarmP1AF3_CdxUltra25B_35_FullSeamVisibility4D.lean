import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A strict inner disk cannot move between disconnected interior pockets
by using the prescribed seam. Its whole interior lies in a single
connected component whose closure contains EVERY seam point. This
strengthens the anchor-component region, and gives an exact further
cluster decomposition with a simple nonexistence certificate. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Sub24OutwardCaps Qv hLift}
  (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)

local notation "I" => SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
local notation "b" => extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq)
local notation "C₀" => extra05E_sub25_initCap sep

/-- Only those interior components from which the full prescribed seam
is visible in the closure can support a continuous filling. -/
def cdxUltra25B_fullSeamVisibleRegion (x : I) : Set M :=
  cdxUltra25B_seamInnerRegion sep x ∩
    {q | cdxUltra25B_halfSeam sep x ⊆
      closure (connectedComponentIn (cdxUltra25B_innerAllowed sep x) q)}

/-- A single strict interior component contains the entire strict
inner image and its closure contains the whole prescribed seam. -/
theorem cdxUltra25B_candidate_full_seam_visibility
    (C : ∀ x : I, SmoothCap4D (b x))
    (hCol : ∀ x (p : StandardHandle), x.2.1.isRight = true →
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ → (C x).disc.framing p = (C₀ x).disc.framing p)
    (hSmall : ∀ x, x.2.1.isRight = true →
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (C x).disc.framing))
    (hOpen : ∀ x (u : ClosedD2), x.2.1.isRight = true →
      ‖(u : Euc2)‖ < 1/2 → (C x).disc.core u ∉ extra05E_sub25_Zopen Qv S1)
    (hCore : ∀ x (u : ClosedD2), x.2.1.isRight = true →
      ‖(u : Euc2)‖ < 1/2 → (C x).disc.core u ∉ extra05E_sub25_Zcore sep x)
    (hIO : ∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc2)‖ < 1/2 → (1 / 2 : ℝ) ≤ ‖(v : Euc2)‖ →
      (C x).disc.core u ≠ (C₀ y).disc.core v)
    (x : I) (hx : x.2.1.isRight = true) (u : ClosedD2) (hu : ‖(u : Euc2)‖ < 1/2) :
    (C x).disc.core u ∈ cdxUltra25B_fullSeamVisibleRegion sep x ∧
    (C x).disc.core '' {v : ClosedD2 | ‖(v : Euc2)‖ < 1/2} ⊆
      connectedComponentIn (cdxUltra25B_innerAllowed sep x) ((C x).disc.core u) := by
  have hOld (v : ClosedD2) (hv : ‖(v : Euc2)‖ < 1/2) :
      (C x).disc.core v ∈ cdxUltra25B_seamInnerRegion sep x :=
    cdxUltra25B_candidate_inner_mem_seamRegion sep C hCol hSmall hOpen hCore hIO x hx v hv
  let g := discCoreMap4D (C x).disc
  let U := Metric.ball (0 : Euc2) (1/2)
  let A := cdxUltra25B_innerAllowed sep x
  let p := (C x).disc.core u
  have hg : Continuous g := (swarmW03_contMDiff_discCoreMap4D _).continuous
  have hConn : IsPreconnected (g '' U) :=
    (convex_ball _ _).isPreconnected.image g hg.continuousOn
  have hSub : g '' U ⊆ A := by
    rintro _ ⟨z,hz,rfl⟩
    have hzn : ‖z‖ < 1/2 := mem_ball_zero_iff.mp hz
    let w : ClosedD2 := ⟨z,mem_closedBall_zero_iff.mpr (hzn.le.trans (by norm_num))⟩
    rw [show g z = (C x).disc.core w from discCoreMap4D_eq_core _ w]
    exact (hOld w hzn).1
  have hp : p ∈ g '' U := ⟨u.1,mem_ball_zero_iff.mpr hu,discCoreMap4D_eq_core _ u⟩
  have hComp : g '' U ⊆ connectedComponentIn A p := hConn.subset_connectedComponentIn hp hSub
  have hVis : cdxUltra25B_halfSeam sep x ⊆ closure (connectedComponentIn A p) := by
    rintro _ ⟨v,hv,rfl⟩
    have hv' : v.1 ∈ closure U := by
      rw [show U = Metric.ball (0 : Euc2) (1/2) from rfl,closure_ball _ (by norm_num)]
      exact mem_closedBall_zero_iff.mpr hv.le
    have he : g v.1 = (C₀ x).disc.core v :=
      (discCoreMap4D_eq_core _ v).trans (hCol x (v,⟨0,mem_closedBall_self zero_le_one⟩) hx hv.ge)
    rw [← he]
    exact closure_mono hComp (image_closure_subset_closure_image hg ⟨v.1,hv',rfl⟩)
  exact ⟨⟨hOld u hu,hVis⟩,fun _ ⟨v,hv,he⟩ => hComp
    ⟨v.1,mem_ball_zero_iff.mpr hv,(discCoreMap4D_eq_core _ v).trans he⟩⟩

/-- A branch whose rigid seam sees no connected allowed interior
component cannot have a relative repair, even before embeddedness is
requested. -/
theorem cdxUltra25B_no_candidate_of_invisible_seam
    (x : I) (hx : x.2.1.isRight = true)
    (hNo : ∀ q ∈ cdxUltra25B_innerAllowed sep x,
      ¬ cdxUltra25B_halfSeam sep x ⊆
        closure (connectedComponentIn (cdxUltra25B_innerAllowed sep x) q)) :
    ¬ CdxUltra25BInnerCandidateGeom sep := by
  rintro ⟨C,hCol,hSmall,hOpen,hCore,_,hIO⟩
  let u : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hu : ‖(u : Euc2)‖ < (1/2 : ℝ) := by simp [u]
  have h := (cdxUltra25B_candidate_full_seam_visibility sep C hCol hSmall hOpen hCore hIO x hx u hu).1
  exact hNo ((C x).disc.core u) h.1.1 h.2

/-- These smaller regions retain local finiteness, since they only
remove subsets of the previous overlap regions. -/
theorem cdxUltra25B_fullSeamVisibleRegion_lf :
    LocallyFinite (cdxUltra25B_fullSeamVisibleRegion sep) :=
  (cdxUltra25B_seamInnerRegion_lf sep).subset fun _ _ hp => hp.1

/-- The four conditions in a new cluster are the same as before, but
the core is confined to the full-seam visibility region. -/
def CdxUltra25BVisibleCluster (J : Type) (π : I → J) (j : J) : Prop :=
  ∃ C : ∀ x : I, SmoothCap4D (b x),
    (∀ x (p : StandardHandle), x.2.1.isRight = true → π x = j →
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ → (C x).disc.framing p = (C₀ x).disc.framing p) ∧
    (∀ x, x.2.1.isRight = true → π x = j →
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (C x).disc.framing)) ∧
    (∀ x (u : ClosedD2), x.2.1.isRight = true → π x = j →
      ‖(u : Euc2)‖ < 1/2 → (C x).disc.core u ∈ cdxUltra25B_fullSeamVisibleRegion sep x) ∧
    (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      π x = j → π y = j → ‖(u : Euc2)‖ < 1/2 → ‖(v : Euc2)‖ < 1/2 →
      (C x).disc.core u = (C y).disc.core v → (x,u) = (y,v))

theorem cdxUltra25B_visible_clusters_iff
    {J : Type} (π : I → J)
    (hSplit : ∀ x y : I, x.2.1.isRight = true → y.2.1.isRight = true →
      π x ≠ π y → Disjoint (cdxUltra25B_fullSeamVisibleRegion sep x)
        (cdxUltra25B_fullSeamVisibleRegion sep y)) :
    CdxUltra25BInnerCandidateGeom sep ↔ ∀ j, CdxUltra25BVisibleCluster sep J π j := by
  classical
  constructor
  · rintro ⟨C,hCol,hSmall,hOpen,hCore,hII,hIO⟩ j
    exact ⟨C,fun x p hx _ hp => hCol x p hx hp,fun x hx _ => hSmall x hx,
      fun x u hx _ hu => (cdxUltra25B_candidate_full_seam_visibility sep
        C hCol hSmall hOpen hCore hIO x hx u hu).1,
      fun x y u v hx hy _ _ hu hv he => hII x y u v hx hy hu hv he⟩
  · intro H
    choose C hCol hSmall hReg hII using H
    let D (x : I) : SmoothCap4D (b x) := C (π x) x
    have hLoc (x : I) (u : ClosedD2) (hx : x.2.1.isRight = true)
        (hu : ‖(u : Euc2)‖ < 1/2) :
        (D x).disc.core u ∈ cdxUltra25B_fullSeamVisibleRegion sep x :=
      hReg (π x) x u hx rfl hu
    refine ⟨D,fun x p hx hp => hCol (π x) x p hx rfl hp,
      fun x hx => hSmall (π x) x hx rfl,
      fun x u hx hu => (hLoc x u hx hu).1.1.1.1.1.2,
      fun x u hx hu => (hLoc x u hx hu).1.1.1.1.2,?_,?_⟩
    · intro x y u v hx hy hu hv he
      by_cases e : π x = π y
      · apply hII (π x) x y u v hx hy rfl e.symm hu hv
        simpa only [D,e] using he
      · exact (Set.disjoint_left.mp (hSplit x y hx hy e) (hLoc x u hx hu)
          (he.symm ▸ hLoc y v hy hv)).elim
    · intro x y u v hx hy hu hv he
      exact (hLoc x u hx hu).1.1.1.2
        (mem_iUnion.mpr ⟨⟨y,hy⟩,v,hv,he.symm⟩)

def CdxUltra25BVisibleOverlap (x y : I) : Prop :=
  x.2.1.isRight = true ∧ y.2.1.isRight = true ∧
    (cdxUltra25B_fullSeamVisibleRegion sep x ∩ cdxUltra25B_fullSeamVisibleRegion sep y).Nonempty

abbrev CdxUltra25BVisibleComponent := Quot (CdxUltra25BVisibleOverlap sep)
def cdxUltra25B_visibleComponent (x : I) : CdxUltra25BVisibleComponent sep := Quot.mk _ x

/-- Exact component-wise remaining geometry after discarding every
strict interior component whose closure misses even one seam point. -/
theorem cdxUltra25B_visibleOverlap_components_iff :
    CdxUltra25BInnerCandidateGeom sep ↔
      ∀ j : CdxUltra25BVisibleComponent sep,
        CdxUltra25BVisibleCluster sep (CdxUltra25BVisibleComponent sep)
          (cdxUltra25B_visibleComponent sep) j := by
  apply cdxUltra25B_visible_clusters_iff sep (cdxUltra25B_visibleComponent sep)
  intro x y hx hy hne
  exact Set.disjoint_left.mpr fun p hpx hpy =>
    hne (Quot.sound (show CdxUltra25BVisibleOverlap sep x y from ⟨hx,hy,p,hpx,hpy⟩))

#print axioms cdxUltra25B_fullSeamVisibleRegion
#print axioms cdxUltra25B_candidate_full_seam_visibility
#print axioms cdxUltra25B_no_candidate_of_invisible_seam
#print axioms cdxUltra25B_fullSeamVisibleRegion_lf
#print axioms CdxUltra25BVisibleCluster
#print axioms cdxUltra25B_visible_clusters_iff
#print axioms CdxUltra25BVisibleOverlap
#print axioms cdxUltra25B_visibleComponent
#print axioms cdxUltra25B_visibleOverlap_components_iff

end Poincare4DModern.Core
