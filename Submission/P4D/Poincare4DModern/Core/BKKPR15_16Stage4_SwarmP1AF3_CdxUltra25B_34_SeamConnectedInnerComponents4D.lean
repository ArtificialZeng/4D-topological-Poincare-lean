import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact sharper component decomposition for relative inner-half repair.
Only the connected part reachable from the prescribed half-circle seam
can contain a candidate. The allowed interior also excludes every rigid
B outer core and tests the control budget against the entire fixed
outer framing, not just the attaching circle. -/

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

/-- The rigid outer B cores, including the half-circle seams. -/
def cdxUltra25B_rigidOuterB : Set M :=
  ⋃ x : {x : I // x.2.1.isRight = true}, (C₀ x.1).disc.core ''
    {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc2)‖}

/-- A stronger, separator-dependent allowed region for the strict inner
core. The first factor permits inherited local-finiteness estimates.
The remaining constraints test clearance of the exact obstacles,
ALL rigid B outer cores, and two-sided control from every fixed
outer framing point. -/
def cdxUltra25B_innerAllowed (x : I) : Set M :=
  cdxUltra25B_fixedAllowedCore x ∩
    (extra05E_sub25_Zopen Qv S1)ᶜ ∩
    (extra05E_sub25_Zcore sep x)ᶜ ∩
    (cdxUltra25B_rigidOuterB sep)ᶜ ∩
    {q | ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ →
      dist (r ((C₀ x).disc.framing p)) (r q) <
        extra05_r1WhitRadius η_fill (r ((C₀ x).disc.framing p)) ∧
      dist (r q) (r ((C₀ x).disc.framing p)) < extra05_r1WhitRadius η_fill (r q)}

def cdxUltra25B_halfSeam (x : I) : Set M :=
  (C₀ x).disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = (1 / 2 : ℝ)}

def cdxUltra25B_halfAnchor : ClosedD2 :=
  ⟨(1 / 2 : ℝ) • basePointS1.1, mem_closedBall_zero_iff.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
      mem_sphere_zero_iff_norm.mp basePointS1.2]
    norm_num)⟩

theorem cdxUltra25B_halfAnchor_norm : ‖(cdxUltra25B_halfAnchor : Euc2)‖ = (1 / 2 : ℝ) := by
  change ‖(1 / 2 : ℝ) • basePointS1.1‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2),
    mem_sphere_zero_iff_norm.mp basePointS1.2, mul_one]

/-- Discard all connected components of the candidate region plus
the prescribed seam that do not meet one fixed seam point. -/
def cdxUltra25B_seamInnerRegion (x : I) : Set M :=
  cdxUltra25B_innerAllowed sep x ∩
    connectedComponentIn (cdxUltra25B_innerAllowed sep x ∪ cdxUltra25B_halfSeam sep x)
      ((C₀ x).disc.core cdxUltra25B_halfAnchor)

/-- Necessary localization of every admissible relative candidate:
the strictly inner core lies in the narrower region reachable from
the fixed half-circle seam. Consequently disconnected pockets of the
larger allowed-core set can be discarded. -/
theorem cdxUltra25B_candidate_inner_mem_seamRegion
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
    (C x).disc.core u ∈ cdxUltra25B_seamInnerRegion sep x := by
  have h := fun (v : ClosedD2) (hv : (1 / 2 : ℝ) ≤ ‖(v : Euc2)‖) =>
    hCol x (v,⟨0,mem_closedBall_self zero_le_one⟩) hx hv
  have hAllowed (v : ClosedD2) (hv : ‖(v : Euc2)‖ < 1/2) :
      (C x).disc.core v ∈ cdxUltra25B_innerAllowed sep x := by
    have ho := hOpen x v hx hv
    have hc := hCore x v hx hv
    have hcv : (C x).disc.core v ∈ Set.range (C x).disc.framing :=
      (C x).disc.range_core_subset ⟨v,rfl⟩
    have hFixed : (C x).disc.core v ∈ cdxUltra25B_fixedAllowedCore x := by
      refine ⟨⟨cdxUltra25B_controlled_core_in_band r _ (C x) (hSmall x hx) ⟨v,rfl⟩,
        fun hm => ho hm.1⟩,fun hm => hc (Or.inl hm)⟩
    have hOut : (C x).disc.core v ∉ cdxUltra25B_rigidOuterB sep := by
      intro hm
      obtain ⟨y,w,hw,he⟩ := mem_iUnion.mp hm
      exact hIO x y.1 v w hx y.2 hv hw he.symm
    refine ⟨⟨⟨⟨hFixed,ho⟩,hc⟩,hOut⟩,?_⟩
    intro p hp
    have hmem : (C₀ x).disc.framing p ∈ Set.range (C x).disc.framing :=
      ⟨p,hCol x p hx hp⟩
    exact ⟨hSmall x hx _ hmem _ hcv,hSmall x hx _ hcv _ hmem⟩
  let g := discCoreMap4D (C x).disc
  let L := Metric.closedBall (0 : Euc2) (1/2)
  have hg : Continuous g := (swarmW03_contMDiff_discCoreMap4D _).continuous
  have hL : IsPreconnected (g '' L) := (convex_closedBall _ _).isPreconnected.image g hg.continuousOn
  have hLsub : g '' L ⊆ cdxUltra25B_innerAllowed sep x ∪ cdxUltra25B_halfSeam sep x := by
    rintro _ ⟨z,hz,rfl⟩
    let v : ClosedD2 := ⟨z,mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans (by norm_num))⟩
    have hEq : g z = (C x).disc.core v := discCoreMap4D_eq_core _ v
    rw [hEq]
    by_cases hlt : ‖(v : Euc2)‖ < 1/2
    · exact Or.inl (hAllowed v hlt)
    · have he : ‖(v : Euc2)‖ = (1/2 : ℝ) :=
        le_antisymm (mem_closedBall_zero_iff.mp hz) (not_lt.mp hlt)
      exact Or.inr ⟨v,he,(h v he.ge).symm⟩
  have hAnc : (C₀ x).disc.core cdxUltra25B_halfAnchor ∈ g '' L := by
    refine ⟨cdxUltra25B_halfAnchor.1,mem_closedBall_zero_iff.mpr cdxUltra25B_halfAnchor_norm.le,?_⟩
    exact (discCoreMap4D_eq_core _ cdxUltra25B_halfAnchor).trans
      (h cdxUltra25B_halfAnchor cdxUltra25B_halfAnchor_norm.ge)
  exact ⟨hAllowed u hu,hL.subset_connectedComponentIn hAnc hLsub
    ⟨u.1,mem_closedBall_zero_iff.mpr hu.le,discCoreMap4D_eq_core _ u⟩⟩

/-- Unlike the original broad fixed allowed regions, the new narrower
ones depend on the chosen separator, but inherit local finiteness. -/
theorem cdxUltra25B_seamInnerRegion_lf :
    LocallyFinite (cdxUltra25B_seamInnerRegion sep) :=
  (cdxUltra25B_fixedAllowed_locallyFinite sep).subset
    (fun _ _ h => h.1.1.1.1.1)

/-- A cluster now has only four requirements. Every strict inner point
must lie in the seam-connected region, encoding obstacle avoidance and
ALL inner-to-outer separation as unary conditions. Only inner-inner
injectivity is tested between two members of the same cluster. -/
def CdxUltra25BSeamCluster (J : Type) (π : I → J) (j : J) : Prop :=
  ∃ C : ∀ x : I, SmoothCap4D (b x),
    (∀ x (p : StandardHandle), x.2.1.isRight = true → π x = j →
      (1 / 2 : ℝ) ≤ ‖(p.1 : Euc2)‖ → (C x).disc.framing p = (C₀ x).disc.framing p) ∧
    (∀ x, x.2.1.isRight = true → π x = j →
      HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (C x).disc.framing)) ∧
    (∀ x (u : ClosedD2), x.2.1.isRight = true → π x = j →
      ‖(u : Euc2)‖ < 1/2 → (C x).disc.core u ∈ cdxUltra25B_seamInnerRegion sep x) ∧
    (∀ x y (u v : ClosedD2), x.2.1.isRight = true → y.2.1.isRight = true →
      π x = j → π y = j → ‖(u : Euc2)‖ < 1/2 → ‖(v : Euc2)‖ < 1/2 →
      (C x).disc.core u = (C y).disc.core v → (x,u) = (y,v))

theorem cdxUltra25B_seam_clusters_iff
    {J : Type} (π : I → J)
    (hSplit : ∀ x y : I, x.2.1.isRight = true → y.2.1.isRight = true →
      π x ≠ π y → Disjoint (cdxUltra25B_seamInnerRegion sep x)
        (cdxUltra25B_seamInnerRegion sep y)) :
    CdxUltra25BInnerCandidateGeom sep ↔ ∀ j, CdxUltra25BSeamCluster sep J π j := by
  classical
  constructor
  · rintro ⟨C,hCol,hSmall,hOpen,hCore,hII,hIO⟩ j
    exact ⟨C,fun x p hx _ hp => hCol x p hx hp,fun x hx _ => hSmall x hx,
      fun x u hx _ hu => cdxUltra25B_candidate_inner_mem_seamRegion sep C hCol hSmall hOpen hCore hIO x hx u hu,
      fun x y u v hx hy _ _ hu hv he => hII x y u v hx hy hu hv he⟩
  · intro H
    choose C hCol hSmall hReg hII using H
    let D (x : I) : SmoothCap4D (b x) := C (π x) x
    have hLoc (x : I) (u : ClosedD2) (hx : x.2.1.isRight = true)
        (hu : ‖(u : Euc2)‖ < 1/2) :
        (D x).disc.core u ∈ cdxUltra25B_seamInnerRegion sep x :=
      hReg (π x) x u hx rfl hu
    refine ⟨D,fun x p hx hp => hCol (π x) x p hx rfl hp,
      fun x hx => hSmall (π x) x hx rfl,
      fun x u hx hu => (hLoc x u hx hu).1.1.1.1.2,
      fun x u hx hu => (hLoc x u hx hu).1.1.1.2,?_,?_⟩
    · intro x y u v hx hy hu hv he
      by_cases e : π x = π y
      · apply hII (π x) x y u v hx hy rfl e.symm hu hv
        simpa only [D,e] using he
      · exact (Set.disjoint_left.mp (hSplit x y hx hy e) (hLoc x u hx hu)
          (he.symm ▸ hLoc y v hy hv)).elim
    · intro x y u v hx hy hu hv he
      exact (hLoc x u hx hu).1.1.2
        (mem_iUnion.mpr ⟨⟨y,hy⟩,v,hv,he.symm⟩)

/-- Overlap graph using the seam-reachable strict inner regions only. -/
def CdxUltra25BSeamOverlap (x y : I) : Prop :=
  x.2.1.isRight = true ∧ y.2.1.isRight = true ∧
    (cdxUltra25B_seamInnerRegion sep x ∩ cdxUltra25B_seamInnerRegion sep y).Nonempty

abbrev CdxUltra25BSeamComponent := Quot (CdxUltra25BSeamOverlap sep)
def cdxUltra25B_seamComponent (x : I) : CdxUltra25BSeamComponent sep := Quot.mk _ x

theorem cdxUltra25B_seamOverlap_components_iff :
    CdxUltra25BInnerCandidateGeom sep ↔
      ∀ j : CdxUltra25BSeamComponent sep,
        CdxUltra25BSeamCluster sep (CdxUltra25BSeamComponent sep)
          (cdxUltra25B_seamComponent sep) j := by
  apply cdxUltra25B_seam_clusters_iff sep (cdxUltra25B_seamComponent sep)
  intro x y hx hy hne
  exact Set.disjoint_left.mpr fun p hpx hpy =>
    hne (Quot.sound (show CdxUltra25BSeamOverlap sep x y from ⟨hx,hy,p,hpx,hpy⟩))

#print axioms cdxUltra25B_rigidOuterB
#print axioms cdxUltra25B_innerAllowed
#print axioms cdxUltra25B_halfSeam
#print axioms cdxUltra25B_halfAnchor
#print axioms cdxUltra25B_halfAnchor_norm
#print axioms cdxUltra25B_seamInnerRegion
#print axioms cdxUltra25B_candidate_inner_mem_seamRegion
#print axioms cdxUltra25B_seamInnerRegion_lf
#print axioms CdxUltra25BSeamCluster
#print axioms cdxUltra25B_seam_clusters_iff
#print axioms CdxUltra25BSeamOverlap
#print axioms cdxUltra25B_seamComponent
#print axioms cdxUltra25B_seamOverlap_components_iff

end Poincare4DModern.Core
