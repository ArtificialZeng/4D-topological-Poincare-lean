import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_27_SelectedBodyOffClosedCorridor4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Forget auxiliary generic pre-thinning after the construction.
The literal Body constraints are monotone in the containing generic
framings. This permits using the original (smaller) generic collar
threshold for further ChildA analysis, without any moving, redefining,
or weakening of the actual body or frozen V3 data. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G G' : Cdx25p1CorridorGenericFamily sep}

private def cdx25p1_widenEmbedded
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (B : Extra05ESub25EmbeddedBody G' x) : Extra05ESub25EmbeddedBody G x :=
  { B with hSub_G := B.hSub_G.trans (h x) }

private def cdx25p1_widenPunctured
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (B : Extra05ESub25PuncturedBody G' x) : Extra05ESub25PuncturedBody G x :=
  { B with
    hSub_G := B.hSub_G.trans (h x)
    hT_sub := fun j => (B.hT_sub j).trans (h (B.target j))
    hCT := fun j => (B.hCT j).mono (Set.inter_subset_inter_left _ (h x)) }

private def cdx25p1_widenBranch
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (B : Extra05ESub25BodyBranch G' x) : Extra05ESub25BodyBranch G x :=
  match B with
  | .embedded E => .embedded (cdx25p1_widenEmbedded h E)
  | .punctured Q => .punctured (cdx25p1_widenPunctured h Q)

private theorem cdx25p1_widenBranch_env
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (B : Extra05ESub25BodyBranch G' x) :
    (cdx25p1_widenBranch h B).bodyEnv = B.bodyEnv := by
  cases B <;> rfl

/-- The exact frozen Body can be reinterpreted over the original generic
family, while the physical carrier remains unchanged. -/
def cdx25p1_forget_generic_prethin
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (Body : Extra05ESub25BodyData G') : Extra05ESub25BodyData G where
  branch := fun x => cdx25p1_widenBranch h (Body.branch x)
  bodies_pw := by
    intro x y hxy
    rw [cdx25p1_widenBranch_env,cdx25p1_widenBranch_env]
    exact Body.bodies_pw hxy

theorem cdx25p1_forget_generic_prethin_env
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (Body : Extra05ESub25BodyData G') (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ((cdx25p1_forget_generic_prethin h Body).branch x).bodyEnv = (Body.branch x).bodyEnv :=
  cdx25p1_widenBranch_env h (Body.branch x)

theorem cdx25p1_forget_generic_prethin_genus
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (Body : Extra05ESub25BodyData G') (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
    ((cdx25p1_forget_generic_prethin h Body).branch x).genus = (Body.branch x).genus := by
  change (cdx25p1_widenBranch h (Body.branch x)).genus = (Body.branch x).genus
  cases Body.branch x <;> rfl

private theorem cdx25p1_widenBranch_data
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (B : Extra05ESub25BodyBranch G' x)
    (e : (cdx25p1_widenBranch h B).genus = B.genus)
    (j : Fin (cdx25p1_widenBranch h B).genus) :
    (cdx25p1_widenBranch h B).bA j = B.bA (j.cast e) ∧
    (cdx25p1_widenBranch h B).bB j = B.bB (j.cast e) ∧
    (cdx25p1_widenBranch h B).target j = B.target (j.cast e) := by
  cases B with
  | embedded E => exact Fin.elim0 j
  | punctured Q => exact ⟨rfl,rfl,rfl⟩

/-- Preserve each entire framed A/B boundary and partner at its exact
puncture index when forgetting the pre-thinning. -/
theorem cdx25p1_forget_generic_prethin_data
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (Body : Extra05ESub25BodyData G') (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin ((cdx25p1_forget_generic_prethin h Body).branch x).genus) :
    let e := cdx25p1_forget_generic_prethin_genus h Body x
    let j' := j.cast e
    ((cdx25p1_forget_generic_prethin h Body).branch x).bA j = (Body.branch x).bA j' ∧
    ((cdx25p1_forget_generic_prethin h Body).branch x).bB j = (Body.branch x).bB j' ∧
    ((cdx25p1_forget_generic_prethin h Body).branch x).target j = (Body.branch x).target j' :=
  cdx25p1_widenBranch_data h (Body.branch x) (cdx25p1_forget_generic_prethin_genus h Body x) j

/-- The literal OutCor certificate is transported by the same
carrier/framed-boundary identification. No new body or cap is chosen. -/
def cdx25p1_forget_generic_prethin_cert
    (h : ∀ y, Set.range (G'.C y).disc.framing ⊆ Set.range (G.C y).disc.framing)
    (Body : Extra05ESub25BodyData G') (Cert : Sub25SealOutCorBodyCert Body) :
    Sub25SealOutCorBodyCert (cdx25p1_forget_generic_prethin h Body) where
  hBody_union_cl := by simpa only [cdx25p1_forget_generic_prethin_env] using Cert.hBody_union_cl
  hBA_sub_Mopp := by
    intro x j
    dsimp only
    obtain ⟨ha,_,ht⟩ := cdx25p1_forget_generic_prethin_data h Body x j
    rw [ha,ht]
    exact Cert.hBA_sub_Mopp x (j.cast (cdx25p1_forget_generic_prethin_genus h Body x))
  V_inj := Cert.V_inj
  hVinj_open := Cert.hVinj_open
  hMod_Vinj := Cert.hMod_Vinj
  hVinj_dom := Cert.hVinj_dom
  hVinj_inj := Cert.hVinj_inj
  U_mer := fun x j => Cert.U_mer x (j.cast (cdx25p1_forget_generic_prethin_genus h Body x))
  hUmer_open := fun x j => Cert.hUmer_open x (j.cast (cdx25p1_forget_generic_prethin_genus h Body x))
  hUmer_small := fun x j => Cert.hUmer_small x (j.cast (cdx25p1_forget_generic_prethin_genus h Body x))
  hUmer_stage1 := by
    intro x j
    dsimp only
    rw [(cdx25p1_forget_generic_prethin_data h Body x j).2.2]
    exact Cert.hUmer_stage1 x (j.cast (cdx25p1_forget_generic_prethin_genus h Body x))

#print axioms cdx25p1_forget_generic_prethin
#print axioms cdx25p1_forget_generic_prethin_env
#print axioms cdx25p1_forget_generic_prethin_genus
#print axioms cdx25p1_forget_generic_prethin_data
#print axioms cdx25p1_forget_generic_prethin_cert
end Poincare4DModern.Core
