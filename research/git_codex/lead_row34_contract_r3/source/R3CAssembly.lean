import R3CStatements
import R3v2Transfer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContinuousMap Manifold ContDiff

namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3
open Thm51Rows34
open Thm51Rows34.R2 (r2_row3OutputTarget_holds r2_lowSpinePi1Target_holds)
open Row4Design (negligible_of_three lowNonterminal pinned_spines theorem41Target_of_strong
  theorem42Target_of_strong theorem43Target_of_strong theorem44Target_of_strong
  embeddedShadowTarget_of_strong)

theorem torusCompressionBridgeTarget_of_parts (hcap : CapInteriorSmoothingTarget)
    (hpair : ParallelCapWhitneyPairingTarget) : torusCompressionBridgeTarget :=
  A9A.torusCompressionBridgeTargetInward_of_parts hcap hpair

theorem a9Target_of_parts (hgeom : CompatibleInwardGeometryTarget)
    (hcap : CapInteriorSmoothingTarget) (hpair : ParallelCapWhitneyPairingTarget) : a9Target :=
  A9A.a9TargetInward_of_parts hgeom hcap hpair

theorem row3AlgebraicDualTarget_of (hgeom : torusTransverseOnceTarget)
    (hbridge : torusCompressionBridgeTarget) : row3AlgebraicDualTarget := by
  intro Q hQ
  obtain ⟨R⟩ := r2_row3OutputTarget_holds Q hQ
  obtain ⟨E⟩ := hgeom Q
  exact ⟨R, E, hbridge Q R E⟩

theorem lemma31_of_parts (h1 : lemma31MovesTarget) (h2 : geometricDualNegligibleTarget) :
    lemma31Target := by
  intro Q hQ R E hN A
  obtain ⟨M⟩ := h1 Q hQ R E hN A
  exact ⟨M,h2 Q hQ E M⟩

/-- **B6.** A9 ∧ B4 ∧ B5 ⇒ strong Theorem 4.1, using the proved Lemma 4.1 of row 3 revision 2. -/
theorem theorem41Strong_of (hA9 : a9Target) (hB4 : lemma31Target) (hB5 : towerNeighbourhoodTarget) :
    theorem41Strong := by
  intro Q G pin
  have hQ : LowNonterminal Q 2 := lowNonterminal G
  have hS : G.spines = SpinesR3Assembly.finiteSpines Q 2 := pinned_spines G pin
  obtain ⟨R,E,hcompat,hN,⟨W⟩⟩ := hA9 Q G pin
  obtain ⟨M,hM⟩ := hB4 Q hQ R E hN W.toOutput
  obtain ⟨Re,hagree,_,hpc,hsub,hbij⟩ := hB5 Q G pin E hcompat M
  refine ⟨Re,hagree,?_⟩
  rw [hS]
  exact negligible_of_three Re.into _ M.spine M.spine_sub hsub hpc hbij hM.2
    (r2_lowSpinePi1Target_holds Q hQ).2

theorem theorem41Target_of (hA9 : a9Target) (hB4 : lemma31Target) (hB5 : towerNeighbourhoodTarget) :
    R2.theorem41Target :=
  theorem41Target_of_strong (theorem41Strong_of hA9 hB4 hB5)

theorem theorem42Strong_of (h41 : theorem41Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hpi : graftPi1Target) : theorem42Strong := by
  intro Q G pin
  let P : ∀ a : PortIndex Q 0, SubTower (m := 2) G a := fun a => (hsub Q 2 G pin a).some
  have hJ : ∀ a, ∃ R : Reembedding (P a).tower 2,
      R.AgreesUpTo 1 (by norm_num) (by norm_num) ∧ R.into.Negligible (P a).tower.spines :=
    fun a => h41 _ (P a).tower (P a).pin
  choose J hJa hJn using hJ
  obtain ⟨W,hW⟩ := hgraft Q 2 G pin P J 1 (by norm_num) hJa
  obtain ⟨hn,hb⟩ := hpi Q G pin P J hJa hJn W hW
  exact ⟨W.whole,hW,hn,hb⟩

theorem theorem42Target_of (h41 : theorem41Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hpi : graftPi1Target) : R2.theorem42Target :=
  theorem42Target_of_strong (theorem42Strong_of h41 hsub hgraft hpi)

theorem cleanCollarTarget_of_strong (h : cleanCollarStrong) : cleanCollarTarget := by
  intro Q G pin
  obtain ⟨R, hagree, hneg, hbased, hcollar⟩ := h Q G pin
  exact ⟨R.tree, R.tower, R.into, R.pin, R.smooth, hagree 2 le_rfl, hneg, hbased, hcollar⟩

theorem cleanCollarTarget_of (hs : R2.embeddedShadowTarget) (hc : collarCorrectionTarget) :
    cleanCollarTarget := by
  intro Q G pin
  obtain ⟨T,G',I,pin',hsm,hag,hneg,hb,⟨S⟩⟩ := hs Q G pin
  obtain ⟨C,_⟩ := hc Q G pin T G' I pin' hsm hag hneg hb S
  exact ⟨T,G',I,pin',hsm,hag,hneg,hb,⟨C⟩⟩

theorem cleanCollarStrong_of (hs : embeddedShadowStrong) (hc : collarCorrectionTarget) :
    cleanCollarStrong := by
  intro Q G pin
  obtain ⟨R,hag,hneg,hb,⟨S⟩⟩ := hs Q G pin
  obtain ⟨C,_⟩ := hc Q G pin R.tree R.tower R.into R.pin R.smooth (hag 2 le_rfl) hneg hb S
  exact ⟨R,hag,hneg,hb,⟨C⟩⟩

/-- A chain with one collar is exactly the strong clean collar. -/
theorem collarChain_zero (h : cleanCollarStrong) (Q : LevelTree) (G : GeometricTower Q 3)
    (pin : BlockPin G) : Nonempty (CollarChain G 0) := by
  obtain ⟨R,hag,hneg,hb,⟨C⟩⟩ := h Q G pin
  exact ⟨{ stage := fun _ => R
           first_agrees := hag
           first_negligible := hneg
           first_based := hb
           first_collar := C
           step := fun j => j.elim0
           step_comp := fun j => j.elim0
           step_smooth := fun j => j.elim0
           step_agrees := fun j => j.elim0
           step_negligible := fun j => j.elim0
           step_based := fun j => j.elim0
           port := fun j => j.elim0
           port_injective := fun j => j.elim0
           later := fun j => j.elim0
           annulus := fun _ a => (C.annuli a).annulus
           annulus_zero := fun _ => rfl
           annulus_succ := fun j => j.elim0
           matched := fun j => j.elim0 }⟩

/-- **B8.** The chain by induction on the number of further applications of Theorem 4.2. -/
theorem collarChainTarget_of (h0 : cleanCollarStrong) (hstep : collarChainStepTarget) :
    collarChainTarget := by
  intro Q G pin w
  induction w with
  | zero => exact collarChain_zero h0 Q G pin
  | succ w ih => exact hstep Q G pin w ih

theorem RestrictedTower.pin {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m+1)}
    (G₀ : RestrictedTower G) (pin : BlockPin G) : BlockPin G₀.tower := by
  intro d v
  rw [G₀.spines_eq]
  exact pin ⟨d.val,by omega⟩ v

/-! ## Leaf: composition of internal towers (the chain of F:1344–1346) -/

/-- **B11.** Nullity is derived from the triangular stage; it is not an output of B10. -/
theorem theorem43Strong_of (hres : restrictTowerTarget) (hchain : collarChainTarget)
    (hV : triangularStageTarget) (hadd : addendumFiveTarget) : theorem43Strong := by
  intro Q G pin
  obtain ⟨G₃⟩ := hres Q 3 G pin
  obtain ⟨C⟩ := hchain Q G₃.tower (G₃.pin pin) (collarCount Q)
  obtain ⟨V,_⟩ := hV Q G pin G₃ C
  obtain ⟨R,hag,hneg,hin⟩ := hadd Q G pin G₃ V
  refine ⟨R,hag,hneg,?_⟩
  intro x γ
  apply V.null
  rintro _ ⟨t,rfl⟩
  exact hin ⟨γ t,rfl⟩

theorem theorem43Target_of (hres : restrictTowerTarget) (hchain : collarChainTarget)
    (hV : triangularStageTarget) (hadd : addendumFiveTarget) : R2.theorem43Target :=
  theorem43Target_of_strong (theorem43Strong_of hres hchain hV hadd)

theorem theorem44Strong_of (h43 : theorem43Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hadd : addendumSevenTarget) : theorem44Strong := by
  intro Q G pin
  let P : ∀ a : PortIndex Q 0, SubTower (m := 4) G a := fun a => (hsub Q 4 G pin a).some
  have hJ : ∀ a, ∃ R : Reembedding (P a).tower 4,
      R.AgreesUpTo 2 (by norm_num) (by norm_num) ∧ R.into.Negligible (P a).tower.spines ∧
        R.into.Nullity :=
    fun a => h43 _ (P a).tower (P a).pin
  choose J hJa hJn hJz using hJ
  obtain ⟨W,hW⟩ := hgraft Q 4 G pin P J 2 (by norm_num) hJa
  exact hadd Q G pin P J hJa hJn hJz W hW

theorem theorem44Target_of (h43 : theorem43Strong) (hsub : subTowerTarget) (hgraft : graftTarget)
    (hadd : addendumSevenTarget) : R2.theorem44Target :=
  theorem44Target_of_strong (theorem44Strong_of h43 hsub hgraft hadd)

/-- The frozen Row 4 conclusions from the revised leaves. -/
theorem row4_of_leaves
    (hA9 : a9Target) (hB4a : lemma31MovesTarget) (hB4b : geometricDualNegligibleTarget)
    (hB5 : towerNeighbourhoodTarget) (hB7a : subTowerTarget) (hB7b : graftTarget)
    (hB7c : graftPi1Target) (hB8a : restrictTowerTarget) (hB8s : embeddedShadowStrong)
    (hB8c : collarCorrectionTarget) (hB8 : collarChainStepTarget) (hB9 : triangularStageTarget)
    (hB10 : addendumFiveTarget) (hB10' : addendumSevenTarget) :
    R2.theorem41Target ∧ R2.theorem42Target ∧ R2.theorem43Target ∧ R2.theorem44Target ∧
      R2.embeddedShadowTarget ∧ cleanCollarTarget := by
  have h41 := theorem41Strong_of hA9 (lemma31_of_parts hB4a hB4b) hB5
  have hcc := cleanCollarStrong_of hB8s hB8c
  have h43 := theorem43Strong_of hB8a (collarChainTarget_of hcc hB8) hB9 hB10
  exact ⟨theorem41Target_of_strong h41,theorem42Target_of h41 hB7a hB7b hB7c,
    theorem43Target_of_strong h43,theorem44Target_of h43 hB7a hB7b hB10',
    embeddedShadowTarget_of_strong hB8s,cleanCollarTarget_of_strong hcc⟩

end Poincare4D.Row34R3
