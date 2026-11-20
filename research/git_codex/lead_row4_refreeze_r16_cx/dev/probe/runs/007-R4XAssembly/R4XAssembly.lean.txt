import R4XStatements

/-! The Row 4 assembly with the revised B7 input contracts. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.Row4Revision2
open FiniteBranchingPlumbingTower (PortIndex)
open Thm51Rows34
open Row4Design (theorem41Strong_of theorem41Target_of_strong theorem42Target_of_strong
  theorem43Strong_of theorem43Target_of_strong theorem44Target_of_strong
  lemma31_of_parts cleanCollarStrong_of collarChainTarget_of
  embeddedShadowTarget_of_strong cleanCollarTarget_of_strong)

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
      R2.embeddedShadowTarget ∧ R2.cleanCollarTarget := by
  have h41 := theorem41Strong_of hA9 (lemma31_of_parts hB4a hB4b) hB5
  have hcc := cleanCollarStrong_of hB8s hB8c
  have h43 := theorem43Strong_of hB8a (collarChainTarget_of hcc hB8) hB9 hB10
  exact ⟨theorem41Target_of_strong h41,theorem42Target_of h41 hB7a hB7b hB7c,
    theorem43Target_of_strong h43,theorem44Target_of h43 hB7a hB7b hB10',
    embeddedShadowTarget_of_strong hB8s,cleanCollarTarget_of_strong hcc⟩

end Poincare4D.Row4Revision2
