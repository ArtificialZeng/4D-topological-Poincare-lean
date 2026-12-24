import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step5_AlignmentAndProduct5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 2 — Standalone Cobordism Handle Reindexing

Standalone helper defining `reindexRegular23Cobordism5D` so that `BKKPR20_ActiveEndToEndBridge5D`
and downstream Step 2/Step 3 modules can reindex handle sets of a `Regular23HandleCobordism5D`
without pulling `BKKPR20_Step2_ParallelBlockPasting5D` or `BKKPR20_Step2_CobordismSlide5D`
into the bridge import closure.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

/-- Reindex the 2-handles (`eι : ι' ≃ ι`) and 3-handles (`eκ : κ' ≃ κ`) of any
`Regular23HandleCobordism5D` without touching the ambient cobordism, collars, or flows. -/
def reindexRegular23Cobordism5D
    {W M₀ M_mid M₁ ι κ ι' κ' : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (eι : ι' ≃ ι) (eκ : κ' ≃ κ) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι' κ' :=
  have hU_H2 : (⋃ i' : ι', R.lo.H2 (eι i')) = ⋃ i : ι, R.lo.H2 i := eι.surjective.iUnion_comp _
  have hU_H3 : (⋃ j' : κ', R.hi.H3 (eκ j')) = ⋃ j : κ, R.hi.H3 j := eκ.surjective.iUnion_comp _
  have hdomA :
      ((⋃ i' : ι', (fun q : ModelA2 => (R.lo.attach2 (eι i') q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      ((⋃ i : ι, (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
    congr 1; exact eι.surjective.iUnion_comp (fun i => (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})
  have hcodB2 :
      ((⋃ i' : ι', R.lo.belt2 (eι i') '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) =
      ((⋃ i : ι, R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) := by
    congr 1; exact eι.surjective.iUnion_comp (fun i => R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})
  have hdomA3 :
      ((⋃ j' : κ', (fun q : ModelAttach3 => (R.hi.attach3 (eκ j') q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ j : κ, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    congr 1; exact eκ.surjective.iUnion_comp (fun j => (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})
  have hcodB3 :
      ((⋃ j' : κ', R.hiBelt3 (eκ j') '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j : κ, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    congr 1; exact eκ.surjective.iUnion_comp (fun j => R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})
  { C := R.C
    U_bot := R.U_bot
    lo :=
      { collarLo := R.lo.collarLo
        isClosed_collarLo := R.lo.isClosed_collarLo
        collarLoHomeo := R.lo.collarLoHomeo
        H2 := fun i' => R.lo.H2 (eι i')
        isClosed_H2 := fun i' => R.lo.isClosed_H2 (eι i')
        disjoint_H2 := fun _ _ hne => R.lo.disjoint_H2 (eι.injective.ne hne)
        locallyFinite_H2 := R.lo.locallyFinite_H2.comp_injective eι.injective
        h2Chart := fun i' => R.lo.h2Chart (eι i')
        cover_lo := hU_H2.symm ▸ R.lo.cover_lo
        A := fun i' => R.lo.A (eι i')
        isClosed_A := fun i' => R.lo.isClosed_A (eι i')
        disjoint_A := fun _ _ hne => R.lo.disjoint_A (eι.injective.ne hne)
        locallyFinite_A := R.lo.locallyFinite_A.comp_injective eι.injective
        attach2 := fun i' => R.lo.attach2 (eι i')
        h2_attach_eq := fun i' => R.lo.h2_attach_eq (eι i')
        topEmb := R.lo.topEmb
        continuous_topEmb := R.lo.continuous_topEmb
        belt2 := fun i' => R.lo.belt2 (eι i')
        continuous_belt2 := fun i' => R.lo.continuous_belt2 (eι i')
        topEmb_belt2 := fun i' => R.lo.topEmb_belt2 (eι i') }
    hi :=
      { collarHi := R.hi.collarHi
        isClosed_collarHi := R.hi.isClosed_collarHi
        collarHiHomeo := R.hi.collarHiHomeo
        H3 := fun j' => R.hi.H3 (eκ j')
        isClosed_H3 := fun j' => R.hi.isClosed_H3 (eκ j')
        disjoint_H3 := fun _ _ hne => R.hi.disjoint_H3 (eκ.injective.ne hne)
        locallyFinite_H3 := R.hi.locallyFinite_H3.comp_injective eκ.injective
        h3Chart := fun j' => R.hi.h3Chart (eκ j')
        cover_hi := hU_H3.symm ▸ R.hi.cover_hi
        C := fun j' => R.hi.C (eκ j')
        isClosed_C := fun j' => R.hi.isClosed_C (eκ j')
        disjoint_C := fun _ _ hne => R.hi.disjoint_C (eκ.injective.ne hne)
        locallyFinite_C := R.hi.locallyFinite_C.comp_injective eκ.injective
        attach3 := fun j' => R.hi.attach3 (eκ j')
        botEmb := R.hi.botEmb
        continuous_botEmb := R.hi.continuous_botEmb
        botEmb_attach3 := fun j' => R.hi.botEmb_attach3 (eκ j') }
    lo_top_eq := R.lo_top_eq
    hi_bot_eq := R.hi_bot_eq
    loFlow := (Homeomorph.setCongr hdomA).trans (R.loFlow.trans (Homeomorph.setCongr hcodB2).symm)
    loFlow_collar := fun m => R.loFlow_collar ⟨m.1, hdomA ▸ m.2⟩
    loFlow_corner := fun i' q hB hm => R.loFlow_corner (eι i') q hB (hdomA ▸ hm)
    lo_inter_collar_H2 := fun i' => R.lo_inter_collar_H2 (eι i')
    lo_inter_top_collar := fun m₀ t m h => by
      obtain ⟨ht, hm₀, hmEq⟩ := R.lo_inter_top_collar m₀ t m h
      exact ⟨ht, hdomA.symm ▸ hm₀, hmEq⟩
    lo_inter_top_H2 := fun i' => R.lo_inter_top_H2 (eι i')
    hiBelt3 := fun j' => R.hiBelt3 (eκ j')
    continuous_hiBelt3 := fun j' => R.continuous_hiBelt3 (eκ j')
    injective_hiBelt3 := fun j' => R.injective_hiBelt3 (eκ j')
    disjoint_hiBelt3 := fun _ _ hne => R.disjoint_hiBelt3 (eκ.injective.ne hne)
    locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3.comp_injective eκ.injective
    hiBelt3_collar := fun j' => R.hiBelt3_collar (eκ j')
    hiFlow := (Homeomorph.setCongr hdomA3).trans (R.hiFlow.trans (Homeomorph.setCongr hcodB3).symm)
    hiFlow_collar := fun m => R.hiFlow_collar ⟨m.1, hdomA3 ▸ m.2⟩
    hiFlow_corner := fun j' q hB hm => R.hiFlow_corner (eκ j') q hB (hdomA3 ▸ hm)
    hi_inter_collar_H3 := fun j' => R.hi_inter_collar_H3 (eκ j')
    hi_inter_bot_collar := fun m m₁ s h => by
      obtain ⟨hs, hm, hm₁Eq⟩ := R.hi_inter_bot_collar m m₁ s h
      exact ⟨hs, hdomA3.symm ▸ hm, hm₁Eq⟩
    hi_inter_bot_H3 := fun j' => R.hi_inter_bot_H3 (eκ j')
    loTube := fun i' => R.loTube (eι i')
    continuous_loTube := fun i' => R.continuous_loTube (eι i')
    injective_loTube := fun i' => R.injective_loTube (eι i')
    disjoint_loTube := fun _ _ hne => R.disjoint_loTube (eι.injective.ne hne)
    locallyFinite_loTube := R.locallyFinite_loTube.comp_injective eι.injective
    lo_r₀ := fun i' => R.lo_r₀ (eι i')
    lo_r₀_pos := fun i' => R.lo_r₀_pos (eι i')
    loBelt_eq_loTube := fun i' => R.loBelt_eq_loTube (eι i')
    hiTube := fun j' => R.hiTube (eκ j')
    continuous_hiTube := fun j' => R.continuous_hiTube (eκ j')
    injective_hiTube := fun j' => R.injective_hiTube (eκ j')
    disjoint_hiTube := fun _ _ hne => R.disjoint_hiTube (eκ.injective.ne hne)
    locallyFinite_hiTube := R.locallyFinite_hiTube.comp_injective eκ.injective
    hi_r₀ := fun j' => R.hi_r₀ (eκ j')
    hi_r₀_pos := fun j' => R.hi_r₀_pos (eκ j')
    hiAtt_eq_hiTube := fun j' => R.hiAtt_eq_hiTube (eκ j') }

#print axioms reindexRegular23Cobordism5D

end Poincare4DModern.Outer
