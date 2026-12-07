import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_16_RebuiltHandleImage4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_20_KeptBodyClear4D

/-!
# Genuine source support split across the localized negative graft

Isolates tower combinatorics from the post-graft ambient transport. All
rebuilt inactive source support is old retained support or the interior
of a replacement on a different negative Stage-2 child. This is the
source-local statement needed to transport the clean exterior room.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Function
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

private lemma ultra87_h2Body5_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    cdxS1_h2Body5 dec i₁ i₂ ⊆ (dec.h₂ i₁ i₂).support := by
  refine union_subset (union_subset
    (dec.eq₃ i₁ i₂ ▸ Tower.stage _)
    (iUnion_subset fun i₃ =>
      (dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _).trans (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃)))
    (iUnion₂_subset fun i₃ i₄ =>
      ((dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _).trans
        (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄)).trans
        (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃))

private lemma ultra87_stage6_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) :
    (dec.stage6 j).support ⊆ (dec.h₂ j.1 j.2.1).support := by
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  have h5 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _
  have h4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
  have h3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support :=
    dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
  have h2 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support :=
    dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
  exact h5.trans (h4.trans (h3.trans h2))

private lemma ultra87_stage6_sub_h3 {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (i₃ : (dec.r₃ i₁ i₂).Outlet)
    (i₄ : (dec.r₄ i₁ i₂ i₃).Outlet) (i₅ : (dec.r₅ i₁ i₂ i₃ i₄).Outlet) :
    (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
  have h5 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
    dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _
  have h4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
  have h3 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support :=
    dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
  exact h5.trans (h4.trans h3)

private lemma ultra87_stage5Outlet_sub_h2Body5 {T : Tower} (dec : SixLevelTowerDecomp T)
    (j : dec.Stage5Idx) :
    (dec.stage5OutletCircle j).support ⊆ cdxS1_h2Body5 dec j.1 j.2.1 := by
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  intro x hx
  exact Or.inr (mem_iUnion₂.mpr ⟨i₃, i₄, (dec.r₅ i₁ i₂ i₃ i₄).nostrict ((dec.r₅ i₁ i₂ i₃ i₄).tips i₅ hx)⟩)

set_option maxHeartbeats 1800000 in
theorem cdxUltra3A_rebuilt_baseRest_source_split
    {T T' : Tower} (dec : SixLevelTowerDecomp T)
    (stage_new : {j : dec.Stage5Idx // dec.isPlus5 j = false} → TowerStage .partiallyCapped)
    (hStage_germ : ∀ j, SameBoundaryGerm (stage_new j).surface.attachingBoundary.chart
      (dec.stage5OutletCircle j.1).chart)
    (hTow : T' = dec.rebuildTower (dec.replaceMinusStage6 stage_new))
    (dec' : SixLevelTowerDecomp T')
    (hDec : dec' = hTow.symm ▸ p1bStep3_rebuiltDecomp dec (dec.replaceMinusStage6 stage_new))
    (hr1 : dec'.r₁ = dec.r₁) (hr2 : ∀ i₁, dec'.r₂ i₁ = dec.r₂ (hr1 ▸ i₁))
    (i₁ : dec'.r₁.Outlet) (i₂ : (dec'.r₂ i₁).Outlet) (hp : dec'.isPlus2 i₂ = true) :
    let i₁₀ := hr1 ▸ i₁
    let i₂₀ := hr2 i₁ ▸ i₂
    let i₂d₀ := p1bStep3_dualStage2Outlet dec i₂₀
    let S_rest' : Set complexTwoSpace :=
      dec'.r₁.support ∪
      (⋃ (i₁' : dec'.r₁.Outlet) (_ : i₁' ≠ i₁), (dec'.h₁ i₁').support) ∪
      (⋃ (i₂' : (dec'.r₂ i₁).Outlet) (_ : i₂' ≠ i₂ ∧ i₂' ≠ p1bStep3_dualStage2Outlet dec' i₂),
        (dec'.h₂ i₁ i₂').support) ∪
      (⋃ i₃ : (dec'.r₃ i₁ i₂).Outlet, (dec'.h₃ i₁ i₂ i₃).support)
    let S_rest : Set complexTwoSpace :=
      dec.r₁.support ∪
      (⋃ (i₁' : dec.r₁.Outlet) (_ : i₁' ≠ i₁₀), (dec.h₁ i₁').support) ∪
      (⋃ (i₂' : (dec.r₂ i₁₀).Outlet) (_ : i₂' ≠ i₂₀ ∧ i₂' ≠ i₂d₀), (dec.h₂ i₁₀ i₂').support) ∪
      (⋃ i₃ : (dec.r₃ i₁₀ i₂₀).Outlet, (dec.h₃ i₁₀ i₂₀ i₃).support)
    let K_keep_body : Set complexTwoSpace :=
      dec.body5Support ∪
        ⋃ jP : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 jP.1).support
    ∀ x ∈ S_rest',
      (x ∈ S_rest ∧ x ∈ K_keep_body) ∨
      ∃ jm : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨jm.1.1, jm.1.2.1⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁₀, i₂d₀⟩ ∧
        x ∈ (stage_new jm).interiorSupport := by
  subst hTow; subst hDec
  intro i₁₀ i₂₀ i₂d₀ S_rest' S_rest K_keep_body x hx
  let rnew := dec.replaceMinusStage6 stage_new
  have hClassH2 : ∀ (a : dec.r₁.Outlet) (o : (dec.r₂ a).Outlet)
      (hne : (⟨a, o⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩) (y : complexTwoSpace),
      y ∈ ((p1bStep3_rebuiltDecomp dec rnew).h₂ a o).support →
      (y ∈ (dec.h₂ a o).support ∧ y ∈ K_keep_body) ∨
      ∃ jm : {j : dec.Stage5Idx // dec.isPlus5 j = false},
        (⟨jm.1.1, jm.1.2.1⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩ ∧
        y ∈ (stage_new jm).interiorSupport := by
    intro a o hne y hy
    rw [cdxS1_rebuilt_h2_support dec rnew a o] at hy
    rcases hy with hb5 | hq
    · exact Or.inl ⟨ultra87_h2Body5_sub_h2 dec a o hb5, Or.inl (cdxS1_h2Body5_sub_body5 dec a o hb5)⟩
    · rcases mem_iUnion.mp hq with ⟨q, hqy⟩
      let j : dec.Stage5Idx := ⟨a, o, q.1, q.2.1, q.2.2⟩
      by_cases hpl : dec.isPlus5 j = false
      · let jm : {j : dec.Stage5Idx // dec.isPlus5 j = false} := ⟨j, hpl⟩
        have hr_eq : rnew j = stage_new jm := by
          unfold rnew SixLevelTowerDecomp.replaceMinusStage6
          rw [dite_eq_left hpl]
        rw [hr_eq] at hqy
        rcases hqy with hSurf | hCap
        · by_cases hbd : y ∈ (stage_new jm).surface.attachingBoundary.support
          · rw [(hStage_germ jm).framedCircle_image_eq] at hbd
            have hb5 : y ∈ cdxS1_h2Body5 dec a o := ultra87_stage5Outlet_sub_h2Body5 dec j hbd
            exact Or.inl ⟨ultra87_h2Body5_sub_h2 dec a o hb5, Or.inl (cdxS1_h2Body5_sub_body5 dec a o hb5)⟩
          · exact Or.inr ⟨jm, hne, Or.inl ⟨hSurf, hbd⟩⟩
        · exact Or.inr ⟨jm, hne, Or.inr hCap⟩
      · have hpt : dec.isPlus5 j = true := Bool.eq_true_of_not_eq_false hpl
        have hr_eq : rnew j = dec.stage6 j := by
          unfold rnew SixLevelTowerDecomp.replaceMinusStage6
          rw [dite_eq_right hpl]
        rw [hr_eq] at hqy
        exact Or.inl ⟨ultra87_stage6_sub_h2 dec j hqy, Or.inr (mem_iUnion.mpr ⟨⟨j, hpt⟩, hqy⟩)⟩
  rcases hx with ((hr1x | hh1x) | hh2x) | hh3x
  · exact Or.inl ⟨Or.inl (Or.inl (Or.inl hr1x)),
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr1x))))⟩
  · rcases mem_iUnion₂.mp hh1x with ⟨i₁', hi₁', hx1⟩
    change x ∈ (Tower.attach (dec.r₂ i₁') (fun o => (p1bStep3_rebuiltDecomp dec rnew).h₂ i₁' o)).support at hx1
    rcases hx1 with hr2x | ho
    · exact Or.inl ⟨Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁', hi₁', dec.eq₂ i₁' ▸ Tower.stage _ hr2x⟩))),
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨i₁', hr2x⟩)))))⟩
    · rcases mem_iUnion.mp ho with ⟨o, hox⟩
      have hne : (⟨i₁', o⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩ :=
        fun h => hi₁' (congrArg Sigma.fst h)
      rcases hClassH2 i₁' o hne x hox with ⟨h2, hk⟩ | hnew
      · exact Or.inl ⟨Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁', hi₁', dec.eq₂ i₁' ▸ Tower.child_subset _ o h2⟩))), hk⟩
      · exact Or.inr hnew
  · rcases mem_iUnion₂.mp hh2x with ⟨i₂', ⟨hi₂'2, hi₂'d⟩, hx2⟩
    have hne : (⟨i₁, i₂'⟩ : Σ u : dec.r₁.Outlet, (dec.r₂ u).Outlet) ≠ ⟨i₁, i₂d₀⟩ :=
      fun h => hi₂'d (eq_of_heq (Sigma.mk.inj h).2)
    rcases hClassH2 i₁ i₂' hne x hx2 with ⟨h2, hk⟩ | hnew
    · exact Or.inl ⟨Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₂', ⟨hi₂'2, hi₂'d⟩, h2⟩)), hk⟩
    · exact Or.inr hnew
  · rcases mem_iUnion.mp hh3x with ⟨i₃, hx3⟩
    change x ∈ (Tower.attach (dec.r₄ i₁ i₂ i₃) fun i₄ =>
      Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) fun i₅ =>
        Tower.singleStage (rnew ⟨i₁, i₂, i₃, i₄, i₅⟩)).support at hx3
    rcases hx3 with hr4 | hx4
    · exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨i₃, dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _ hr4⟩),
        Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁, i₂, mem_iUnion.mpr ⟨i₃, hr4⟩⟩)))⟩
    · rcases mem_iUnion.mp hx4 with ⟨i₄, hr5 | hx5⟩
      · exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨i₃,
            (dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄) (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _ hr5)⟩),
          Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i₁, i₂, mem_iUnion₂.mpr ⟨i₃, i₄, hr5⟩⟩))⟩
      · rcases mem_iUnion.mp hx5 with ⟨i₅, hx6⟩
        let j : dec.Stage5Idx := ⟨i₁, i₂, i₃, i₄, i₅⟩
        have hj_plus : dec.isPlus5 j = true := hp
        have hnf : ¬ dec.isPlus5 j = false := by rw [hj_plus]; decide
        have hr_eq : rnew j = dec.stage6 j := by
          unfold rnew SixLevelTowerDecomp.replaceMinusStage6
          rw [dite_eq_right hnf]
        dsimp only at hx6
        rw [Tower.singleStage_W] at hx6
        rw [hr_eq] at hx6
        exact Or.inl ⟨Or.inr (mem_iUnion.mpr ⟨i₃, ultra87_stage6_sub_h3 dec i₁ i₂ i₃ i₄ i₅ hx6⟩),
          Or.inr (mem_iUnion.mpr ⟨⟨j, hj_plus⟩, hx6⟩)⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_rebuilt_baseRest_source_split
