import Submission.P4D.Port436
import Submission.P4D.PullbackHomotopyTools

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory CategoryTheory.Limits SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial
namespace LashofKanPullbackComparison

/-- A strict inverse candidate and its actual right inverse homotopy. The
chosen homotopy on B' is preserved exactly while lifting the A' component. -/
theorem exists_right_inverse
    {A B C A' B' C' : SSet.{u}} [KanComplex A'] [KanComplex C']
    (p : A ⟶ C) (g : B ⟶ C) (p' : A' ⟶ C') (g' : B' ⟶ C')
    [Fibration p] [Fibration p']
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (ha : InverseData a) (hb : InverseData b) (hc : InverseData c)
    (sqA : p ≫ c = a ≫ p') (sqB : g ≫ c = b ≫ g') :
    ∃ r : pullback p' g' ⟶ pullback p g,
      Nonempty (SSet.Homotopy
        (r ≫ pullback.map p g p' g' a b c sqA sqB) (𝟙 (pullback p' g'))) := by
  let b₀ := pullback.snd p' g' ≫ hb.inv
  let HB : SSet.Homotopy (b₀ ≫ b) (pullback.snd p' g') := by
    simpa only [b₀,Category.assoc,Category.comp_id] using
      LashofKanHomotopyJoin.whiskerLeft (pullback.snd p' g') hb.inv_hom
  let Hbase : SSet.Homotopy ((b₀ ≫ g) ≫ c) (pullback.fst p' g' ≫ p') := {
    h := HB.h ≫ g'
    h₀ := by
      rw [← Category.assoc,HB.h₀,Category.assoc,← sqB,← Category.assoc]
      rfl
    h₁ := by
      rw [← Category.assoc,HB.h₁]
      exact (pullback.condition (f := p') (g := g')).symm
    rel := by ext n x; exact (show False from x.1.property).elim }
  obtain ⟨a₀,ha₀,HA,hHA⟩ := LashofComparison.exists_comparison_of_homotopy_equivalences
    p p' a ha.inv ha.hom_inv ha.inv_hom c hc.inv hc.hom_inv hc.inv_hom sqA
    (pullback p' g') (b₀ ≫ g) (pullback.fst p' g') Hbase
  let r := pullback.lift a₀ b₀ ha₀
  let F := pullback.map p g p' g' a b c sqA sqB
  let HA' : SSet.Homotopy ((r ≫ F) ≫ pullback.fst p' g')
      (𝟙 (pullback p' g') ≫ pullback.fst p' g') := {
    h := HA.h
    h₀ := by
      change SSet.ι₀ ≫ HA.h = (r ≫ F) ≫ pullback.fst p' g'
      simpa only [r,F,pullback.map,Category.assoc,pullback.lift_fst,
        pullback.lift_fst_assoc] using HA.h₀
    h₁ := by
      change SSet.ι₁ ≫ HA.h = 𝟙 (pullback p' g') ≫ pullback.fst p' g'
      simpa only [Category.id_comp] using HA.h₁
    rel := by ext n x; exact (show False from x.1.property).elim }
  let HB' : SSet.Homotopy ((r ≫ F) ≫ pullback.snd p' g')
      (𝟙 (pullback p' g') ≫ pullback.snd p' g') := {
    h := HB.h
    h₀ := by
      change SSet.ι₀ ≫ HB.h = (r ≫ F) ≫ pullback.snd p' g'
      simpa only [r,F,pullback.map,Category.assoc,pullback.lift_snd,
        pullback.lift_snd_assoc] using HB.h₀
    h₁ := by
      change SSet.ι₁ ≫ HB.h = 𝟙 (pullback p' g') ≫ pullback.snd p' g'
      simpa only [Category.id_comp] using HB.h₁
    rel := by ext n x; exact (show False from x.1.property).elim }
  exact ⟨r,⟨pullbackHomotopy p' g' HA' HB' hHA⟩⟩

#print axioms exists_right_inverse
end LashofKanPullbackComparison
