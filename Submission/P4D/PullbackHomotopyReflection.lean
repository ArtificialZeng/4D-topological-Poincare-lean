import Submission.P4D.Port436
import Submission.P4D.PullbackHomotopyTools

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalClosed SSet HomotopicalAlgebra
open SSet.modelCategoryQuillen LashofMappingParameters
open scoped Simplicial
namespace LashofKanPullbackComparison

/-- A homotopy of the images in the strict pullback is reflected to a genuine
homotopy of the original maps. The two separately lifted component classes
are made literally compatible by an actual Kan edge correction. -/
theorem reflects_homotopy
    {A B C A' B' C' : SSet.{u}}
    [KanComplex A] [KanComplex B] [KanComplex C]
    (p : A ⟶ C) (g : B ⟶ C) (p' : A' ⟶ C') (g' : B' ⟶ C')
    [Fibration p]
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (ha : InverseData a) (hb : InverseData b) (hc : InverseData c)
    (sqA : p ≫ c = a ≫ p') (sqB : g ≫ c = b ≫ g')
    {K : SSet.{u}} (u₀ u₁ : K ⟶ pullback p g)
    (H : SSet.Homotopy
      (u₀ ≫ pullback.map p g p' g' a b c sqA sqB)
      (u₁ ≫ pullback.map p g p' g' a b c sqA sqB)) :
    Nonempty (SSet.Homotopy u₀ u₁) := by
  let HA' : SSet.Homotopy ((u₀ ≫ pullback.fst p g) ≫ a)
      ((u₁ ≫ pullback.fst p g) ≫ a) := {
    h := H.h ≫ pullback.fst p' g'
    h₀ := by
      change SSet.ι₀ ≫ (H.h ≫ pullback.fst p' g') = (u₀ ≫ pullback.fst p g) ≫ a
      rw [← Category.assoc,H.h₀]
      simp only [pullback.map,Category.assoc,pullback.lift_fst]
    h₁ := by
      change SSet.ι₁ ≫ (H.h ≫ pullback.fst p' g') = (u₁ ≫ pullback.fst p g) ≫ a
      rw [← Category.assoc,H.h₁]
      simp only [pullback.map,Category.assoc,pullback.lift_fst]
    rel := by ext n x; exact (show False from x.1.property).elim }
  let HB' : SSet.Homotopy ((u₀ ≫ pullback.snd p g) ≫ b)
      ((u₁ ≫ pullback.snd p g) ≫ b) := {
    h := H.h ≫ pullback.snd p' g'
    h₀ := by
      change SSet.ι₀ ≫ (H.h ≫ pullback.snd p' g') = (u₀ ≫ pullback.snd p g) ≫ b
      rw [← Category.assoc,H.h₀]
      simp only [pullback.map,Category.assoc,pullback.lift_snd]
    h₁ := by
      change SSet.ι₁ ≫ (H.h ≫ pullback.snd p' g') = (u₁ ≫ pullback.snd p g) ≫ b
      rw [← Category.assoc,H.h₁]
      simp only [pullback.map,Category.assoc,pullback.lift_snd]
    rel := by ext n x; exact (show False from x.1.property).elim }
  obtain ⟨HA,hA⟩ := exists_homotopy_preimage_class a ha HA'
  obtain ⟨HB,hB⟩ := exists_homotopy_preimage_class b hb HB'
  have hAarrow : (mapFundamentalGroupoid ((ihom K).map a)).mapArrow.obj (pathArrow HA) =
      pathArrow HA' := congrArg Arrow.mk hA
  have hBarrow : (mapFundamentalGroupoid ((ihom K).map b)).mapArrow.obj (pathArrow HB) =
      pathArrow HB' := congrArg Arrow.mk hB
  have htarget : pathArrow (post HA' p') = pathArrow (post HB' g') := by
    apply pathArrow_eq_of_hom_eq
    change (H.h ≫ pullback.fst p' g') ≫ p' = (H.h ≫ pullback.snd p' g') ≫ g'
    rw [Category.assoc,Category.assoc,pullback.condition]
  let HC : SSet.Homotopy ((u₀ ≫ pullback.fst p g) ≫ p)
      ((u₁ ≫ pullback.fst p g) ≫ p) := {
    h := HB.h ≫ g
    h₀ := by
      change SSet.ι₀ ≫ (HB.h ≫ g) = (u₀ ≫ pullback.fst p g) ≫ p
      rw [← Category.assoc,HB.h₀]
      simp only [Category.assoc,pullback.condition]
    h₁ := by
      change SSet.ι₁ ≫ (HB.h ≫ g) = (u₁ ≫ pullback.fst p g) ≫ p
      rw [← Category.assoc,HB.h₁]
      simp only [Category.assoc,pullback.condition]
    rel := by ext n x; exact (show False from x.1.property).elim }
  have hHC : pathArrow HC = pathArrow (post HB g) := pathArrow_eq_of_hom_eq HC (post HB g) rfl
  have hmap : (mapFundamentalGroupoid ((ihom K).map c)).mapArrow.obj (pathArrow (post HA p)) =
      (mapFundamentalGroupoid ((ihom K).map c)).mapArrow.obj (pathArrow HC) := by
    rw [hHC,← pathArrow_post HA p,← pathArrow_post HB g,
      mapArrow_comp,mapArrow_comp,sqA,sqB,← mapArrow_comp,← mapArrow_comp,
      hAarrow,hBarrow,pathArrow_post,pathArrow_post]
    exact htarget
  let FC := mapFundamentalGroupoid ((ihom K).map c)
  let : FC.IsEquivalence := hc.mappingGroupoid_isEquivalence K
  have hclass : FundamentalGroupoid.homMk (homotopyEdge (post HA p)) =
      FundamentalGroupoid.homMk (homotopyEdge HC) := by
    apply FC.map_injective
    exact (Arrow.mk_injective _ _) hmap
  have hexact : FundamentalGroupoid.homMk ((homotopyEdge HA).map ((ihom K).map p)) =
      FundamentalGroupoid.homMk (homotopyEdge HC) := by
    rw [homotopyEdge_post]
    exact hclass
  obtain ⟨e,he,_⟩ := LashofKanExactEdge.exists_exact_edge_lift
    ((ihom K).map p) (homotopyEdge HA) (homotopyEdge HC) hexact
  let HA₀ := edgeHomotopy e
  have hprojection : HA₀.h ≫ p = HC.h := by
    apply (homotopyEdge_map_edge_eq_iff HA₀ HC p).mp
    change ((homotopyEdge (edgeHomotopy e)).map ((ihom K).map p)).edge = _
    rw [homotopyEdge_edgeHomotopy,he]
  exact ⟨pullbackHomotopy p g HA₀ HB hprojection⟩

#print axioms reflects_homotopy
end LashofKanPullbackComparison
