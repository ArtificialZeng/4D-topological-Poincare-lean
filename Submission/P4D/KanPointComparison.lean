import Submission.P4D.Port436
import Submission.P4D.ComparisonGroupoid
import Submission.P4D.KanGroupoidLifting
import Submission.P4D.KanSingleEdge
import Submission.P4D.KanExactEdge
import Submission.P4D.SimplicialHomotopyGroupoid

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! The point case of the actual simplicial comparison. First construct a
comparison in the fundamental groupoids, then correct its representative by
a genuine Kan triangle lift to preserve the originally selected base edge. -/

noncomputable section
open CategoryTheory SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen

namespace LashofComparison
universe u

private theorem homMk_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (e : Edge x y) (h₀ : x = x') (h₁ : y = y') :
    FundamentalGroupoid.homMk (e.ofEq h₀ h₁) =
      eqToHom (congrArg FundamentalGroupoid.mk h₀.symm) ≫
        FundamentalGroupoid.homMk e ≫
        eqToHom (congrArg FundamentalGroupoid.mk h₁) := by
  subst x'
  subst y'
  have he : e.ofEq rfl rfl = e := Edge.ext rfl
  simp [he]

theorem exists_point_comparison_class
    {A₁ A₂ B₁ B₂ : SSet.{u}} [KanComplex B₁]
    (p : A₁ ⟶ A₂) (q : B₁ ⟶ B₂) (d₁ : A₁ ⟶ B₁) (d₂ : A₂ ⟶ B₂)
    [Fibration p] [(mapFundamentalGroupoid d₁).EssSurj]
    [(mapFundamentalGroupoid d₂).Full] [(mapFundamentalGroupoid d₂).Faithful]
    (square : p ≫ d₂ = d₁ ≫ q)
    (a₂ : A₂ _⦋0⦌) (b₁ : B₁ _⦋0⦌)
    (h₂ : Edge (d₂.app _ a₂) (q.app _ b₁)) :
    ∃ (a₁ : A₁ _⦋0⦌) (_ha : p.app _ a₁ = a₂)
      (h₁ : Edge (d₁.app _ a₁) b₁)
      (hs : q.app _ (d₁.app _ a₁) = d₂.app _ a₂),
      FundamentalGroupoid.homMk ((h₁.map q).ofEq hs rfl) =
        FundamentalGroupoid.homMk h₂ := by
  have sq : mapFundamentalGroupoid p ⋙ mapFundamentalGroupoid d₂ =
      mapFundamentalGroupoid d₁ ⋙ mapFundamentalGroupoid q := by
    rw [← LashofSimplicialHomotopy.mapFundamentalGroupoid_comp,
      ← LashofSimplicialHomotopy.mapFundamentalGroupoid_comp,square]
  obtain ⟨a₁,ha,h₁,hproj⟩ := exists_comparison_lift
    (mapFundamentalGroupoid p) (mapFundamentalGroupoid q)
    (mapFundamentalGroupoid d₁) (mapFundamentalGroupoid d₂)
    (eqToIso sq) (kan_hasIsoLifting p)
    (FundamentalGroupoid.mk a₂) (FundamentalGroupoid.mk b₁)
    (asIso (FundamentalGroupoid.homMk h₂))
  obtain ⟨a₁,rfl⟩ := FundamentalGroupoid.mk_surjective a₁
  have ha₀ : p.app _ a₁ = a₂ := congrArg Truncated.FundamentalGroupoid.pt ha
  obtain ⟨e,he⟩ := LashofKanRepresentatives.homMk_surjective h₁.hom
  have hsq : d₂.app _ (p.app _ a₁) = q.app _ (d₁.app _ a₁) :=
    congrArg (fun f => f.app _ a₁) square
  let hs := hsq.symm.trans (congrArg (d₂.app _) ha₀)
  refine ⟨a₁,ha₀,e,hs,?_⟩
  have hp := congrArg Iso.hom hproj
  simp only [Iso.trans_hom,Functor.mapIso_hom,eqToIso.hom,asIso_hom] at hp
  rw [← he] at hp
  have hp' := congrArg (fun f =>
    eqToHom (congrArg (mapFundamentalGroupoid d₂).obj ha.symm) ≫ f) hp
  rw [homMk_ofEq]
  simpa [eqToHom_map,← Category.assoc] using hp'

/-- Comparison at one point, retaining the actual original base edge, from
the categorical comparison hypotheses and genuine vertical Kan fibrations. -/
theorem exists_point_comparison_exact
    {A₁ A₂ B₁ B₂ : SSet.{u}} [KanComplex B₁] [KanComplex B₂]
    (p : A₁ ⟶ A₂) (q : B₁ ⟶ B₂) (d₁ : A₁ ⟶ B₁) (d₂ : A₂ ⟶ B₂)
    [Fibration p] [Fibration q] [(mapFundamentalGroupoid d₁).EssSurj]
    [(mapFundamentalGroupoid d₂).Full] [(mapFundamentalGroupoid d₂).Faithful]
    (square : p ≫ d₂ = d₁ ≫ q)
    (a₂ : A₂ _⦋0⦌) (b₁ : B₁ _⦋0⦌)
    (h₂ : Edge (d₂.app _ a₂) (q.app _ b₁)) :
    ∃ (a₁ : A₁ _⦋0⦌) (_ha : p.app _ a₁ = a₂)
      (h₁ : Edge (d₁.app _ a₁) b₁), (h₁.map q).edge = h₂.edge := by
  obtain ⟨a₁,ha,e,hs,hclass⟩ := exists_point_comparison_class p q d₁ d₂ square a₂ b₁ h₂
  let b := h₂.ofEq hs.symm rfl
  have hb : FundamentalGroupoid.homMk (e.map q) = FundamentalGroupoid.homMk b := by
    rw [homMk_ofEq] at hclass
    have hh := congrArg (fun f => eqToHom (congrArg FundamentalGroupoid.mk hs) ≫ f) hclass
    simpa [b,homMk_ofEq,← Category.assoc] using hh
  obtain ⟨e',he',_⟩ := LashofKanExactEdge.exists_exact_edge_lift q e b hb
  exact ⟨a₁,ha,e',congrArg Edge.edge he'⟩

/-- Lashof's comparison conclusion for a point parameter. The horizontal
equivalence hypotheses are supplied as actual simplicial inverse homotopies;
the vertical maps are actual Kan fibrations. No desired extension is assumed. -/
theorem exists_point_comparison_of_homotopy_equivalences
    {A₁ A₂ B₁ B₂ : SSet.{u}} [KanComplex B₁] [KanComplex B₂]
    (p : A₁ ⟶ A₂) (q : B₁ ⟶ B₂) [Fibration p] [Fibration q]
    (d₁ : A₁ ⟶ B₁) (r₁ : B₁ ⟶ A₁)
    (H₁ : SSet.Homotopy (d₁ ≫ r₁) (𝟙 A₁))
    (G₁ : SSet.Homotopy (r₁ ≫ d₁) (𝟙 B₁))
    (d₂ : A₂ ⟶ B₂) (r₂ : B₂ ⟶ A₂)
    (H₂ : SSet.Homotopy (d₂ ≫ r₂) (𝟙 A₂))
    (G₂ : SSet.Homotopy (r₂ ≫ d₂) (𝟙 B₂))
    (square : p ≫ d₂ = d₁ ≫ q)
    (a₂ : A₂ _⦋0⦌) (b₁ : B₁ _⦋0⦌)
    (h₂ : Edge (d₂.app _ a₂) (q.app _ b₁)) :
    ∃ (a₁ : A₁ _⦋0⦌) (_ha : p.app _ a₁ = a₂)
      (h₁ : Edge (d₁.app _ a₁) b₁), (h₁.map q).edge = h₂.edge := by
  letI := LashofSimplicialHomotopy.isEquivalence_map_of_homotopies d₁ r₁ H₁ G₁
  letI := LashofSimplicialHomotopy.isEquivalence_map_of_homotopies d₂ r₂ H₂ G₂
  exact exists_point_comparison_exact p q d₁ d₂ square a₂ b₁ h₂

end LashofComparison

#print axioms LashofComparison.exists_point_comparison_class
#print axioms LashofComparison.exists_point_comparison_exact
#print axioms LashofComparison.exists_point_comparison_of_homotopy_equivalences
