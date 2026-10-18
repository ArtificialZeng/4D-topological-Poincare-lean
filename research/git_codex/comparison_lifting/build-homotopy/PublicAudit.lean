import SimplicialHomotopyGroupoid

#print axioms LashofSimplicialHomotopy.mapFundamentalGroupoid_id
#print axioms LashofSimplicialHomotopy.mapFundamentalGroupoid_comp
#print axioms LashofSimplicialHomotopy.ofCombinatorialHomotopy
#print axioms LashofSimplicialHomotopy.ofHomotopy
#print axioms LashofSimplicialHomotopy.equivalenceOfHomotopies
#print axioms LashofSimplicialHomotopy.isEquivalence_map_of_homotopies

open CategoryTheory
universe u
example {X Y : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ X)
    (Hfg : SSet.Homotopy (f ≫ g) (𝟙 X))
    (Hgf : SSet.Homotopy (g ≫ f) (𝟙 Y)) :
    (SSet.mapFundamentalGroupoid f).IsEquivalence :=
  LashofSimplicialHomotopy.isEquivalence_map_of_homotopies f g Hfg Hgf
