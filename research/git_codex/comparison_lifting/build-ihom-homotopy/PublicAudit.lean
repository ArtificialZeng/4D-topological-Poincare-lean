import InternalHomHomotopy

#print axioms LashofSimplicialHomotopy.mapInternalHom

open CategoryTheory
universe u
example {X Y : SSet.{u}} (K : SSet.{u}) {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    SSet.Homotopy ((ihom K).map f) ((ihom K).map g) :=
  LashofSimplicialHomotopy.mapInternalHom K H
