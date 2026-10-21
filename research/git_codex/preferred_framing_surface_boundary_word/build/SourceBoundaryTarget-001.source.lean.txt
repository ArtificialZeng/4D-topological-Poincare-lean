import ActualSeifertAbelianConsumer

/-! Exact final theorem TYPE ONLY. No proof, axiom or new assumption. -/
set_option autoImplicit false
open Poincare4D.ActualCorrectedLongitudeAbelianNull
#check (∀ s : Bool, SourceBoundaryAbelianNull s)
#print SourceBoundaryAbelianNull
#check @sourceBoundaryElement
#check @sourceBoundaryCircle
#check @correctedLongitude_abelian_null_of_source_boundary
