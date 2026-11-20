import I4CCollarHomotopy
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.Algebra.Category.ModuleCat.Colimits

noncomputable section
set_option autoImplicit false
open Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.ProperCobordism
open CategoryTheory CategoryTheory.Limits AlgebraicTopology

#print CappedCylinder
#print bottom
#print top
#check @TopCat.singularHomology₀Iso
#check @ModuleCat.coprodIsoDirectSum
#check @ModuleCat.coproductIsoDirectSum
