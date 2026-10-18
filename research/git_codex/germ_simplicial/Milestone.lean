import RegularGermKan
import GeneralComparison

/-! Combined compatibility and terminal-axiom check. This file introduces no
new mathematical claim and is not counted as an additional proved module. -/

#check LashofRegularGermSSet.regular
#check LashofRegularGermSSet.restriction
#check LashofComparison.exists_comparison_of_homotopy_equivalences

#print axioms LashofRegularGermSSet.regular_kan
#print axioms LashofRegularGermSSet.index_zero_restriction_fibration
#print axioms LashofRegularGermSSet.index_one_restriction_fibration
#print axioms LashofRegularGermSSet.index_two_restriction_fibration
#print axioms LashofRegularGermSSet.index_three_restriction_fibration
#print axioms LashofComparison.exists_comparison_of_homotopy_equivalences
