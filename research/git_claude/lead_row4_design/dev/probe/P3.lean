import R4DAssembly
#check @MonoidAlgebra.single_right_injective
#check @MonoidAlgebra.single_right_inj
#check @MonoidAlgebra.single_apply
#check @MonoidAlgebra.single_injective
example (h1 : (MonoidAlgebra.single 1 (1 + 1 + 1) : MonoidAlgebra ℤ (Multiplicative (ZMod 1))) = MonoidAlgebra.single 1 1) : False := by
  have := MonoidAlgebra.single_right_inj.mp h1
  omega
