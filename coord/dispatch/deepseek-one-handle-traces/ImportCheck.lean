import LashofHandleContract
set_option autoImplicit false
open Set Poincare4D LashofHandleContract
#check Euclidean4
#check transverse
#check continuous_transverse
#check attaching
#check attachingPoint_mem
#check (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Euclidean4)
#check (-EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : Euclidean4)
#check PiLp.continuous_apply
#check isClosed_eq
#check isClosed_le
#print transverse
#print attaching
#print axioms LashofHandleContract.continuous_transverse
#print axioms LashofHandleContract.attachingPoint_mem
