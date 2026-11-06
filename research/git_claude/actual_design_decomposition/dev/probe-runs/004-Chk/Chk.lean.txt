import DesignComplement
open Poincare4D
example : CompactSpace ActualSignedRamifiedDesignBridge.Parameters := inferInstance
example : T2Space ActualSignedRamifiedDesignBridge.Parameters := inferInstance
#print ActualSignedRamifiedDesignBridge.Parameters
#check @Homeomorph.symm_symm
example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : e.symm.symm = e := rfl
#check @Set.disjoint_image_iff
