import FormalGermSSet

noncomputable section
open CategoryTheory
variable (E E' : Type*) [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [TopologicalSpace E'] [AddCommGroup E'] [IsTopologicalAddGroup E']
  (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] [ChartedSpace E' M] [ChartedSpace E' Q]
  (X : Set M)
/-- Exact unweakened target type only; this declaration is not a proof. -/
def ModelIsoContract : Type _ :=
  LashofFormalGermSSet.formal (E := E) M Q X ≅
    LashofFormalGermSSet.formal (E := E') M Q X
#check ModelIsoContract
