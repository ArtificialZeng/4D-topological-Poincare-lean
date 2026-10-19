import TimeMaps
import ClosedRepresentativePasting
import ClosedParameterRepresentatives

noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalHornAssembly

namespace DS028

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]
  {X : Set M}

/-- The left pasting piece: the adapter instantiated at the left half with `doubleLeft`. -/
def leftBMR {F : FormalRepresentative (E := E) (P × unitInterval) M Q X}
    {W : TopologicalSpace.Opens M} (hW : W ≤ F.domain) :
    BundleMapRepresentative
      (pullback (FamilyBundle (E := E) (P × unitInterval) M W)
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(parameterClosedBase (leftHalf (P := P)) W, (P × unitInterval) × W)))
      (tangentMicrobundle (E := E) (M := Q))
      (F.base.comp (closedParameterBase (leftHalf (P := P)) (doubleLeft (P := P)) hW)) :=
  closedParameterRepresentative (E := E) (H := P × unitInterval) (leftHalf (P := P))
    (doubleLeft (P := P)) F hW

/-- The right pasting piece. -/
def rightBMR {F : FormalRepresentative (E := E) (P × unitInterval) M Q X}
    {W : TopologicalSpace.Opens M} (hW : W ≤ F.domain) :
    BundleMapRepresentative
      (pullback (FamilyBundle (E := E) (P × unitInterval) M W)
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(parameterClosedBase (rightHalf (P := P)) W, (P × unitInterval) × W)))
      (tangentMicrobundle (E := E) (M := Q))
      (F.base.comp (closedParameterBase (rightHalf (P := P)) (doubleRight (P := P)) hW)) :=
  closedParameterRepresentative (E := E) (H := P × unitInterval) (rightHalf (P := P))
    (doubleRight (P := P)) F hW

end DS028
