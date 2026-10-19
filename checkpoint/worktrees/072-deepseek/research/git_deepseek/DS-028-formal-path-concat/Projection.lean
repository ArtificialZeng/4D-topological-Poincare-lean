import Transport

noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace DS028

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]

/-- Project a full family total to the half-tagged family total, using the base point's half
membership. -/
def projectHalf (W : TopologicalSpace.Opens M) (h : ↥(leftHalf (P := P)) × W)
    (x : FamilyTotal (E := E) (P × unitInterval) M W)
    (hx : ((h.1.val, h.2) : (P × unitInterval) × W) = x.val.1) :
    FamilyTotal (E := E) (↥(leftHalf (P := P))) M W :=
  ⟨(((⟨h.1.val, h.1.property⟩ : ↥(leftHalf (P := P))), h.2), x.val.2), by
    show (h.2.val : M) = x.val.2.1
    rw [show (h.2.val : M) = x.val.1.2.val from congrArg (fun z => z.2.val) hx]
    exact x.property⟩

end DS028
