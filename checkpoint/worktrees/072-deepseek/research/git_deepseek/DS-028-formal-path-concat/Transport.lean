import Reindex

noncomputable section
open Set Function
open LashofFormalSpatialGerms
open PunctureSmoothing PunctureSmoothing.Microbundle

namespace DS028

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
  {P : Type*} [TopologicalSpace P]
  {X : Set M}

/-- The left half of the parameter injects into the lifted cover. -/
def leftInto (W : TopologicalSpace.Opens M) : C(↥(leftHalf (P := P)) × W, ↥(liftLeft (P := P) W)) where
  toFun z := ⟨(z.1.val, z.2), z.1.property⟩
  continuous_toFun := by
    have h1 : Continuous (fun z : ↥(leftHalf (P := P)) × W => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hpair : Continuous (fun z : ↥(leftHalf (P := P)) × W => (z.1.val, z.2)) :=
      h1.prodMk continuous_snd
    exact Continuous.subtype_mk hpair _

/-- The right half of the parameter injects into the lifted cover. -/
def rightInto (W : TopologicalSpace.Opens M) : C(↥(rightHalf (P := P)) × W, ↥(liftRight (P := P) W)) where
  toFun z := ⟨(z.1.val, z.2), z.1.property⟩
  continuous_toFun := by
    have h1 : Continuous (fun z : ↥(rightHalf (P := P)) × W => z.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hpair : Continuous (fun z : ↥(rightHalf (P := P)) × W => (z.1.val, z.2)) :=
      h1.prodMk continuous_snd
    exact Continuous.subtype_mk hpair _

/-- The left base map into the full family base. -/
def leftBase (W : TopologicalSpace.Opens M) : C(↥(leftHalf (P := P)) × W, (P × unitInterval) × W) where
  toFun z := (z.1.val, z.2)
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

/-- The right base map into the full family base. -/
def rightBase (W : TopologicalSpace.Opens M) : C(↥(rightHalf (P := P)) × W, (P × unitInterval) × W) where
  toFun z := (z.1.val, z.2)
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd

/-- Rebuild a half family total as a full family total (same spatial point and fibre). -/
def rebuildTotal (W : TopologicalSpace.Opens M)
    (x : FamilyTotal (E := E) (↥(leftHalf (P := P))) M W) :
    FamilyTotal (E := E) (P × unitInterval) M W :=
  ⟨(((x.val.1.1.val, x.val.1.2)), x.val.2), x.property⟩

/-- Rebuilding is continuous. -/
theorem continuous_rebuildTotal (W : TopologicalSpace.Opens M) :
    Continuous (rebuildTotal (E := E) (P := P) W) := by
  have h1 : Continuous (fun x : FamilyTotal (E := E) (↥(leftHalf (P := P))) M W =>
      x.val.1.1.val) :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_fst.comp continuous_subtype_val))
  have h2 : Continuous (fun x : FamilyTotal (E := E) (↥(leftHalf (P := P))) M W =>
      x.val.1.2) :=
    continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
  have h3 : Continuous (fun x : FamilyTotal (E := E) (↥(leftHalf (P := P))) M W =>
      x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  exact Continuous.subtype_mk ((h1.prodMk h2).prodMk h3) _

end DS028
