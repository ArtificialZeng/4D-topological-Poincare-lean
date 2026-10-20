import ActualNativeRegularCollar
import ProtectedFiniteOriginalData

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.BufferedFiniteCriticalAttachments
open ProperCobordism ProperJointHandles OrderedInteriorSlabs
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open RegularCollarAttachment FiniteCommonCriticalAttachments

variable {P : Type} [TopologicalSpace P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a s : ℝ}
  {Y : Type} [TopologicalSpace Y] (e : Y≃ₜSublevelSpace g a)
  (has : a<s) (C : NativeCollarData U g a s has.le)

/-- The only attachment to the previous source is the genuine old-point face
map transported along the ALREADY KNOWN previous realization. -/
def collarAttaching : level g a→Y := e.symm ∘ attaching g a
abbrev collarSource := AdjunctionSpace (face g a s has.le) (collarAttaching e)

def collarHomeo : collarSource e has≃ₜSublevelSpace g s :=
  (adjunctionHomeoOfLowerEquiv (face g a s has.le) (attaching g a) e.symm).trans
    C.realization.homeo

theorem collarHomeo_lower (x : Y) :
    (collarHomeo e has C (adjunctionLower (collarAttaching e) x)).val=(e x).val := by
  change (C.realization.homeo (adjunctionLower (attaching g a) (e x))).val=(e x).val
  exact C.realization.lower_value (e x)

theorem collarHomeo_cell (q : collar g a s) :
    (collarHomeo e has C
      (adjunctionCell (face g a s has.le) (collarAttaching e) q)).val=(C.product.homeo q).val := by
  change (C.realization.homeo (adjunctionCell (face g a s has.le) (attaching g a) q)).val=_
  exact C.realization.collar_value q

def collarTrace (Q : Set (CappedCylinder (U:Set P))) : Set (collarSource e has) :=
  adjunctionLower (collarAttaching e) '' {x | (e x).val∈Q} ∪
    adjunctionCell (face g a s has.le) (collarAttaching e) '' {q | q.1.val∈Q}

theorem collarHomeo_trace (Q : Set (CappedCylinder (U:Set P)))
    (hQ : ∀q, (C.product.homeo q).val∈Q ↔ q.1.val∈Q) (z : collarSource e has) :
    (collarHomeo e has C z).val∈Q ↔ z∈collarTrace e has Q := by
  constructor
  · intro hz
    rcases Quot.exists_rep z with ⟨r,rfl⟩
    cases r with
    | inl q =>
      change (collarHomeo e has C
        (adjunctionCell (face g a s has.le) (collarAttaching e) q)).val∈Q at hz
      rw [collarHomeo_cell] at hz
      exact Or.inr ⟨q,(hQ q).mp hz,rfl⟩
    | inr x =>
      change (collarHomeo e has C (adjunctionLower (collarAttaching e) x)).val∈Q at hz
      rw [collarHomeo_lower] at hz
      exact Or.inl ⟨x,hz,rfl⟩
  · rintro (⟨x,hx,rfl⟩|⟨q,hq,rfl⟩)
    · rwa [collarHomeo_lower]
    · rw [collarHomeo_cell]
      exact (hQ q).mpr hq

/-- The source contains the full regular product collar. The base-coordinate
inverse belongs only to this already constructed seed; the actual old-source
transition below is separately DEFINED using literal lower copies. -/
def bufferedInitialStage : CommonStage U g s s where
  carrier := collarSource e has
  topology := inferInstance
  homeo := collarHomeo e has C
  base := (collarHomeo e has C).symm
  base_continuous := (collarHomeo e has C).symm.continuous
  bottomTrace := collarTrace e has (range (bottom (U:Set P)))
  topTrace := collarTrace e has (range (top (U:Set P)))
  ends := fun z => ⟨collarHomeo_trace e has C _ C.bottom_collar z,
    collarHomeo_trace e has C _ C.top_collar z⟩
  depth := a
  depth_lt := has
  deep_fixed := fun x _ => congrArg Subtype.val ((collarHomeo e has C).apply_symm_apply x)

theorem bufferedInitial_lower (x : Y) :
    adjunctionLower (i:=face g a s has.le) (collarAttaching e) x=
      (bufferedInitialStage e has C).base ⟨(e x).val,(e x).property.trans has.le⟩ := by
  apply (collarHomeo e has C).injective
  change collarHomeo e has C _=(collarHomeo e has C)
    ((collarHomeo e has C).symm _)
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (collarHomeo_lower e has C x)

end Poincare4D.BufferedFiniteCriticalAttachments
