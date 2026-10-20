import ActualNativeSublevelExtension
import DifferentialGeometry.Topology.Attachment.Union

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.ActualLevelIsotopySlabExtension
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open RegularCollarAttachment

universe u v
variable {A : Type u} {B : Type v} [TopologicalSpace B]
  {X : Type} [TopologicalSpace X] {g : X→ℝ} {a b : ℝ}
  {I : CompactLevelIsotopy (level g b)}

/-- The REAL changed attaching map is E ∘ φ. No assertion identifies it with
φ. This is the existing proved lower-equivalence construction, in old→new
direction, with the genuine original sublevel extension. -/
def changedAttachmentHomeomorph (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) :
    AdjunctionSpace i φ≃ₜAdjunctionSpace i (E.homeo∘φ) :=
  (adjunctionHomeoOfLowerEquiv i φ E.homeo).symm

/-- Every old lower-copy point is sent by the ACTUAL sublevel map. -/
theorem changedAttachmentHomeomorph_lower (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) (x : SublevelSpace g b) :
    changedAttachmentHomeomorph E i φ (adjunctionLower φ x)=
      adjunctionLower (E.homeo∘φ) (E.homeo x) := rfl

/-- The entire actual cell copy is retained pointwise, not merely its core. -/
theorem changedAttachmentHomeomorph_cell (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) (q : B) :
    changedAttachmentHomeomorph E i φ (adjunctionCell i φ q)=
      adjunctionCell i (E.homeo∘φ) q := rfl

theorem changedAttachmentHomeomorph_inverse_lower (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) (x : SublevelSpace g b) :
    (changedAttachmentHomeomorph E i φ).symm (adjunctionLower (E.homeo∘φ) x)=
      adjunctionLower φ (E.homeo.symm x) := rfl

theorem changedAttachmentHomeomorph_inverse_cell (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) (q : B) :
    (changedAttachmentHomeomorph E i φ).symm (adjunctionCell i (E.homeo∘φ) q)=
      adjunctionCell i φ q := rfl

/-- The protected ORIGINAL low points agree as literal lower copies. The
ambient quotient types differ; this is the precise relative equality. -/
theorem changedAttachmentHomeomorph_protected_lower (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) (x : SublevelSpace g b) (hx : g x.val≤a) :
    changedAttachmentHomeomorph E i φ (adjunctionLower φ x)=
      adjunctionLower (E.homeo∘φ) x := by
  rw [changedAttachmentHomeomorph_lower,E.lower_fixed x hx]

/-- The complete cell image is genuinely preserved in BOTH directions. -/
theorem changedAttachmentHomeomorph_cell_range_iff (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) (z : AdjunctionSpace i φ) :
    changedAttachmentHomeomorph E i φ z∈range (adjunctionCell i (E.homeo∘φ))↔
      z∈range (adjunctionCell i φ) := by
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,(changedAttachmentHomeomorph E i φ).injective ?_⟩
    rw [changedAttachmentHomeomorph_cell]
    exact hq
  · rintro ⟨q,rfl⟩
    exact ⟨q,changedAttachmentHomeomorph_cell E i φ q |>.symm⟩

/-- Every lower-copy point remains a lower-copy point, in both directions. -/
theorem changedAttachmentHomeomorph_lower_range_iff (E : SublevelIsotopyExtension g a b I)
    (i : A→B) (φ : A→SublevelSpace g b) (z : AdjunctionSpace i φ) :
    changedAttachmentHomeomorph E i φ z∈range (adjunctionLower (i:=i) (E.homeo∘φ))↔
      z∈range (adjunctionLower (i:=i) φ) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨E.homeo.symm x,(changedAttachmentHomeomorph E i φ).injective ?_⟩
    rw [changedAttachmentHomeomorph_lower,Homeomorph.apply_symm_apply]
    exact hx
  · rintro ⟨x,rfl⟩
    exact ⟨E.homeo x,changedAttachmentHomeomorph_lower E i φ x |>.symm⟩

end Poincare4D.ActualLevelIsotopySlabExtension
