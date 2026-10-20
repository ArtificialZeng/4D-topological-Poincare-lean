import CompensatedRetainedSide

/-!
Restriction to a smaller inward foot box leaves all five original coordinates
unchanged, including the independent inward coordinate and canonical anchor.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualCompensatedRetainedFoot

open Set Function Topology
open ActualHeightCompensatedFoot CompensatedRetainedSide

/-- The original coordinate inclusion into a wider inward foot box. -/
def inwardFootBoxInclusion {c e w r : ℝ} (hew : e ≤ w) :
    InwardFootBox c e r → InwardFootBox c w r := fun q =>
  ((⟨(q.1.1 : ℝ), by linarith [q.1.1.property.1],
      by linarith [q.1.1.property.2]⟩, q.1.2),
    ⟨(q.2 : ℝ), q.2.property.1, q.2.property.2.trans hew⟩)

@[simp] theorem inwardFootBoxInclusion_time {c e w r : ℝ} (hew : e ≤ w)
    (q : InwardFootBox c e r) :
    ((inwardFootBoxInclusion hew q).1.1 : ℝ) = (q.1.1 : ℝ) := rfl

@[simp] theorem inwardFootBoxInclusion_normal {c e w r : ℝ} (hew : e ≤ w)
    (q : InwardFootBox c e r) :
    (inwardFootBoxInclusion hew q).1.2 = q.1.2 := rfl

@[simp] theorem inwardFootBoxInclusion_inward {c e w r : ℝ} (hew : e ≤ w)
    (q : InwardFootBox c e r) :
    ((inwardFootBoxInclusion hew q).2 : ℝ) = (q.2 : ℝ) := rfl

@[fun_prop] theorem continuous_inwardFootBoxInclusion {c e w r : ℝ} (hew : e ≤ w) :
    Continuous (inwardFootBoxInclusion (c := c) (r := r) hew) := by
  unfold inwardFootBoxInclusion
  fun_prop

theorem inwardFootBoxInclusion_continuous {c e w r : ℝ} (hew : e ≤ w) :
    Continuous (inwardFootBoxInclusion (c := c) (r := r) hew) :=
  continuous_inwardFootBoxInclusion hew

theorem injective_inwardFootBoxInclusion {c e w r : ℝ} (hew : e ≤ w) :
    Injective (inwardFootBoxInclusion (c := c) (r := r) hew) := by
  intro q q' heq
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : InwardFootBox c w r => (z.1.1 : ℝ)) heq
    · exact congrArg (fun z : InwardFootBox c w r => z.1.2) heq
  · apply Subtype.ext
    exact congrArg (fun z : InwardFootBox c w r => (z.2 : ℝ)) heq

theorem isClosedEmbedding_inwardFootBoxInclusion {c e w r : ℝ} (hew : e ≤ w) :
    IsClosedEmbedding (inwardFootBoxInclusion (c := c) (r := r) hew) :=
  (continuous_inwardFootBoxInclusion hew).isClosedEmbedding
    (injective_inwardFootBoxInclusion hew)

/-- Inclusion preserves the actual anchor independently of nonnegativity proofs. -/
@[simp] theorem inwardFootBoxInclusion_anchor {c e w r : ℝ} (hew : e ≤ w)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hr hr' : 0 ≤ r) :
    inwardFootBoxInclusion hew (inwardFootAnchor c e r he hr) =
      inwardFootAnchor c w r hw hr' := rfl

end Poincare4D.ActualCompensatedRetainedFoot
