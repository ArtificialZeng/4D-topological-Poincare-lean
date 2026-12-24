import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderTorusHomeomorph

noncomputable section

/-! The actual pasted and descended maps agree with the original cylinder
embedding on the central slab. This is literal equality, not an estimate. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

variable {P X : Type*} [TopologicalSpace P] [T2Space P]
  [TopologicalSpace X] [T2Space X] [CompactSpace X]

/-- The shifted image lies below the actual central input. The entire central
slab therefore belongs to the unchanged branch of the original paste. -/
theorem cylinderPasted_central (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδsmall : δ ≤ 1 / 12)
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (q : Cylinder X) (hq : -2 ≤ (q.1 : ℝ)) :
    cylinderPasted h hh (p, q) = h (p, q) := by
  have hc := abs_le.mp (hclose p q)
  have hb : CylinderStretch.barOmega (h (p, q)) = h (p, q) :=
    CylinderStretch.barOmega_high _ (by linarith)
  have hz : (cylinderStretchedInput h (p, q)).val ∉
      CompactEmbeddingFamily.Image (shiftedFamily h) := by
    rintro ⟨⟨p', r⟩, he⟩
    have hp : p' = p := congrArg Prod.fst he
    subst p'
    have hy := congrArg (fun z : P × (ℝ × X) => z.2.1) he
    change (h (p, r)).1 - 8 = (CylinderStretch.barOmega (h (p, q))).1 at hy
    rw [hb] at hy
    have hr := (abs_le.mp (hclose p r)).2
    linarith [r.1.property.2]
  exact (CompactEmbeddingFamily.pastedConjugation_of_notMem _ _ _ _ _ hz).trans hb

variable [ConnectedSpace X]

/-- The native quotient descent retains the original map on the central slab. -/
theorem cylinderDescended_central (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (u : CylinderOrbitFibers.Short × X) (hu : -2 ≤ (u.1 : ℝ)) :
    cylinderDescended h hh hδ hδsmall hopen hclose (p, shortProjection u) =
      circleProjection (h (p, CylinderOrbitFibers.toLong u)) := by
  rw [cylinderDescended_on_cylinder,
    cylinderPasted_central h hh (by linarith) hclose p _ hu]

/-- The actual torus homeomorphism, without an input openness certificate,
agrees with the original cylinder family on its whole central slab. -/
theorem cylinderTorusHomeomorph_central
    (m : ℕ) (h : C(P × Cylinder (TorusBase m), ℝ × TorusBase m))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (u : CylinderOrbitFibers.Short × TorusBase m)
    (hu : -2 ≤ (u.1 : ℝ)) :
    cylinderTorusHomeomorph m h hh hδ hδsmall hclose p (shortProjection u) =
      circleProjection (h (p, CylinderOrbitFibers.toLong u)) := by
  rw [cylinderTorusHomeomorph_on_cylinder,
    cylinderPasted_central h hh (by linarith) hclose p _ hu]

end EdwardsKirbyPeriodization
