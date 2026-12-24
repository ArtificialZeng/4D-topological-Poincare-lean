import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderQuotient

noncomputable section

/-! Exact identity normalization of the actual pasted and descended families.
Identity of the original family at a parameter is preserved pointwise. -/

noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyPeriodization
open Set Topology Function
open scoped ContinuousMap
variable {P X : Type*} [TopologicalSpace P] [T2Space P]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- At a parameter where the original map is the inclusion, the actual h2
is exactly the inclusion on the entire compact cylinder. -/
theorem cylinderPasted_eq_identity_at (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (hid : ∀ q : Cylinder X, h (p, q) = ((q.1 : ℝ), q.2))
    (t : Cylinder X) : cylinderPasted h hh (p, t) = ((t.1 : ℝ), t.2) := by
  classical
  let f := shiftedFamily h
  let hf := shiftedFamily_injective h hh
  let z := cylinderStretchedInput h (p, t)
  by_cases hz : z.val ∈ CompactEmbeddingFamily.Image f
  · let q := CompactEmbeddingFamily.inverse f hf ⟨z.val, hz⟩
    have he := CompactEmbeddingFamily.apply_inverse f hf ⟨z.val, hz⟩
    change ((h (p, q)).1 - 8, (h (p, q)).2) = CylinderStretch.barOmega (h (p, t)) at he
    rw [hid q, hid t] at he
    have hy : (q.1 : ℝ) = CylinderStretch.omega0.symm ((t.1 : ℝ) + 8) := by
      have he' := congrArg Prod.fst he
      change (q.1 : ℝ) - 8 = CylinderStretch.omega0.symm ((t.1 : ℝ) + 8) - 8 at he'
      linarith
    have hx : q.2 = t.2 := congrArg (fun z : ℝ × X => z.2) he
    have hout : cylinderPasted h hh (p, t) = f (p, CylinderStretch.cylinderW q) :=
      CompactEmbeddingFamily.pastedConjugation_of_mem f hf _ _ z hz
    rw [hout]
    change ((h (p, CylinderStretch.cylinderW q)).1 - 8,
      (h (p, CylinderStretch.cylinderW q)).2) = _
    rw [hid]
    change (CylinderStretch.omega0 (q.1 : ℝ) - 8, q.2) = _
    rw [hy, Homeomorph.apply_symm_apply, hx]
    exact Prod.ext (by ring) rfl
  · exact (CompactEmbeddingFamily.pastedConjugation_of_notMem f hf _ _ z hz).trans
      ((stretchedInput_eq_of_notMem h hδ hδsmall hopen hclose (p, t) hz).trans (hid t))

/-- Quotient descent retains every parameter at which the original h is identity. -/
theorem cylinderDescended_eq_identity_at (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (hid : ∀ q : Cylinder X, h (p, q) = ((q.1 : ℝ), q.2))
    (y : PeriodCircle × X) : cylinderDescended h hh hδ hδsmall hopen hclose (p, y) = y := by
  obtain ⟨t, rfl⟩ := surjective_shortProjection y
  rw [cylinderDescended_on_cylinder,
    cylinderPasted_eq_identity_at h hh hδ (by linarith) hopen hclose p hid]
  rfl
end EdwardsKirbyPeriodization
