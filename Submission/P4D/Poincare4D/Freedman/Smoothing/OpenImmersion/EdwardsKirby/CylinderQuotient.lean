import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderPasting
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section

/-! Descend the actual pasted cylinder to the actual period-eight circle product.
The quotient relation is the native AddCircle relation, not a kernel defined
from the desired output. Joint parameter continuity is retained. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function
open scoped ContinuousMap

abbrev PeriodCircle := AddCircle (8 : ℝ)
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]

def circleProjection : C(ℝ × X, PeriodCircle × X) :=
  ⟨fun z => ((z.1 : PeriodCircle), z.2),
    ((AddCircle.continuous_mk' (8 : ℝ)).comp continuous_fst).prodMk continuous_snd⟩

theorem circleProjection_eq_iff_orbit (u v : ℝ × X) :
    circleProjection u = circleProjection v ↔
      ∃ k : ℤ, u.2 = v.2 ∧ u.1 - v.1 = 8 * (k : ℝ) := by
  have hc : (u.1 : PeriodCircle) = v.1 ↔ ∃ k : ℤ, u.1 - v.1 = 8 * (k : ℝ) := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_comm, eq_comm]
  constructor
  · intro he
    obtain ⟨k, hk⟩ := hc.mp (congrArg Prod.fst he)
    exact ⟨k, congrArg (fun z : PeriodCircle × X => z.2) he, hk⟩
  · rintro ⟨k, hn, hk⟩
    exact Prod.ext (hc.mpr ⟨k, hk⟩) hn

def shortProjection : C(CylinderOrbitFibers.Short × X, PeriodCircle × X) :=
  ⟨fun z => (((z.1 : ℝ) : PeriodCircle), z.2), by fun_prop⟩

def shortCircleProjection : C(CylinderOrbitFibers.Short, PeriodCircle) :=
  ⟨fun t => ((t : ℝ) : PeriodCircle), by fun_prop⟩

theorem surjective_shortCircleProjection : Surjective shortCircleProjection := by
  intro θ
  have h : θ ∈ (fun t : ℝ => (t : PeriodCircle)) '' Icc (-4 : ℝ) 4 := by
    have he := AddCircle.coe_image_Icc_eq (8 : ℝ) (-4)
    norm_num at he
    rw [he]
    exact mem_univ _
  obtain ⟨t, ht, he⟩ := h
  exact ⟨⟨t, ht⟩, he⟩

theorem surjective_shortProjection : Surjective (shortProjection (X := X)) := by
  rintro ⟨θ, x⟩
  obtain ⟨t, ht⟩ := surjective_shortCircleProjection θ
  exact ⟨(t, x), Prod.ext ht rfl⟩

theorem isProperMap_shortProjection : IsProperMap (shortProjection (X := X)) :=
  shortCircleProjection.continuous.isProperMap.prodMap isProperMap_id

def totalShortProjection : C(P × (CylinderOrbitFibers.Short × X), P × (PeriodCircle × X)) :=
  ⟨fun z => (z.1, shortProjection z.2),
    continuous_fst.prodMk (shortProjection.continuous.comp continuous_snd)⟩

theorem isQuotientMap_totalShortProjection :
    IsQuotientMap (totalShortProjection (P := P) (X := X)) := by
  have hp : IsProperMap (totalShortProjection (P := P) (X := X)) :=
    isProperMap_id.prodMap isProperMap_shortProjection
  exact hp.isClosedMap.isQuotientMap hp.continuous
    ((surjective_id : Surjective (id : P → P)).prodMap surjective_shortProjection)

/-- The native source quotient identifies exactly the actual endpoint faces. -/
theorem shortProjection_eq_iff (u v : CylinderOrbitFibers.Short × X) :
    shortProjection u = shortProjection v ↔
    u = v ∨ (∃ x, u = CylinderOrbitFibers.top x ∧ v = CylinderOrbitFibers.bottom x) ∨
      (∃ x, u = CylinderOrbitFibers.bottom x ∧ v = CylinderOrbitFibers.top x) := by
  rw [show shortProjection u = shortProjection v ↔
      circleProjection ((u.1 : ℝ), u.2) = circleProjection ((v.1 : ℝ), v.2) from Iff.rfl,
    circleProjection_eq_iff_orbit]
  apply CylinderOrbitFibers.orbit_iff_eq_or_endpoints
    (fun q => ((q.1 : ℝ), q.2)) (fun q => ((q.1 : ℝ), q.2))
  · intro q r he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : ℝ × X => z.2) he)
  · intro q r he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : ℝ × X => z.2) he)
  · intro q
    simp
  · intro q hq
    rfl
  · intro q hq
    exact Prod.ext (by dsimp [CylinderOrbitFibers.raisePoint]; ring) rfl

variable [T2Space P] [T2Space X] [CompactSpace X] [ConnectedSpace X]

/-- The actual output and actual input have exactly the same circle-product fibres. -/
theorem cylinderPasted_projection_eq_iff (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (u v : CylinderOrbitFibers.Short × X) :
    circleProjection (cylinderPasted h hh (p, CylinderOrbitFibers.toLong u)) =
      circleProjection (cylinderPasted h hh (p, CylinderOrbitFibers.toLong v)) ↔
      shortProjection u = shortProjection v := by
  rw [circleProjection_eq_iff_orbit, cylinderPasted_orbit_iff h hh hδ hδsmall hopen hclose,
    shortProjection_eq_iff]

/-- The original h2 followed by projection, jointly in the same parameter. -/
def projectedCylinderPasted (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    C(P × (CylinderOrbitFibers.Short × X), PeriodCircle × X) :=
  ⟨fun z => circleProjection (cylinderPasted h hh (z.1, CylinderOrbitFibers.toLong z.2)),
    circleProjection.continuous.comp ((continuous_cylinderPasted h hh hδ
      (by linarith) hopen hclose).comp (by
        change Continuous (fun z : P × (CylinderOrbitFibers.Short × X) =>
          (z.1, ((⟨(z.2.1 : ℝ), z.2.1.property.1, le_trans z.2.1.property.2 (by norm_num)⟩ : CylinderImageStrip.Segment), z.2.2)))
        fun_prop))⟩

private theorem projectedCylinderPasted_factors (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    FactorsThrough (projectedCylinderPasted h hh hδ hδsmall hopen hclose)
      (totalShortProjection (P := P) (X := X)) := by
  rintro ⟨p, u⟩ ⟨q, v⟩ he
  have hp : p = q := congrArg Prod.fst he
  subst q
  exact (cylinderPasted_projection_eq_iff h hh hδ hδsmall hopen hclose p u v).mpr
    (congrArg Prod.snd he)

/-- Actual quotient descent; its value is determined on the entire closed cylinder. -/
def cylinderDescended (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    C(P × (PeriodCircle × X), PeriodCircle × X) :=
  isQuotientMap_totalShortProjection.lift
    (projectedCylinderPasted h hh hδ hδsmall hopen hclose)
    (projectedCylinderPasted_factors h hh hδ hδsmall hopen hclose)

theorem cylinderDescended_on_cylinder (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (u : CylinderOrbitFibers.Short × X) :
    cylinderDescended h hh hδ hδsmall hopen hclose (p, shortProjection u) =
      circleProjection (cylinderPasted h hh (p, CylinderOrbitFibers.toLong u)) := by
  exact ContinuousMap.congr_fun (isQuotientMap_totalShortProjection.lift_comp
    (projectedCylinderPasted h hh hδ hδsmall hopen hclose)
    (projectedCylinderPasted_factors h hh hδ hδsmall hopen hclose)) (p, u)

theorem injective_cylinderDescended (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    ∀ p, Injective (fun q => cylinderDescended h hh hδ hδsmall hopen hclose (p, q)) := by
  intro p u v he
  obtain ⟨u', rfl⟩ := surjective_shortProjection u
  obtain ⟨v', rfl⟩ := surjective_shortProjection v
  dsimp only at he
  rw [cylinderDescended_on_cylinder, cylinderDescended_on_cylinder] at he
  exact (cylinderPasted_projection_eq_iff h hh hδ hδsmall hopen hclose p u' v').mp he

end EdwardsKirbyPeriodization
