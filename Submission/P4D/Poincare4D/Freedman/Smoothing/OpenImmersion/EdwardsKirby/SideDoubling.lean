import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.HandleCollarStraightening
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderInteriorOpen

noncomputable section

/-! Actual spatial doubling in the fixed attaching-side coordinate. The map
on the inside may mix every coordinate; no side-preserving product-family
assumption is used. The extension by identity is constructed and proved
continuous and injective before applying the existing manifold IoD theorem. -/

noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyRelativeHandle
open Set Topology Function
open scoped ContinuousMap
open CylinderImageStrip

local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩

variable {X : Type*} [TopologicalSpace X]

private def realSide : C(ℝ, Side) :=
  ⟨projIcc (-1 : ℝ) 1 (by norm_num), continuous_projIcc⟩

private theorem realSide_val {b : ℝ} (hb : |b| ≤ 1) : (realSide b : ℝ) = b := by
  simp only [realSide, ContinuousMap.coe_mk, projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1)
    (abs_le.mp hb)]

/-- Forget only the actual side subtype, leaving both other coordinates intact. -/
def includeCylinderTarget : C(ℝ × (Side × X), ℝ × (ℝ × X)) :=
  ⟨fun p => (p.1, ((p.2.1 : ℝ), p.2.2)), by fun_prop⟩

private theorem injective_includeCylinderTarget :
    Injective (includeCylinderTarget (X := X)) := by
  intro p q h
  apply Prod.ext
  · exact congrArg (fun r : ℝ × (ℝ × X) => r.1) h
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun r : ℝ × (ℝ × X) => r.2.1) h)
    · exact congrArg (fun r : ℝ × (ℝ × X) => r.2.2) h

private def normalizeCylinder : C(Segment × (ℝ × X), Segment × (Side × X)) :=
  ⟨fun p => (p.1, (realSide p.2.1, p.2.2)), by
    exact continuous_fst.prodMk
      ((realSide.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))⟩

private def doubleCylinderValue (h : C(Segment × (Side × X), ℝ × (Side × X)))
    (p : Segment × (ℝ × X)) : ℝ × (ℝ × X) :=
  if |p.2.1| ≤ 1 then includeCylinderTarget (h (normalizeCylinder p))
  else ((p.1 : ℝ), p.2)

/-- Fixed sides are original geometric input, not openness or a desired double. -/
def FixesCylinderSides (h : C(Segment × (Side × X), ℝ × (Side × X))) : Prop :=
  ∀ p, |(p.2.1 : ℝ)| = 1 → h p = ((p.1 : ℝ), p.2)

private theorem doubleCylinder_edge
    (h : C(Segment × (Side × X), ℝ × (Side × X)))
    (hfix : FixesCylinderSides h) (p : Segment × (ℝ × X)) (hp : |p.2.1| = 1) :
    includeCylinderTarget (h (normalizeCylinder p)) = ((p.1 : ℝ), p.2) := by
  have hs : |((normalizeCylinder p).2.1 : ℝ)| = 1 := by
    change |(realSide p.2.1 : ℝ)| = 1
    rw [realSide_val hp.le, hp]
  rw [hfix _ hs]
  change ((p.1 : ℝ), ((realSide p.2.1 : ℝ), p.2.2)) = _
  apply Prod.ext
  · rfl
  · exact Prod.ext (realSide_val hp.le) rfl

private theorem continuous_doubleCylinderValue
    (h : C(Segment × (Side × X), ℝ × (Side × X)))
    (hfix : FixesCylinderSides h) : Continuous (doubleCylinderValue h) := by
  exact (includeCylinderTarget.continuous.comp (h.continuous.comp normalizeCylinder.continuous)).if_le
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    ((continuous_fst.comp continuous_snd).abs) continuous_const
    (doubleCylinder_edge h hfix)

/-- An actual continuous extension over the whole real side coordinate. -/
def doubleCylinder (h : C(Segment × (Side × X), ℝ × (Side × X)))
    (hfix : FixesCylinderSides h) : C(Segment × (ℝ × X), ℝ × (ℝ × X)) :=
  ⟨doubleCylinderValue h, continuous_doubleCylinderValue h hfix⟩

theorem doubleCylinder_on_original
    (h : C(Segment × (Side × X), ℝ × (Side × X)))
    (hfix : FixesCylinderSides h) (p : Segment × (Side × X)) :
    doubleCylinder h hfix (p.1, ((p.2.1 : ℝ), p.2.2)) = includeCylinderTarget (h p) := by
  have hb : |(p.2.1 : ℝ)| ≤ 1 := abs_le.mpr p.2.1.property
  change doubleCylinderValue h _ = _
  rw [doubleCylinderValue, ite_eq_left hb]
  congr 2
  apply Prod.ext
  · rfl
  · exact Prod.ext (Subtype.ext (realSide_val hb)) rfl

theorem injective_doubleCylinder
    (h : C(Segment × (Side × X), ℝ × (Side × X)))
    (hinj : Injective h) (hfix : FixesCylinderSides h) :
    Injective (doubleCylinder h hfix) := by
  intro p q hpq
  change doubleCylinderValue h p = doubleCylinderValue h q at hpq
  unfold doubleCylinderValue at hpq
  split_ifs at hpq with hp hq hq
  · have he := hinj (injective_includeCylinderTarget hpq)
    apply Prod.ext
    · exact congrArg (fun r : Segment × (Side × X) => r.1) he
    · apply Prod.ext
      · have hb := congrArg (fun r : Segment × (Side × X) => (r.2.1 : ℝ)) he
        change (realSide p.2.1 : ℝ) = (realSide q.2.1 : ℝ) at hb
        rwa [realSide_val hp, realSide_val hq] at hb
      · exact congrArg (fun r : Segment × (Side × X) => r.2.2) he
  · have hb : |((h (normalizeCylinder p)).2.1 : ℝ)| ≤ 1 :=
      abs_le.mpr (h (normalizeCylinder p)).2.1.property
    have he := congrArg (fun r : ℝ × (ℝ × X) => r.2.1) hpq
    change ((h (normalizeCylinder p)).2.1 : ℝ) = q.2.1 at he
    exact False.elim (hq (by rw [← he]; exact hb))
  · have hb : |((h (normalizeCylinder q)).2.1 : ℝ)| ≤ 1 :=
      abs_le.mpr (h (normalizeCylinder q)).2.1.property
    have he := congrArg (fun r : ℝ × (ℝ × X) => r.2.1) hpq
    change p.2.1 = ((h (normalizeCylinder q)).2.1 : ℝ) at he
    exact False.elim (hp (by rw [he]; exact hb))
  · apply Prod.ext
    · exact Subtype.ext (congrArg (fun r : ℝ × (ℝ × X) => r.1) hpq)
    · exact congrArg (fun r : ℝ × (ℝ × X) => r.2) hpq

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X]
include E

/-- The genuine geometric openness premise needed by relative cylinder
periodization follows from constructed doubling and existing native IoD. -/
theorem isOpen_image_sourceInterior_side
    (h : C(Segment × (Side × X), ℝ × (Side × X)))
    (hinj : Injective h) (hfix : FixesCylinderSides h) :
    IsOpen (h '' sourceInterior (Side × X)) := by
  let : ChartedSpace (ℝ × E) (ℝ × X) :=
    inferInstanceAs (ChartedSpace (ModelProd ℝ E) (ℝ × X))
  have hopen := CylinderInteriorOpen.isOpen_image_sourceInterior (E := ℝ × E)
    (doubleCylinder h hfix) (injective_doubleCylinder h hinj hfix)
  have heq : h '' sourceInterior (Side × X) =
      includeCylinderTarget ⁻¹' (doubleCylinder h hfix '' sourceInterior (ℝ × X)) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ((p.2.1 : ℝ), p.2.2)), hp, doubleCylinder_on_original h hfix p⟩
    · rintro ⟨p, hp, he⟩
      by_cases hb : |p.2.1| ≤ 1
      · let q : Segment × (Side × X) := (p.1, (⟨p.2.1, abs_le.mp hb⟩, p.2.2))
        refine ⟨q, hp, injective_includeCylinderTarget ?_⟩
        have hc := doubleCylinder_on_original h hfix q
        exact hc.symm.trans he
      · change doubleCylinderValue h p = includeCylinderTarget y at he
        rw [doubleCylinderValue, ite_eq_right hb] at he
        have hs := congrArg (fun r : ℝ × (ℝ × X) => r.2.1) he
        exact False.elim (hb (by rw [hs]; exact abs_le.mpr y.2.1.property))
  rw [heq]
  exact hopen.preimage includeCylinderTarget.continuous

/-- The compact side-cylinder range is really open. This will supply the
surjectivity step of the relative torus consumer. -/
theorem isOpen_range_side_selfMap (f : C(Side × X, Side × X))
    (hinj : Injective f) (hfix : ∀ p, |(p.1 : ℝ)| = 1 → f p = p) :
    IsOpen (range f) := by
  let h : C(Segment × (Side × X), ℝ × (Side × X)) :=
    ⟨fun p => ((p.1 : ℝ), f p.2),
      (continuous_subtype_val.comp continuous_fst).prodMk
        (f.continuous.comp continuous_snd)⟩
  have hhi : Injective h := by
    intro p q hpq
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun r : ℝ × (Side × X) => r.1) hpq)
    · exact hinj (congrArg (fun r : ℝ × (Side × X) => r.2) hpq)
  have hhfix : FixesCylinderSides h := by
    intro p hp
    change ((p.1 : ℝ), f p.2) = ((p.1 : ℝ), p.2)
    rw [hfix p.2 hp]
  have hopen := isOpen_image_sourceInterior_side (E := E) h hhi hhfix
  have heq : range f = (fun y : Side × X => ((0 : ℝ), y)) ⁻¹'
      (h '' sourceInterior (Side × X)) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(⟨0, by constructor <;> norm_num⟩, p), by constructor <;> norm_num, rfl⟩
    · rintro ⟨p, _, hp⟩
      exact ⟨p.2, congrArg (fun r : ℝ × (Side × X) => r.2) hp⟩
  rw [heq]
  exact hopen.preimage (continuous_const.prodMk continuous_id)

theorem surjective_side_selfMap [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (f : C(Side × X, Side × X)) (hinj : Injective f)
    (hfix : ∀ p, |(p.1 : ℝ)| = 1 → f p = p) : Surjective f := by
  let : ConnectedSpace Side := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  have hclopen : IsClopen (range f) :=
    ⟨(isCompact_range f.continuous).isClosed, isOpen_range_side_selfMap (E := E) f hinj hfix⟩
  exact range_eq_univ.mp (hclopen.eq_univ (range_nonempty f))

omit E

/-- The actual native period-eight tori have the required ordinary charts;
no half-space or already-open-image certificate is supplied by the caller. -/
theorem isOpen_image_sourceInterior_side_torus (m : ℕ)
    (h : C(Segment × (Side × (Fin m → AddCircle (8 : ℝ))),
      ℝ × (Side × (Fin m → AddCircle (8 : ℝ)))))
    (hinj : Injective h) (hfix : FixesCylinderSides h) :
    IsOpen (h '' sourceInterior (Side × (Fin m → AddCircle (8 : ℝ)))) := by
  let e : AddCircle (8 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (AddCircle (8 : ℝ)) := e.symm.chartedSpace
  let : ChartedSpace (Fin m → EuclideanSpace ℝ (Fin 1)) (Fin m → AddCircle (8 : ℝ)) :=
    inferInstanceAs (ChartedSpace (ModelPi (fun _ : Fin m => EuclideanSpace ℝ (Fin 1)))
      (Fin m → AddCircle (8 : ℝ)))
  exact isOpen_image_sourceInterior_side (E := Fin m → EuclideanSpace ℝ (Fin 1)) h hinj hfix

theorem surjective_side_torus_selfMap (m : ℕ)
    (f : C(Side × (Fin m → AddCircle (8 : ℝ)), Side × (Fin m → AddCircle (8 : ℝ))))
    (hinj : Injective f) (hfix : ∀ p, |(p.1 : ℝ)| = 1 → f p = p) : Surjective f := by
  let e : AddCircle (8 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (AddCircle (8 : ℝ)) := e.symm.chartedSpace
  let : ChartedSpace (Fin m → EuclideanSpace ℝ (Fin 1)) (Fin m → AddCircle (8 : ℝ)) :=
    inferInstanceAs (ChartedSpace (ModelPi (fun _ : Fin m => EuclideanSpace ℝ (Fin 1)))
      (Fin m → AddCircle (8 : ℝ)))
  exact surjective_side_selfMap (E := Fin m → EuclideanSpace ℝ (Fin 1)) f hinj hfix

end EdwardsKirbyRelativeHandle
