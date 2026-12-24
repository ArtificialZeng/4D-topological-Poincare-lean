import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.SideDoubling

noncomputable section

/-! Actual extension across two attaching coordinates. Both real side
coordinates are spatial and the input may mix all coordinates. The whole
boundary of the square is fixed, and the extension is identity outside it. -/
noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyMultiHandle
open Set Topology Function EdwardsKirbyRelativeHandle CylinderImageStrip
open scoped ContinuousMap

abbrev SidePair := Side × Side
abbrev TwoSide (X : Type*) := SidePair × X

def sideBoundary (b : SidePair) : Prop := |(b.1 : ℝ)| = 1 ∨ |(b.2 : ℝ)| = 1

private def boxSize (b : ℝ × ℝ) : ℝ := max |b.1| |b.2|

private theorem continuous_boxSize : Continuous boxSize :=
  continuous_fst.abs.max continuous_snd.abs

private def clamp : C(ℝ, Side) :=
  ⟨projIcc (-1 : ℝ) 1 (by norm_num), continuous_projIcc⟩

private theorem clamp_val {b : ℝ} (hb : |b| ≤ 1) : (clamp b : ℝ) = b := by
  simp only [clamp, ContinuousMap.coe_mk,
    projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (abs_le.mp hb)]

private theorem sidePair_bound (b : SidePair) : boxSize ((b.1 : ℝ), (b.2 : ℝ)) ≤ 1 :=
  max_le (abs_le.mpr b.1.property) (abs_le.mpr b.2.property)

variable {X : Type*} [TopologicalSpace X]

def includeTwoCylinderTarget : C(ℝ × TwoSide X, ℝ × ((ℝ × ℝ) × X)) :=
  ⟨fun p => (p.1, (((p.2.1.1 : ℝ), (p.2.1.2 : ℝ)), p.2.2)), by fun_prop⟩

private theorem injective_includeTwoCylinderTarget :
    Injective (includeTwoCylinderTarget (X := X)) := by
  intro p q h
  apply Prod.ext
  · exact congrArg (fun r : ℝ × ((ℝ × ℝ) × X) => r.1) h
  · apply Prod.ext
    · exact Prod.ext (Subtype.ext (congrArg (fun p => p.2.1.1) h))
        (Subtype.ext (congrArg (fun p => p.2.1.2) h))
    · exact congrArg (fun p => p.2.2) h

private def normalizeTwo : C(Segment × ((ℝ × ℝ) × X), Segment × TwoSide X) :=
  ⟨fun p => (p.1, ((clamp p.2.1.1, clamp p.2.1.2), p.2.2)), by fun_prop⟩

def FixesTwoSides (h : C(Segment × TwoSide X, ℝ × TwoSide X)) : Prop :=
  ∀ p, sideBoundary p.2.1 → h p = ((p.1 : ℝ), p.2)

private def doubleTwoValue (h : C(Segment × TwoSide X, ℝ × TwoSide X))
    (p : Segment × ((ℝ × ℝ) × X)) : ℝ × ((ℝ × ℝ) × X) :=
  if boxSize p.2.1 ≤ 1 then includeTwoCylinderTarget (h (normalizeTwo p))
  else ((p.1 : ℝ), p.2)

private theorem doubleTwo_edge (h : C(Segment × TwoSide X, ℝ × TwoSide X))
    (hfix : FixesTwoSides h) (p : Segment × ((ℝ × ℝ) × X))
    (hp : boxSize p.2.1 = 1) :
    includeTwoCylinderTarget (h (normalizeTwo p)) = ((p.1 : ℝ), p.2) := by
  have hb := max_le_iff.mp hp.le
  have he : sideBoundary (normalizeTwo p).2.1 := by
    change |(clamp p.2.1.1 : ℝ)| = 1 ∨ |(clamp p.2.1.2 : ℝ)| = 1
    rw [clamp_val hb.1, clamp_val hb.2]
    rcases le_total |p.2.1.1| |p.2.1.2| with h | h
    · exact Or.inr (by simpa only [boxSize, max_eq_right h] using hp)
    · exact Or.inl (by simpa only [boxSize, max_eq_left h] using hp)
  rw [hfix _ he]
  change ((p.1 : ℝ), (((clamp p.2.1.1 : ℝ), (clamp p.2.1.2 : ℝ)), p.2.2)) = _
  rw [clamp_val hb.1, clamp_val hb.2]

/-- Actual continuous identity extension across the complete square boundary. -/
def doubleTwoCylinder (h : C(Segment × TwoSide X, ℝ × TwoSide X))
    (hfix : FixesTwoSides h) : C(Segment × ((ℝ × ℝ) × X), ℝ × ((ℝ × ℝ) × X)) :=
  ⟨doubleTwoValue h,
    (includeTwoCylinderTarget.continuous.comp (h.continuous.comp normalizeTwo.continuous)).if_le
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (continuous_boxSize.comp (continuous_fst.comp continuous_snd)) continuous_const
      (doubleTwo_edge h hfix)⟩

theorem doubleTwoCylinder_on_original
    (h : C(Segment × TwoSide X, ℝ × TwoSide X)) (hfix : FixesTwoSides h)
    (p : Segment × TwoSide X) :
    doubleTwoCylinder h hfix (p.1, (((p.2.1.1 : ℝ), (p.2.1.2 : ℝ)), p.2.2)) =
      includeTwoCylinderTarget (h p) := by
  have hb := sidePair_bound p.2.1
  change doubleTwoValue h _ = _
  rw [doubleTwoValue, ite_eq_left hb]
  congr 2
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact Prod.ext (Subtype.ext (clamp_val (max_le_iff.mp hb).1))
        (Subtype.ext (clamp_val (max_le_iff.mp hb).2))
    · rfl

/-- Outside the square the constructed double is literally the original
cylinder inclusion, with no bound on the other coordinates. -/
theorem doubleTwoCylinder_of_outside
    (h : C(Segment × TwoSide X, ℝ × TwoSide X)) (hfix : FixesTwoSides h)
    (p : Segment × ((ℝ × ℝ) × X)) (hp : 1 < max |p.2.1.1| |p.2.1.2|) :
    doubleTwoCylinder h hfix p = ((p.1 : ℝ), p.2) := by
  change doubleTwoValue h p = _
  exact ite_eq_right (not_le.mpr hp)

theorem injective_doubleTwoCylinder
    (h : C(Segment × TwoSide X, ℝ × TwoSide X))
    (hinj : Injective h) (hfix : FixesTwoSides h) :
    Injective (doubleTwoCylinder h hfix) := by
  intro p q hpq
  change doubleTwoValue h p = doubleTwoValue h q at hpq
  unfold doubleTwoValue at hpq
  split_ifs at hpq with hp hq hq
  · have he := hinj (injective_includeTwoCylinderTarget hpq)
    apply Prod.ext
    · exact congrArg (fun r : Segment × TwoSide X => r.1) he
    · apply Prod.ext
      · have hb := congrArg (fun r : Segment × TwoSide X =>
          ((r.2.1.1 : ℝ), (r.2.1.2 : ℝ))) he
        change ((clamp p.2.1.1 : ℝ), (clamp p.2.1.2 : ℝ)) =
          ((clamp q.2.1.1 : ℝ), (clamp q.2.1.2 : ℝ)) at hb
        rwa [clamp_val (max_le_iff.mp hp).1, clamp_val (max_le_iff.mp hp).2,
          clamp_val (max_le_iff.mp hq).1, clamp_val (max_le_iff.mp hq).2] at hb
      · exact congrArg (fun r : Segment × TwoSide X => r.2.2) he
  · have hb := sidePair_bound (h (normalizeTwo p)).2.1
    have he := congrArg (fun r : ℝ × ((ℝ × ℝ) × X) => r.2.1) hpq
    exact False.elim (hq (by rw [← he]; exact hb))
  · have hb := sidePair_bound (h (normalizeTwo q)).2.1
    have he := congrArg (fun r : ℝ × ((ℝ × ℝ) × X) => r.2.1) hpq
    exact False.elim (hp (by rw [he]; exact hb))
  · exact Prod.ext (Subtype.ext (congrArg (fun r : ℝ × ((ℝ × ℝ) × X) => r.1) hpq))
      (congrArg (fun r : ℝ × ((ℝ × ℝ) × X) => r.2) hpq)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E X]
include E

/-- Relative openness at every side and corner follows from the actual double
and boundaryless Euclidean-model IoD, without charts on the cornered source. -/
theorem isOpen_image_sourceInterior_twoSides
    (h : C(Segment × TwoSide X, ℝ × TwoSide X))
    (hinj : Injective h) (hfix : FixesTwoSides h) :
    IsOpen (h '' sourceInterior (TwoSide X)) := by
  let : ChartedSpace ((ℝ × ℝ) × E) ((ℝ × ℝ) × X) :=
    inferInstanceAs (ChartedSpace (ModelProd (ModelProd ℝ ℝ) E) ((ℝ × ℝ) × X))
  have hopen := CylinderInteriorOpen.isOpen_image_sourceInterior (E := (ℝ × ℝ) × E)
    (doubleTwoCylinder h hfix) (injective_doubleTwoCylinder h hinj hfix)
  have heq : h '' sourceInterior (TwoSide X) =
      includeTwoCylinderTarget ⁻¹' (doubleTwoCylinder h hfix '' sourceInterior ((ℝ × ℝ) × X)) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, (((p.2.1.1 : ℝ), (p.2.1.2 : ℝ)), p.2.2)), hp,
        doubleTwoCylinder_on_original h hfix p⟩
    · rintro ⟨p, hp, he⟩
      by_cases hb : boxSize p.2.1 ≤ 1
      · let q : Segment × TwoSide X :=
          (p.1, ((⟨p.2.1.1, abs_le.mp (max_le_iff.mp hb).1⟩,
            ⟨p.2.1.2, abs_le.mp (max_le_iff.mp hb).2⟩), p.2.2))
        exact ⟨q, hp, injective_includeTwoCylinderTarget
          ((doubleTwoCylinder_on_original h hfix q).symm.trans he)⟩
      · change doubleTwoValue h p = includeTwoCylinderTarget y at he
        rw [doubleTwoValue, ite_eq_right hb] at he
        have hs := congrArg (fun r : ℝ × ((ℝ × ℝ) × X) => r.2.1) he
        exact False.elim (hb (by rw [hs]; exact sidePair_bound y.2.1))
  rw [heq]
  exact hopen.preimage includeTwoCylinderTarget.continuous

theorem isOpen_range_twoSide_selfMap (f : C(TwoSide X, TwoSide X))
    (hinj : Injective f) (hfix : ∀ p, sideBoundary p.1 → f p = p) :
    IsOpen (range f) := by
  let h : C(Segment × TwoSide X, ℝ × TwoSide X) :=
    ⟨fun p => ((p.1 : ℝ), f p.2), by fun_prop⟩
  have hi : Injective h := by
    intro p q hpq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (hinj (congrArg Prod.snd hpq))
  have hfix' : FixesTwoSides h := by
    intro p hp
    change ((p.1 : ℝ), f p.2) = ((p.1 : ℝ), p.2)
    rw [hfix p.2 hp]
  have hopen := isOpen_image_sourceInterior_twoSides (E := E) h hi hfix'
  have heq : range f = (fun y : TwoSide X => ((0 : ℝ), y)) ⁻¹'
      (h '' sourceInterior (TwoSide X)) := by
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(⟨0, by constructor <;> norm_num⟩, p), by constructor <;> norm_num, rfl⟩
    · rintro ⟨p, _, hp⟩
      exact ⟨p.2, congrArg Prod.snd hp⟩
  rw [heq]
  exact hopen.preimage (continuous_const.prodMk continuous_id)

theorem surjective_twoSide_selfMap [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (f : C(TwoSide X, TwoSide X)) (hinj : Injective f)
    (hfix : ∀ p, sideBoundary p.1 → f p = p) : Surjective f := by
  let : ConnectedSpace Side := isConnected_iff_connectedSpace.mp
    (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))
  have hclopen : IsClopen (range f) :=
    ⟨(isCompact_range f.continuous).isClosed, isOpen_range_twoSide_selfMap (E := E) f hinj hfix⟩
  exact range_eq_univ.mp (hclopen.eq_univ (range_nonempty f))

end EdwardsKirbyMultiHandle
