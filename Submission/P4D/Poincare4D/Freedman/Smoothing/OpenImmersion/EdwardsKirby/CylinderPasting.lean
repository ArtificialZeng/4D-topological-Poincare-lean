import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderImageStrip
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ParametricConjugation
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderStretchControl
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderOrbitFibers

noncomputable section

/-! Quantitative control of the actual total-family relative frontier in
the Edwards--Kirby cylinder construction. The strip is derived from the
original cylinder map; it is not a range-containment certificate. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology
open scoped ContinuousMap

abbrev Cylinder (X : Type*) := CylinderImageStrip.Segment × X

variable {P X : Type*} [TopologicalSpace P] [T2Space P]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

def shiftedFamily (h : C(P × Cylinder X, ℝ × X)) : C(P × Cylinder X, ℝ × X) :=
  ⟨fun z => ((h z).1 - 8, (h z).2),
    (h.continuous.fst.sub continuous_const).prodMk h.continuous.snd⟩

omit [T2Space P] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
theorem shiftedFamily_injective (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q))) :
    ∀ p, Function.Injective (fun q => shiftedFamily h (p, q)) := by
  intro p q r he
  apply hh p
  apply Prod.ext
  · have hs := congrArg Prod.fst he
    change (h (p, q)).1 - 8 = (h (p, r)).1 - 8 at hs
    linarith
  · have hs := congrArg Prod.snd he
    exact hs

omit [T2Space P] in
/-- Uniform central coverage in the literal shifted total image. -/
theorem shifted_strip_subset_image (h : C(P × Cylinder X, ℝ × X))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    (univ : Set P) ×ˢ (Ioo (-12 + δ) (-3 - δ) ×ˢ (univ : Set X)) ⊆
      CompactEmbeddingFamily.Image (shiftedFamily h) := by
  rintro ⟨p, y⟩ ⟨_, ⟨hylo, hyhi⟩, _⟩
  have hs : (p, (y.1 + 8, y.2)) ∈
      (univ : Set P) ×ˢ CylinderImageStrip.strip X δ := by
    exact ⟨mem_univ _, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩⟩
  obtain ⟨⟨p', q⟩, he⟩ :=
    CylinderImageStrip.parameter_strip_subset_total_image h hδ hδsmall hopen hclose hs
  have hp : p' = p := congrArg Prod.fst he
  subst p'
  have hq : h (p, q) = (y.1 + 8, y.2) := congrArg Prod.snd he
  refine ⟨(p, q), ?_⟩
  apply Prod.ext
  · rfl
  change ((h (p, q)).1 - 8, (h (p, q)).2) = y
  rw [hq]
  exact Prod.ext (by dsimp; ring) rfl

/-- The quantitative cylinder hypotheses produce the required fixed-point
condition on the **total**, parameter-dependent frontier. The ambient B is
a genuine homeomorphism, not a one-direction image-containment assertion. -/
theorem fixed_inverse_on_relative_frontier
    (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (w : C(Cylinder X, Cylinder X))
    (hw : ∀ q, (14 / 3 : ℝ) ≤ (q.1 : ℝ) → w q = q)
    (B : (P × (ℝ × X)) ≃ₜ (P × (ℝ × X)))
    (hB : ∀ z, z.2.1 < (-35 / 3 : ℝ) → B z = z) :
    let f := shiftedFamily h
    let hf := shiftedFamily_injective h hh
    let D := B '' CompactEmbeddingFamily.Image f
    ∀ z ∈ frontier (Subtype.val ⁻¹' CompactEmbeddingFamily.Image f : Set D),
      ∀ hz : z.val ∈ CompactEmbeddingFamily.Image f,
        w (CompactEmbeddingFamily.inverse f hf ⟨z.val, hz⟩) =
          CompactEmbeddingFamily.inverse f hf ⟨z.val, hz⟩ := by
  classical
  dsimp only
  let f := shiftedFamily h
  let hf := shiftedFamily_injective h hh
  let Q := CompactEmbeddingFamily.Image f
  let D := B '' Q
  let A : Set D := Subtype.val ⁻¹' Q
  let W : Set (P × (ℝ × X)) := {z | z.2.1 < (-35 / 3 : ℝ)}
  let V : Set (P × (ℝ × X)) :=
    univ ×ˢ (Ioo (-12 + δ) (-3 - δ) ×ˢ univ)
  have hW : IsOpen W := isOpen_lt (continuous_fst.comp continuous_snd) continuous_const
  have hV : IsOpen V := isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ)
  have hVQ : V ⊆ Q := shifted_strip_subset_image h hδ hδsmall hopen hclose
  have low_interior (z : D) (hz : z.val ∈ W) : z ∈ interior A := by
    apply mem_interior.mpr
    refine ⟨Subtype.val ⁻¹' W, ?_, hW.preimage continuous_subtype_val, hz⟩
    intro y hy
    obtain ⟨q, hq, he⟩ := y.property
    have hBy : B y.val = y.val := hB y.val hy
    have hqy : q = y.val := B.injective (he.trans hBy.symm)
    change y.val ∈ Q
    rwa [← hqy]
  have central_interior (z : D) (hz : z.val ∈ V) : z ∈ interior A := by
    exact mem_interior.mpr ⟨Subtype.val ⁻¹' V,
      fun _ hy => hVQ hy, hV.preimage continuous_subtype_val, hz⟩
  intro z hz hzi
  let q := CompactEmbeddingFamily.inverse f hf ⟨z.val, hzi⟩
  apply hw q
  by_contra hn
  have hqhi : (q.1 : ℝ) < 14 / 3 := lt_of_not_ge hn
  have he := CompactEmbeddingFamily.apply_inverse f hf ⟨z.val, hzi⟩
  have hy : (h (z.val.1, q)).1 - 8 = z.val.2.1 := congrArg Prod.fst he
  have hc := (abs_le.mp (hclose z.val.1 q)).2
  have hzupper : z.val.2.1 < -3 - δ := by linarith
  by_cases hl : z.val.2.1 < (-35 / 3 : ℝ)
  · exact hz.2 (low_interior z hl)
  · have hzlower : -12 + δ < z.val.2.1 := by
      have hh := le_of_not_gt hl
      linarith
    exact hz.2 (central_interior z ⟨mem_univ _, ⟨⟨hzlower, hzupper⟩, mem_univ _⟩⟩)


/-- The actual ambient homeomorphism B, retaining the parameter. -/
def cylinderAmbientB : (P × (ℝ × X)) ≃ₜ (P × (ℝ × X)) :=
  (Homeomorph.refl P).prodCongr CylinderStretch.B

/-- The literal transformed image used as the domain of rho. -/
def cylinderPastingDomain (h : C(P × Cylinder X, ℝ × X)) : Set (P × (ℝ × X)) :=
  cylinderAmbientB '' CompactEmbeddingFamily.Image (shiftedFamily h)

omit [T2Space P] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
private theorem cylinderStretchedInput_mem (h : C(P × Cylinder X, ℝ × X))
    (z : P × Cylinder X) :
    (z.1, CylinderStretch.barOmega (h z)) ∈ cylinderPastingDomain h := by
  refine ⟨(z.1, shiftedFamily h z), ⟨z, rfl⟩, ?_⟩
  apply Prod.ext
  · rfl
  change CylinderStretch.B (CylinderStretch.lambda (h z)) = _
  rw [CylinderStretch.B_composition, Homeomorph.symm_apply_apply]

/-- The actual barOmega h map into that domain. -/
def cylinderStretchedInput (h : C(P × Cylinder X, ℝ × X)) :
    C(P × Cylinder X, cylinderPastingDomain h) where
  toFun z := ⟨(z.1, CylinderStretch.barOmega (h z)), cylinderStretchedInput_mem h z⟩
  continuous_toFun :=
    (continuous_fst.prodMk (CylinderStretch.barOmega.continuous.comp h.continuous)).subtype_mk _

/-- The actual pasted map on the full compact source cylinder. -/
def cylinderPasted (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q))) : P × Cylinder X → ℝ × X :=
  fun z => CompactEmbeddingFamily.pastedConjugation (shiftedFamily h)
    (shiftedFamily_injective h hh) CylinderStretch.cylinderW
    (cylinderPastingDomain h) (cylinderStretchedInput h z)

/-- The actual E-K PL map satisfies the joint-frontier condition. -/
theorem cylinder_fixed_frontier (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    ∀ z ∈ frontier (Subtype.val ⁻¹' CompactEmbeddingFamily.Image (shiftedFamily h) :
      Set (cylinderPastingDomain h)),
      ∀ hz : z.val ∈ CompactEmbeddingFamily.Image (shiftedFamily h),
        CylinderStretch.cylinderW
          (CompactEmbeddingFamily.inverse (shiftedFamily h) (shiftedFamily_injective h hh)
            ⟨z.val, hz⟩) =
        CompactEmbeddingFamily.inverse (shiftedFamily h) (shiftedFamily_injective h hh)
          ⟨z.val, hz⟩ := by
  apply fixed_inverse_on_relative_frontier h hh hδ hδsmall hopen hclose
    CylinderStretch.cylinderW
  · intro q hq
    exact CylinderStretch.cylinderW_fixed q hq
  · intro z hz
    exact Prod.ext rfl (CylinderStretch.B_fixed z.2 (le_of_lt hz))

/-- Joint continuity of the actual h2, with geometric frontier control derived. -/
theorem continuous_cylinderPasted (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    Continuous (cylinderPasted h hh) :=
  (CompactEmbeddingFamily.continuous_pastedConjugation _ _ _ _
    (cylinder_fixed_frontier h hh hδ hδsmall hopen hclose)).comp
      (cylinderStretchedInput h).continuous

omit [ConnectedSpace X] in
/-- Injectivity across the literal inside/outside seam, not an output premise. -/
theorem injective_cylinderPasted (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q))) :
    ∀ p, Function.Injective (fun q => cylinderPasted h hh (p, q)) := by
  intro p q r he
  have hg := CompactEmbeddingFamily.injective_pastedConjugation_total
    (shiftedFamily h) (shiftedFamily_injective h hh) CylinderStretch.cylinderW
    CylinderStretch.injective_cylinderW (cylinderPastingDomain h)
  have hi : cylinderStretchedInput h (p, q) = cylinderStretchedInput h (p, r) :=
    hg (Prod.ext rfl he)
  apply hh p
  apply CylinderStretch.barOmega.injective
  exact congrArg (fun z : cylinderPastingDomain h => z.val.2) hi

/-- The total family h2 is a genuine closed embedding. -/
theorem isClosedEmbedding_cylinderPasted (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ) :
    IsClosedEmbedding (fun z : P × Cylinder X => (z.1, cylinderPasted h hh z)) :=
  CompactEmbeddingFamily.isClosedEmbedding_total
    ⟨_, continuous_cylinderPasted h hh hδ hδsmall hopen hclose⟩
    (injective_cylinderPasted h hh)


omit [T2Space P] in
/-- Outside the shifted image the actual barOmega already fixes the point.
This is derived from the uniform strip and the three explicit PL regions. -/
theorem stretchedInput_eq_of_notMem (h : C(P × Cylinder X, ℝ × X))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (z : P × Cylinder X)
    (hz : (cylinderStretchedInput h z).val ∉ CompactEmbeddingFamily.Image (shiftedFamily h)) :
    CylinderStretch.barOmega (h z) = h z := by
  apply CylinderStretch.barOmega_high
  by_contra hn
  have ha : (h z).1 < -10 / 3 := lt_of_not_ge hn
  by_cases hlo : (h z).1 ≤ -11 / 3
  · apply hz
    change (z.1, CylinderStretch.barOmega (h z)) ∈ _
    rw [CylinderStretch.barOmega_low (h z) hlo]
    exact ⟨z, rfl⟩
  · have hm : CylinderStretch.barOmega0 (h z).1 = 25 * (h z).1 + 80 := by
      rw [CylinderStretch.barOmega0_value, CylinderStretch.inverse_middle]
      · ring
      · dsimp [CylinderStretch.a1]
        linarith
      · dsimp [CylinderStretch.b1]
        linarith
    apply hz
    apply shifted_strip_subset_image h hδ hδsmall hopen hclose
    change (z.1, (CylinderStretch.barOmega0 (h z).1, (h z).2)) ∈ _
    rw [hm]
    exact ⟨mem_univ _, ⟨⟨by linarith, by linarith⟩, mem_univ _⟩⟩

omit [ConnectedSpace X] in
/-- The entire upper collar of h2 is literally the original h. -/
theorem cylinderPasted_upper (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδsmall : δ ≤ 1 / 12)
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (q : Cylinder X) (hq : 23 / 6 ≤ (q.1 : ℝ)) :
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

/-- Translation of a source point in the actual lower collar into C. -/
def cylinderRaise (q : Cylinder X) (hq : (q.1 : ℝ) ≤ -23 / 6) : Cylinder X :=
  (⟨(q.1 : ℝ) + 8, by constructor <;> linarith [q.1.property.1]⟩, q.2)

omit [ConnectedSpace X] in
/-- The entire lower collar is the translated original upper collar. -/
theorem cylinderPasted_lower (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδsmall : δ ≤ 1 / 12)
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (q : Cylinder X) (hq : (q.1 : ℝ) ≤ -23 / 6) :
    cylinderPasted h hh (p, q) = shiftedFamily h (p, cylinderRaise q hq) := by
  have hc := (abs_le.mp (hclose p q)).2
  have hb : CylinderStretch.barOmega (h (p, q)) = CylinderStretch.lambda (h (p, q)) :=
    CylinderStretch.barOmega_low _ (by linarith)
  have he : (cylinderStretchedInput h (p, q)).val = (p, shiftedFamily h (p, q)) :=
    Prod.ext rfl hb
  have hz : (cylinderStretchedInput h (p, q)).val ∈
      CompactEmbeddingFamily.Image (shiftedFamily h) := by rw [he]; exact ⟨(p, q), rfl⟩
  have hinv : CompactEmbeddingFamily.inverse (shiftedFamily h) (shiftedFamily_injective h hh)
      ⟨(cylinderStretchedInput h (p, q)).val, hz⟩ = q := by
    have hh' : (⟨(cylinderStretchedInput h (p, q)).val, hz⟩ :
        CompactEmbeddingFamily.Image (shiftedFamily h)) = ⟨(p, shiftedFamily h (p, q)), ⟨(p, q), rfl⟩⟩ :=
      Subtype.ext he
    rw [hh', CompactEmbeddingFamily.inverse_apply]
  have hw : CylinderStretch.cylinderW q = cylinderRaise q hq := by
    apply Prod.ext
    · apply Subtype.ext
      exact CylinderStretch.omega0_low (by dsimp [CylinderStretch.a0]; linarith)
    · rfl
  unfold cylinderPasted
  rw [CompactEmbeddingFamily.pastedConjugation_of_mem _ _ _ _ _ hz, hinv, hw]
  rfl


/-- The actual pasted map has height error at most three times the input error.
Both the conjugated branch and the unchanged branch are proved from their definitions. -/
theorem cylinderPasted_height_bound (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 12)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (t : Cylinder X) :
    |(cylinderPasted h hh (p, t)).1 - (t.1 : ℝ)| ≤ 3 * δ := by
  classical
  let f := shiftedFamily h
  let hf := shiftedFamily_injective h hh
  let z := cylinderStretchedInput h (p, t)
  by_cases hz : z.val ∈ CompactEmbeddingFamily.Image f
  · let q := CompactEmbeddingFamily.inverse f hf ⟨z.val, hz⟩
    have he := CompactEmbeddingFamily.apply_inverse f hf ⟨z.val, hz⟩
    have hy : (h (p, q)).1 = CylinderStretch.omega0.symm ((h (p, t)).1 + 8) := by
      have hv := congrArg Prod.fst he
      change (h (p, q)).1 - 8 =
        CylinderStretch.omega0.symm ((h (p, t)).1 + 8) - 8 at hv
      linarith
    have hi : |(q.1 : ℝ) - CylinderStretch.omega0.symm ((h (p, t)).1 + 8)| ≤ δ := by
      rw [← hy, abs_sub_comm]
      exact hclose p q
    have hw : |CylinderStretch.omega0 (q.1 : ℝ) - ((h (p, t)).1 + 8)| ≤ δ := by
      have hw' := CylinderStretch.omega0_abs_sub_le (q.1 : ℝ)
        (CylinderStretch.omega0.symm ((h (p, t)).1 + 8))
      rw [Homeomorph.apply_symm_apply] at hw'
      exact hw'.trans hi
    have hc := abs_le.mp (hclose p (CylinderStretch.cylinderW q))
    have ht := abs_le.mp (hclose p t)
    have hw' := abs_le.mp hw
    have hout : cylinderPasted h hh (p, t) = f (p, CylinderStretch.cylinderW q) :=
      CompactEmbeddingFamily.pastedConjugation_of_mem f hf _ _ z hz
    rw [hout]
    change |(h (p, CylinderStretch.cylinderW q)).1 - 8 - (t.1 : ℝ)| ≤ 3 * δ
    change -δ ≤ (h (p, CylinderStretch.cylinderW q)).1 -
        CylinderStretch.omega0 (q.1 : ℝ) ∧
      (h (p, CylinderStretch.cylinderW q)).1 - CylinderStretch.omega0 (q.1 : ℝ) ≤ δ at hc
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have he : cylinderPasted h hh (p, t) = h (p, t) :=
      (CompactEmbeddingFamily.pastedConjugation_of_notMem f hf _ _ z hz).trans
        (stretchedInput_eq_of_notMem h hδ hδsmall hopen hclose (p, t) hz)
    rw [he]
    exact (hclose p t).trans (by linarith)


/-- Exact period-eight fibres for the actual constructed h2 on [-4,4] x X.
Only hypotheses on the original h are used. -/
theorem cylinderPasted_orbit_iff (h : C(P × Cylinder X, ℝ × X))
    (hh : ∀ p, Function.Injective (fun q => h (p, q)))
    {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
    (hopen : ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior X))
    (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)
    (p : P) (u v : CylinderOrbitFibers.Short × X) :
    (∃ k : ℤ,
      (cylinderPasted h hh (p, CylinderOrbitFibers.toLong u)).2 =
        (cylinderPasted h hh (p, CylinderOrbitFibers.toLong v)).2 ∧
      (cylinderPasted h hh (p, CylinderOrbitFibers.toLong u)).1 -
        (cylinderPasted h hh (p, CylinderOrbitFibers.toLong v)).1 = 8 * (k : ℝ)) ↔
    u = v ∨ (∃ x, u = CylinderOrbitFibers.top x ∧ v = CylinderOrbitFibers.bottom x) ∨
      (∃ x, u = CylinderOrbitFibers.bottom x ∧ v = CylinderOrbitFibers.top x) := by
  have hδ' : δ ≤ 1 / 12 := by linarith
  apply CylinderOrbitFibers.orbit_iff_eq_or_endpoints
    (fun q => h (p, q)) (fun q => cylinderPasted h hh (p, CylinderOrbitFibers.toLong q))
    (hh p)
  · intro q r he
    have hi := injective_cylinderPasted h hh p he
    exact Prod.ext (Subtype.ext (congrArg (fun z : Cylinder X => (z.1 : ℝ)) hi))
      (congrArg (fun z : Cylinder X => z.2) hi)
  · intro q
    exact (cylinderPasted_height_bound h hh hδ hδ' hopen hclose p
      (CylinderOrbitFibers.toLong q)).trans (by linarith)
  · intro q hq
    exact cylinderPasted_upper h hh hδ' hclose p (CylinderOrbitFibers.toLong q) hq
  · intro q hq
    exact cylinderPasted_lower h hh hδ' hclose p (CylinderOrbitFibers.toLong q) hq

/-- A literal nonvacuous original family, independent of the parameter. -/
def cylinderInclusion : C(P × Cylinder X, ℝ × X) :=
  ⟨fun z => ((z.2.1 : ℝ), z.2.2), by fun_prop⟩

omit [T2Space P] [T2Space X] [CompactSpace X] [ConnectedSpace X] in
/-- The actual inclusion satisfies all original input conditions at delta=1/100. -/
theorem cylinderInclusion_inputs :
    (∀ p : P, Function.Injective (fun q => cylinderInclusion (p, q) : Cylinder X → ℝ × X)) ∧
    (∀ p : P, IsOpen ((fun q => cylinderInclusion (p, q)) '' CylinderImageStrip.sourceInterior X)) ∧
    (∀ (p : P) (q : Cylinder X), |(cylinderInclusion (p, q)).1 - (q.1 : ℝ)| ≤ (1 / 100 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q r he
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (congrArg (fun z : ℝ × X => z.2) he)
  · intro p
    have he : (fun q => cylinderInclusion (p, q)) '' CylinderImageStrip.sourceInterior X =
        Ioo (-4 : ℝ) 5 ×ˢ (univ : Set X) := by
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨hq, mem_univ _⟩
      · rintro ⟨hz, _⟩
        exact ⟨(⟨z.1, le_of_lt hz.1, le_of_lt hz.2⟩, z.2), hz, rfl⟩
    rw [he]
    exact isOpen_Ioo.prod isOpen_univ
  · intro p q
    change |(q.1 : ℝ) - (q.1 : ℝ)| ≤ (1 / 100 : ℝ)
    norm_num

end EdwardsKirbyPeriodization
