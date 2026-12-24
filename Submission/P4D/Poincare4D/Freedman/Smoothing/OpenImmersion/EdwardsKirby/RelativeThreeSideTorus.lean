import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.ThreeSideDoubling
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderTorusHomeomorph

noncomputable section

/-! Relative E-K periodization on the actual three-side cube times a torus.
All three side coordinates are spatial, may be mixed by the input, and are fixed
throughout the actual construction. Openness and surjectivity are proved,
not caller certificates. -/

noncomputable section
set_option autoImplicit false
namespace EdwardsKirbyIndexThree
open Set Topology Function EdwardsKirbyPeriodization EdwardsKirbyRelativeHandle
open scoped ContinuousMap
local instance : Fact (0 < (8 : ℝ)) := ⟨by norm_num⟩
local instance : ConnectedSpace Side :=
  isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1))

abbrev ThreeSideTorusBase (m : ℕ) := ThreeSide (TorusBase m)
abbrev ThreeSideFullTorus (m : ℕ) := PeriodCircle × ThreeSideTorusBase m

variable {P : Type*} [TopologicalSpace P] [T2Space P]
  (m : ℕ) (h : C(P × Cylinder (ThreeSideTorusBase m), ℝ × ThreeSideTorusBase m))
  (hh : ∀ p, Injective (fun q => h (p, q)))
  (hfix : ∀ p q, attachingBoundary q.2.1 → h (p, q) = ((q.1 : ℝ), q.2))
  (hproper : ∀ p q, attachingBoundary (h (p, q)).2.1 ↔ attachingBoundary q.2.1)

omit [T2Space P] in
include hh hfix in
private theorem threeSide_fibre_open :
    ∀ p, IsOpen ((fun q => h (p, q)) '' CylinderImageStrip.sourceInterior (ThreeSideTorusBase m)) := by
  intro p
  let f : C(Cylinder (ThreeSideTorusBase m), ℝ × ThreeSideTorusBase m) :=
    ⟨fun q => h (p, q), h.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let E₂ := Fin m → E₁
  let e : PeriodCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace E₁ PeriodCircle := e.symm.chartedSpace
  let : ChartedSpace E₂ (TorusBase m) :=
    inferInstanceAs (ChartedSpace (ModelPi (fun _ : Fin m => E₁)) (TorusBase m))
  exact isOpen_image_sourceInterior_threeSides (E := E₂) f (hh p) (hfix p)

variable {δ : ℝ} (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 72)
  (hclose : ∀ p q, |(h (p, q)).1 - (q.1 : ℝ)| ≤ δ)

include hfix hproper hδ hδsmall hclose in
/-- The actual pasted map fixes all six entire attaching-side cylinders. -/
theorem cylinderPasted_fixes_sides (p : P) (t : Cylinder (ThreeSideTorusBase m))
    (ht : attachingBoundary t.2.1) :
    cylinderPasted h hh (p, t) = ((t.1 : ℝ), t.2) := by
  classical
  let f := shiftedFamily h
  let hf := shiftedFamily_injective h hh
  let z := cylinderStretchedInput h (p, t)
  have hidt := hfix p t ht
  by_cases hz : z.val ∈ CompactEmbeddingFamily.Image f
  · let q := CompactEmbeddingFamily.inverse f hf ⟨z.val, hz⟩
    have he := CompactEmbeddingFamily.apply_inverse f hf ⟨z.val, hz⟩
    change ((h (p, q)).1 - 8, (h (p, q)).2) = CylinderStretch.barOmega (h (p, t)) at he
    have hb : attachingBoundary (h (p, q)).2.1 := by
      have hb' := congrArg (fun r : ℝ × ThreeSideTorusBase m => r.2.1) he
      change (h (p, q)).2.1 = (h (p, t)).2.1 at hb'
      rw [hb', hidt]
      exact ht
    have hq := (hproper p q).mp hb
    have hidq := hfix p q hq
    have hidw := hfix p (CylinderStretch.cylinderW q) hq
    rw [hidq, hidt] at he
    have hy : (q.1 : ℝ) = CylinderStretch.omega0.symm ((t.1 : ℝ) + 8) := by
      have he' := congrArg Prod.fst he
      change (q.1 : ℝ) - 8 = CylinderStretch.omega0.symm ((t.1 : ℝ) + 8) - 8 at he'
      linarith
    have hx : q.2 = t.2 := congrArg (fun r : ℝ × ThreeSideTorusBase m => r.2) he
    have hout : cylinderPasted h hh (p, t) = f (p, CylinderStretch.cylinderW q) :=
      CompactEmbeddingFamily.pastedConjugation_of_mem f hf _ _ z hz
    rw [hout]
    change ((h (p, CylinderStretch.cylinderW q)).1 - 8,
      (h (p, CylinderStretch.cylinderW q)).2) = _
    rw [hidw]
    change (CylinderStretch.omega0 (q.1 : ℝ) - 8, q.2) = _
    rw [hy, Homeomorph.apply_symm_apply, hx]
    exact Prod.ext (by ring) rfl
  · exact (CompactEmbeddingFamily.pastedConjugation_of_notMem f hf _ _ z hz).trans
      ((stretchedInput_eq_of_notMem h hδ (by linarith)
        (threeSide_fibre_open m h hh hfix) hclose (p, t) hz).trans hidt)

/-- The native circle quotient of the actual pasted map. -/
def relativeThreeSideCylinderTorusMap : C(P × ThreeSideFullTorus m, ThreeSideFullTorus m) :=
  cylinderDescended h hh hδ hδsmall (threeSide_fibre_open m h hh hfix) hclose

theorem injective_relativeThreeSideCylinderTorusMap (p : P) :
    Injective (fun y => relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose (p, y)) :=
  injective_cylinderDescended h hh hδ hδsmall (threeSide_fibre_open m h hh hfix) hclose p

include hproper in
/-- The full boundary-cube times torus, not just its corners, is fixed. -/
theorem relativeThreeSideCylinderTorusMap_fixes_sides (p : P) (y : ThreeSideFullTorus m)
    (hy : attachingBoundary y.2.1) :
    relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose (p, y) = y := by
  obtain ⟨u, rfl⟩ := surjective_shortProjection y
  rw [relativeThreeSideCylinderTorusMap, cylinderDescended_on_cylinder,
    cylinderPasted_fixes_sides m h hh hfix hproper hδ hδsmall hclose p _ hy]
  rfl

private def threeSideReorder : ThreeSideFullTorus m ≃ₜ ThreeSide (FullTorus m) where
  toFun p := (p.2.1, (p.1, p.2.2))
  invFun p := (p.2.1, (p.1, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

include hproper in
/-- Onto follows from actual spatial doubling, compactness, connectedness,
and native IoD; it is not an additional relative-homeomorphism hypothesis. -/
theorem surjective_relativeThreeSideCylinderTorusMap (p : P) :
    Surjective (fun y => relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose (p, y)) := by
  let f : C(ThreeSide (FullTorus m), ThreeSide (FullTorus m)) :=
    ⟨fun y => threeSideReorder m (relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose
      (p, (threeSideReorder m).symm y)),
      (threeSideReorder m).continuous.comp
        ((relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose).continuous.comp
          (continuous_const.prodMk (threeSideReorder m).symm.continuous))⟩
  have hfi : Injective f := (threeSideReorder m).injective.comp
    ((injective_relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose p).comp
      (threeSideReorder m).symm.injective)
  have hff : ∀ y, attachingBoundary y.1 → f y = y := by
    intro y hy
    change threeSideReorder m (relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose
      (p, (threeSideReorder m).symm y)) = y
    rw [relativeThreeSideCylinderTorusMap_fixes_sides m h hh hfix hproper hδ hδsmall hclose p _ hy]
    exact (threeSideReorder m).apply_symm_apply y
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let E₂ := Fin m → E₁
  let e : PeriodCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace E₁ PeriodCircle := e.symm.chartedSpace
  let : ChartedSpace E₂ (TorusBase m) :=
    inferInstanceAs (ChartedSpace (ModelPi (fun _ : Fin m => E₁)) (TorusBase m))
  let : ChartedSpace (E₁ × E₂) (FullTorus m) :=
    inferInstanceAs (ChartedSpace (ModelProd E₁ E₂) (FullTorus m))
  have hs := surjective_threeSide_selfMap (E := E₁ × E₂) f hfi hff
  intro y
  obtain ⟨z, hz⟩ := hs (threeSideReorder m y)
  exact ⟨(threeSideReorder m).symm z, (threeSideReorder m).injective hz⟩

/-- A genuine homeomorphism on the full cube times the whole native torus. -/
def relativeThreeSideCylinderTorusHomeomorph (p : P) : ThreeSideFullTorus m ≃ₜ ThreeSideFullTorus m :=
  (Equiv.ofBijective (fun y => relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose (p, y))
    ⟨injective_relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose p,
      surjective_relativeThreeSideCylinderTorusMap m h hh hfix hproper hδ hδsmall hclose p⟩).toHomeomorphOfContinuousClosed
      ((relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose).continuous.comp
        (continuous_const.prodMk continuous_id))
      ((relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose).continuous.comp
        (continuous_const.prodMk continuous_id)).isClosedMap

theorem relativeThreeSideCylinderTorusHomeomorph_fixes_sides (p : P) (y : ThreeSideFullTorus m)
    (hy : attachingBoundary y.2.1) :
    relativeThreeSideCylinderTorusHomeomorph m h hh hfix hproper hδ hδsmall hclose p y = y :=
  relativeThreeSideCylinderTorusMap_fixes_sides m h hh hfix hproper hδ hδsmall hclose p y hy

include hproper in
private theorem total_relative_image (z : P × ThreeSideFullTorus m) :
    z ∈ CompactEmbeddingFamily.Image
      (relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose) := by
  obtain ⟨q, hq⟩ := surjective_relativeThreeSideCylinderTorusMap m h hh hfix hproper hδ hδsmall hclose z.1 z.2
  exact ⟨(z.1, q), Prod.ext rfl hq⟩

/-- The actual inverses of this same relative torus family are jointly continuous. -/
def relativeThreeSideCylinderTorusInverse : C(P × ThreeSideFullTorus m, ThreeSideFullTorus m) :=
  (CompactEmbeddingFamily.inverse (relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose)
    (injective_relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose)).comp
    ⟨fun z => ⟨z, total_relative_image m h hh hfix hproper hδ hδsmall hclose z⟩,
      continuous_id.subtype_mk _⟩

theorem relativeThreeSideCylinderTorusMap_apply_inverse (p : P) (y : ThreeSideFullTorus m) :
    relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose
      (p, relativeThreeSideCylinderTorusInverse m h hh hfix hproper hδ hδsmall hclose (p, y)) = y :=
  CompactEmbeddingFamily.apply_inverse
    (relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose)
    (injective_relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose)
    ⟨(p, y), total_relative_image m h hh hfix hproper hδ hδsmall hclose (p, y)⟩

theorem relativeThreeSideCylinderTorusInverse_eq_symm (p : P) (y : ThreeSideFullTorus m) :
    relativeThreeSideCylinderTorusInverse m h hh hfix hproper hδ hδsmall hclose (p, y) =
      (relativeThreeSideCylinderTorusHomeomorph m h hh hfix hproper hδ hδsmall hclose p).symm y := by
  apply (relativeThreeSideCylinderTorusHomeomorph m h hh hfix hproper hδ hδsmall hclose p).injective
  rw [Homeomorph.apply_symm_apply]
  exact relativeThreeSideCylinderTorusMap_apply_inverse m h hh hfix hproper hδ hδsmall hclose p y

theorem continuous_relativeThreeSideCylinderTorusHomeomorph : Continuous
    (fun z : P × ThreeSideFullTorus m =>
      relativeThreeSideCylinderTorusHomeomorph m h hh hfix hproper hδ hδsmall hclose z.1 z.2) :=
  (relativeThreeSideCylinderTorusMap m h hh hfix hδ hδsmall hclose).continuous

theorem continuous_relativeThreeSideCylinderTorusHomeomorph_symm : Continuous
    (fun z : P × ThreeSideFullTorus m =>
      (relativeThreeSideCylinderTorusHomeomorph m h hh hfix hproper hδ hδsmall hclose z.1).symm z.2) := by
  apply (relativeThreeSideCylinderTorusInverse m h hh hfix hproper hδ hδsmall hclose).continuous.congr
  intro z
  exact relativeThreeSideCylinderTorusInverse_eq_symm m h hh hfix hproper hδ hδsmall hclose z.1 z.2

/-- The exact formula on the whole original closed cylinder, including faces. -/
theorem relativeThreeSideCylinderTorusHomeomorph_on_cylinder (p : P)
    (u : CylinderOrbitFibers.Short × ThreeSideTorusBase m) :
    relativeThreeSideCylinderTorusHomeomorph m h hh hfix hproper hδ hδsmall hclose p (shortProjection u) =
      circleProjection (cylinderPasted h hh (p, CylinderOrbitFibers.toLong u)) :=
  cylinderDescended_on_cylinder h hh hδ hδsmall (threeSide_fibre_open m h hh hfix) hclose p u

/-- Original inclusion normalization is retained by the actual relative output. -/
theorem relativeThreeSideCylinderTorusHomeomorph_eq_refl_at (p : P)
    (hid : ∀ q : Cylinder (ThreeSideTorusBase m), h (p, q) = ((q.1 : ℝ), q.2)) :
    relativeThreeSideCylinderTorusHomeomorph m h hh hfix hproper hδ hδsmall hclose p =
      Homeomorph.refl (ThreeSideFullTorus m) := by
  apply Homeomorph.ext
  intro y
  exact cylinderDescended_eq_identity_at h hh hδ hδsmall
    (threeSide_fibre_open m h hh hfix) hclose p hid y

end EdwardsKirbyIndexThree
