import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaRectangles
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AlphaRectanglePhase
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderQuotient
import Submission.P4D.Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.CylinderInteriorOpen

noncomputable section

/-! The actual adjusted planar annulus embedding. Its formula is the boundary
of an explicitly nested rectangle. Only the original period-eight endpoint
relation is quotiented; injectivity is proved from the concrete geometry. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyPeriodization
open Set Topology Function

/-- The actual open first-coordinate interval in the Edwards--Kirby alpha. -/
def alphaInterval : TopologicalSpace.Opens ℝ := ⟨Ioo (-6 : ℝ) 6, isOpen_Ioo⟩
abbrev AlphaInterval := alphaInterval

private theorem alpha_short_projection_eq_iff (s t : CylinderOrbitFibers.Short) :
    shortCircleProjection s = shortCircleProjection t ↔
      (s : ℝ) = t ∨ ((s : ℝ) = -4 ∧ (t : ℝ) = 4) ∨
      ((s : ℝ) = 4 ∧ (t : ℝ) = -4) := by
  have he := shortProjection_eq_iff (s, ()) (t, ())
  simpa [shortProjection, shortCircleProjection, CylinderOrbitFibers.top,
    CylinderOrbitFibers.bottom, Prod.mk.injEq, Subtype.ext_iff, or_comm, or_left_comm] using he

/-- The original interval-times-circle projection. -/
def alphaCircleProjection :
    C(AlphaInterval × CylinderOrbitFibers.Short, AlphaInterval × PeriodCircle) :=
  ⟨fun p => (p.1, shortCircleProjection p.2),
    continuous_fst.prodMk (shortCircleProjection.continuous.comp continuous_snd)⟩

theorem surjective_alphaCircleProjection : Surjective alphaCircleProjection :=
  (surjective_id : Surjective (id : AlphaInterval → AlphaInterval)).prodMap
    surjective_shortCircleProjection

theorem isQuotientMap_alphaCircleProjection : IsQuotientMap alphaCircleProjection := by
  have hp : IsProperMap alphaCircleProjection :=
    isProperMap_id.prodMap shortCircleProjection.continuous.isProperMap
  exact hp.isClosedMap.isQuotientMap hp.continuous surjective_alphaCircleProjection

/-- The explicit rectangular parametrization before identifying the endpoints. -/
def alphaRectangleMap : C(AlphaInterval × CylinderOrbitFibers.Short, ℝ × ℝ) :=
  ⟨fun p => AlphaRectanglePhase.phase
    (alphaLeft p.1) (alphaRight p.1) (alphaHeight p.1) p.2,
    AlphaRectanglePhase.continuous_phase.comp
      (((continuous_alphaLeft.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        ((continuous_alphaRight.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_alphaHeight.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
            (continuous_subtype_val.comp continuous_snd))⟩

theorem alphaRectangleMap_boundary (t : AlphaInterval) (s : CylinderOrbitFibers.Short) :
    RectBoundary t (alphaRectangleMap (t, s)) := by
  obtain ⟨_, hlr, _, hh, _⟩ := alphaRectangle_bounds t.property
  obtain ⟨h1, h2, h3, h4⟩ :=
    AlphaRectanglePhase.phase_mem_rectangle hlr hh s.property
  exact ⟨h1, h2, h3, h4, AlphaRectanglePhase.phase_mem_boundary _ _ _ _⟩

/-- Actual equality of rectangular points has exactly the native source fibres. -/
theorem alphaRectangleMap_eq_iff (p q : AlphaInterval × CylinderOrbitFibers.Short) :
    alphaRectangleMap p = alphaRectangleMap q ↔
      alphaCircleProjection p = alphaCircleProjection q := by
  constructor
  · intro he
    have ht : p.1 = q.1 := Subtype.ext <|
      (alphaRectangleMap_boundary p.1 p.2).parameter_eq
        (he.symm ▸ alphaRectangleMap_boundary q.1 q.2)
    rcases p with ⟨t, s⟩
    rcases q with ⟨u, v⟩
    dsimp only at ht
    subst u
    obtain ⟨_, hlr, _, hh, _⟩ := alphaRectangle_bounds t.property
    have hphase := (AlphaRectanglePhase.phase_eq_iff hlr hh s.property v.property).mp he
    exact Prod.ext rfl ((alpha_short_projection_eq_iff s v).mpr hphase)
  · intro he
    have ht : p.1 = q.1 := congrArg (fun z : AlphaInterval × PeriodCircle => z.1) he
    rcases p with ⟨t, s⟩
    rcases q with ⟨u, v⟩
    dsimp only at ht
    subst u
    obtain ⟨_, hlr, _, hh, _⟩ := alphaRectangle_bounds t.property
    exact (AlphaRectanglePhase.phase_eq_iff hlr hh s.property v.property).mpr
      ((alpha_short_projection_eq_iff s v).mp (congrArg Prod.snd he))

/-- Actual joint continuous descent through the original period-eight circle. -/
def alphaPlane : C(AlphaInterval × PeriodCircle, ℝ × ℝ) :=
  isQuotientMap_alphaCircleProjection.lift alphaRectangleMap
    (fun p q he => (alphaRectangleMap_eq_iff p q).mpr he)

theorem alphaPlane_on_interval (t : AlphaInterval) (s : CylinderOrbitFibers.Short) :
    alphaPlane (t, shortCircleProjection s) = alphaRectangleMap (t, s) :=
  ContinuousMap.congr_fun (isQuotientMap_alphaCircleProjection.lift_comp
    alphaRectangleMap (fun p q he => (alphaRectangleMap_eq_iff p q).mpr he)) (t, s)

theorem injective_alphaPlane : Injective alphaPlane := by
  intro p q he
  obtain ⟨p', rfl⟩ := surjective_alphaCircleProjection p
  obtain ⟨q', rfl⟩ := surjective_alphaCircleProjection q
  exact (alphaRectangleMap_eq_iff p' q').mp
    ((alphaPlane_on_interval p'.1 p'.2).symm.trans
      (he.trans (alphaPlane_on_interval q'.1 q'.2)))

/-- The output has the original cube bound, with a strict margin. -/
theorem alphaPlane_bounds (p : AlphaInterval × PeriodCircle) :
    |(alphaPlane p).1| < 4 ∧ |(alphaPlane p).2| < 4 := by
  obtain ⟨s, hs⟩ := surjective_shortCircleProjection p.2
  have hb := (alphaRectangleMap_boundary p.1 s).mem_openBox p.1.property
  change |(alphaPlane (p.1, p.2)).1| < 4 ∧ |(alphaPlane (p.1, p.2)).2| < 4
  rw [← hs, alphaPlane_on_interval]
  exact ⟨abs_lt.mpr ⟨hb.1, hb.2.1⟩, abs_lt.mpr ⟨hb.2.2.1, hb.2.2.2⟩⟩

/-- Central identity is stated through the actual quotient coordinates. -/
theorem alphaPlane_central (t : AlphaInterval) {s : ℝ}
    (ht : |(t : ℝ)| ≤ 3) (hs : |s| ≤ 3) :
    alphaPlane (t, (s : PeriodCircle)) = ((t : ℝ), s) := by
  let u : CylinderOrbitFibers.Short := ⟨s, by
    have hh := abs_le.mp hs
    constructor <;> linarith⟩
  have he := alphaPlane_on_interval t u
  change alphaPlane (t, (s : PeriodCircle)) = _ at he
  rw [he]
  change AlphaRectanglePhase.phase (alphaLeft t) (alphaRight t) (alphaHeight t) s = _
  rw [AlphaRectanglePhase.phase_central _ _ _ _ hs, alphaLeft_eq_self_of_abs_le ht]

/-- The chosen zero phase remains on the first real coordinate axis. -/
theorem alphaPlane_zero (t : AlphaInterval) :
    alphaPlane (t, 0) = (alphaLeft t, 0) := by
  have he := alphaPlane_on_interval t ⟨0, by norm_num⟩
  simpa [shortCircleProjection, alphaRectangleMap,
    AlphaRectanglePhase.phase_central _ _ _ _ (show |(0 : ℝ)| ≤ 3 by norm_num)] using he

/-- Openness is a conclusion of the concrete map and the actual annulus charts. -/
theorem isOpenEmbedding_alphaPlane : IsOpenEmbedding alphaPlane := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let H := EuclideanSpace ℝ (Fin 2)
  let eCircle : PeriodCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num)
  let : ChartedSpace E₁ PeriodCircle := eCircle.symm.chartedSpace
  let : ChartedSpace ℝ AlphaInterval := inferInstanceAs (ChartedSpace ℝ alphaInterval)
  let : ChartedSpace (ModelProd ℝ E₁) (AlphaInterval × PeriodCircle) := inferInstance
  let eS : (ℝ × E₁) ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [E₁, H])
  let eT : (ℝ × ℝ) ≃L[ℝ] H := ContinuousLinearEquiv.ofFinrankEq (by simp [H])
  let eSmodel : ModelProd ℝ E₁ ≃ₜ H := eS.toHomeomorph
  let : ChartedSpace H (AlphaInterval × PeriodCircle) :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph
      (M := AlphaInterval × PeriodCircle) eSmodel
  let : ChartedSpace H (ℝ × ℝ) :=
    DifferentialGeometry.Manifold.chartedSpaceTransHomeomorph (M := ℝ × ℝ) eT.toHomeomorph
  exact isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨alphaPlane.continuous, injective_alphaPlane,
      DifferentialGeometry.Topology.isOpenMap_of_continuous_injective
        (E := H) alphaPlane.continuous injective_alphaPlane⟩

end EdwardsKirbyPeriodization
