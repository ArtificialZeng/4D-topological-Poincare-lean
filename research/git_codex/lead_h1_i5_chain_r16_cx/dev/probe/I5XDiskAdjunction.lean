import I5XRetractPi1

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

section Generic

variable {Z : Type} [TopologicalSpace Z]

/-- The effect needed from a single abstract two-disk adjunction at all basepoints. -/
def attachedCircle {A : Set Z} (f : Disk 2 → Z) (hf : Continuous f)
    (hb : f '' CircleSource ⊆ A) : C(CircleSource, A) :=
  ⟨fun z => ⟨f z, hb (mem_image_of_mem f z.property)⟩,
    (hf.comp continuous_subtype_val).subtype_mk _⟩

def attachedCircleLoops {A : Set Z} (f : C(CircleSource, A))
    (x : A) : Set (FundamentalGroup A x) :=
  {g | ∃ z, ∃ a : FundamentalGroup CircleSource z, ∃ p : Path (f z) x,
    FundamentalGroup.fundamentalGroupMulEquivOfPath p (FundamentalGroup.map f z a) = g}

def twoDiskAdjunctionTarget : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] (A : Set Z) (_ : IsClosed A)
    (f : Disk 2 → Z) (hf : Continuous f)
    (_ : InjOn f (closedBall 0 1)) (hb : f '' CircleSource ⊆ A)
    (_ : f '' ball 0 1 ⊆ Aᶜ),
    pi1Surj A (A ∪ f '' closedBall 0 1) subset_union_left ∧
    ∀ x : A, (FundamentalGroup.map
      (inc A (A ∪ f '' closedBall 0 1) subset_union_left) x).ker =
      Subgroup.normalClosure (attachedCircleLoops (attachedCircle f hf hb) x)

def threeDiskAdjunctionTarget : Prop :=
  ∀ {Z : Type} [TopologicalSpace Z] [T2Space Z] (A : Set Z) (_ : IsClosed A)
    (f : CD 2 → Z) (_ : Continuous f)
    (_ : InjOn f (closedBall 0 1)) (_ : f '' sphere 0 1 ⊆ A)
    (_ : f '' ball 0 1 ⊆ Aᶜ),
    Pi1Iso A (A ∪ f '' closedBall 0 1) subset_union_left

private theorem inc_map_comp {A C T : Set Z} (hAC : A ⊆ C) (hCT : C ⊆ T) (x : A) :
    FundamentalGroup.map (inc A T (hAC.trans hCT)) x =
      (FundamentalGroup.map (inc C T hCT) (inc A C hAC x)).comp
        (FundamentalGroup.map (inc A C hAC) x) := by
  apply MonoidHom.ext
  intro p
  exact congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.map_comp (p := p.toPath)
      (f := inc A C hAC) (g := inc C T hCT))

theorem pi1Surj_comp_iso {A C T : Set Z} (hAC : A ⊆ C) (hCT : C ⊆ T)
    (hA : pi1Surj A C hAC) (hC : Pi1Iso C T hCT) :
    pi1Surj A T (hAC.trans hCT) := by
  let f := inc A C hAC
  let g := inc C T hCT
  refine ⟨?_, ?_, ?_⟩
  · intro t
    obtain ⟨c, hct⟩ := hC.1 t
    obtain ⟨a, hac⟩ := hA.1 c
    exact ⟨a, (hac.map g.continuous).trans hct⟩
  · intro a b h
    exact hA.2.1 a b (hC.2.1 (f a) (f b) h)
  · intro a
    rw [inc_map_comp]
    exact (hC.2.2 (f a)).2.comp (hA.2.2 a)

theorem pi1Iso_comp {A C T : Set Z} (hAC : A ⊆ C) (hCT : C ⊆ T)
    (hA : Pi1Iso A C hAC) (hC : Pi1Iso C T hCT) :
    Pi1Iso A T (hAC.trans hCT) := by
  have hs : pi1Surj A C hAC := ⟨hA.1, hA.2.1, fun x => (hA.2.2 x).2⟩
  have ht := pi1Surj_comp_iso hAC hCT hs hC
  refine ⟨ht.1, ht.2.1, fun x => ⟨?_, ht.2.2 x⟩⟩
  rw [inc_map_comp hAC hCT x]
  exact (hC.2.2 _).1.comp (hA.2.2 x).1

theorem inc_ker_eq_of_pi1Iso {A C T : Set Z} (hAC : A ⊆ C) (hCT : C ⊆ T)
    (hC : Pi1Iso C T hCT) (x : A) :
    (FundamentalGroup.map (inc A T (hAC.trans hCT)) x).ker =
      (FundamentalGroup.map (inc A C hAC) x).ker := by
  rw [inc_map_comp hAC hCT x]
  apply Subgroup.ext
  intro q
  let f := FundamentalGroup.map (inc A C hAC) x
  let g := FundamentalGroup.map (inc C T hCT) (inc A C hAC x)
  change g (f q) = 1 ↔ f q = 1
  constructor
  · intro h
    apply (hC.2.2 _).1
    change g (f q) = g 1
    rw [map_one]
    exact h
  · intro h
    rw [h, map_one]

end Generic

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The real incoming/outgoing maps follow from the two closed disk adjunction
calculations and the frozen result's two retractions. -/
theorem frontierTradePi1Target_of_diskAdjunctions
    (h2 : twoDiskAdjunctionTarget) (h3 : threeDiskAdjunctionTarget) :
    frontierTradePi1Target U := by
  intro B X N mode M Res
  let T := trace mode X Res.tail
  let f := M.core.core
  let g : CocoreR2 Res.tail T M.support .interior 2 := Res.cocore 0
  let K₂ := frontier X ∪ f '' closedBall 0 1
  let K₃ := frontier Res.tail ∪ g.map '' closedBall 0 1
  have hcore : (⋃ i, (M.sites i).disk) = f '' closedBall 0 1 := by
    change (⋃ _ : Fin 1, f '' closedBall 0 1) = f '' closedBall 0 1
    exact iUnion_const _
  have hcocore : (⋃ i, (Res.cocore i).set) = g.map '' closedBall 0 1 := by
    ext w
    constructor
    · intro hw
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      have he : i = 0 := Subsingleton.elim _ _
      subst i
      exact hi
    · intro hw
      exact mem_iUnion.mpr ⟨0, hw⟩
  have r₂ : SetRetract T K₂ := by
    apply setRetract_of_stratRetract (U := U)
    simpa only [K₂, ← hcore] using Res.retract_core
  have r₃ : SetRetract T K₃ := by
    apply setRetract_of_stratRetract (U := U)
    simpa only [K₃, ← hcocore] using Res.retract_cocore
  have hinner₂ : f '' ball 0 1 ⊆ (frontier X)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ closedBall 0 1 \ sphere 0 1 := by
      rwa [closedBall_sdiff_sphere]
    have hx := M.core.side (mem_image_of_mem f hz')
    cases mode with
    | attach => exact fun hF => hx ((neat_isClosed N).frontier_subset hF)
    | subtract => exact fun hF => hF.2 hx
  have hbdry₃ : g.map '' sphere 0 1 ⊆ frontier Res.tail := by
    rintro _ ⟨z, hz, rfl⟩
    exact g.boundary (mem_image_of_mem _ ⟨hz, sphere_subset_closedBall hz⟩)
  have hinner₃ : g.map '' ball 0 1 ⊆ (frontier Res.tail)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact (g.inside (mem_image_of_mem _ ⟨hz, ball_subset_closedBall hz⟩)).2
  obtain ⟨hπ₂, hk⟩ := h2 (frontier X) isClosed_frontier f M.core.smooth.continuous
    M.core.injOn M.core.attaching hinner₂
  have hπ₃ := h3 (frontier Res.tail) isClosed_frontier g.map g.continuous g.injOn hbdry₃ hinner₃
  have hRet₂ := pi1Iso_of_setRetract r₂
  refine ⟨subset_union_left.trans r₂.1, subset_union_left.trans r₃.1,
    pi1Surj_comp_iso subset_union_left r₂.1 hπ₂ hRet₂,
    pi1Iso_comp subset_union_left r₃.1 hπ₃ (pi1Iso_of_setRetract r₃), ?_⟩
  intro x
  rw [inc_ker_eq_of_pi1Iso subset_union_left r₂.1 hRet₂]
  exact hk x

end Poincare4D.H1.Handle.I5X
