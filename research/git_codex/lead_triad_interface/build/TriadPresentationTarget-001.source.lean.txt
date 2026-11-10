import CompactTriadGeometry

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CompactTriadInterface
open ProperCobordism NativeComparisonTransport OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse CountableBufferedAttachments
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The old stage as the actual image in its successor. -/
def Old {U : Opens P} {A B : CompactTriad U} {k n : ℕ} (L : RelativeLayer A B k n) :
    Set B.carrier := range (inc A.carrier B.carrier L.inclusion)

def oldPull {U : Opens P} {A B : CompactTriad U} {k n : ℕ}
    (L : RelativeLayer A B k n) : C(Old L, A.carrier) :=
  { toFun := fun x => ⟨x.val.val, by
      obtain ⟨a, ha⟩ := x.property
      have hv : x.val.val = a.val := (congrArg Subtype.val ha).symm
      rw [hv]
      exact a.property⟩
    continuous_toFun := by
      apply Continuous.subtype_mk
      exact continuous_subtype_val.comp continuous_subtype_val }


/-- Actual handle pair map, induced by the same attaching-quotient cell map. -/
def cellHomology {U : Opens P} {A B : CompactTriad U} {k n : ℕ}
    (L : RelativeLayer A B k n) (j : Fin n) :
    integralRelativeHomology k (Foot k) →ₗ[ℤ] integralRelativeHomology k (Old L) :=
  integralRelativeHomologyMap k
    (L.cells.comp ⟨fun q => (j, q), continuous_const.prodMk continuous_id⟩)
    (by
      intro q hq
      exact ⟨(L.attach (j, ⟨q, hq⟩)).val, (L.seam (j, ⟨q, hq⟩)).symm⟩)

/-- Oriented handle generators are their actual pair-map images. The bases
cannot be changed while these equations and orientations are retained. -/
structure HandleHomology {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) where
  orientationTwo : Fin D.two → Module.Basis (Fin 1) ℤ (integralRelativeHomology 2 (Foot 2))
  orientationThree : Fin D.three → Module.Basis (Fin 1) ℤ (integralRelativeHomology 3 (Foot 3))
  twoBasis : (Fin D.two → ℤ) ≃ₗ[ℤ] integralRelativeHomology 2 (Old D.twoLayer)
  threeBasis : (Fin D.three → ℤ) ≃ₗ[ℤ] integralRelativeHomology 3 (Old D.threeLayer)
  two_generator : ∀ j, twoBasis (Pi.single j 1) =
    cellHomology D.twoLayer j (orientationTwo j 0)
  three_generator : ∀ j, threeBasis (Pi.single j 1) =
    cellHomology D.threeLayer j (orientationThree j 0)

/-- DEFINED from the filtration's actual pair connecting map, pullback of the
old-stage image, and quotient to the preceding pair. There is no boundary field. -/
def incidence {U : Opens P} {Z : CompactTriad U} {D : RelativeFiltration Z}
    (H : HandleHomology D) : (Fin D.three → ℤ) →ₗ[ℤ] (Fin D.two → ℤ) :=
  H.twoBasis.symm.toLinearMap.comp
    ((integralAbsoluteToRelative 2 (Old D.twoLayer)).comp
      ((integralSingularHomologyMap 2 (oldPull D.threeLayer)).comp
        ((integralRelativeConnecting 2 (Old D.threeLayer)).comp H.threeBasis.toLinearMap)))

/-- Canonical change of relative subspace: lower face to the whole middle stage. -/
def lowerToMiddle {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) :
    integralRelativeHomology 3 Z.lower →ₗ[ℤ] integralRelativeHomology 3 (Old D.threeLayer) :=
  integralRelativeHomologyMap 3 (ContinuousMap.id Z.carrier) (by
    intro x hx
    rw [D.threeLayer.lower_eq] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact ⟨a, rfl⟩)

/-- Explicit homology lift on C3 cycles, with a canonical commuting square and
uniqueness. It is not a basis of an unrelated module or a map on noncycles.
Constructing this lift from the finite attachment chain model is OPEN. -/
structure RelativeClassLift {U : Opens P} {Z : CompactTriad U} {D : RelativeFiltration Z}
    (H : HandleHomology D) where
  classes : LinearMap.ker (incidence H) →ₗ[ℤ] integralRelativeHomology 3 Z.lower
  square : ∀ c, lowerToMiddle D (classes c) = H.threeBasis c.val
  faithful : Injective (lowerToMiddle D)

/-- Zero and sphere inclusions used in the literal handle-coordinate marks. -/
def zeroDisk (k : ℕ) : Disk k := ⟨0, by simp⟩
def sphereDisk (s : Sphere2) : Disk 3 := ⟨s.val, by
  exact Metric.mem_closedBall.mpr (le_of_eq s.property)⟩
def sphereFoot (s : Sphere2) (a : Disk 2) : Foot 3 :=
  ⟨(sphereDisk s, a), by simpa only [Foot, mem_ofPred_eq, sphereDisk, Metric.mem_sphere, dist_zero_right] using s.property⟩

/-- Actual tubes at the intrinsic outgoing face after all 2-handles. The belt
and attaching marks are forced to be the same layer cell/foot maps. -/
structure MarkedMiddle {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) where
  ascendingTube : Fin D.two → C(Sphere2 × Disk 2, D.afterTwo.upper)
  descendingTube : Fin D.three → C(Sphere2 × Disk 2, D.afterTwo.upper)
  ascending_emb : ∀ j, IsClosedEmbedding (ascendingTube j)
  descending_emb : ∀ j, IsClosedEmbedding (descendingTube j)
  belt_eq : ∀ j s a, (ascendingTube j (s,a)).val =
    D.twoLayer.cells (j, (a, sphereDisk s))
  attaching_eq : ∀ j s a, descendingTube j (s,a) = D.threeLayer.attach (j, sphereFoot s a)

/-- Revised sphere record is indexed by the same filtration and oriented
homology comparisons; it has no independently erasable matrix. -/
structure RevisedSphereRecord {U : Opens P} {Z : CompactTriad U}
    (D : RelativeFiltration Z) (H : HandleHomology D) where
  marks : MarkedMiddle D
  relativeClasses : RelativeClassLift H

def RevisedSphereRecord.ascending {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H)
    (j : Fin D.two) : C(Sphere2, D.afterTwo.upper) :=
  (S.marks.ascendingTube j).comp ⟨fun s => (s, zeroDisk 2), continuous_id.prodMk continuous_const⟩
def RevisedSphereRecord.descending {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H)
    (j : Fin D.three) : C(Sphere2, D.afterTwo.upper) :=
  (S.marks.descendingTube j).comp ⟨fun s => (s, zeroDisk 2), continuous_id.prodMk continuous_const⟩
def RevisedSphereRecord.boundary {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (_S : RevisedSphereRecord D H) := incidence H

def RevisedSphereRecord.handleToRelativeHomology {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H) :=
  S.relativeClasses.classes

abbrev OriginalStage {U : Opens P} (R : OriginalRealization U) (n : ℕ) :=
  (stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n).carrier

def twoCenter {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) (j : Fin D.two) :
    Z.carrier := inc D.afterTwo.carrier Z.carrier D.threeLayer.inclusion
      (D.twoLayer.cells (j, (zeroDisk 2, zeroDisk 3)))
def threeCenter {U : Opens P} {Z : CompactTriad U} (D : RelativeFiltration Z) (j : Fin D.three) :
    Z.carrier := D.threeLayer.cells (j, (zeroDisk 3, zeroDisk 2))

/-- A relative function can be changed or parity-inverted. It is compared to
one R on the same carrier, never declared to be its exhaustion restriction. -/
structure RelativeModification {U : Opens P} (R : OriginalRealization U)
    (Z : CompactTriad U) (D : RelativeFiltration Z) where
  function : C(Z.carrier, ℝ)
  smooth : letI := Z.charts; ContMDiff triadModel 𝓘(ℝ,ℝ) ∞ function
  lower : ∀ x ∈ Z.lower, function x = 0
  upper : ∀ x ∈ Z.upper, function x = 1
  side : ∀ x : Z.side, function x.val = ((Z.side_product x).2 : ℝ)
  cuts : Fin 2 → ℝ
  cut_order : 0 < cuts 0 ∧ cuts 0 < cuts 1 ∧ cuts 1 < 1
  initial_sublevel : range (fun x : D.initial.carrier =>
    inc D.afterTwo.carrier Z.carrier D.threeLayer.inclusion
      (inc D.initial.carrier D.afterTwo.carrier D.twoLayer.inclusion x)) =
    {x | function x ≤ cuts 0}
  middle_sublevel : Old D.threeLayer = {x | function x ≤ cuts 1}
  critical_exact : letI := Z.charts; ∀ x : Z.carrier,
    IsCriticalPointAt triadModel function x ↔
      x ∈ range (twoCenter D) ∨ x ∈ range (threeCenter D)
  nondegenerate : letI := Z.charts; ∀ x : Z.carrier,
    IsCriticalPointAt triadModel function x →
      IsNondegenerateCriticalPointAt triadModel function x
  two_index : letI := Z.charts; ∀ j,
    sigNeg (chartHessianAt (fun y => function ((extChartAt triadModel (twoCenter D j)).symm y))
      (extChartAt triadModel (twoCenter D j) (twoCenter D j))) = 2
  three_index : letI := Z.charts; ∀ j,
    sigNeg (chartHessianAt (fun y => function ((extChartAt triadModel (threeCenter D j)).symm y))
      (extChartAt triadModel (threeCenter D j) (threeCenter D j))) = 3
  protectedSet : Set Z.carrier
  comparison : C(unitInterval × Z.carrier, ℝ)
  original_end : ∀ x, comparison (0,x) = R.function x.val
  relative_end : ∀ x, comparison (1,x) = function x
  fixed : ∀ t x, x ∈ protectedSet → comparison (t,x) = R.function x.val
  originalIndex : ℕ
  toOriginal : C(Z.carrier, OriginalStage R originalIndex)
  same_point : ∀ x, R.realization
    (colimitInclusion R.inputs R.data.smooth R.data.sublevels R.bottom_baseline
      R.top_baseline originalIndex (toOriginal x)) = x.val

/-- An explicit output contract for ONE relative modification. No instance or
existence theorem for this record is supplied by OriginalRealization alone. -/
structure ActualRelativePresentation {U : Opens P} (R : OriginalRealization U) where
  triad : CompactTriad U
  filtration : RelativeFiltration triad
  homology : HandleHomology filtration
  classes : RelativeClassLift homology
  middle : MarkedMiddle filtration
  modification : RelativeModification R triad filtration

/-- The only frozen theorem target is the conditional projection retaining
actual sphere marks, the defined incidence and the tied relative classes. -/
def triadSphereProjectionTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
    (A : ActualRelativePresentation R),
    ∃ S : RevisedSphereRecord A.filtration A.homology,
      S.marks = A.middle ∧ S.relativeClasses = A.classes

end Poincare4D.CompactTriadInterface
