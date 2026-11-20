import H3TargetR4
import H2FData

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism H2R5 H3
open DifferentialGeometry.Topology
open CompactTriadInterface (Foot)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

private def forwardTwo {Z : RelTriad U} {T : Relative23 Z}
    (E : PresentationExportR21 T) (j : Fin T.two) : C(CompactTriadInterface.Handle 2,W U) :=
  E.canonical.middleMap.comp (E.canonical.triad.filtration.twoLayer.cells.comp
    ⟨fun q => (E.a j,q),continuous_const.prodMk continuous_id⟩)

private def forwardThree {Z : RelTriad U} {T : Relative23 Z}
    (E : PresentationExportR21 T) (j : Fin T.three) : C(CompactTriadInterface.Handle 3,W U) :=
  E.canonical.final.comp (E.canonical.triad.filtration.threeLayer.cells.comp
    ⟨fun q => (E.d j,q),continuous_const.prodMk continuous_id⟩)

private def reversingThree : C(CompactTriadInterface.Handle 3, CompactTriadInterface.Handle 2) :=
  ⟨Prod.swap,continuous_swap⟩

private def reversingTwo : C(CompactTriadInterface.Handle 2, CompactTriadInterface.Handle 3) :=
  ⟨Prod.swap,continuous_swap⟩

private def integralCoeffIsoR2 : ModuleCat.of ℤ ℤ ≅ integralSingularCoefficients where
  hom := ModuleCat.ofHom ULift.moduleEquiv.symm.toLinearMap
  inv := ModuleCat.ofHom ULift.moduleEquiv.toLinearMap
  hom_inv_id := by ext; rfl
  inv_hom_id := by ext; rfl

/-- The coefficients in R4 are ℤ and the topology API uses ULift ℤ.
The canonical coefficient isomorphism induces the bridge on the very
same relative quotient, by naturality on the top-subspace inclusion. -/
private def integralTopIsoR2 (U : Opens P) :
    relativeComplexR4 U ≅ integralRelativeChains (topFace U) := by
  let C : ModuleCat.{0} ℤ ⥤ TopCat.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
    AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)
  let η := C.mapIso integralCoeffIsoR2
  let incl := TopCat.ofHom (singularSubspaceInclusion (topFace U))
  change Limits.cokernel ((C.obj (ModuleCat.of ℤ ℤ)).map incl) ≅
    Limits.cokernel ((C.obj integralSingularCoefficients).map incl)
  exact Limits.cokernel.mapIso _ _ (η.app _) (η.app _) (η.hom.naturality incl)

/-- Q7. In the local relative pair at this marked handle a compare
column is the singular characteristic chain with the specified orientation.
The quotient by the actual old region permits lower-stage corrections.
Survival of the generator in this quotient is the local excision input. -/
structure OrientedCellNormalizationR2 (k : ℕ) (e : C(CompactTriadInterface.Handle k,W U))
    (orientation : integralRelativeHomology k (Foot k))
    (value : (relativeComplexR4 U).X k) where
  previous : Set (W U)
  top_in : topFace U ⊆ previous
  foot_in : MapsTo e (Foot k) previous
  cycle : (integralRelativeChains (Foot k)).cycles k
  orientation_eq : ((integralRelativeChains (Foot k)).homologyπ k).hom cycle = orientation
  projects_to_cell :
    ((integralRelativeChainMap (ContinuousMap.id _) top_in).f k).hom
      (((integralTopIsoR2 U).hom.f k).hom value) =
      ((integralRelativeChainMap e foot_in).f k).hom
        (((integralRelativeChains (Foot k)).iCycles k).hom cycle)
  survives : integralRelativeHomologyMap k e foot_in orientation ≠ 0

theorem OrientedCellNormalizationR2.value_ne_zero {k : ℕ}
    {e : C(CompactTriadInterface.Handle k,W U)} {orientation : integralRelativeHomology k (Foot k)}
    {value : (relativeComplexR4 U).X k} (N : OrientedCellNormalizationR2 k e orientation value) :
    value ≠ 0 := by
  intro hz
  let f := integralRelativeChainMap e N.foot_in
  have hp := N.projects_to_cell
  simp only [hz, map_zero] at hp
  have hc := congrArg (fun g => g.hom N.cycle) (HomologicalComplex.cyclesMap_i f k)
  change ((integralRelativeChains N.previous).iCycles k).hom
      ((HomologicalComplex.cyclesMap f k).hom N.cycle) =
    (f.f k).hom (((integralRelativeChains (Foot k)).iCycles k).hom N.cycle) at hc
  have hz' : (HomologicalComplex.cyclesMap f k).hom N.cycle = 0 := by
    apply (ModuleCat.mono_iff_injective ((integralRelativeChains N.previous).iCycles k)).1
      inferInstance
    rw [map_zero, hc]
    exact hp.symm
  have hh := congrArg (fun g => g.hom N.cycle) (HomologicalComplex.homologyπ_naturality f k)
  change integralRelativeHomologyMap k e N.foot_in
      (((integralRelativeChains (Foot k)).homologyπ k).hom N.cycle) =
    ((integralRelativeChains N.previous).homologyπ k).hom
      ((HomologicalComplex.cyclesMap f k).hom N.cycle) at hh
  rw [N.orientation_eq, hz', map_zero] at hh
  exact N.survives hh

/-- COMPARE reads the actual cells of the marked B/X exports. In the even
direction the two disk factors are exchanged and the degree is switched.
The even dual orientations must be supplied with the chain equations of
the same signed joint export. -/
structure PieceCompareR2 (J : JointExportR4 B) (i : ℕ) {Z : RelTriad U}
    {T : Relative23 Z} (E : PresentationExportR21 T)
    (two : Fin T.two → H3.Handle B.core) (three : Fin T.three → H3.Handle B.core) : Prop where
  oddTwo : i % 2 = 1 → ∀ j, Nonempty (OrientedCellNormalizationR2 2 (forwardTwo E j)
    (E.canonical.triad.homology.orientationTwo (E.a j) 0) (J.compare2 (Finsupp.single (two j) 1)))
  oddThree : i % 2 = 1 → ∀ j, Nonempty (OrientedCellNormalizationR2 3 (forwardThree E j)
    (E.canonical.triad.homology.orientationThree (E.d j) 0) (J.compare3 (Finsupp.single (three j) 1)))
  evenTwo : i % 2 ≠ 1 → ∀ j, ∃ a : Module.Basis (Fin 1) ℤ (integralRelativeHomology 3 (Foot 3)),
    Nonempty (OrientedCellNormalizationR2 3 ((forwardTwo E j).comp reversingThree)
      (a 0) (J.compare3 (Finsupp.single (two j) 1)))
  evenThree : i % 2 ≠ 1 → ∀ j, ∃ a : Module.Basis (Fin 1) ℤ (integralRelativeHomology 2 (Foot 2)),
    Nonempty (OrientedCellNormalizationR2 2 ((forwardThree E j).comp reversingTwo)
      (a 0) (J.compare2 (Finsupp.single (three j) 1)))

/-- Q7. F:3854–3873. Normalization for both degrees of the actual R4 chain
map, including its even dual. This is an H3-facing condition on the SAME B. -/
def CompareTargetR2 (J : JointExportR4 B) : Prop :=
  ∀ i, PieceCompareR2 J i (B.Bexport i) (hB2 B.core i) (hB3 B.core i) ∧
    PieceCompareR2 J i (B.Xexport i) (hX2 B.core i) (hX3 B.core i)

def JointExportTargetR2 (B : BlueprintR21 O) : Prop :=
  ∃ J : JointExportR4 B, CompareTargetR2 J

theorem compare3_ne_zero_of_three {J : JointExportR4 B} (N : CompareTargetR2 J)
    (σ : H3.Handle B.core) (hσ : σ.is3 1) : J.compare3 ≠ 0 := by
  intro hz
  have hval : J.compare3 (Finsupp.single σ 1) = 0 :=
    congrArg (fun m => m (Finsupp.single σ 1)) hz
  rcases σ with ⟨i, (j | j) | (j | j)⟩
  · have h : i % 2 = 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨C⟩ := (N i).1.oddThree h j
    exact C.value_ne_zero hval
  · have h : i % 2 = 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨C⟩ := (N i).2.oddThree h j
    exact C.value_ne_zero hval
  · have h : i % 2 ≠ 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨_,⟨C⟩⟩ := (N i).1.evenTwo h j
    exact C.value_ne_zero hval
  · have h : i % 2 ≠ 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨_,⟨C⟩⟩ := (N i).2.evenTwo h j
    exact C.value_ne_zero hval

theorem compare2_ne_zero_of_two {J : JointExportR4 B} (N : CompareTargetR2 J)
    (σ : H3.Handle B.core) (hσ : ¬ σ.is3 1) : J.compare2 ≠ 0 := by
  intro hz
  have hval : J.compare2 (Finsupp.single σ 1) = 0 :=
    congrArg (fun m => m (Finsupp.single σ 1)) hz
  rcases σ with ⟨i, (j | j) | (j | j)⟩
  · have h : i % 2 ≠ 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨_,⟨C⟩⟩ := (N i).1.evenThree h j
    exact C.value_ne_zero hval
  · have h : i % 2 ≠ 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨_,⟨C⟩⟩ := (N i).2.evenThree h j
    exact C.value_ne_zero hval
  · have h : i % 2 = 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨C⟩ := (N i).1.oddTwo h j
    exact C.value_ne_zero hval
  · have h : i % 2 = 1 := by simpa [H3.Handle.is3] using hσ
    obtain ⟨C⟩ := (N i).2.oddTwo h j
    exact C.value_ne_zero hval

/-- Q5. A global flow forces these scaled heights to agree at every common
realized point. The supported isotopy and marked-contact clauses alone
supply no such equality or compatible local flow germ. -/
theorem flow_height_agrees_at_BX_overlap (F : FlowExportR3 B) (i j : ℕ)
    (x : (B.Bexport i).canonical.spaces.X) (y : (B.Xexport j).canonical.spaces.X)
    (h : (B.Bexport i).canonical.final x = (B.Xexport j).canonical.final y) :
    F.Boffset i + dir i * F.Bscale i * (B.Bexport i).canonical.triad.regular.height x =
      F.Xoffset j + dir j * F.Xscale j * (B.Xexport j).canonical.triad.regular.height y := by
  rw [← F.B_height i x, ← F.X_height j y, h]

end Poincare4D.H2F
