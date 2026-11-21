import H345MotionR4

/-! R11 phase measurements on the actual corrected-stage returned charts.
The glued disk uses the zero normal core of that chart and the original shadow. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold ContinuousMap
namespace Poincare4D.H345.R4

open Section10Skeleton OriginalCountableMorseDecomposition H2R5 H2R5Port H2R5PortBridge
open H3 ThreadingContract FiniteBranchingPlumbingTower
open Poincare4D.R11F
open Poincare4D.H345.R2 (CorrectedReturnRead H4Read)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : ThreadingRequestR3 R S₀ S₁ Q}
  {Z : Set S₀}

structure CorrectedPhaseRead (H : CorrectedReturnRead ρ Z)
    (shadow : C(unitInterval × unitInterval,S₁)) (D A : Set S₁) where
  disk : CoreShadowInput S₁ (rootR Q)
  core_eq : ∀ z, disk.core z = H.witness.chart.returned.chart
    (z,zeroNormal _ H.request.corrected.radius_ok.1.le)
  shadow_eq : disk.shadow = shadow
  phase : RelativePhaseRead _ _ H.witness.chart.returned.chart disk.glue D A

variable {O : H1.H1Output R} {B : BlueprintR21 O} {F : FlowExportR3 B}
  {Pk : PackageR3 B F} {H : H4Read Pk}

/-- The two literal phase slots used by Row 11, with the same sheets and
shadows that enter the corrected B-minus and X returns. -/
structure H4BoundaryPhaseReads (H : H4Read Pk) where
  b : ∀ i j, let pair := (Pk.a.bsys (i+1)).cover.pair j
    CorrectedPhaseRead (H.minus i j) (Pk.d.base.minus_attachment i j).shadow
      (range ((Pk.a.bsys (i+1)).d pair.k)) (range ((Pk.a.bsys (i+1)).a pair.j))
  x : ∀ i j, let pair := Pk.X.pair i j
    CorrectedPhaseRead (H.x i j) (Pk.X.attachment i j).shadow
      (range (Pk.N.descending i pair.k)) (range (ascending Pk.T i pair.a))

def H4WhitneyFramingLeaf (M : H4BoundaryPhaseReads H) : Prop :=
  (∀ i j, (M.b i j).phase.defect (FiniteKinkPorts.outerRadius_pos _) = 0) ∧
  (∀ i j, (M.x i j).phase.defect (FiniteKinkPorts.outerRadius_pos _) = 0)

def XAtlasAt (M : H4BoundaryPhaseReads H) (i : ℕ) (j : Fin (Pk.X.XT i).count) :=
  let pair := Pk.X.pair i j
  RelativeProductAtlas _ _ (H.x i j).witness.chart.returned.chart (M.x i j).disk.glue
    (range (Pk.N.descending i pair.k)) (range (ascending Pk.T i pair.a))
    (Pk.N.descending i pair.k pair.first.d) (Pk.N.descending i pair.k pair.second.d)

def BAtlasAt (M : H4BoundaryPhaseReads H) (i : ℕ) (j : Fin (Pk.T.Bconstructed (i+1)).count) :=
  let pair := (Pk.a.bsys (i+1)).cover.pair j
  RelativeProductAtlas _ _ (H.minus i j).witness.chart.returned.chart (M.b i j).disk.glue
    (range ((Pk.a.bsys (i+1)).d pair.k)) (range ((Pk.a.bsys (i+1)).a pair.j))
    ((Pk.a.bsys (i+1)).d pair.k pair.first.x) ((Pk.a.bsys (i+1)).d pair.k pair.second.x)

structure CalibratedAtlasLeaf (M : H4BoundaryPhaseReads H) : Prop where
  b : ∀ i j, let pair := (Pk.a.bsys (i+1)).cover.pair j
    CalibratedAtlasInput (M.b i j).phase (FiniteKinkPorts.outerRadius_pos _)
      ((Pk.a.bsys (i+1)).d pair.k pair.first.x) ((Pk.a.bsys (i+1)).d pair.k pair.second.x)
  x : ∀ i j, let pair := Pk.X.pair i j
    CalibratedAtlasInput (M.x i j).phase (FiniteKinkPorts.outerRadius_pos _)
      (Pk.N.descending i pair.k pair.first.d) (Pk.N.descending i pair.k pair.second.d)

structure FittedProducts (M : H4BoundaryPhaseReads H) where
  b : ∀ i j, BAtlasAt M i j
  x : ∀ i j, XAtlasAt M i j

def fittedProducts (M : H4BoundaryPhaseReads H) (h : H4WhitneyFramingLeaf M)
    (A : CalibratedAtlasLeaf M) : FittedProducts M where
  b i j := Classical.choice ((relativeAtlas_of_defect_zero (M.b i j).phase _ (h.1 i j)
    (A.b i j)).elim fun _ ⟨T, _⟩ => ⟨T⟩)
  x i j := Classical.choice ((relativeAtlas_of_defect_zero (M.x i j).phase _ (h.2 i j)
    (A.x i j)).elim fun _ ⟨T, _⟩ => ⟨T⟩)

end Poincare4D.H345.R4
