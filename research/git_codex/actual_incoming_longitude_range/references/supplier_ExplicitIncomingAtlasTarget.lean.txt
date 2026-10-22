import SameSeamMeridianTarget


noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameSeamMeridianNextSpec
open Set Metric Topology unitInterval Function
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteOuterTorusTwist (phaseCoordinate)
open ThreeStageMeridian ThreeStageSmoothAtlas

/-- Explicit depth-zero parent interior and original incoming corrected seam,
inside the ORIGINAL complement. No opaque existential filling is used. -/
def explicitIncomingFootprint (T : LevelTree) (v : Vertex T 1) :
    Set (ThreeStageLowSpineComplement T) :=
  saSet T v ∪
    {x | ∃ p : FiniteKinkPlumbing.Space (T.sign 0 (parentOf T v)),
      p∈blockInterior (T.sign 0 (parentOf T v)) ∧
      x.val=CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 0 (parentOf T v) p} ∪
    {x | ∃ a : FiniteKinkPorts.OuterTorus (T.kinkCount 1 v),
      ‖(a.2:ℂ)‖<GlobalSelfPlumbing.normalRadius ∧
      x.val=CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn T 1 v
        (FiniteCorrectedOuterMark.correctedMark (T.sign 1 v) a)}

/-- Concrete next atlas producer on literal original pieces. It does not assume
or assert that an opaque old null-homotopy has range in this footprint. -/
def explicitIncomingAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    ∃ W : Set (ThreeStageLowSpineComplement T),IsOpen W ∧
      explicitIncomingFootprint T v ⊆ W ∧
      ∃ hsub : saSet T v ⊆ W,
        ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
          @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
          (∀ x:W,@ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
          (letI := A
           letI := lChartedSpace (saFamily T v)
           ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞
             (fun x : saSet T v => (⟨x.val,hsub x.property⟩ : W))) ∧
          ∀ k : Fin (T.kinkCount 1 v),
            ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _ (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
                (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4) Ambient _ _ W _ A ∞,
              ThreeStageSmoothAtlas.annulus (TorusNeighborhood.collarWidth/2) ⊆ c.source ∧
              ∀ (p : Ambient) (hp : p∈ThreeStageSmoothAtlas.annulus (TorusNeighborhood.collarWidth/2)),
                (((c.toPartialEquiv p : W) : ThreeStageLowSpineComplement T) :
                  CassonDesignRealization.ArbitraryTree.InfiniteCorrected.BlockUnion T)=
                    TorusNeighborhood.innerOpenPoint T v k (annulusMark p hp)

#print axioms explicitIncomingFootprint
#print axioms explicitIncomingAtlasTarget
end Poincare4D.ActualSameSeamMeridianNextSpec
