import SameSeamMeridianTarget
import SurgeryInput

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

/-- Literal original second-coordinate loop. -/
def wParameter (α : Circle) : C(loopCircle,Circle × Circle) :=
  ⟨fun θ=>(α,phaseCoordinate θ),continuous_const.prodMk phaseCoordinate.continuous⟩

/-- The already proved original whole-complement trace, not an input nullity.
It is intentionally NOT recast as a map into saSet. -/
def originalWTrace (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (α : Circle) :
    C(I × loopCircle,ThreeStageLowSpineComplement T) :=
  let H := Classical.choose (TorusNeighborhood.innerPi1Zero_holds T hT v j (wParameter α))
  let hH := Classical.choose_spec (TorusNeighborhood.innerPi1Zero_holds T hT v j (wParameter α))
  ⟨fun p=>⟨H p,hH.1 p⟩,H.continuous.subtype_mk _⟩

/-- Safe minimal enlarged-atlas consumer. It contains the actual already-proved
trace and existing marked footprint, with a smooth inclusion of the existing
atlas and unchanged actual marked charts. It does NOT assert every trace point
is native-interior: that is a separate required relative-pushing leaf. -/
def originalWFillingFootprintAtlasTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (α : Circle),
    ∃ W : Set (ThreeStageLowSpineComplement T),IsOpen W ∧
      ∃ hsub : saSet T v ⊆ W,
        (∀ p,originalWTrace T hT v j α p∈W) ∧
        ∃ A : ChartedSpace (EuclideanHalfSpace 4) W,
          @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ W _ A ∧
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

#print axioms originalWTrace
#print axioms originalWFillingFootprintAtlasTarget
end Poincare4D.ActualSameSeamMeridianNextSpec
