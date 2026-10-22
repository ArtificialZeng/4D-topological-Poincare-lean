import SeamChart

/-!
# CL-ACTUAL-OUTSIDE-SEAM-ATLAS: frozen targets

Task: integration `643f0c43a` (`coord/lead/tasks/CL-ACTUAL-OUTSIDE-SEAM-ATLAS/TASK.md`, `SPEC.md`). Earlier
targets (`SmoothAtlasTarget`, `SeamTarget`) and every earlier source are unchanged.

**Footprint (`outsideSeamSet`, literal from SPEC).** Inside the ORIGINAL complement `T₃ − C₁₋₂`, it is the union of:
- the depth-1 non-boundary set `depthOneSet T v` of CP4;
- for every depth-2 child `w` of `v`, the non-boundary points of the ORIGINAL block `w`;
- for every such `w`, the range of the proved outside-arc seam chart `seamChart T w`.

**Frozen targets.**
- `outsideSeamAtlasTarget` (literal from SPEC): the footprint is open and carries ONE `C^∞` half-space atlas,
  all of whose points are interior. For every kink `j` of `v`, a partial diffeomorphism with source containing
  the annulus has value literally `innerOpenPoint T v j (annulusMark p)`.
- `outsideSeamCompatibleAtlasTarget`: the same statement with the SAME atlas `A` also carrying:
  - every concrete seam chart `seamChart T w`, as a partial diffeomorphism with source exactly
    `seamSrc (seamDelta T w) seamEps` and quotient value `seamChart T w` at every source point;
  - every CP3 chart of block `v` with nonempty off-spine source, restricted to that source `wSrc T v i`,
    with value the original `blockIn T 1 v (blockMap …)`;
  - every CP3 chart of every child `w`, on its full source `blockSrc i`, with value the original
    `blockIn T 2 w (blockMap …)`.

Neither target takes an atlas, a transition package or nullity as input. The local PL arc, the path junctions,
depth 0, physical corners and working-interior nullity are not part of these targets and remain OPEN.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (BlockUnion blockIn)
open ThreeStageMeridian (threeStagePrefix lowSpine ThreeStageLowSpineComplement)
open TorusNeighborhood (innerOpenPoint collarWidth)

/-- The literal footprint: depth-1 interior, depth-2 child interiors and the proved outside-arc seam charts. -/
def outsideSeamSet (T : LevelTree) (v : Vertex T 1) :
    Set (ThreeStageLowSpineComplement T) :=
  depthOneSet T v ∪
    {x | ∃ w : Vertex T 2, (T.children 1 w).1 = v ∧
      (x.val ∈ blockIn T 2 w '' blockInterior (T.sign 2 w) ∨
       x.val ∈ Set.range (seamChart T w))}

/-- **Target (frozen, literal from SPEC).** One marked `C^∞` atlas on the outside-seam footprint. -/
def outsideSeamAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1),
    IsOpen (outsideSeamSet T v) ∧
    ∃ A : ChartedSpace (EuclideanHalfSpace 4) (outsideSeamSet T v),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ (outsideSeamSet T v) _ A ∧
      (∀ x : outsideSeamSet T v,
        @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      ∀ j : Fin (T.kinkCount 1 v),
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _
            (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
            Ambient _ _ (outsideSeamSet T v) _ A ∞,
          annulus (collarWidth / 2) ⊆ c.source ∧
          ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
            (((c.toPartialEquiv p : outsideSeamSet T v) :
                ThreeStageLowSpineComplement T) : BlockUnion T) =
              innerOpenPoint T v j (annulusMark p hp)

/-- **Target (frozen).** The SAME atlas carries the marked chart, every concrete seam chart and every original
CP3 chart, each as a partial diffeomorphism with its exact original value. -/
def outsideSeamCompatibleAtlasTarget : Prop :=
  ∀ (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T)
    (v : Vertex T 1),
    IsOpen (outsideSeamSet T v) ∧
    ∃ A : ChartedSpace (EuclideanHalfSpace 4) (outsideSeamSet T v),
      @IsManifold ℝ _ _ _ _ _ _ (𝓡∂ 4) ∞ (outsideSeamSet T v) _ A ∧
      (∀ x : outsideSeamSet T v,
        @ModelWithCorners.IsInteriorPoint ℝ _ _ _ _ _ _ (𝓡∂ 4) _ _ A x) ∧
      (∀ j : Fin (T.kinkCount 1 v),
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _
            (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
            Ambient _ _ (outsideSeamSet T v) _ A ∞,
          annulus (collarWidth / 2) ⊆ c.source ∧
          ∀ (p : Ambient) (hp : p ∈ annulus (collarWidth / 2)),
            (((c.toPartialEquiv p : outsideSeamSet T v) :
                ThreeStageLowSpineComplement T) : BlockUnion T) =
              innerOpenPoint T v j (annulusMark p hp)) ∧
      (∀ w : Vertex T 2, (T.children 1 w).1 = v →
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _
            (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
            Ambient _ _ (outsideSeamSet T v) _ A ∞,
          c.source = seamSrc (seamDelta T w) seamEps ∧
          ∀ (q : Ambient) (hq : q ∈ seamSrc (seamDelta T w) seamEps),
            (((c.toPartialEquiv q : outsideSeamSet T v) :
                ThreeStageLowSpineComplement T) : BlockUnion T) =
              seamChart T w ⟨q, hq⟩) ∧
      (∀ i : Option (Label (T.kinkCount 1 v)), (wSrc T v i).Nonempty →
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _
            (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
            Ambient _ _ (outsideSeamSet T v) _ A ∞,
          c.source = wSrc T v i ∧
          ∀ (p : Ambient) (hp : p ∈ wSrc T v i),
            (((c.toPartialEquiv p : outsideSeamSet T v) :
                ThreeStageLowSpineComplement T) : BlockUnion T) =
              blockIn T 1 v (blockMap (T.sign 1 v) i ⟨p, wSrc_sub T v i hp⟩).val) ∧
      ∀ w : Vertex T 2, (T.children 1 w).1 = v → ∀ i : Option (Label (T.kinkCount 2 w)),
        ∃ c : @PartialDiffeomorph ℝ _ Ambient _ _
            (EuclideanSpace ℝ (Fin 4)) _ _ Ambient _
            (EuclideanHalfSpace 4) _ 𝓘(ℝ, Ambient) (𝓡∂ 4)
            Ambient _ _ (outsideSeamSet T v) _ A ∞,
          c.source = blockSrc i ∧
          ∀ (p : Ambient) (hp : p ∈ blockSrc i),
            (((c.toPartialEquiv p : outsideSeamSet T v) :
                ThreeStageLowSpineComplement T) : BlockUnion T) =
              blockIn T 2 w (blockMap (T.sign 2 w) i ⟨p, hp⟩).val

end Poincare4D.ThreeStageSmoothAtlas

#print Poincare4D.ThreeStageSmoothAtlas.outsideSeamSet
#print Poincare4D.ThreeStageSmoothAtlas.outsideSeamAtlasTarget
#print Poincare4D.ThreeStageSmoothAtlas.outsideSeamCompatibleAtlasTarget
