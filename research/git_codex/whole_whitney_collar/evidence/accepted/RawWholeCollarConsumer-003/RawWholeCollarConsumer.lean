import SourceCornerPullback
import LensFillingTransfer
import ActualBandRibbonConsumer
import CornerEdgeRibbons
import TubeMapInterpolation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.WholeWhitneyCollar
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open NormalTubeParallelTransversality PrescribedLocalCornerPatch
open SmoothSignedWhitneyBoundaries CleanSphereArcs ActualWhitneyCircle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Recoverable predecessor checkpoint on the SAME actual C4 networks,
original tube pair and old null-disk. The two pulled-back corner patches
are immersed on actual OPEN lens-source sets. The filling has both whole
edge equations. No overlap agreement or whole collar is asserted. -/
theorem retained_network_corners_and_source_filling
    {Idx Jdx : Type} {f g : C(CleanSphereArcs.SphereTwo,X)}
    {e : Idx⊕Idx→X} {d : Jdx⊕Jdx→X}
    (L : LiftedSheetNetwork (J:=𝓡∂ 4) Idx f e)
    (R : LiftedSheetNetwork (J:=𝓡∂ 4) Jdx g d)
    (i : Idx) (j : Jdx) (A : TubeArcData O T Q S a b)
    (hL : A.arcs.leftExtension=L.network.extension i)
    (hR : A.arcs.rightExtension=R.network.extension j)
    (D : C(ClosedDisk,X))
    (hD : ∀ z : Circle, D ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap A.arcs.pair z) :
    ∃ (C₀ : CornerPiece O T Q S a b (normalSlice O T a A.u₀)
        A.arcs.leftExtension A.arcs.rightExtension cornerSourceZero)
      (C₁ : CornerPiece O T Q S a b (normalSlice O T a A.u₁)
        (fun t=>A.arcs.leftExtension (1-t)) (fun t=>A.arcs.rightExtension (1-t)) cornerSourceOne),
      (ContMDiffOn planeModel (𝓡∂ 4) ∞ (C₀.map ∘ sourceCornerHomeoZero.symm)
        (cornerSourceZero '' openSquare C₀.width) ∧
       (∀ z∈cornerSourceZero '' openSquare C₀.width,
        Injective (mfderiv planeModel (𝓡∂ 4) (C₀.map ∘ sourceCornerHomeoZero.symm) z)) ∧
       ∀ z∈openSquare C₀.width,
        (C₀.map ∘ sourceCornerHomeoZero.symm) (cornerSourceZero z)=C₀.map z) ∧
      (ContMDiffOn planeModel (𝓡∂ 4) ∞ (C₁.map ∘ sourceCornerHomeoOne.symm)
        (cornerSourceOne '' openSquare C₁.width) ∧
       (∀ z∈cornerSourceOne '' openSquare C₁.width,
        Injective (mfderiv planeModel (𝓡∂ 4) (C₁.map ∘ sourceCornerHomeoOne.symm) z)) ∧
       ∀ z∈openSquare C₁.width,
        (C₁.map ∘ sourceCornerHomeoOne.symm) (cornerSourceOne z)=C₁.map z) ∧
      ∃ E : Lens≃ₜClosedDisk, BoundaryComparison E ∧
        ∃ F : C(Lens,X), (∀ z, F z=D (E z)) ∧
          (∀ t : unitInterval, F (lensDiam t)=A.arcs.leftExtension t) ∧
          (∀ t : unitInterval, F (lensUpper t)=A.arcs.rightExtension t) := by
  obtain ⟨⟨C₀⟩,⟨C₁⟩⟩ := retained_C4_two_corner_pieces O T Q S a b L R i j A hL hR
  exact ⟨C₀,C₁,corner_zero_pullback O T Q S a b C₀,
    corner_one_pullback O T Q S a b C₁,
    smooth_pair_source_transferred_filling (𝓡∂ 4) A.arcs D hD⟩

end Poincare4D.WholeWhitneyCollar
