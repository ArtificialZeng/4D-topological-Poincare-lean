import MarkedBoundaryFrameTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualNormalQuotientBundle ActualWhitneyBoundaryFraming

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual total tangent-bundle continuity of the literal marked derivative. -/
theorem markedColumn_continuous (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hb : ∀ u : Circle, cap (u:ℂ)=c.toPartialEquiv ((u:ℂ),β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (i : Fin 2) :
    Continuous (fun u : Circle =>
      (⟨cap (u:ℂ),markedColumn cap c β hb u i⟩ : TangentBundle JFour X)) := by
  let s : Circle → TangentBundle ICoord (ℂ × ℂ) :=
    fun u => ⟨((u:ℂ),β),(0,Complex.basisOneI i)⟩
  have hs : Continuous s := by
    convert! (tangentBundleModelSpaceHomeomorph ICoord).symm.continuous.comp
      ((continuous_subtype_val.prodMk continuous_const).prodMk
        (continuous_const : Continuous (fun _ : Circle => ((0:ℂ),Complex.basisOneI i)))) using 1
  have hm : Continuous (fun u => tangentMap ICoord JFour c.toPartialEquiv (s u)) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hc := c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds (hsource u))
    exact (hc.continuousAt_tangentMap (by simp)).comp hs.continuousAt
  apply hm.congr
  intro u
  exact (tangent_bundle_transport (hb u).symm _).symm

/-- Lifting the ACTUAL vector to the pullback, before taking its quotient. -/
theorem markedColumn_pullback_continuous (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hb : ∀ u : Circle, cap (u:ℂ)=c.toPartialEquiv ((u:ℂ),β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (i : Fin 2) :
    Continuous (fun u : Circle =>
      (⟨boundaryBase (Homeomorph.refl disk) u,markedColumn cap c β hb u i⟩ : NativePullback cap disk)) := by
  have hbase : Continuous (boundaryBase (Homeomorph.refl disk)) := by
    change Continuous (fun u : Circle => (⟨(u:ℂ),sphere_subset_closedBall u.property⟩ : disk))
    exact continuous_subtype_val.subtype_mk _
  apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
    (TangentSpace JFour) (fun z : disk => cap z)).continuous_iff.mpr
  exact hbase.prodMk (markedColumn_continuous cap c β hb hsource i)

/-- Continuity in the pre-existing COINDUCED normal quotient topology. -/
theorem markedQuotientColumn_continuous (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hb : ∀ u : Circle, cap (u:ℂ)=c.toPartialEquiv ((u:ℂ),β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (i : Fin 2) :
    Continuous (fun u : Circle =>
      (⟨boundaryBase (Homeomorph.refl disk) u,
        Submodule.Quotient.mk (markedColumn cap c β hb u i)⟩ : NormalTotal cap disk)) :=
  (nativeQuotient_continuous cap disk).comp
    (markedColumn_pullback_continuous cap c β hb hsource i)

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedQuotientColumn_continuous
