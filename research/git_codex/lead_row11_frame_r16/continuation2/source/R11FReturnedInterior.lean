import R11FOpenTube

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open OriginalCountableMorseDecomposition Section10Skeleton H2R5Port H2R5PortBridge H3
open FiniteBranchingPlumbingTower Consumers
open ManifoldRelativeImmersion (JFour)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : ThreadingRequestR3 R S₀ S₁ Q}

/-- The open radial and normal interior of the literal compact return. -/
def returnedInteriorDomain (Q : LevelTree) (r : ℝ) : Opens (ℂ × ℂ) :=
  ⟨ball 0 (rootR Q) ×ˢ ball 0 r,isOpen_ball.prod isOpen_ball⟩

def returnedInteriorIn (z : returnedInteriorDomain Q ρ.radius) :
    ThreadingContract.CompactHandle Q ρ.radius :=
  (⟨z.val.1,ball_subset_closedBall z.property.1⟩,
    ⟨z.val.2,ball_subset_closedBall z.property.2⟩)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The returned full marking already gives an open product at its inner
core points in the actual four-level. The original chart is merely restricted. -/
theorem returnedInterior_openEmbedding [ChartedSpace (EuclideanHalfSpace 4) S₁]
    (c : ReturnedChartR3 ρ) :
    IsOpenEmbedding (fun z : returnedInteriorDomain Q ρ.radius => c.returned.chart (returnedInteriorIn z)) := by
  have hcont : Continuous (returnedInteriorIn (ρ := ρ)) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  let g : ThreadingContract.CompactHandle Q ρ.radius → ℂ × ℂ :=
    Prod.map Subtype.val Subtype.val
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  have he : IsEmbedding (returnedInteriorIn (ρ := ρ)) := by
    apply IsEmbedding.of_comp (g := g) hcont hg.continuous
    exact IsEmbedding.subtypeVal
  let f : returnedInteriorDomain Q ρ.radius → S₁ := c.returned.chart ∘ returnedInteriorIn
  have hf : Continuous f := c.returned.chart.continuous.comp hcont
  have hi : Injective f := c.returned.embedding.injective.comp he.injective
  have ho : IsOpenMap f :=
    isOpenMap_of_chart_injection 𝓘(ℝ,ℂ × ℂ) JFour
      (by simp [Module.finrank_prod]) (fun _ => BoundarylessManifold.isInteriorPoint) hf hi
  exact ⟨c.returned.embedding.isEmbedding.comp he,ho.isOpen_range⟩

theorem returnedInterior_nonempty : Nonempty (returnedInteriorDomain Q ρ.radius) :=
  ⟨⟨(0,0),mem_ball_self (FiniteKinkPorts.outerRadius_pos _),mem_ball_self ρ.radius_ok.1⟩⟩

theorem returnedInterior_core_read (c : ReturnedChartR3 ρ) (z : ball (0 : ℂ) (rootR Q)) :
    c.returned.chart (returnedInteriorIn (ρ := ρ) ⟨(z.val,0),z.property,mem_ball_self ρ.radius_ok.1⟩) =
      returnedCore c ⟨z.val,ball_subset_closedBall z.property⟩ := rfl

variable {seed : OriginalRealization U} (C : CanonicalReturns seed)

theorem canonicalB_open_returned_product (i : ℕ) (j : C.BIndex i) :
    IsOpenEmbedding (fun z => (C.bReturn i j).returned.chart (returnedInteriorIn z)) := by
  letI : ChartedSpace (EuclideanHalfSpace 4) (C.h3.toR3.T.N (i+1) 7) :=
    (C.h3.toR3.T.Nsmooth (i+1) 7).charts
  exact returnedInterior_openEmbedding (C.bReturn i j)

theorem canonicalX_open_returned_product (i : ℕ) (j : C.XIndex i) :
    IsOpenEmbedding (fun z => (C.xReturn i j).returned.chart (returnedInteriorIn z)) := by
  letI : ChartedSpace (EuclideanHalfSpace 4) ((C.h3.toR3.T.withPostPass C.h3.toR3.X).M2 i) :=
    (C.h3.toR3.T.M2smooth i).charts
  exact returnedInterior_openEmbedding (C.xReturn i j)

end Poincare4D.R11F
