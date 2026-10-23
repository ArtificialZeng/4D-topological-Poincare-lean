import StageLayerGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageBoundaryLayers
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays

variable (T : LevelTree) (N : ℕ)
variable (γ : C(loopCircle,PositiveBoundary T N)) (r s : I)

theorem shadow_closedEmbedding (hγ : Injective γ) (hr : 0 < r) (hrs : r < s) :
    IsClosedEmbedding (shadow T N γ r s) := by
  apply (shadow T N γ r s).continuous.isClosedEmbedding
  intro p q h
  have he := positive_injective T N (clock_ne_zero hr hrs.le p.2)
    (clock_ne_zero hr hrs.le q.2) h
  exact Prod.ext (hγ (congrArg Prod.fst he)) (clock_injective hrs (congrArg Prod.snd he))

theorem shadow_zero (z : loopCircle) :
    shadow T N γ r s (z,0) = layer T N r (γ z) := by
  change actualRay T N (γ z,Icc.convexComb r s 0) = actualRay T N (γ z,r)
  rw [Icc.convexComb_zero]

theorem shadow_one (z : loopCircle) :
    shadow T N γ r s (z,1) = layer T N s (γ z) := by
  change actualRay T N (γ z,Icc.convexComb r s 1) = actualRay T N (γ z,s)
  rw [Icc.convexComb_one]

theorem shadow_away (hr : 0 < r) (hrs : r ≤ s) (p : loopCircle × I) :
    shadow T N γ r s p ∉ connectingSpine T N :=
  actualRay_away T N _ _ (clock_ne_zero hr hrs p.2)

theorem shadow_negative_iff (hr : 0 < r) (hrs : r ≤ s) (p : loopCircle × I) :
    shadow T N γ r s p ∈ negativeFace T N ↔ γ p.1 ∈ edge T N :=
  ray_negative_iff T N _ _ (clock_ne_zero hr hrs p.2)

/-- The actual annular surface meets each intermediate boundary layer in
exactly its indicated parametrized circle. Both inclusions retain the same ray. -/
theorem shadow_slice (hr : 0 < r) (hrs : r < s) (t : I) (hrt : r ≤ t) (hts : t ≤ s) :
    range (shadow T N γ r s) ∩ range (layer T N t) =
      range (fun z => layer T N t (γ z)) := by
  ext x
  constructor
  · rintro ⟨⟨⟨z,u⟩,rfl⟩,⟨a,ha⟩⟩
    have ht : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hr hrt)
    have he := positive_injective T N (clock_ne_zero hr hrs.le u) ht ha.symm
    have htime : Icc.convexComb r s u = t := congrArg Prod.snd he
    refine ⟨z,?_⟩
    change actualRay T N (γ z,t) = actualRay T N (γ z,Icc.convexComb r s u)
    rw [htime]
  · rintro ⟨z,rfl⟩
    obtain ⟨u,hu⟩ := (clock_range hrs).symm ▸ (show t ∈ Icc r s from ⟨hrt,hts⟩)
    refine ⟨⟨(z,u),?_⟩,⟨γ z,rfl⟩⟩
    change actualRay T N (γ z,Icc.convexComb r s u) = actualRay T N (γ z,t)
    rw [hu]

/-- Disjoint original boundary circles have disjoint entire annular shadows,
even if their chosen nonzero time bands overlap. -/
theorem shadows_disjoint (δ : C(loopCircle,PositiveBoundary T N))
    (hγδ : Disjoint (range γ) (range δ)) (u v : I)
    (hr : 0 < r) (hrs : r < s) (hu : 0 < u) (huv : u < v) :
    Disjoint (range (shadow T N γ r s)) (range (shadow T N δ u v)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have he := positive_injective T N (clock_ne_zero hr hrs.le p.2)
    (clock_ne_zero hu huv.le q.2) hq.symm
  have hc : γ p.1 = δ q.1 := congrArg Prod.fst he
  exact disjoint_left.mp hγδ ⟨p.1,rfl⟩ ⟨q.1,hc.symm⟩

end Poincare4D.ActualStageBoundaryLayers
