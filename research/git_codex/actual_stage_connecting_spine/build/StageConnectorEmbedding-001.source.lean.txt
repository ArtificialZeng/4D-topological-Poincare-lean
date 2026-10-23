import StageConnectingTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageConnectingSpine
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open ActualReembeddingContract ActualKinkyBlockMappingCylinder
variable {n : ℕ}

/-- Actual restricted positive rays retain the complete parent's injectivity.
At zero, precisely the original projection fibers are identified. -/
theorem connectorIn_injective (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    Injective (connectorIn sign m k) := by
  have hzero (b : CoreCircle m) (t : I) (c : ActualCore sign)
      (h : connectorRay sign m k (b,t) = c.val) : t = 0 := by
    by_contra ht
    obtain ⟨s,hs,he⟩ := blockRay_positive sign (attachingCoreCircle sign m k b) t ht
    exact positiveRay_away sign (attachingCoreCircle sign m k b,s)
      ((he.trans h).symm ▸ c.property)
  intro x y h
  obtain ⟨x,rfl⟩ := Quot.exists_rep x
  obtain ⟨y,rfl⟩ := Quot.exists_rep y
  rcases x with x | x <;> rcases y with y | y
  · change connectorRay sign m k x = connectorRay sign m k y at h
    rcases x with ⟨b,s⟩
    rcases y with ⟨c,t⟩
    by_cases hs : s = 0
    · subst s
      have ht : t = 0 := hzero c t (connectorProjection sign m k b) (by
        simpa [connectorRay,connectorProjection] using h.symm)
      subst t
      change mappingCylinderProduct (connectorProjection sign m k) (b,0) =
        mappingCylinderProduct (connectorProjection sign m k) (c,0)
      rw [mappingCylinder_seam,mappingCylinder_seam]
      exact congrArg (mappingCylinderOriginal (connectorProjection sign m k))
        (Subtype.ext (by simpa [connectorRay,connectorProjection] using h))
    · have ht : t ≠ 0 := by
        intro ht
        subst t
        exact hs (hzero b s (connectorProjection sign m k c) (by
          simpa [connectorRay,connectorProjection] using h))
      obtain ⟨s',hs',heS⟩ := blockRay_positive sign (attachingCoreCircle sign m k b) s hs
      obtain ⟨t',ht',heT⟩ := blockRay_positive sign (attachingCoreCircle sign m k c) t ht
      have he := positiveRay_injective sign (heS.trans (h.trans heT.symm))
      have hbc : b = c := injective_attachingCoreCircle sign m k (congrArg Prod.fst he)
      have hst := congrArg (fun p : PositiveBoundary sign × ActualPlumbingMappingCylinder.PositiveTime =>
        ActualPlumbingMappingCylinder.unitTime p.2) he
      rw [hs',ht'] at hst
      exact congrArg (mappingCylinderProduct (connectorProjection sign m k)) (Prod.ext hbc hst)
  · change connectorRay sign m k x = y.val at h
    apply (mappingCylinder_product_eq_original_iff (connectorProjection sign m k) x y).mpr
    have ht := hzero x.1 x.2 y h
    have hx : x = (x.1,0) := Prod.ext rfl ht
    rw [hx] at h
    exact ⟨ht,Subtype.ext (by simpa [connectorRay,connectorProjection] using h)⟩
  · change x.val = connectorRay sign m k y at h
    symm
    apply (mappingCylinder_product_eq_original_iff (connectorProjection sign m k) y x).mpr
    have ht := hzero y.1 y.2 x h.symm
    have hy : y = (y.1,0) := Prod.ext rfl ht
    rw [hy] at h
    exact ⟨ht,Subtype.ext (by simpa [connectorRay,connectorProjection] using h.symm)⟩
  · change x.val = y.val at h
    exact congrArg (mappingCylinderOriginal (connectorProjection sign m k)) (Subtype.ext h)

theorem isClosedEmbedding_connectorIn (sign : Fin n → Bool) (m : ℕ) (k : Fin n) :
    IsClosedEmbedding (connectorIn sign m k) :=
  (connectorIn sign m k).continuous.isClosedEmbedding (connectorIn_injective sign m k)

open ActualCorrectedInfiniteCasson FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree

theorem isClosedEmbedding_stageConnector (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : IsClosedEmbedding (stageConnector T N d hd w) :=
  (isClosedEmbedding_stageBlock T N d ((Nat.le_succ d).trans hd) (T.children d w).1).comp
    (isClosedEmbedding_connectorIn _ _ _)

theorem isClosedEmbedding_stageChildCore (T : LevelTree) (N d : ℕ) (hd : d+1 ≤ N)
    (w : Vertex T (d+1)) : IsClosedEmbedding (stageChildCore T N d hd w) :=
  (stageChildCore T N d hd w).continuous.isClosedEmbedding
    ((injective_stageBlock T N (d+1) hd w).comp Subtype.val_injective)

end Poincare4D.ActualStageConnectingSpine
