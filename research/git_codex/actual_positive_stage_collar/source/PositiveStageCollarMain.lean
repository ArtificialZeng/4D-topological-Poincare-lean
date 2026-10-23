import PositiveStageCollarTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveStageCollar
open Set Topology Function ContinuousMap unitInterval
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers

variable (T : LevelTree) (N : ℕ)

theorem ray_away_iff (p : PositiveBoundary T N × I) :
    actualRay T N p ∉ connectingSpine T N ↔ p.2 ≠ 0 := by
  constructor
  · intro hp ht
    rcases p with ⟨a,t⟩
    dsimp only at ht
    subst t
    exact hp ((actualRay_zero T N a).symm ▸ (actualProjection T N a).property)
  · exact actualRay_away T N p.1 p.2

/-- The domain change retains the literal boundary point and time. -/
def positiveSource : (PositiveBoundary T N × PositiveTime) ≃ₜ
    (actualRay T N ⁻¹' (connectingSpine T N)ᶜ) where
  toFun p := ⟨(p.1,p.2.val),actualRay_away T N p.1 p.2.val p.2.property⟩
  invFun p := (p.val.1,⟨p.val.2,(ray_away_iff T N p.val).mp p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

def awayMap : (actualRay T N ⁻¹' (connectingSpine T N)ᶜ) → ↥((connectingSpine T N)ᶜ) :=
  ((connectingSpine T N)ᶜ).restrictPreimage (actualRay T N)

/-- Closedness comes from the full compact cylinder before restriction, not
from an invalid compactness assertion about the punctured time interval. -/
theorem isHomeomorph_awayMap : IsHomeomorph (awayMap T N) := by
  apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
  refine ⟨(actualRay T N).continuous.restrictPreimage,
    (actualRay T N).continuous.isClosedMap.restrictPreimage _,?_,?_⟩
  · intro p q h
    apply Subtype.ext
    exact positive_injective T N ((ray_away_iff T N p.val).mp p.property)
      ((ray_away_iff T N q.val).mp q.property) (congrArg Subtype.val h)
  · intro x
    obtain ⟨a,t,ht,h⟩ := actualRay_cover T N x.val x.property
    exact ⟨⟨(a,t),actualRay_away T N a t ht⟩,Subtype.ext h⟩

def positiveCollarHomeomorph : (PositiveBoundary T N × PositiveTime) ≃ₜ
    ↥((connectingSpine T N)ᶜ) :=
  (positiveSource T N).trans (isHomeomorph_awayMap T N).homeomorph

theorem positiveCollarHomeomorph_val (p : PositiveBoundary T N × PositiveTime) :
    (positiveCollarHomeomorph T N p).val = positiveRay T N p := rfl

theorem positiveRay_openEmbedding : IsOpenEmbedding (positiveRay T N) := by
  exact (isClosed_connectingSpine T N).isOpen_compl.isOpenEmbedding_subtypeVal.comp
    (positiveCollarHomeomorph T N).isOpenEmbedding

theorem positiveRay_range : range (positiveRay T N) = (connectingSpine T N)ᶜ := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact actualRay_away T N p.1 p.2.val p.2.property
  · intro hx
    obtain ⟨a,t,ht,h⟩ := actualRay_cover T N x hx
    exact ⟨(a,⟨t,ht⟩),h⟩

theorem positiveStageCollarTarget_holds : positiveStageCollarTarget := by
  intro T N
  exact ⟨positiveRay_openEmbedding T N,positiveRay_range T N,actualRay_one T N,
    fun p => ray_negative_iff T N p.1 p.2.val p.2.property⟩

end Poincare4D.ActualPositiveStageCollar
#print axioms Poincare4D.ActualPositiveStageCollar.positiveStageCollarTarget_holds
