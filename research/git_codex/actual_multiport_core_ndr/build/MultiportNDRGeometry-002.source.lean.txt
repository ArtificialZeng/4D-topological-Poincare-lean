import MultiportNDRTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMultiportCoreNDR
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract ActualAttachingCoreNDR RelativeMappingCylinderCollapse
open ActualStageSpineRelativeCollapse FiniteKinkGeneratorTubes
variable {n : ℕ}

theorem wideCharts_disjoint (sign : Fin n → Bool) {k j : Fin n} (hkj : k ≠ j)
    (R S : ℝ)
    (hk : univ ×ˢ closedBall (0 : Plane) R ⊆ originalOpenCoordinates sign k)
    (hj : univ ×ˢ closedBall (0 : Plane) S ⊆ originalOpenCoordinates sign j) :
    Disjoint (range (widePositiveChart sign k R hk)) (range (widePositiveChart sign j S hj)) := by
  rw [disjoint_left]
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  have ha := congrArg Subtype.val hq
  change actualMap sign (wideBoundaryLift sign j S hj q).val =
    actualMap sign (wideBoundaryLift sign k R hk p).val at ha
  have ho := congrArg (oldMap sign) ((isOpenEmbedding_actualMap sign).injective ha)
  have hjq := congrArg Subtype.val (wideBoundaryLift_spec sign j S hj q)
  have hkp := congrArg Subtype.val (wideBoundaryLift_spec sign k R hk p)
  have hl := congrArg Sigma.fst (hjq.symm.trans (ho.trans hkp))
  exact hkj hl.symm

/-- The actual individually constructed motion stays inside its own enlarged
chart and is identity outside it. No invariance is assumed of the block. -/
theorem chartMotion_mapsTo {B : Type*} [TopologicalSpace B] {R : ℝ}
    (hR : 0 < R) (δ ρ : ℝ) (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e) (t : I) :
    MapsTo (fun b => globalMotion hR δ ρ e he (t,b)) (range e) (range e) := by
  rintro _ ⟨p,rfl⟩
  change globalMotion hR δ ρ e he (t,e p) ∈ range e
  rw [globalMotion_chart]
  exact ⟨_,rfl⟩

theorem chartMotion_outside {B : Type*} [TopologicalSpace B] {R : ℝ}
    (hR : 0 < R) (δ ρ : ℝ) (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)
    (t : I) (b : B) (hb : b ∉ range e) : globalMotion hR δ ρ e he (t,b) = b := by
  simp [globalMotion,hb]

theorem chartDistance_outside {B : Type*} [TopologicalSpace B] {R : ℝ}
    (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)
    (b : B) (hb : b ∉ range e) : globalDistance hR δ hδ e he b = 1 := by
  simp [globalDistance,hb]

#print axioms wideCharts_disjoint
end Poincare4D.ActualMultiportCoreNDR
