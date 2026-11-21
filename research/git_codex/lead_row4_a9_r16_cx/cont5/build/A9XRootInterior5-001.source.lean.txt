import A9XStageInteriorChart5

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set Topology
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree)

variable {Q : LevelTree}

private def chartLift (e : OpenPartialHomeomorph (Stage Q 2) FourSpace) (y : e.target) : Handle Q :=
  (e.symm y.val).val

private theorem chartLift_embedding (e : OpenPartialHomeomorph (Stage Q 2) FourSpace) :
    IsEmbedding (chartLift e) :=
  (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp e.toHomeomorphSourceTarget.symm.isEmbedding

private theorem chartLift_open (e : OpenPartialHomeomorph (Stage Q 2) FourSpace) :
    IsOpen (range (chartLift e)) := by
  classical
  let f : FourSpace → FourSpace := fun x =>
    if h : x ∈ e.target then handleCoordinates (chartLift e ⟨x,h⟩) else 0
  have he (x : e.target) : f x.val = handleCoordinates (chartLift e x) := by simp [f,x.property]
  have hc : ContinuousOn f e.target := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((handleCoordinates_embedding Q).continuous.comp (chartLift_embedding e).continuous).congr
      fun x => (he x).symm
  have hi : InjOn f e.target := by
    intro x hx y hy h
    have hd := (he ⟨x,hx⟩).symm.trans (h.trans (he ⟨y,hy⟩))
    exact congrArg Subtype.val ((chartLift_embedding e).injective ((handleCoordinates_embedding Q).injective hd))
  have ho := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
    rfl e.open_target hc hi
  have hset : range (chartLift e) = handleCoordinates ⁻¹' (f '' e.target) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,he x⟩
    · rintro ⟨x,hx,hy⟩
      exact ⟨⟨x,hx⟩,(handleCoordinates_embedding Q).injective ((he ⟨x,hx⟩).symm.trans hy)⟩
  rw [hset]
  exact ho.preimage (handleCoordinates_embedding Q).continuous

private def liftedChartInverse (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) : OpenPartialHomeomorph FourSpace (Handle Q) := by
  let U : TopologicalSpace.Opens FourSpace := ⟨e.target,e.open_target⟩
  letI : Nonempty U := hn
  let em : IsOpenEmbedding (chartLift e) := ⟨chartLift_embedding e,chartLift_open e⟩
  exact (U.openPartialHomeomorphSubtypeCoe inferInstance).symm.trans
    (em.toOpenPartialHomeomorph (chartLift e))

private theorem liftedChartInverse_source (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) : (liftedChartInverse e hn).source = e.target := by
  ext x
  simp [liftedChartInverse,OpenPartialHomeomorph.trans_source]

private theorem liftedChartInverse_apply (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) (x : e.target) :
    liftedChartInverse e hn x.val = chartLift e x := by
  let U : TopologicalSpace.Opens FourSpace := ⟨e.target,e.open_target⟩
  have hleft := (U.openPartialHomeomorphSubtypeCoe hn).left_inv
    (show (x : U) ∈ (U.openPartialHomeomorphSubtypeCoe hn).source by simp)
  change (U.openPartialHomeomorphSubtypeCoe hn).symm x.val = x at hleft
  change chartLift e ((U.openPartialHomeomorphSubtypeCoe hn).symm x.val) = _
  rw [hleft]

def extendStageChart (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) : OpenPartialHomeomorph (Handle Q) FourSpace :=
  (liftedChartInverse e hn).symm

theorem extendStageChart_target (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) : (extendStageChart e hn).target = e.target :=
  liftedChartInverse_source e hn

theorem extendStageChart_symm_apply (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) {y : FourSpace} (hy : y ∈ e.target) :
    (extendStageChart e hn).symm y = (e.symm y).val :=
  liftedChartInverse_apply e hn ⟨y,hy⟩

theorem extendStageChart_source (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) : (extendStageChart e hn).source = Subtype.val '' e.source := by
  ext y
  constructor
  · intro hy
    have h := (extendStageChart e hn).map_source hy
    rw [extendStageChart_target] at h
    exact ⟨e.symm ((extendStageChart e hn) y),e.map_target h,
      (extendStageChart_symm_apply e hn h).symm.trans ((extendStageChart e hn).left_inv hy)⟩
  · rintro ⟨z,hz,rfl⟩
    have h : e z ∈ (extendStageChart e hn).target := by rw [extendStageChart_target]; exact e.map_source hz
    have h' := (extendStageChart e hn).map_target h
    have heq := extendStageChart_symm_apply e hn (e.map_source hz)
    rw [e.left_inv hz] at heq
    rwa [heq] at h'

theorem extendStageChart_apply (e : OpenPartialHomeomorph (Stage Q 2) FourSpace)
    (hn : Nonempty e.target) {z : Stage Q 2} (hz : z ∈ e.source) :
    extendStageChart e hn z.val = e z := by
  have h : e z ∈ (extendStageChart e hn).target := by rw [extendStageChart_target]; exact e.map_source hz
  have heq := extendStageChart_symm_apply e hn (e.map_source hz)
  rw [e.left_inv hz] at heq
  exact heq ▸ (extendStageChart e hn).right_inv h

end Poincare4D.A9X
