import SBA5R4ParentRawChart
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace Poincare4D.SBA5.R4
open FiniteBranchingPlumbingTower (LevelTree)
open ParentCollarLead
open PlacementContractR3 (Stage blockIn)
open SmoothStageLead SSLeafCarrier
variable {T : LevelTree} {m : ℕ} (s : SeamIndex T m) (P : R2.Parent s)
include P

theorem rawParent_off (τ : ℝ) {x : SBase.Block (T.sign s.d s.parent)}
    (hx : x ∈ (rawParentChart P τ).source) :
    blockIn T m s.d (le_of_lt s.hd) s.parent x ∉ seamLocus T m := by
  rw [rawParentChart_source] at hx
  obtain ⟨q,hq,rfl⟩ := hx
  apply R2.parent_off_seams s (R3.concreteHalves s P) hq.1.1 (RevPC.parentPiece_im hq.1)
  rintro ⟨hzero,hnorm⟩
  rcases hq.1.2 with hneg | hnorm'
  · linarith
  · exact (not_lt_of_ge hnorm) hnorm'

theorem offParent_nonempty : Nonempty (BaseR2.offBlock T m s.d (le_of_lt s.hd) s.parent) := by
  let u : parentTarget s.delta P.ε 0 := Classical.choice
    (parentTarget_nonempty (ExplicitFiniteGeneratorTubes.radius_pos _ _) P.ε_pos 0)
  have hu : u.val ∈ (rawParentChart P 0).target := by rw [rawParentChart_target]; exact u.property
  have hx := (rawParentChart P 0).map_target hu
  exact ⟨⟨_,rawParent_off s P 0 hx⟩⟩

def liftedRawParent (τ : ℝ) : OpenPartialHomeomorph (Stage T m) H4 :=
  transport (BaseR2.offBlock T m s.d (le_of_lt s.hd) s.parent) (offParent_nonempty s P)
    (offSeamMap T m s.d (le_of_lt s.hd) s.parent)
    (isOpenEmbedding_offSeamMap T m s.d (le_of_lt s.hd) s.parent) (rawParentChart P τ)

theorem parentChart_eq_transport (Q : R2.ParentCharts s (R3.concreteHalves s P)) (τ : ℝ) :
    Q.chart τ ≈ liftedRawParent s P τ := by
  constructor
  · rw [Q.source,liftedRawParent,transport_source]
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hs : P.G q ∈ (rawParentChart P τ).source := by rw [rawParentChart_source]; exact ⟨q,hq,rfl⟩
      let r : BaseR2.offBlock T m s.d (le_of_lt s.hd) s.parent := ⟨P.G q,rawParent_off s P τ hs⟩
      refine ⟨r,hs,?_⟩
      exact (R2.glued_parent_eq s (R3.concreteHalves s P) (RevPC.parentPiece_im hq.1)).symm
    · rintro ⟨r,hr,rfl⟩
      rw [rawParentChart_source] at hr
      obtain ⟨q,hq,hqr⟩ := hr
      refine ⟨q,hq,?_⟩
      rw [R2.glued_parent_eq s (R3.concreteHalves s P) (RevPC.parentPiece_im hq.1)]
      exact congrArg (blockIn T m s.d (le_of_lt s.hd) s.parent) hqr
  · intro x hx
    rw [Q.source] at hx
    obtain ⟨q,hq,rfl⟩ := hx
    have hs : P.G q ∈ (rawParentChart P τ).source := by rw [rawParentChart_source]; exact ⟨q,hq,rfl⟩
    let r : BaseR2.offBlock T m s.d (le_of_lt s.hd) s.parent := ⟨P.G q,rawParent_off s P τ hs⟩
    have hΓ : R2.glued s (R3.concreteHalves s P) q = offSeamMap T m s.d (le_of_lt s.hd) s.parent r :=
      R2.glued_parent_eq s (R3.concreteHalves s P) (RevPC.parentPiece_im hq.1)
    have hv : liftedRawParent s P τ (R2.glued s (R3.concreteHalves s P) q) = rawParentChart P τ r.val := by
      rw [hΓ]
      exact transport_apply _ _ _ _ _ r
    apply Subtype.ext
    rw [Q.apply τ q hq,hv]
    exact (rawParentChart_apply P τ q hq).symm

theorem parent_compat_certified_base_of_raw (hA1 : SBase.A1)
    (Q : R2.ParentCharts s (R3.concreteHalves s P))
    (hc : ∀ τ i, Compat (rawParentChart P τ) ((BaseR3.rawFamily T hA1 s.d s.parent).chart i))
    (τ : ℝ) (j : (baseOfA1Certified T m hA1).ι) :
    Compat (Q.chart τ) ((baseOfA1Certified T m hA1).chart j) := by
  have h := raw_transition_to_certified_base hA1 T m s.d (le_of_lt s.hd) s.parent
    (rawParentChart P τ) (offParent_nonempty s P) (hc τ) j
  exact (contDiffGroupoid ∞ (𝓡∂ 4)).mem_of_eqOnSource h
    (OpenPartialHomeomorph.EqOnSource.trans' (parentChart_eq_transport s P Q τ).symm' (refl _))
end Poincare4D.SBA5.R4
