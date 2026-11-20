import GPLOriginalInwardTorusStrip
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

def strictStrip : Set FourSpace :=
  {x | ‖x.1‖ < 1 ∧ ‖x.2‖ < 4 / 3 ∧ x.1 ≠ 0 ∧ x.2 ≠ 0}

theorem strictStrip_open : IsOpen strictStrip := by
  exact (isOpen_lt continuous_fst.norm continuous_const).inter
    ((isOpen_lt continuous_snd.norm continuous_const).inter
      ((isClosed_eq continuous_fst continuous_const).isOpen_compl.inter
        (isClosed_eq continuous_snd continuous_const).isOpen_compl))

theorem strictStrip_inward : strictStrip ⊆ row3InwardStrip :=
  fun _ h => ⟨h.1.le,h.2.1.le,h.2.2⟩

private def strictPoint : strictStrip :=
  ⟨((1 / 2 : ℂ), 1), by
    change ‖(1 / 2 : ℂ)‖ < 1 ∧ ‖(1 : ℂ)‖ < 4 / 3 ∧ (1 / 2 : ℂ) ≠ 0 ∧ (1 : ℂ) ≠ 0
    norm_num [norm_div]⟩

/-- The topology on the actual handle is induced by its product-of-disks coordinates. -/
def handleCoordinates {Q : LevelTree} (x : Handle Q) : FourSpace :=
  ((x.1 : ℂ), (x.2 : ℂ))

theorem handleCoordinates_embedding (Q : LevelTree) :
    IsEmbedding (@handleCoordinates Q) :=
  IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal

def strictNative {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) : Handle Q :=
  (row3InwardStripMap Q a (inclusion strictStrip_inward x)).val.val

private theorem strictNative_embedding {Q : LevelTree} (a : PortIndex Q 1) :
    IsEmbedding (strictNative a) := by
  have hi : IsEmbedding (inclusion strictStrip_inward) := by
    apply IsEmbedding.of_comp (continuous_inclusion strictStrip_inward) continuous_subtype_val
    exact IsEmbedding.subtypeVal
  exact (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp
    ((row3InwardStrip_embedding Q a).comp hi)

theorem strictNative_open {Q : LevelTree} (a : PortIndex Q 1) : IsOpen (range (strictNative a)) := by
  classical
  let f : FourSpace → FourSpace := fun x =>
    if hx : x ∈ strictStrip then handleCoordinates (strictNative a ⟨x,hx⟩) else 0
  have he (x : strictStrip) : f x = handleCoordinates (strictNative a x) := by
    simp [f,x.property]
  have hc : ContinuousOn f strictStrip := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((handleCoordinates_embedding Q).continuous.comp (strictNative_embedding a).continuous).congr
      fun x => (he x).symm
  have hi : InjOn f strictStrip := by
    intro x hx y hy h
    have heq : handleCoordinates (strictNative a ⟨x,hx⟩) =
        handleCoordinates (strictNative a ⟨y,hy⟩) :=
      (he ⟨x,hx⟩).symm.trans (h.trans (he ⟨y,hy⟩))
    exact congrArg Subtype.val ((strictNative_embedding a).injective
      ((handleCoordinates_embedding Q).injective heq))
  have ho := DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
    rfl strictStrip_open hc hi
  have hset : range (strictNative a) = handleCoordinates ⁻¹' (f '' strictStrip) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,x.property,he x⟩
    · rintro ⟨x,hx,hy⟩
      exact ⟨⟨x,hx⟩,(handleCoordinates_embedding Q).injective ((he ⟨x,hx⟩).symm.trans hy)⟩
  rw [hset]
  exact ho.preimage (handleCoordinates_embedding Q).continuous

/-- Literal inward-strip coordinates on the strict arm of the original handle.
Strictness gives a four-dimensional open window by invariance of domain. -/
def strictNativeChart {Q : LevelTree} (a : PortIndex Q 1) :
    OpenPartialHomeomorph FourSpace (Handle Q) := by
  let U : TopologicalSpace.Opens FourSpace := ⟨strictStrip,strictStrip_open⟩
  letI : Nonempty U := ⟨strictPoint⟩
  let em : IsOpenEmbedding (strictNative a) := ⟨strictNative_embedding a,strictNative_open a⟩
  exact (U.openPartialHomeomorphSubtypeCoe inferInstance).symm.trans
    (em.toOpenPartialHomeomorph (strictNative a))

theorem strictNativeChart_source {Q : LevelTree} (a : PortIndex Q 1) :
    (strictNativeChart a).source = strictStrip := by
  ext x
  simp [strictNativeChart, OpenPartialHomeomorph.trans_source]

theorem strictNativeChart_apply {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) :
    strictNativeChart a x.val = strictNative a x := by
  let U : TopologicalSpace.Opens FourSpace := ⟨strictStrip,strictStrip_open⟩
  have hleft := (U.openPartialHomeomorphSubtypeCoe ⟨strictPoint⟩).left_inv
    (show (x : U) ∈ (U.openPartialHomeomorphSubtypeCoe ⟨strictPoint⟩).source by simp)
  change (U.openPartialHomeomorphSubtypeCoe ⟨strictPoint⟩).symm x.val = x at hleft
  change strictNative a ((U.openPartialHomeomorphSubtypeCoe ⟨strictPoint⟩).symm x.val) = _
  rw [hleft]

theorem strictNativeChart_inverse {Q : LevelTree} (a : PortIndex Q 1) (x : strictStrip) :
    (strictNativeChart a).symm (strictNative a x) = x.val := by
  rw [← strictNativeChart_apply a x]
  exact (strictNativeChart a).left_inv (by rw [strictNativeChart_source]; exact x.property)

end Poincare4D.A9X
