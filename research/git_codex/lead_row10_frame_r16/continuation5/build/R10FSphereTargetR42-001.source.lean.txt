import R10FMarkedRangeR42
import Mathlib.Topology.Compactification.OnePoint.Sphere

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Metric Topology Filter Function
open scoped OnePoint ContinuousMap

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open CoreCassonTarget (standardAttachingMap OpenAttachingRegion rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle)
open R10F.Corrected (FramedTower Placement)

section Compactification

variable {T : LevelTree} {D : SBDefiningData T} (B : BetaPresentationR4 D)

def betaTargetInterior : Set B.Space := (B.q '' B.negativeFace)ᶜ

theorem betaTargetInterior_preimage (g : BetaInteriorGeometryR4 B) :
    B.q ⁻¹' betaTargetInterior B = B.Interior := by
  ext x
  change (B.q x ∉ B.q '' B.negativeFace) ↔ x ∉ B.negativeFace
  constructor
  · exact fun h hx => h ⟨x,hx,rfl⟩
  · rintro h ⟨y,hy,he⟩
    exact h ((g.regular_negative y hy x he.symm).symm ▸ hy)

def betaInteriorMap (g : BetaInteriorGeometryR4 B) : C(B.Interior, betaTargetInterior B) :=
  let j : B.Interior ≃ₜ (B.q ⁻¹' betaTargetInterior B) :=
    Homeomorph.setCongr (betaTargetInterior_preimage B g).symm
  ⟨(betaTargetInterior B).restrictPreimage B.q ∘ j,
    (g.proper.restrictPreimage (betaTargetInterior B)).continuous.comp j.continuous⟩

theorem betaTargetInterior_eq_image (g : BetaInteriorGeometryR4 B) :
    betaTargetInterior B = B.q '' B.Interior := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := B.quotient_q.surjective y
    exact ⟨x, (Set.ext_iff.mp (betaTargetInterior_preimage B g) x).mp hy, rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (betaInteriorMap B g ⟨x,hx⟩).property

theorem betaInteriorMap_surjective (g : BetaInteriorGeometryR4 B) : Surjective (betaInteriorMap B g) := by
  intro y
  obtain ⟨x,hx,he⟩ := (Set.ext_iff.mp (betaTargetInterior_eq_image B g) y.val).mp y.property
  exact ⟨⟨x,hx⟩, Subtype.ext he⟩

theorem betaInteriorMap_proper (g : BetaInteriorGeometryR4 B) : IsProperMap (betaInteriorMap B g) := by
  let e := Homeomorph.setCongr (betaTargetInterior_preimage B g).symm
  exact (g.proper.restrictPreimage (betaTargetInterior B)).comp e.isProperMap

def betaInteriorOnePoint (g : BetaInteriorGeometryR4 B) :
    C(OnePoint B.Interior, OnePoint (betaTargetInterior B)) := by
  refine ⟨OnePoint.map (betaInteriorMap B g), OnePoint.continuous_map (betaInteriorMap B g).continuous ?_⟩
  refine (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 ?_
  rintro s ⟨hs,hc⟩
  exact ⟨_, ⟨hs.preimage (betaInteriorMap B g).continuous,
    (betaInteriorMap_proper B g).isCompact_preimage hc⟩, fun _ h => h⟩

theorem betaInteriorOnePoint_surj (g : BetaInteriorGeometryR4 B) :
    Surjective (betaInteriorOnePoint B g) := by
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨∞,rfl⟩
  | coe y =>
    obtain ⟨x,hx⟩ := betaInteriorMap_surjective B g y
    exact ⟨OnePoint.some x, congrArg OnePoint.some hx⟩

theorem betaInteriorOnePoint_fibers (g : BetaInteriorGeometryR4 B) (x y : OnePoint B.Interior) :
    betaInteriorOnePoint B g x = betaInteriorOnePoint B g y ↔ B.sphereQ x = B.sphereQ y := by
  cases x using OnePoint.rec <;> cases y using OnePoint.rec
  · exact iff_of_true rfl rfl
  · constructor
    · intro h
      exact ((OnePoint.coe_ne_infty _ h.symm)).elim
    · intro h
      exact (OnePoint.coe_ne_infty _ (B.sphere_infty_singleton h.symm)).elim
  · constructor
    · intro h
      exact (OnePoint.coe_ne_infty _ h).elim
    · intro h
      exact (OnePoint.coe_ne_infty _ (B.sphere_infty_singleton h)).elim
  · rw [R10F.sphereQR4_coe_eq]
    exact OnePoint.coe_injective.eq_iff.trans Subtype.ext_iff

/-- The quotient is the compactification of the range of the β interior.
The supplied range chart is used as an explicit output identification. -/
def sphereFromInterior (g : BetaInteriorGeometryR4 B)
    (e : OnePoint (betaTargetInterior B) ≃ₜ DiagramSphere) : B.SphereQuotient ≃ₜ DiagramSphere := by
  let f : OnePoint B.Interior → DiagramSphere := e ∘ betaInteriorOnePoint B g
  have hfib (x y) : f x = f y ↔ B.sphereQ x = B.sphereQ y :=
    e.injective.eq_iff.trans (betaInteriorOnePoint_fibers B g x y)
  let r : B.SphereQuotient → DiagramSphere := Quotient.lift f (fun x y h =>
    (hfib x y).mpr (Quotient.sound h))
  have hc : Continuous r := isQuotientMap_quotient_mk'.continuous_iff.mpr
    (e.continuous.comp (betaInteriorOnePoint B g).continuous)
  have hi : Injective r := by
    rintro ⟨x⟩ ⟨y⟩ h
    exact (hfib x y).mp h
  have hs : Surjective r := by
    intro y
    obtain ⟨x,hx⟩ := (e.surjective.comp (betaInteriorOnePoint_surj B g)) y
    exact ⟨B.sphereQ x,hx⟩
  exact (Equiv.ofBijective r ⟨hi,hs⟩).toHomeomorphOfContinuousClosed hc hc.isClosedMap

end Compactification

def complexBall (r : ℝ) (hr : 0 < r) : ℂ ≃ₜ ball (0 : ℂ) r :=
  (Homeomorph.Set.univ ℂ).symm.trans
    ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source (0 : ℂ) r).symm).trans
      ((OpenPartialHomeomorph.univBall (0 : ℂ) r).toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (0 : ℂ) hr))))

def handleInterior (Q : LevelTree) : Set (OpenHandle Q) := (range (standardAttachingMap Q))ᶜ

private theorem handleInterior_mem (Q : LevelTree) (z : OpenHandle Q) :
    z ∈ handleInterior Q ↔ ‖z.1.val‖ < outerRadius (rootKinks Q) := by
  constructor
  · intro hz
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp z.1.property) ?_
    intro he
    apply hz
    exact ⟨(⟨z.1.val,mem_sphere_zero_iff_norm.mpr he⟩,z.2),rfl⟩
  · rintro hz ⟨a,rfl⟩
    exact (ne_of_lt hz) (mem_sphere_zero_iff_norm.mp a.1.property)

def handleInteriorEuclidean (Q : LevelTree) : handleInterior Q ≃ₜ (ℂ × ℂ) := by
  let e : handleInterior Q ≃ₜ
      (ball (0 : ℂ) (outerRadius (rootKinks Q)) × ball (0 : ℂ) normalRadius) :=
    { toFun := fun z => (⟨z.val.1.val,mem_ball_zero_iff.mpr ((handleInterior_mem Q _).mp z.2)⟩,z.val.2)
      invFun := fun z => ⟨(⟨z.1.val,ball_subset_closedBall z.1.2⟩,z.2),
        (handleInterior_mem Q _).mpr (mem_ball_zero_iff.mp z.1.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val.fst).subtype_mk _).prodMk
        continuous_subtype_val.snd
      continuous_invFun := (((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
        continuous_snd).subtype_mk _ }
  exact e.trans ((complexBall _ (outerRadius_pos _)).symm.prodCongr
    (complexBall _ (by norm_num [normalRadius])).symm)

section AlphaTarget

variable {N : Type} [TopologicalSpace N] {Q : LevelTree} {F : FramedTower N Q}
  {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) {P : Placement F D.Retained}
  (C : R41.FullCollarBinding M P)

def alphaInteriorChart (hneg : range P.attaching = M.B.negativeFace) :
    betaTargetInterior M.B ≃ₜ (ℂ × ℂ) := by
  let e := alphaToBeta M C
  have he : e '' handleInterior Q = betaTargetInterior M.B := by
    rw [handleInterior, Homeomorph.image_compl, alphaToBeta_negative M C hneg]
    rfl
  exact ((Homeomorph.setCongr he.symm).trans (e.image (handleInterior Q)).symm).trans
    (handleInteriorEuclidean Q)

def alphaSphereTarget (hneg : range P.attaching = M.B.negativeFace)
    (g : BetaInteriorGeometryR4 M.B) : M.B.SphereQuotient ≃ₜ DiagramSphere :=
  sphereFromInterior M.B g ((alphaInteriorChart M C hneg).onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by
      rw [Module.finrank_prod, Complex.finrank_real_complex]
      decide)))

include C in
theorem b6_target (hneg : range P.attaching = M.B.negativeFace)
    (g : BetaInteriorGeometryR4 M.B) : Nonempty (M.B.SphereQuotient ≃ₜ DiagramSphere) :=
  ⟨alphaSphereTarget M C hneg g⟩

end AlphaTarget
end Poincare4D.R10F.R42
