import ActualWhiteheadPeripheralLift
import Mathlib.Analysis.Convex.Contractible

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum
open Set Topology Metric Real
open BingShrinking.Whitehead (spanEdge)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)
open ActualBoundaryPsi (continuous_signedTubeParam₀)

theorem shift_mem_adjacentCore_of_mem_oldCore (b : Bool) {x : ℝ × ℂ}
    (hx : x ∈ mirrorLift b '' (liftedSpan '' spanEdge)) :
    shiftPeriod x ∈ range (adjacentSignedCore b) := by
  obtain ⟨_,⟨p,hp,rfl⟩,rfl⟩ := hx
  refine ⟨capsuleEdgeCoordinates ⟨p,hp⟩,?_⟩
  have hc := congrArg Subtype.val (capsuleEdgeCoordinates.symm_apply_apply ⟨p,hp⟩)
  simp only [adjacentSignedCore,adjacentCore,hc]
  cases b <;> rfl

theorem shifted_ne (x : ℝ × ℂ) : shiftPeriod x ≠ x := by
  intro h
  have he := congrArg (fun x : ℝ × ℂ => x.1) h
  change x.1 + 2 * π = x.1 at he
  linarith [Real.pi_pos]

/-- A simply connected embedded region containing the literal prototype
core lifts to a single region containing the chosen adjacent lift. That
entire lifted region avoids the fixed old lift. -/
theorem exists_liftedCoreRegion {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    [LocallyPathConnectedSpace Z] (b : Bool) (j : C(Z,Parameters)) (hj : IsEmbedding j)
    (hcore : ∀ u : Real.Angle, signedTubeParam₀ b (zeroTubeParam u) ∈ range j) :
    ∃ (a : C(Real.Angle,Z)) (J : C(Z,SignedLiftComplement b)),
      (∀ u, j (a u) = signedTubeParam₀ b (zeroTubeParam u)) ∧
      (∀ z, projectLift (J z).val = toPair (j z)) ∧
      ∀ u, (J (a u)).val = adjacentSignedCore b u := by
  let e := hj.toHomeomorph
  let a₀ : C(Real.Angle,range j) :=
    ⟨fun u => ⟨signedTubeParam₀ b (zeroTubeParam u),hcore u⟩,
      (((continuous_signedTubeParam₀ b).comp continuous_zeroTubeParam).subtype_mk _)⟩
  let a : C(Real.Angle,Z) := (e.symm : C(range j,Z)).comp a₀
  have ha (u : Real.Angle) : j (a u) = signedTubeParam₀ b (zeroTubeParam u) :=
    congrArg Subtype.val (e.apply_symm_apply (a₀ u))
  let α : C(Z,Real.Angle) := ⟨fun z => (j z).1,continuous_fst.comp j.continuous⟩
  have hc (u : Real.Angle) : (((adjacentSignedCore b u).1 : ℝ) : Real.Angle) = α (a u) := by
    change (projectLift (adjacentSignedCore b u)).1 = (j (a u)).1
    rw [adjacentSignedCore_project,ha]
    rfl
  obtain ⟨L,⟨hL₀,hL⟩,_⟩ := whiteheadAngleCover.existsUnique_continuousMap_lifts α
    (a 0) (adjacentSignedCore b 0).1 (hc 0)
  let K : C(Z,ℝ × ℂ) := ⟨fun z => (L z,(j z).2.val),
    L.continuous.prodMk ((continuous_subtype_val.comp continuous_snd).comp j.continuous)⟩
  have hK (z : Z) : projectLift (K z) = toPair (j z) := Prod.ext (congrFun hL z) rfl
  have hx (u : Real.Angle) : K (a u) = adjacentSignedCore b u := by
    let d : Real.Angle → ℝ := fun x => L (a x) - (adjacentSignedCore b x).1
    have hd : Continuous d := (L.continuous.comp a.continuous).sub
      (continuous_fst.comp (continuous_adjacentSignedCore b))
    have hzero (v : Real.Angle) : (d v : Real.Angle) = 0 := by
      change ((L (a v) - (adjacentSignedCore b v).1 : ℝ) : Real.Angle) = 0
      have hread : (L (a v) : Real.Angle) = α (a v) := congrFun hL (a v)
      rw [Real.Angle.coe_sub, hread, hc, sub_self]
    have hsame := whiteheadAngleCover.const_of_comp hd (fun v w => (hzero v).trans (hzero w).symm) u 0
    have hfirst : L (a u) = (adjacentSignedCore b u).1 := by
      change L (a u) - (adjacentSignedCore b u).1 = L (a 0) - (adjacentSignedCore b 0).1 at hsame
      rw [hL₀,sub_self] at hsame
      exact sub_eq_zero.mp hsame
    have e₂ := congrArg (fun x : PrototypeAmbient => x.2) (adjacentSignedCore_project b u)
    refine Prod.ext hfirst ?_
    change (j (a u)).2.val = (adjacentSignedCore b u).2
    rw [ha]
    exact e₂.symm
  have havoids (z : Z) : K z ∉ mirrorLift b '' (liftedSpan '' spanEdge) := by
    intro hz
    obtain ⟨u,hu⟩ := shift_mem_adjacentCore_of_mem_oldCore b hz
    have he : K (a u) = shiftPeriod (K z) := (hx u).trans hu
    have hp := congrArg projectLift he
    rw [projectLift_shiftPeriod,hK,hK] at hp
    have heq := hj.injective (injective_toPair_parameter hp)
    exact shifted_ne (K z) (he.symm.trans (congrArg K heq))
  refine ⟨a,⟨fun z => ⟨K z,havoids z⟩,K.continuous.subtype_mk _⟩,ha,hK,hx⟩

end Poincare4D.ActualDesignDatum
