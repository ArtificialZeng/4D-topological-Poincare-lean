import R3CB4SupportedMove

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.Row34R3
open FiniteBranchingPlumbingTower (LevelTree)
open Thm51Rows34.R2 (Plane)
open PlacementContractR3

/-- A local time family on a genuine open source patch, with agreement
throughout the overlap outside the chosen compact support. -/
structure B4PatchTrack {X : Type*} [TopologicalSpace X] (f : C(Plane,X)) where
  domain : Set Plane
  domain_open : IsOpen domain
  support : Set Plane
  support_compact : IsCompact support
  support_in : support ⊆ domain
  localTrack : C(unitInterval × ↥domain, X)
  initial : ∀ x : domain, localTrack (0,x) = f x.val
  outer : ∀ t (x : domain), x.val ∉ support → localTrack (t,x) = f x.val

namespace B4PatchTrack
variable {X : Type*} [TopologicalSpace X] {f : C(Plane,X)} (P : B4PatchTrack f)

/-- Glue the actual local model to the unchanged core using the open overlap. -/
def gluedTrack : C(unitInterval × Plane, X) := by
  classical
  let F (p : unitInterval × Plane) :=
    if hp : p.2 ∈ P.domain then P.localTrack (p.1,⟨p.2,hp⟩) else f p.2
  have hdomain : ContinuousOn F (Prod.snd ⁻¹' P.domain) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let read : (Prod.snd ⁻¹' P.domain : Set (unitInterval × Plane)) → unitInterval × ↥P.domain :=
      fun x => (x.val.1,⟨x.val.2,x.property⟩)
    have hr : Continuous read :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (P.localTrack.continuous.comp hr).congr (fun x => by
      have hx : x.val.2 ∈ P.domain := x.property
      simp [F, read, hx])
  have houter : ContinuousOn F (Prod.snd ⁻¹' P.supportᶜ) := by
    apply (f.continuous.comp continuous_snd).continuousOn.congr
    intro p hp
    by_cases hd : p.2 ∈ P.domain
    · simp only [F, dite_eq_left hd]
      exact P.outer p.1 ⟨p.2,hd⟩ hp
    · simp [F,hd]
  have hU := P.domain_open.preimage (continuous_snd (X := unitInterval))
  have hV := P.support_compact.isClosed.isOpen_compl.preimage
    (continuous_snd (X := unitInterval))
  have hcov : (Prod.snd ⁻¹' P.domain : Set (unitInterval × Plane)) ∪
      Prod.snd ⁻¹' P.supportᶜ = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p.2 ∈ P.support
    · exact Or.inl (P.support_in hp)
    · exact Or.inr hp
  have hcont := hdomain.union_of_isOpen houter hU hV
  rw [hcov, continuousOn_univ] at hcont
  exact ⟨F,hcont⟩

theorem gluedTrack_on_domain (t : unitInterval) (x : P.domain) :
    P.gluedTrack (t,x.val) = P.localTrack (t,x) := by
  classical
  simp [gluedTrack, x.property]

theorem gluedTrack_outside (t : unitInterval) {x : Plane} (hx : x ∉ P.support) :
    P.gluedTrack (t,x) = f x := by
  classical
  by_cases hxd : x ∈ P.domain
  · rw [P.gluedTrack_on_domain t ⟨x,hxd⟩]
    exact P.outer t ⟨x,hxd⟩ hx
  · simp [gluedTrack,hxd]

def endpoint : C(Plane,X) :=
  P.gluedTrack.comp ⟨fun x => (1,x),continuous_const.prodMk continuous_id⟩

theorem gluedTrack_initial (x : Plane) : P.gluedTrack (0,x) = f x := by
  by_cases hxd : x ∈ P.domain
  · rw [P.gluedTrack_on_domain 0 ⟨x,hxd⟩]
    exact P.initial ⟨x,hxd⟩
  · exact P.gluedTrack_outside 0 (fun h => hxd (P.support_in h))

def homotopy : f.Homotopy P.endpoint :=
  ⟨P.gluedTrack, P.gluedTrack_initial, fun _ => rfl⟩

end B4PatchTrack

/-- The local Euclidean move, once read in the actual complement chart, can
be installed with exactly its original compact source support. -/
def B4PatchTrack.toSupportedCoreHomotopy {Q : LevelTree} {f : C(Plane,Complement Q)}
    (P : B4PatchTrack f) : SupportedCoreHomotopy f P.endpoint :=
  ⟨P.support, P.support_compact, P.homotopy, fun t _x hx => P.gluedTrack_outside t hx⟩

theorem B4PatchTrack.endpoint_proper {Q : LevelTree} {f : C(Plane,Complement Q)}
    (P : B4PatchTrack f) (hf : IsProperMap f) :
    IsProperMap P.endpoint :=
  P.toSupportedCoreHomotopy.proper_end hf

theorem B4PatchTrack.endpoint_off_boundary {Q : LevelTree} {f : C(Plane,Complement Q)}
    (P : B4PatchTrack f)
    (ho : ∀ x ∉ P.support, (f x).val ∉ physicalBoundary Q 2)
    (hi : ∀ x : P.domain, (P.localTrack (1,x)).val ∉ physicalBoundary Q 2) :
    ∀ x, (P.endpoint x).val ∉ physicalBoundary Q 2 := by
  intro x
  change (P.gluedTrack (1,x)).val ∉ physicalBoundary Q 2
  by_cases hx : x ∈ P.support
  · rw [P.gluedTrack_on_domain 1 ⟨x,P.support_in hx⟩]
    exact hi ⟨x,P.support_in hx⟩
  · rw [P.gluedTrack_outside 1 hx]
    exact ho x hx

namespace B4Model
open Metric

/-- A genuine motion whose compact support is smaller than its open patch. -/
def compactPatchModel : B4PatchTrack (ContinuousMap.id Plane) where
  domain := ball (0 : Plane) 2
  domain_open := isOpen_ball
  support := closedBall (0 : Plane) 1
  support_compact := isCompact_closedBall _ _
  support_in := Metric.closedBall_subset_ball (by norm_num)
  localTrack := ⟨fun p => p.2.val + (p.1.val : ℝ) • ((max (1 - ‖p.2.val‖) 0 : ℝ) : ℂ),
    by fun_prop⟩
  initial := by intro z; simp
  outer := by
    intro t z hz
    have h : 1 < ‖z.val‖ := lt_of_not_ge (fun hc => hz (mem_closedBall_zero_iff.mpr hc))
    simp [max_eq_right (by linarith : (1 : ℝ) - ‖z.val‖ ≤ 0)]

theorem compactPatchMovesOrigin : compactPatchModel.endpoint 0 = 1 := by
  change compactPatchModel.gluedTrack (1,0) = 1
  rw [compactPatchModel.gluedTrack_on_domain 1 (⟨0,mem_ball_self (by norm_num)⟩ : compactPatchModel.domain)]
  change (0 : ℂ) + (1 : ℝ) • ((max (1 - ‖(0 : ℂ)‖) 0 : ℝ) : ℂ) = 1
  norm_num

end B4Model
end Poincare4D.Row34R3
