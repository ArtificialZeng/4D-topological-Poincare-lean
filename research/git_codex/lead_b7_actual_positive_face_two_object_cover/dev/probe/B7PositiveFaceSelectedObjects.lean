import B7PositiveFaceGroupoid
import B7PositiveFaceMotion
import B7OutsideBasePaths

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval Function
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
namespace Poincare4D.B7PositiveFaceCover
open B7PositiveRoot

variable {n : ℕ} (s : Fin n → Bool) (k : Fin n)

def inTail (e : Bool) (t : I) : Prop := if e then 3/5 < (t : ℝ) else (t : ℝ) < 2/5

theorem inTail_tails (e : Bool) {t : I} (h : inTail e t) : t ∈ tails := by
  cases e
  · exact Or.inl h
  · exact Or.inr h

theorem inTail_objectTime (e : Bool) : inTail e (objectTime e) := by
  cases e
  · exact (objectTime_mem false).2
  · exact (objectTime_mem true).1

private theorem blend_end_inTail (e : Bool) (u : I) {t : I} (h : inTail e t) :
    inTail e (blend u (endTime e) t) := by
  cases e
  · have h0 : ((0 : I) : ℝ) ≤ (t : ℝ) := t.2.1
    exact (blend_le _ _ _ h0 le_rfl).trans_lt (show (t : ℝ) < 2/5 from h)
  · have h1 : (t : ℝ) ≤ ((1 : I) : ℝ) := t.2.2
    exact (show (3/5 : ℝ) < (t : ℝ) from h).trans_le (le_blend _ _ _ h1 le_rfl)

def outsideU (q : OutsideRim n) : ↥(U s k) :=
  ⟨outside s q,outside_mem_U s k q⟩

theorem continuous_outsideU : Continuous (outsideU s k) :=
  (continuous_adjunctionLower _ _).subtype_mk _

def outsideEnd (j : Fin n) (e : Bool) (p : RimPort) : OutsideRim n :=
  attachOutside ⟨(j,e),p⟩

def inCylinderU (j : Fin n) (q : TorusPhases) (t : I) (h : j ≠ k ∨ t ∈ tails) : ↥(U s k) :=
  ⟨atCylinder s j (q,t),h⟩

private def portTrack (j : Fin n) (e : Bool) (p : RimPort) (t : I)
    (h : j ≠ k ∨ inTail e t) (u : I) : ↥(U s k) :=
  inCylinderU s k j (portPhases (s j) e p) (blend u (endTime e) t)
    (h.imp id (fun ht => inTail_tails e (blend_end_inTail e u ht)))

def pathFromPort (j : Fin n) (e : Bool) (p : RimPort) (t : I)
    (h : j ≠ k ∨ inTail e t) :
    Path (outsideU s k (outsideEnd j e p))
      (inCylinderU s k j (portPhases (s j) e p) t (h.imp id (inTail_tails e))) where
  toFun := portTrack s k j e p t h
  continuous_toFun := by
    have hp : Continuous (fun u : I => (u,(endTime e,t))) :=
      continuous_id.prodMk continuous_const
    have hc : Continuous (fun u : I => blend u (endTime e) t) :=
      continuous_blend.comp hp
    exact ((continuous_atCylinder s j).comp (continuous_const.prodMk hc)).subtype_mk _
  source' := by
    apply Subtype.ext
    change atCylinder s j (portPhases (s j) e p,blend 0 (endTime e) t) =
      outside s (attachOutside ⟨(j,e),p⟩)
    rw [blend_zero, ← cylinderEnd_time (s j) e p]
    exact atCylinder_end s j e p
  target' := by
    apply Subtype.ext
    change atCylinder s j (portPhases (s j) e p,blend 1 (endTime e) t) =
      atCylinder s j (portPhases (s j) e p,t)
    rw [blend_one]

theorem joined_from_outside (x : ↥(U s k)) : ∃ a : OutsideRim n, Joined (outsideU s k a) x := by
  obtain ⟨x,hx⟩ := x
  revert hx
  refine Quot.induction_on x ?_
  intro r
  cases r with
  | inr a =>
    intro ha
    exact ⟨a,Joined.refl _⟩
  | inl c =>
    obtain ⟨j,q,t⟩ := c
    intro hx
    change j ≠ k ∨ t ∈ tails at hx
    have he : ∃ e : Bool, j ≠ k ∨ inTail e t := by
      rcases hx with hj | ht
      · exact ⟨false,Or.inl hj⟩
      · rcases ht with hl | hr
        · exact ⟨false,Or.inr hl⟩
        · exact ⟨true,Or.inr hr⟩
    obtain ⟨e,he⟩ := he
    obtain ⟨p,rfl⟩ := (portPhasesHomeo (s j) e).surjective q
    exact ⟨outsideEnd j e p,⟨pathFromPort s k j e p t he⟩⟩

theorem U_joined (x y : ↥(U s k)) : Joined x y := by
  obtain ⟨a,hax⟩ := joined_from_outside s k x
  obtain ⟨b,hby⟩ := joined_from_outside s k y
  exact hax.symm.trans (((outsideRim_joined a b).map (continuous_outsideU s k)).trans hby)

def nativeOutsideWhisker :
    Path (outsideEnd k false nativeRimPort) (outsideEnd k true nativeRimPort) :=
  (outsideBase_joined (outsideEnd k false nativeRimPort).1
    (outsideEnd k true nativeRimPort).1).somePath.prod (Path.refl nativeRimPort.2)

theorem nativeOutsideWhisker_normal (t : I) :
    (nativeOutsideWhisker k t).2 = nativeRimPort.2 := rfl

def nativePortTrack (e : Bool) :
    Path (outsideU s k (outsideEnd k e nativeRimPort)) (objectU s k e) :=
  pathFromPort s k k e nativeRimPort (objectTime e) (Or.inr (inTail_objectTime e))

def nativeUWhisker : Path (objectU s k false) (objectU s k true) :=
  (nativePortTrack s k false).symm.trans
    (((nativeOutsideWhisker k).map (continuous_outsideU s k)).trans (nativePortTrack s k true))

def nativeVWhisker : Path (objectV s k false) (objectV s k true) :=
  (V_joined s k _ _).somePath

theorem representative_U : IsRepresentative (selectedIn (marks s k) (U s k)) :=
  fun x => ⟨objectU s k false,⟨false,rfl⟩,U_joined s k (objectU s k false) x⟩

theorem markedPushout :
    selectedGroupoidSquareIsPushoutStatement (marks s k) (U s k) (V s k) :=
  markedPushout_of_U s k (representative_U s k)

end Poincare4D.B7PositiveFaceCover
