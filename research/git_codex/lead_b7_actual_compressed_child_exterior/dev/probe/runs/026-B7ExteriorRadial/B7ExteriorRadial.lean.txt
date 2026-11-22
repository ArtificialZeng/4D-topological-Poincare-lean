import B7ExteriorClampCoordinates

/-! Actual radial clamp with closed pasting at the real cutoff. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7Exterior
open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage GeometricTower)
open SmoothStageLead SeamCompression B7BBranch Row4Design

/-- A based-point-preserving deformation onto the actual smaller subset. -/
structure RetractionTrack {X : Type} [TopologicalSpace X] (A E : Set X) where
  included : E ⊆ A
  track : C(unitInterval × ↥A, ↥A)
  start : ∀ x, track (0,x) = x
  finish : ∀ x, (track (1,x)).val ∈ E
  fixed : ∀ x : A, x.val ∈ E → ∀ u, track (u,x) = x

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}
local notation "T" => B7A.tree Q (seamPort s)
local notation "R" => branchSet Q m (seamPort s)

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε) (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)

private def clampRead (h lam : ℝ) (p : unitInterval × (ℂ × ℂ)) : Stage Q (m + 1) :=
  C.Γ (clampCoord s.delta h lam p)

include hh hhε hp hl in
private theorem clampRead_agrees (u : unitInterval) ⦃p q : ℂ × ℂ⦄
    (h₁ : p ∈ strip s.delta h) (h₂ : q ∈ strip s.delta h) (he : C.Γ p = C.Γ q) :
    clampRead C h lam (u,p) = clampRead C h lam (u,q) := by
  obtain ⟨hz,ht,n,hr⟩ := C.inj p (strip_subset_seamModel C hhε h₁) q (strip_subset_seamModel C hhε h₂) he
  symm
  apply gamma_eq_phase C (strip_subset_seamModel C hhε (clamp_in_strip (delta_pos C) hh hp hl h₁ u)) (n := n)
  · change (1 - (u : ℝ) + (u : ℝ) * (inner s.delta h lam q / max (inner s.delta h lam q) ‖q.2‖)) • q.2 =
        (1 - (u : ℝ) + (u : ℝ) * (inner s.delta h lam p / max (inner s.delta h lam p) ‖p.2‖)) • p.2
    rw [inner, inner, ht, hz]
  · exact ht
  · exact hr

/-- The radial clamp after descent, extended by identity off the closed strip. -/
def clampValue (h lam : ℝ) (p : unitInterval × Stage Q (m + 1)) : Stage Q (m + 1) := by
  classical
  exact if p.2 ∈ closedStripImage C h then descend C (strip s.delta h) (clampRead C h lam) p else p.2

include hh hhε hp hl in
theorem clampValue_gamma {q : ℂ × ℂ} (hq : q ∈ strip s.delta h) (u : unitInterval) :
    clampValue C h lam (u,C.Γ q) = C.Γ (clampCoord s.delta h lam (u,q)) := by
  unfold clampValue
  rw [ite_eq_left (show C.Γ q ∈ closedStripImage C h from ⟨q,hq,rfl⟩)]
  exact descend_apply C (clampRead_agrees C hh hhε hp hl) u hq

theorem clampValue_off {p : unitInterval × Stage Q (m + 1)} (hx : p.2 ∉ closedStripImage C h) :
    clampValue C h lam p = p.2 := by
  unfold clampValue
  rw [ite_eq_right hx]

include hh hhε hp hl in
theorem clampValue_cutoff {p : unitInterval × Stage Q (m + 1)} (hx : p.2 ∉ collarBelow C h) :
    clampValue C h lam p = p.2 := by
  obtain ⟨u,x⟩ := p
  by_cases he : x ∈ closedStripImage C h
  · obtain ⟨q,hq,rfl⟩ := he
    have ht : q.1.im = h := hq.2.1.antisymm (le_of_not_gt
      fun ht => hx ((gamma_mem_collarBelow_iff C h (strip_subset_seamModel C hhε hq)).2 ht))
    rw [clampValue_gamma C hh hhε hp hl hq u, clamp_cutoff (delta_pos C) hh hp hl hq ht]
  · exact clampValue_off C he

include hh hhε hp hl hs in
/-- Continuity includes the entire cutoff face, where the map is the identity. -/
theorem continuousOn_clampValue : ContinuousOn (clampValue C h lam) (univ ×ˢ R) := by
  let K : Set (unitInterval × Stage Q (m + 1)) := univ ×ˢ closedStripImage C h
  let V : Set (unitInterval × Stage Q (m + 1)) := univ ×ˢ (collarBelow C h)ᶜ
  have hK : IsClosed K := isClosed_univ.prod (isCompact_closedStripImage C hhε).isClosed
  have hV : IsClosed V := isClosed_univ.prod (isOpen_collarBelow C h).isClosed_compl
  have hinv ⦃p q : ℂ × ℂ⦄ (hq : p ∈ strip s.delta h) (hz : q.2 = p.2)
      (ht : q.1.im = p.1.im) : q ∈ strip s.delta h := by
    simpa only [strip,mem_ofPred_eq,ht,hz] using hq
  have hc : ContinuousOn (clampRead C h lam) (univ ×ˢ strip s.delta h) :=
    (continuousOn_gamma C).comp (continuousOn_clampCoord (delta_pos C) hh hp hl)
      fun p hp' => strip_subset_seamModel C hhε (clamp_in_strip (delta_pos C) hh hp hl hp'.2 p.1)
  have hcK : ContinuousOn (clampValue C h lam) K := by
    apply (continuousOn_descend C (strip_subset_seamModel C hhε) hinv (clampRead_agrees C hh hhε hp hl) hc).congr
    intro p hq
    unfold clampValue
    rw [ite_eq_left (show p.2 ∈ closedStripImage C h from hq.2)]
  have hcV : ContinuousOn (clampValue C h lam) V :=
    continuous_snd.continuousOn.congr fun _ hx => clampValue_cutoff C hh hhε hp hl hx.2
  refine (hcK.union_of_isClosed hcV hK hV).mono ?_
  intro p hp'
  exact (branch_subset_closed_cover C hs hhε hp'.2).elim
    (fun h => Or.inl ⟨hp'.1,h⟩) (fun h => Or.inr ⟨hp'.1,h⟩)

include hh hhε hp hl in
theorem clampValue_zero (x : Stage Q (m + 1)) : clampValue C h lam (0,x) = x := by
  by_cases hx : x ∈ closedStripImage C h
  · obtain ⟨q,hq,rfl⟩ := hx
    rw [clampValue_gamma C hh hhε hp hl hq,clamp_zero]
  · exact clampValue_off C hx

theorem clampValue_fixed (u : unitInterval) {x : Stage Q (m + 1)}
    (hx : x ∈ range (canonical C hh hhε hp hl hs)) : clampValue C h lam (u,x) = x := by
  by_cases hs' : x ∈ closedStripImage C h
  · obtain ⟨q,hq,rfl⟩ := hs'
    rw [clampValue_gamma C hh hhε hp hl hq,clamp_fixed (delta_pos C) hh hp hl hq
      ((gamma_mem_canonical_range_iff C hh hhε hp hl hs hq).1 hx)]
  · exact clampValue_off C hs'

include hh hhε hp hl hs in
theorem clampValue_finish {x : Stage Q (m + 1)} (hx : x ∈ R) :
    clampValue C h lam (1,x) ∈ range (canonical C hh hhε hp hl hs) := by
  by_cases hs' : x ∈ closedStripImage C h
  · obtain ⟨q,hq,rfl⟩ := hs'
    rw [clampValue_gamma C hh hhε hp hl hq,range_canonical C hh hhε hp hl hs]
    exact Or.inl ⟨_,clamp_one_in_compressed (delta_pos C) hh hp hl hq,rfl⟩
  · rw [clampValue_off C hs',range_canonical C hh hhε hp hl hs]
    exact Or.inr ⟨hx,hs'⟩

end Poincare4D.B7Exterior
