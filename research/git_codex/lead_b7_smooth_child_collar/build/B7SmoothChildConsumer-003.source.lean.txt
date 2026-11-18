import B7SmoothBranch

/-! Actual child reembedding and protection at the very same strip height. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap
namespace Poincare4D.B7SmoothChild

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 (Stage RootTorus rootMark physicalBoundary GeometricTower lowerSpine)
open SmoothStageLead SeamCompression
open B7BBranch (seamPort closedStripImage isCompact_closedStripImage)
open Row4Design (Reembedding)
open Thm51Rows34.R2 (BlockPin)

variable {Q : LevelTree} {m : ℕ} {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)}
variable {h lam : ℝ}

local notation "T" => B7A.tree Q (seamPort s)
local notation "F" => B7A.into Q (seamPort s) m

variable (C : SeamCollar B s) (hh : 0 < h) (hhε : h < C.ε)
variable (hp : 0 < lam) (hl : lam < 1) (hs : s.d = 0)

def adjusted {G : GeometricTower T m} {n : ℕ} (J : Reembedding G n) :
    C(Stage J.tree n, Stage Q (m + 1)) :=
  (canonical C hh hhε hp hl hs).comp J.into.into

theorem isEmbedding_adjusted {G : GeometricTower T m} {n : ℕ} (J : Reembedding G n) :
    IsEmbedding (adjusted C hh hhε hp hl hs J) :=
  (isEmbedding_canonical C hh hhε hp hl hs).comp J.into.embedding

theorem adjusted_rootMark {G : GeometricTower T m} {n : ℕ}
    (J : Reembedding G n) (p : RootTorus J.tree) :
    adjusted C hh hhε hp hl hs J (rootMark J.tree n p) =
      F (rootMark T m (compressMark lam hp hl (Thm51Rows34.castTorus J.into.rootKinks_eq p))) := by
  change canonical C hh hhε hp hl hs (J.into.into (rootMark J.tree n p)) = _
  rw [J.into.root_eq]
  exact (canonical_rootMark C hh hhε hp hl hs _).1

/-- The whole adjusted child avoids the physical boundary, using the actual
boundary-meet equality of the child reembedding. -/
theorem adjusted_disjoint_boundary {G : GeometricTower T m} {n : ℕ} (J : Reembedding G n) :
    Disjoint (range (adjusted C hh hhε hp hl hs J)) (physicalBoundary Q (m + 1)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, rfl⟩ hy
  change canonical C hh hhε hp hl hs (J.into.into x) ∈ physicalBoundary Q (m + 1) at hy
  have hx := canonical_boundary_pullback C hh hhε hp hl hs hy
  have hm : J.into.into x ∈ range J.into.into ∩ physicalBoundary T m := ⟨mem_range_self _, hx⟩
  rw [J.into.boundary_meet] at hm
  obtain ⟨p, hp'⟩ := hm
  rw [← hp'] at hy
  exact (canonical_rootMark C hh hhε hp hl hs p).2 hy

/-- Any strip certified by the existing normal-zero test also fixes the same spine
pointwise under the smooth profile. -/
theorem canonical_fixes_protected (x : Stage T m)
    (hprotect : ∀ q ∈ strip s.delta h, C.Γ q = F x → q.2 = 0) :
    canonical C hh hhε hp hl hs x = F x := by
  by_cases hk : F x ∈ closedStripImage C h
  · obtain ⟨q, hq, he⟩ := hk
    change paste C (h := h) (lam := lam) (F x) = F x
    rw [← he]
    exact paste_normal_zero C hhε hp hl hq (hprotect q hq he)
  · exact canonical_off_strip C hh hhε hp hl hs x hk

theorem exists_canonical_protects_branch_spines
    (G : GeometricTower Q (m + 1)) (pin : BlockPin G) :
    ∃ (height : ℝ) (h₀ : 0 < height) (hε : height < C.ε),
      ∀ (j : Fin (m + 1)) (x : Stage T m),
        F x ∈ lowerSpine G.spines ⟨j.val + 1, by omega⟩ →
          canonical C h₀ hε hp hl hs x = F x := by
  obtain ⟨height, h₀, hε, hprotect⟩ := B7A.exists_strip_protects_branch_spines G pin C hs
  refine ⟨height, h₀, hε, fun j x hx => canonical_fixes_protected C h₀ hε hp hl hs x ?_⟩
  intro q hq he
  have hr : C.Γ q ∈ range F := ⟨x, he.symm⟩
  have hsp : C.Γ q ∈ lowerSpine G.spines ⟨j.val + 1, by omega⟩ := by
    rw [he]
    exact hx
  exact (hprotect j q hq ⟨hr, hsp⟩).1

include hhε in
theorem paste_support_subset_strip :
    closure {x | paste (lam := lam) (h := h) C x ≠ x} ⊆ closedStripImage C h := by
  refine closure_minimal (fun x hx => ?_) (isCompact_closedStripImage C hhε).isClosed
  by_contra hnot
  exact hx (paste_off_strip C hnot)

end Poincare4D.B7SmoothChild
