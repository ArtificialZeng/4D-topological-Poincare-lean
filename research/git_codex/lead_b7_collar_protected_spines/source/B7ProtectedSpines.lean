import B7StripAvoidance

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set
namespace Poincare4D.B7A

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open PlacementContractR3 (Stage blockIn lowerSpine GeometricTower)
open SmoothStageLead SmoothStageLead.SeamCompression
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index)
open Thm51Rows34.R2 (BlockPin)
open Row4Design (rootPortOf)

variable {T : LevelTree} {m : ℕ} {B : StageBase T (m + 1)}
variable {s : SeamIndex T (m + 1)}

private theorem coreRange_eq_of_index_eq {d e : ℕ} {v : Vertex T d} {w : Vertex T e}
    {hd : d ≤ m + 1} {he : e ≤ m + 1}
    (h : (⟨d, v⟩ : Index T) = ⟨e, w⟩) :
    coreRange T (m + 1) d hd v = coreRange T (m + 1) e he w := by
  have hde : d = e := congrArg Sigma.fst h
  subst e
  have hv : v = w := eq_of_heq (Sigma.mk.inj h).2
  subst w
  rfl

private theorem cylinderRange_subset_seamChildCylinders {d : ℕ} {hd : d ≤ m + 1}
    (p : PortIndex T d) (hi : (⟨d, p.1⟩ : Index T) = ⟨s.d + 1, s.w⟩) :
    cylinderRange T (m + 1) d hd p ⊆ seamChildCylinders s := by
  have hd' : d = s.d + 1 := congrArg Sigma.fst hi
  subst d
  obtain ⟨v, k⟩ := p
  have hv : v = s.w := eq_of_heq (Sigma.mk.inj hi).2
  subst v
  exact fun _ hy => mem_iUnion.mpr ⟨k, hy⟩

private theorem strip_top_branch_spine_normal_zero (C : SeamCollar B s)
    (hs : s.d = 0) (a : PortIndex T 0) {h : ℝ} (hhε : h < C.ε)
    (havoid : Disjoint (C.Γ '' strip s.delta h) (seamChildCylinders s))
    {q : ℂ × ℂ} (hq : q ∈ strip s.delta h)
    (hx : C.Γ q ∈ into T a m '' lowerSpine (SpinesR3Assembly.finiteSpines (tree T a) m) (Fin.last m)) :
    q.2 = 0 := by
  rw [lowerSpine_model _ (by intros; rfl)] at hx
  obtain ⟨x, hx, hxq⟩ := hx
  rcases hx with hc | hc
  · obtain ⟨d, hc⟩ := mem_iUnion.mp hc
    obtain ⟨v, hv⟩ := mem_iUnion.mp hc
    have hd : d.val ≤ m := Nat.lt_succ_iff.mp d.isLt
    have hshift : d.val + 1 ≤ m + 1 := Nat.succ_le_succ hd
    have hcore : C.Γ q ∈ coreRange T (m + 1) (d.val + 1) hshift (vertex T a d.val v) := by
      rw [← image_coreRange T a m d.val hd v]
      exact ⟨x, hv, hxq⟩
    have hblock : C.Γ q ∈ range (blockIn T (m + 1) (d.val + 1) hshift (vertex T a d.val v)) := by
      obtain ⟨z, hz⟩ := hcore
      exact ⟨_, hz⟩
    have hi := upper_block_eq_child_of_mem_strip C hhε hq hshift (by omega) _ hblock
    have he := coreRange_eq_of_index_eq (hd := hshift) (he := s.hd) hi
    exact strip_child_core_normal_zero C hhε hq (he ▸ hcore)
  · obtain ⟨d, hc⟩ := mem_iUnion.mp hc
    obtain ⟨p, hp⟩ := mem_iUnion.mp hc
    have hd : d.val ≤ m := Nat.le_of_lt d.isLt
    have hshift : d.val + 1 ≤ m + 1 := Nat.succ_le_succ hd
    have hcyl : C.Γ q ∈ cylinderRange T (m + 1) (d.val + 1) hshift (port T a d.val p) := by
      rw [← image_cylinderRange T a m d.val hd p]
      exact ⟨x, hp, hxq⟩
    have hblock : C.Γ q ∈ range (blockIn T (m + 1) (d.val + 1) hshift (port T a d.val p).1) := by
      obtain ⟨z, hz⟩ := hcyl
      exact ⟨_, hz⟩
    have hi := upper_block_eq_child_of_mem_strip C hhε hq hshift (by omega) _ hblock
    have hout := cylinderRange_subset_seamChildCylinders (port T a d.val p) hi hcyl
    exact (Set.disjoint_left.mp havoid ⟨q, hq, rfl⟩ hout).elim

/-- One closed strip protects every low spine on the original branch of a pinned host.
The conclusion holds for every actual strip lift of the point. -/
theorem exists_strip_protects_branch_spines (G : GeometricTower T (m + 1)) (pin : BlockPin G)
    (C : SeamCollar B s) (hs : s.d = 0) :
    let a := rootPortOf T s.d s.w
    ∃ (h : ℝ) (hh : 0 < h) (hhε : h < C.ε),
      ∀ (j : Fin (m + 1)) (q : ℂ × ℂ) (hq : q ∈ strip s.delta h),
      C.Γ q ∈ range (into T a m) ∩ lowerSpine G.spines ⟨j.val + 1, by omega⟩ →
        q.2 = 0 ∧ ∀ (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
          compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q := by
  obtain ⟨h, hh, hhε, havoid⟩ := exists_strip_disjoint_seamChildCylinders C
  refine ⟨h, hh, hhε, ?_⟩
  intro j q hq hx
  let a := rootPortOf T s.d s.w
  have himage := (Set.ext_iff.mp (spine_eq G pin a j) (C.Γ q)).mpr hx
  have hmono := Thm51Rows34.lowerSpine_mono (SpinesR3Assembly.finiteSpines (tree T a) m) (Fin.le_last j)
  have hz := strip_top_branch_spine_normal_zero C hs a hhε havoid hq (image_mono hmono himage)
  exact ⟨hz, fun lam hp hl => compressionMap_normal_zero C hh hhε hp hl hq hz⟩

/-- The same uniform protection stated on the actual canonical branch spine images. -/
theorem exists_strip_protects_canonical_branch_images
    (G : GeometricTower T (m + 1)) (pin : BlockPin G) (C : SeamCollar B s) (hs : s.d = 0) :
    let a := rootPortOf T s.d s.w
    ∃ (h : ℝ) (hh : 0 < h) (hhε : h < C.ε),
      ∀ (j : Fin (m + 1)) (q : ℂ × ℂ) (hq : q ∈ strip s.delta h),
      C.Γ q ∈ into T a m '' lowerSpine (SpinesR3Assembly.finiteSpines (tree T a) m) j →
        q.2 = 0 ∧ ∀ (lam : ℝ) (hlam_pos : 0 < lam) (hlam_lt : lam < 1),
          compressionMap C hh hhε hlam_pos hlam_lt ⟨C.Γ q, q, hq, rfl⟩ = C.Γ q := by
  obtain ⟨h, hh, hhε, hprotect⟩ := exists_strip_protects_branch_spines G pin C hs
  refine ⟨h, hh, hhε, ?_⟩
  intro j q hq hx
  exact hprotect j q hq ((Set.ext_iff.mp (spine_eq G pin _ j) (C.Γ q)).mp hx)

end Poincare4D.B7A
