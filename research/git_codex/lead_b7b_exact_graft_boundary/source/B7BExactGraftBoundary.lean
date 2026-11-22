import R4DAssembly
import SSLeafCarrier

/-! The physical rim prevents exact grafting along a supplied depth-zero seam collar. -/

set_option autoImplicit false

open Set

namespace Poincare4D.Row4Design

open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount rootVertex rootVertex_unique)
open PlacementContractR3 (GeometricTower Stage blockIn physicalBoundary rootMark)
open SmoothStageLead
open Thm51Rows34 (castTorus upperPart)
open CoreFramedTubeBridge (explicitAttachMap)

variable {Q : LevelTree} {m : ℕ} {G : GeometricTower Q (m + 1)}
variable {P : ∀ a : PortIndex Q 0, SubTower G a}
variable {J : ∀ a : PortIndex Q 0, Reembedding (P a).tower m}

/-- Exact upper-part equality forces each old branch mark's physical-boundary
points onto the global root mark. -/
theorem branch_root_boundary_subset (W : Graft G P J) (a : PortIndex Q 0) :
    ((P a).into '' range (rootMark (P a).tree m)) ∩ physicalBoundary Q (m + 1) ⊆
      range (rootMark Q (m + 1)) := by
  rintro x ⟨⟨_, ⟨t, rfl⟩, rfl⟩, hx⟩
  have hRoot : rootMark (P a).tree m t ∈ range (J a).into.into := by
    refine ⟨rootMark (J a).tree m (castTorus (J a).into.rootKinks_eq.symm t), ?_⟩
    rw [(J a).into.root_eq, castTorus_symm]
  have hUpper : (P a).into (rootMark (P a).tree m t) ∈
      W.whole.into.into '' upperPart W.whole.tree (m + 1) := by
    rw [W.upper_eq]
    exact mem_iUnion.mpr ⟨a, _, hRoot, rfl⟩
  rw [← W.whole.into.boundary_meet]
  obtain ⟨y, _, hy⟩ := hUpper
  exact ⟨⟨y, hy⟩, hx⟩

private theorem rootPortAttach_not_mem_root (a : PortIndex Q 0)
    (t : FiniteKinkPorts.OuterTorus (childCount Q 0 a)) :
    blockIn Q (m + 1) 0 (Nat.zero_le _) a.1
        (explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1, k⟩) a.2 t)
      ∉ range (rootMark Q (m + 1)) := by
  rcases a with ⟨v, k⟩
  have hv : v = rootVertex Q := rootVertex_unique Q v
  subst v
  rintro ⟨u, hu⟩
  apply SSLeafCarrier.correctedMark_ne_attach (Q.sign 0 (rootVertex Q))
    (fun k => childCount Q 0 ⟨rootVertex Q, k⟩) k u t
  exact (blockIn_injective Q (m + 1) 0 (Nat.zero_le _) (rootVertex Q)) hu

/-- The actual collar point at phase zero and normal radius `s.delta` lies on
the old branch mark and the physical boundary, outside the global root mark. -/
theorem seam_rim_witness (P : ∀ a : PortIndex Q 0, SubTower G a)
    {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)} (C : SeamCollar B s)
    (hs : s.d = 0) :
    let a := rootPortOf Q s.d s.w
    C.Γ (0, (s.delta : ℂ)) ∈
      (((P a).into '' range (rootMark (P a).tree m)) ∩ physicalBoundary Q (m + 1)) \
        range (rootMark Q (m + 1)) := by
  rcases s with ⟨d, hd, w⟩
  change d = 0 at hs
  subst d
  let s : SeamIndex Q (m + 1) := ⟨0, hd, w⟩
  let a : PortIndex Q 0 := Q.children 0 w
  let q₀ : ℂ × ℂ := (0, (s.delta : ℂ))
  change C.Γ q₀ ∈
    (((P a).into '' range (rootMark (P a).tree m)) ∩ physicalBoundary Q (m + 1)) \
      range (rootMark Q (m + 1))
  have hδ : 0 < s.delta := lt_trans C.ε_pos C.ε_lt
  have hIm : q₀.1.im = 0 := Complex.zero_im
  have hNorm : ‖q₀.2‖ = s.delta := by
    change ‖(s.delta : ℂ)‖ = s.delta
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hModel : q₀ ∈ seamModel s.delta C.ε := by
    exact ⟨by rw [hIm, abs_zero]; exact C.ε_pos,
      hNorm ▸ lt_add_of_pos_right s.delta C.ε_pos, Or.inr hNorm.le⟩
  have hBoundary : q₀ ∈ seamModelBoundary s.delta :=
    Or.inr ⟨hIm.ge, hNorm⟩
  obtain ⟨t, _, _, ht⟩ := C.seam q₀ hModel hIm hNorm.le
  have hCount : childCount Q 0 a = s.count := by
    change Q.kinkCount 1 ((Q.children 0).symm (Q.children 0 w)) = Q.kinkCount 1 w
    rw [Equiv.symm_apply_apply]
  let t' := castTorus hCount.symm t
  have hCast (n : ℕ) (h : n = s.count) :
      explicitAttachMap (Q.sign 0 a.1) (fun _ => n) a.2 (castTorus h.symm t) =
        explicitAttachMap (Q.sign 0 a.1) (fun _ => s.count) a.2 t := by
    subst n
    rfl
  have hAttach :
      blockIn Q (m + 1) 0 (Nat.zero_le _) a.1
        (explicitAttachMap (Q.sign 0 a.1) (fun k => childCount Q 0 ⟨a.1, k⟩) a.2 t') =
        C.Γ q₀ := by
    rw [ht, SSLeafCarrier.childMark_eq_parentMark]
    exact congrArg (blockIn Q (m + 1) 0 (Nat.zero_le _) a.1) (hCast _ hCount)
  refine ⟨⟨?_, (C.boundary q₀ hModel).mpr hBoundary⟩, ?_⟩
  · rw [(P a).root_eq]
    exact ⟨t', hAttach⟩
  · rw [← hAttach]
    exact rootPortAttach_not_mem_root a t'

/-- With a genuine collar at a depth-zero seam, these actual branch
reembeddings admit no graft satisfying the frozen contract. -/
theorem not_nonempty_graft_of_root_seam (P : ∀ a : PortIndex Q 0, SubTower G a)
    (J : ∀ a : PortIndex Q 0, Reembedding (P a).tower m)
    {B : StageBase Q (m + 1)} {s : SeamIndex Q (m + 1)} (C : SeamCollar B s)
    (hs : s.d = 0) :
    ¬ Nonempty (Graft G P J) := by
  rintro ⟨W⟩
  have hx := seam_rim_witness P C hs
  exact hx.2 (branch_root_boundary_subset W (rootPortOf Q s.d s.w) hx.1)

end Poincare4D.Row4Design
