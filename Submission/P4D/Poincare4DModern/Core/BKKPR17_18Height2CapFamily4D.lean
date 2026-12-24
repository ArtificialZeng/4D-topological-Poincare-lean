import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18FiniteCapPerturbation4D
import Submission.P4D.Poincare4DModern.Core.OAIV3ProperMeridians4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The actual finite family of top caps of a height-two grope, with
their dependent attaching boundaries, and simultaneous relative
generic perturbation preserving the locally finite obstacle exclusions. -/
set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold

section HeightTwoCaps
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

def height2BranchBoundary (G : SmoothModelHeight2Grope4D b)
    (i : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus) :
    FramedDiskBoundary M K :=
  i.elim G.stage1.toThickened.basisA G.stage1.toThickened.basisB

def height2BranchStage (G : SmoothModelHeight2Grope4D b) :
    ∀ i : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus,
    SmoothModelSurfaceStage4D (height2BranchBoundary G i)
  | .inl j => G.stage2A j
  | .inr j => G.stage2B j

/-- All actual top-cap labels; each root outlet has all two-factor
outlets of its particular upper surface. -/
def Height2CapIndex (G : SmoothModelHeight2Grope4D b) :=
  Σ i : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus,
    Fin (height2BranchStage G i).toThickened.genus ⊕
    Fin (height2BranchStage G i).toThickened.genus

instance (G : SmoothModelHeight2Grope4D b) : Fintype (Height2CapIndex G) := by
  unfold Height2CapIndex
  infer_instance

def height2CapBoundary (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    FramedDiskBoundary M K :=
  i.2.elim (height2BranchStage G i.1).toThickened.basisA
    (height2BranchStage G i.1).toThickened.basisB

def height2CapDisc (G : SmoothModelHeight2Grope4D b) :
    ∀ i : Height2CapIndex G, CInfFramedDisc (height2CapBoundary G i)
  | ⟨.inl j,.inl l⟩ => G.capAA j l
  | ⟨.inl j,.inr l⟩ => G.capAB j l
  | ⟨.inr j,.inl l⟩ => G.capBA j l
  | ⟨.inr j,.inr l⟩ => G.capBB j l

theorem height2CapBoundary_subset_branch (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    range (height2CapBoundary G i).map ⊆ (height2BranchStage G i.1).toThickened.thickening := by
  rcases i with ⟨i,j⟩
  cases j with
  | inl l => exact (height2BranchStage G i).toThickened.basisA_subset l
  | inr l => exact (height2BranchStage G i).toThickened.basisB_subset l

theorem height2CapBoundary_subset_body (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    range (height2CapBoundary G i).map ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier := by
  apply (height2CapBoundary_subset_branch G i).trans
  rcases i with ⟨i,j⟩
  cases i with
  | inl l =>
    exact (subset_iUnion (fun q => (G.stage2A q).toThickened.thickening) l).trans
      (subset_union_right.trans subset_union_left)
  | inr l => exact (subset_iUnion (fun q => (G.stage2B q).toThickened.thickening) l).trans subset_union_right

theorem height2CapBoundaries_pairwise (G : SmoothModelHeight2Grope4D b) :
    Pairwise (fun i j : Height2CapIndex G =>
      Disjoint (range (height2CapBoundary G i).map) (range (height2CapBoundary G j).map)) := by
  intro i j hij
  rcases i with ⟨i,a⟩
  rcases j with ⟨j,c⟩
  by_cases h : i = j
  · subst j
    have hh := (height2BranchStage G i).toThickened.basis_pairwiseDisjoint
      (show a ≠ c from fun he => hij (by cases he; rfl))
    cases a <;> cases c <;> exact hh
  · have hb : Disjoint (height2BranchStage G i).toThickened.thickening
        (height2BranchStage G j).toThickened.thickening := by
      have hh := G.stage2_pw_disjoint h
      cases i <;> cases j <;> exact hh
    exact hb.mono (height2CapBoundary_subset_branch G ⟨i,a⟩)
      (height2CapBoundary_subset_branch G ⟨j,c⟩)

theorem height2CapDisc_open_avoids_body (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    Disjoint ((height2CapDisc G i).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      G.toEmbeddedCappedGrope4D.bodyCarrier := by
  rcases i with ⟨i,j⟩
  cases i with
  | inl l =>
    cases j with
    | inl s => exact G.cap_open_disjoint_body.1 l s
    | inr s => exact G.cap_open_disjoint_body.2.1 l s
  | inr l =>
    cases j with
    | inl s => exact G.cap_open_disjoint_body.2.2.1 l s
    | inr s => exact G.cap_open_disjoint_body.2.2.2 l s

theorem height2CapDisc_range_subset_caps (G : SmoothModelHeight2Grope4D b)
    (i : Height2CapIndex G) :
    range (height2CapDisc G i).framing ⊆ G.toEmbeddedCappedGrope4D.capsCarrier := by
  rcases i with ⟨i,j⟩
  cases i with
  | inl l =>
    cases j with
    | inl s =>
      exact (subset_iUnion (fun q => range (G.capAA l q).framing) s).trans
        (subset_union_left.trans ((subset_iUnion
          (fun q => (⋃ t, range (G.capAA q t).framing) ∪ (⋃ t, range (G.capAB q t).framing)) l).trans subset_union_left))
    | inr s =>
      exact (subset_iUnion (fun q => range (G.capAB l q).framing) s).trans
        (subset_union_right.trans ((subset_iUnion
          (fun q => (⋃ t, range (G.capAA q t).framing) ∪ (⋃ t, range (G.capAB q t).framing)) l).trans subset_union_left))
  | inr l =>
    cases j with
    | inl s =>
      exact (subset_iUnion (fun q => range (G.capBA l q).framing) s).trans
        (subset_union_left.trans ((subset_iUnion
          (fun q => (⋃ t, range (G.capBA q t).framing) ∪ (⋃ t, range (G.capBB q t).framing)) l).trans subset_union_right))
    | inr s =>
      exact (subset_iUnion (fun q => range (G.capBB l q).framing) s).trans
        (subset_union_right.trans ((subset_iUnion
          (fun q => (⋃ t, range (G.capBA q t).framing) ∪ (⋃ t, range (G.capBB q t).framing)) l).trans subset_union_right))

def height2SmoothCap (G : SmoothModelHeight2Grope4D b) (i : Height2CapIndex G) :
    SmoothCap4D (height2CapBoundary G i) where
  disc := height2CapDisc G i
  bij_fderiv := by
    rcases i with ⟨i,j⟩
    cases i with
    | inl l =>
      cases j with
      | inl s => exact G.cap_bij_fderiv.1 l s
      | inr s => exact G.cap_bij_fderiv.2.1 l s
    | inr l =>
      cases j with
      | inl s => exact G.cap_bij_fderiv.2.2.1 l s
      | inr s => exact G.cap_bij_fderiv.2.2.2 l s
  open_disj_bdy := (height2CapDisc_open_avoids_body G i).mono_right
    (height2CapBoundary_subset_body G i)

/-- The actual top caps of a height-two grope can be perturbed
simultaneously rel attaching collar in any common respecting open room.
All interior supports stay in the room and all self and pairwise
intersections are finite and transverse. -/
theorem exists_height2_transverse_caps
    (G : SmoothModelHeight2Grope4D b) (V : Set M)
    (hVo : IsOpen V)
    (hVC : ∀ i : Height2CapIndex G, (height2CapDisc G i).framing ''
       {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V)
    (hVK : Disjoint V K) (hVB : Disjoint V G.toEmbeddedCappedGrope4D.bodyCarrier) :
    ∃ (C : ∀ i : Height2CapIndex G, SmoothCap4D (height2CapBoundary G i))
      (r_col : Height2CapIndex G → ℝ),
      (∀ i, r_col i < 1) ∧
      (∀ i (p : StandardHandle), r_col i ≤ ‖(p.1 : Euc2)‖ →
        (C i).disc.framing p = (height2CapDisc G i).framing p) ∧
      (∀ i, (C i).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V) ∧
      (∀ i, ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2, x ≠ y →
        IsManifoldTransverseAt 4 (fun u => (C i).disc.extMap (euc2ProdToEuc4 (u,0)))
          (fun u => (C i).disc.extMap (euc2ProdToEuc4 (u,0))) x y) ∧
      (∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C i).disc.core p.1 = (C i).disc.core p.2}.Finite) ∧
      (∀ i j : Height2CapIndex G, i ≠ j → ∀ x ∈ ClosedD2, ∀ y ∈ ClosedD2,
        IsManifoldTransverseAt 4 (fun u => (C i).disc.extMap (euc2ProdToEuc4 (u,0)))
          (fun u => (C j).disc.extMap (euc2ProdToEuc4 (u,0))) x y) ∧
      (∀ i j : Height2CapIndex G, i ≠ j →
        {p : ClosedD2 × ClosedD2 | (C i).disc.core p.1 = (C j).disc.core p.2}.Finite) := by
  classical
  let e := Fintype.equivFin (Height2CapIndex G)
  let b' (i : Fin (Fintype.card (Height2CapIndex G))) := height2CapBoundary G (e.symm i)
  let C (i : Fin (Fintype.card (Height2CapIndex G))) : SmoothCap4D (b' i) :=
    height2SmoothCap G (e.symm i)
  obtain ⟨D,r,hr,hcol,hV,hself,hfin,hpair,hpfin⟩ :=
    exists_family_transverse_caps_v3 C (fun _ => V) (fun _ => hVo)
      (fun i => hVC (e.symm i)) (fun _ => hVK)
      (fun i j => hVB.mono_right (height2CapBoundary_subset_body G (e.symm j)))
      (fun i j h => height2CapBoundaries_pairwise G (e.symm.injective.ne h))
  have transport (b₀ b₁ : FramedDiskBoundary M K) (h : b₀ = b₁) (C₀ : SmoothCap4D b₀) :
      let C₁ : SmoothCap4D b₁ := h ▸ C₀
      C₁.disc.framing = C₀.disc.framing ∧ C₁.disc.extMap = C₀.disc.extMap ∧
        C₁.disc.core = C₀.disc.core := by
    subst b₁
    exact ⟨rfl,rfl,rfl⟩
  let hEq (i : Height2CapIndex G) : b' (e i) = height2CapBoundary G i := by simp [b']
  let D' (i : Height2CapIndex G) : SmoothCap4D (height2CapBoundary G i) :=
    hEq i ▸ D (e i)
  have hdisc (i : Height2CapIndex G) :
      (D' i).disc.framing = (D (e i)).disc.framing :=
    (transport _ _ (hEq i) (D (e i))).1
  have hData (i : Height2CapIndex G) :
      (D' i).disc.extMap = (D (e i)).disc.extMap ∧
      (D' i).disc.core = (D (e i)).disc.core :=
    (transport _ _ (hEq i) (D (e i))).2
  refine ⟨D',r ∘ e,fun i => hr (e i),?_,?_,?_,?_,?_,?_⟩
  · intro i p hp
    rw [hdisc i,hcol (e i) p hp]
    change (height2CapDisc G (e.symm (e i))).framing p = _
    rw [e.symm_apply_apply]
  · intro i
    rw [hdisc i]
    exact hV (e i)
  · intro i x hx y hy hxy
    rw [(hData i).1]
    exact hself (e i) x hx y hy hxy
  · intro i
    rw [(hData i).2]
    exact hfin (e i)
  · intro i j hij x hx y hy
    rw [(hData i).1,(hData j).1]
    exact hpair (e i) (e j) (e.injective.ne hij) x hx y hy
  · intro i j hij
    rw [(hData i).2,(hData j).2]
    exact hpfin (e i) (e j) (e.injective.ne hij)

end HeightTwoCaps
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.exists_height2_transverse_caps
