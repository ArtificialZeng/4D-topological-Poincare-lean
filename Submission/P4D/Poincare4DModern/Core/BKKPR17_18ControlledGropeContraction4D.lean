import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContractSurface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual two-stage symmetric contraction with control of the full
framed image. This yields immersed smooth caps, not disjoint embedded
caps or an admissible OAI tower. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

/-- A useful control corollary of the existing symmetric contraction:
the entire output lies in N, and its open-base fibers avoid Z. -/
theorem symmetricContractSurfaceStage_controlledAvoidance
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b)
    (CA : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisA j))
    (CB : ∀ j : Fin S.toThickened.genus, SmoothCap4D (S.toThickened.basisB j))
    (hCA : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    (hCB : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      S.toThickened.thickening)
    {V N Z : Set M} (hVo : IsOpen V) (hVN : V ⊆ N) (hVK : Disjoint V K)
    (hVZ : Disjoint V Z)
    (hVtor : ∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆ V)
    (hS : S.toThickened.thickening ⊆ N)
    (hCA_N : ∀ j, range (CA j).disc.framing ⊆ N)
    (hCB_N : ∀ j, range (CB j).disc.framing ⊆ N)
    (hSZ : Disjoint (S.toThickened.thickening \ range b.map) Z)
    (hCA_Z : ∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z)
    (hCB_Z : ∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ),
      r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = S.baseMap (handleToEuc4 p)) ∧
      range C.disc.framing ⊆ N ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) Z := by
  obtain ⟨C,r_col,R_tube,W_tor,hr,hcol,_,_,_,_,hsub,hopen⟩ :=
    symmetricContractSurfaceStage S CA hCA CB hCB V hVo hVtor hVK
  refine ⟨C,r_col,hr,hcol, hsub.trans ?_, ?_⟩
  · refine union_subset (union_subset (union_subset hS ?_) ?_) hVN
    · exact iUnion_subset fun j => (image_subset_range _ _).trans (hCA_N j)
    · exact iUnion_subset fun j => (image_subset_range _ _).trans (hCB_N j)
  · exact (Disjoint.union_left
      (Disjoint.union_left (Disjoint.union_left hSZ (disjoint_iUnion_left.mpr hCA_Z))
        (disjoint_iUnion_left.mpr hCB_Z)) hVZ).mono_left hopen

private theorem smoothCap_of_framedDisc_avoids
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (D : CInfFramedDisc b)
    (hreg : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    {B : Set M} (hb : range b.map ⊆ B)
    (hD : Disjoint (D.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) B) :
    ∃ C : SmoothCap4D b, C.disc = D :=
  ⟨⟨D,hreg,hD.mono_right hb⟩,rfl⟩

/-- Contract one upper branch of a height-2 grope. The original
inter-stage boundary remains fixed and the open-base fibers avoid the
whole root thickening. The required room is only the given interior
of N away from the root. -/
private theorem contractUpperBranch
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b b' : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b')
    (DA : ∀ j : Fin S.toThickened.genus, CInfFramedDisc (S.toThickened.basisA j))
    (DB : ∀ j : Fin S.toThickened.genus, CInfFramedDisc (S.toThickened.basisB j))
    (hregA : ∀ j (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((DA j).extMap (handleToEuc4 p)) ∘ (DA j).extMap) (handleToEuc4 p)))
    (hregB : ∀ j (p : StandardHandle), Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((DB j).extMap (handleToEuc4 p)) ∘ (DB j).extMap) (handleToEuc4 p)))
    {N R : Set M}
    (hRK : IsClosed R) (hNdisj : Disjoint N K)
    (hR_bdy : range b.map ⊆ R)
    (hS_R : S.toThickened.thickening ∩ R = range b'.map)
    (hS : S.toThickened.thickening ⊆ N)
    (hS_int : S.toThickened.thickening \ range b.map ⊆ interior N)
    (hA_N : ∀ j, range (DA j).framing ⊆ N)
    (hB_N : ∀ j, range (DB j).framing ⊆ N)
    (hA_int : ∀ j, range (DA j).framing \ range b.map ⊆ interior N)
    (hB_int : ∀ j, range (DB j).framing \ range b.map ⊆ interior N)
    (hA_disj : ∀ j, Disjoint ((DA j).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S.toThickened.thickening ∪ R))
    (hB_disj : ∀ j, Disjoint ((DB j).framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (S.toThickened.thickening ∪ R)) :
    ∃ C : SmoothCap4D b', range C.disc.framing ⊆ N ∧
      Disjoint (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) R ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior N := by
  let CA (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisA j) :=
    ⟨DA j,hregA j,(hA_disj j).mono_right
      ((S.toThickened.basisA_subset j).trans subset_union_left)⟩
  let CB (j : Fin S.toThickened.genus) : SmoothCap4D (S.toThickened.basisB j) :=
    ⟨DB j,hregB j,(hB_disj j).mono_right
      ((S.toThickened.basisB_subset j).trans subset_union_left)⟩
  let Z := R ∪ (interior N)ᶜ
  let V := interior N ∩ Rᶜ
  have hVtor : ∀ j, S.torusMap j '' modelPuncturedTorus4D ⊆ V := by
    intro j x hx
    have hxS : x ∈ S.toThickened.thickening := by
      rw [S.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
    have hxR : x ∉ R := by
      intro hxR
      have hx' : x ∈ range b'.map := by rw [← hS_R]; exact ⟨hxS,hxR⟩
      exact Set.disjoint_left.mp (torusMap_disjoint_bdy S j) hx hx'
    exact ⟨hS_int ⟨hxS,fun h => hxR (hR_bdy h)⟩,hxR⟩
  have hSZ : Disjoint (S.toThickened.thickening \ range b'.map) Z := by
    rw [Set.disjoint_left]
    intro x hx hZ
    have hxR : x ∉ R := fun h => hx.2 (hS_R ▸ (show x ∈ S.toThickened.thickening ∩ R from ⟨hx.1,h⟩))
    rcases hZ with hR | hN
    · exact hxR hR
    · exact hN (hS_int ⟨hx.1,fun h => hxR (hR_bdy h)⟩)
  have hopenAvoid {d : Type} (D : d → M) (U : Set d)
      (hd : Disjoint (D '' U) (S.toThickened.thickening ∪ R))
      (hdi : range D \ range b.map ⊆ interior N) : Disjoint (D '' U) Z := by
    rw [Set.disjoint_left]
    intro x hx hz
    have hxR : x ∉ R := fun h => Set.disjoint_left.mp hd hx (Or.inr h)
    rcases hz with hR | hN
    · exact hxR hR
    · exact hN (hdi ⟨image_subset_range _ _ hx, fun h => hxR (hR_bdy h)⟩)
  have hVZ : Disjoint V Z := by
    rw [Set.disjoint_left]
    rintro x ⟨hxN,hxR⟩ (hR|hN)
    · exact hxR hR
    · exact hN hxN
  have hVN : V ⊆ N := inter_subset_left.trans interior_subset
  obtain ⟨C,_,_,_,hCN,hCZ⟩ :=
    symmetricContractSurfaceStage_controlledAvoidance S CA CB
      (fun j => (hA_disj j).mono_right subset_union_left)
      (fun j => (hB_disj j).mono_right subset_union_left)
      (isOpen_interior.inter hRK.isOpen_compl) hVN (hNdisj.mono_left hVN) hVZ hVtor
      hS hA_N hB_N hSZ
      (fun j => hopenAvoid (DA j).framing _ (hA_disj j) (hA_int j))
      (fun j => hopenAvoid (DB j).framing _ (hB_disj j) (hB_int j))
  exact ⟨C,hCN,hCZ.mono_right subset_union_left,fun x hx =>
    by_contra fun h => Set.disjoint_left.mp hCZ hx (Or.inr h)⟩

/-- The upper stages can be contracted to framed regular immersed caps,
without changing the bottom body and avoiding its thickening on open
base fibers. This is the actual cap contraction, not the stronger cap
separation needed by later tower construction. -/
theorem SmoothModelHeight2Grope4D.contract_upperStages_controlled
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {N : Set M}
    (hGN : G.toEmbeddedCappedGrope4D.carrier ⊆ N)
    (hGint : G.toEmbeddedCappedGrope4D.carrier \ range b.map ⊆ interior N)
    (hNK : Disjoint N K) :
    ∃ (CA : ∀ j : Fin G.stage1.toThickened.genus, SmoothCap4D (G.stage1.toThickened.basisA j))
      (CB : ∀ j : Fin G.stage1.toThickened.genus, SmoothCap4D (G.stage1.toThickened.basisB j)),
      (∀ j, range (CA j).disc.framing ⊆ N) ∧
      (∀ j, range (CB j).disc.framing ⊆ N) ∧
      (∀ j, Disjoint ((CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.stage1.toThickened.thickening) ∧
      (∀ j, Disjoint ((CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        G.stage1.toThickened.thickening) ∧
      (∀ j, (CA j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior N) ∧
      (∀ j, (CB j).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior N) := by
  let R := G.stage1.toThickened.thickening
  let body := G.toEmbeddedCappedGrope4D.bodyCarrier
  have hBodyA (j : Fin G.stage1.toThickened.genus) :
      (G.stage2A j).toThickened.thickening ∪ R ⊆ body := by
    intro x hx
    rcases hx with h | h
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j,h⟩))
    · exact Or.inl (Or.inl h)
  have hBodyB (j : Fin G.stage1.toThickened.genus) :
      (G.stage2B j).toThickened.thickening ∪ R ⊆ body := by
    intro x hx
    rcases hx with h | h
    · exact Or.inr (mem_iUnion.mpr ⟨j,h⟩)
    · exact Or.inl (Or.inl h)
  let L := G.toEmbeddedCappedGrope4D.carrier
  have hBodyL : body ⊆ L := G.toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
  have hSA (j : Fin G.stage1.toThickened.genus) : (G.stage2A j).toThickened.thickening ⊆ L :=
    subset_union_left.trans ((hBodyA j).trans hBodyL)
  have hSB (j : Fin G.stage1.toThickened.genus) : (G.stage2B j).toThickened.thickening ⊆ L :=
    subset_union_left.trans ((hBodyB j).trans hBodyL)
  have hAA (j : Fin G.stage1.toThickened.genus) (l : Fin (G.stage2A j).toThickened.genus) :
      range (G.capAA j l).framing ⊆ L := fun x hx =>
    Or.inl (Or.inr (mem_iUnion.mpr ⟨j,Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hx⟩))⟩))
  have hAB (j : Fin G.stage1.toThickened.genus) (l : Fin (G.stage2A j).toThickened.genus) :
      range (G.capAB j l).framing ⊆ L := fun x hx =>
    Or.inl (Or.inr (mem_iUnion.mpr ⟨j,Or.inr (mem_iUnion.mpr ⟨l,hx⟩)⟩))
  have hBA (j : Fin G.stage1.toThickened.genus) (l : Fin (G.stage2B j).toThickened.genus) :
      range (G.capBA j l).framing ⊆ L := fun x hx =>
    Or.inr (mem_iUnion.mpr ⟨j,Or.inl (Or.inr (mem_iUnion.mpr ⟨l,hx⟩))⟩)
  have hBB (j : Fin G.stage1.toThickened.genus) (l : Fin (G.stage2B j).toThickened.genus) :
      range (G.capBB j l).framing ⊆ L := fun x hx =>
    Or.inr (mem_iUnion.mpr ⟨j,Or.inr (mem_iUnion.mpr ⟨l,hx⟩)⟩)
  have hAi j := contractUpperBranch (b := b) (G.stage2A j) (G.capAA j) (G.capAB j)
    (G.cap_bij_fderiv.1 j) (G.cap_bij_fderiv.2.1 j)
    G.stage1.toThickened.isCompact_thickening.isClosed hNK G.stage1.toThickened.bdry_subset
    (G.stage2A_inter_stage1 j)
    ((hSA j).trans hGN) ((sdiff_subset_sdiff_left (hSA j)).trans hGint)
    (fun l => (hAA j l).trans hGN) (fun l => (hAB j l).trans hGN)
    (fun l => (sdiff_subset_sdiff_left (hAA j l)).trans hGint)
    (fun l => (sdiff_subset_sdiff_left (hAB j l)).trans hGint)
    (fun l => (G.cap_open_disjoint_body.1 j l).mono_right (hBodyA j))
    (fun l => (G.cap_open_disjoint_body.2.1 j l).mono_right (hBodyA j))
  have hBi j := contractUpperBranch (b := b) (G.stage2B j) (G.capBA j) (G.capBB j)
    (G.cap_bij_fderiv.2.2.1 j) (G.cap_bij_fderiv.2.2.2 j)
    G.stage1.toThickened.isCompact_thickening.isClosed hNK G.stage1.toThickened.bdry_subset
    (G.stage2B_inter_stage1 j)
    ((hSB j).trans hGN) ((sdiff_subset_sdiff_left (hSB j)).trans hGint)
    (fun l => (hBA j l).trans hGN) (fun l => (hBB j l).trans hGN)
    (fun l => (sdiff_subset_sdiff_left (hBA j l)).trans hGint)
    (fun l => (sdiff_subset_sdiff_left (hBB j l)).trans hGint)
    (fun l => (G.cap_open_disjoint_body.2.2.1 j l).mono_right (hBodyB j))
    (fun l => (G.cap_open_disjoint_body.2.2.2 j l).mono_right (hBodyB j))
  choose CA hCA hCA_disj hCAint using hAi
  choose CB hCB hCB_disj hCBint using hBi
  exact ⟨CA,CB,hCA,hCB,hCA_disj,hCB_disj,hCAint,hCBint⟩

/-- Sequentially contract both surface stages to a regular smooth framed
immersion with the original full attaching region, preserving control
and the bottom-stage parametrization on a radial collar. -/
theorem SmoothModelHeight2Grope4D.contract_to_smooth_cap_controlled
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {N : Set M}
    (hGN : G.toEmbeddedCappedGrope4D.carrier ⊆ N)
    (hGint : G.toEmbeddedCappedGrope4D.carrier \ range b.map ⊆ interior N)
    (hNK : Disjoint N K) :
    ∃ (C : SmoothCap4D b) (r_col : ℝ), r_col < 1 ∧
      (∀ p : StandardHandle, r_col ≤ ‖(p.1 : Euc2)‖ →
        C.disc.framing p = G.stage1.baseMap (handleToEuc4 p)) ∧
      range C.disc.framing ⊆ N ∧
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ interior N := by
  obtain ⟨CA,CB,hCA,hCB,hCAd,hCBd,hCAi,hCBi⟩ := G.contract_upperStages_controlled hGN hGint hNK
  have hS : G.stage1.toThickened.thickening ⊆ G.toEmbeddedCappedGrope4D.carrier := by
    intro x hx
    exact Or.inl (Or.inl hx)
  have htor : ∀ j, G.stage1.torusMap j '' modelPuncturedTorus4D ⊆ interior N := by
    intro j x hx
    have hxS : x ∈ G.stage1.toThickened.thickening := by
      rw [G.stage1.thickening_eq]
      exact Or.inr (mem_iUnion.mpr ⟨j,hx⟩)
    exact hGint ⟨hS hxS, fun h => Set.disjoint_left.mp (torusMap_disjoint_bdy G.stage1 j) hx h⟩
  obtain ⟨C,r_col,hr,hcol,hsub,hopen⟩ :=
    symmetricContractSurfaceStage_controlledAvoidance G.stage1 CA CB hCAd hCBd
      (V := interior N) (Z := (interior N)ᶜ) isOpen_interior interior_subset
      (hNK.mono_left interior_subset) disjoint_compl_right htor
      (hS.trans hGN) hCA hCB
      (disjoint_compl_right.mono_left ((sdiff_subset_sdiff_left hS).trans hGint))
      (fun j => disjoint_compl_right.mono_left (hCAi j))
      (fun j => disjoint_compl_right.mono_left (hCBi j))
  exact ⟨C,r_col,hr,hcol,hsub,fun x hx => by_contra fun h => Set.disjoint_left.mp hopen hx h⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.symmetricContractSurfaceStage_controlledAvoidance
#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.contract_upperStages_controlled

#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.contract_to_smooth_cap_controlled
