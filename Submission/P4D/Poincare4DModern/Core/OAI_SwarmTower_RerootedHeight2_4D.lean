import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_RerootedStage4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Retag the actual height-two grope at its rebuilt root. Only the
first-stage base is cut; all upper surfaces and cap maps are retained
literally (up to the finite root index cast). -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped ContDiff Manifold

section Rebase
variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}
    {b b' : FramedDiskBoundary M K}

set_option maxHeartbeats 0 in
theorem swarm_height2_rebase_root
    (G : SmoothModelHeight2Grope4D b) (S : SmoothModelSurfaceStage4D b')
    (hG : S.toThickened.genus = G.stage1.toThickened.genus)
    (hsub : S.toThickened.thickening ⊆ G.stage1.toThickened.thickening)
    (hA : ∀ j p, (S.toThickened.basisA (j.cast hG.symm)).map p = (G.stage1.toThickened.basisA j).map p)
    (hB : ∀ j p, (S.toThickened.basisB (j.cast hG.symm)).map p = (G.stage1.toThickened.basisB j).map p) :
    ∃ G' : SmoothModelHeight2Grope4D b',
      G'.stage1 = S ∧
      G'.toEmbeddedCappedGrope4D.bodyCarrier ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier ∧
      G'.toEmbeddedCappedGrope4D.bodyCarrier = S.toThickened.thickening ∪
        (⋃ j, (G.stage2A j).toThickened.thickening) ∪ (⋃ j, (G.stage2B j).toThickened.thickening) ∧
      ∃ e : Height2CapIndex G' ≃ Height2CapIndex G,
        (∀ i, height2CapBoundary G' i = height2CapBoundary G (e i)) ∧
        (∀ i, (height2CapDisc G' i).extMap = (height2CapDisc G (e i)).extMap) ∧
        (∀ i closed, swarmCapSector G' i closed = swarmCapSector G (e i) closed) := by
  classical
  let I : Fin S.toThickened.genus ≃ Fin G.stage1.toThickened.genus := finCongr hG
  have hA' (j : Fin S.toThickened.genus) (p : attachingRegion) :
      (G.stage1.toThickened.basisA (I j)).map p = (S.toThickened.basisA j).map p := by
    have h := (hA (I j) p).symm
    rwa [show (I j).cast hG.symm = j from Fin.ext rfl] at h
  have hB' (j : Fin S.toThickened.genus) (p : attachingRegion) :
      (G.stage1.toThickened.basisB (I j)).map p = (S.toThickened.basisB j).map p := by
    have h := (hB (I j) p).symm
    rwa [show (I j).cast hG.symm = j from Fin.ext rfl] at h
  let A (j : Fin S.toThickened.genus) := (G.stage2A (I j)).retagBoundary (hA' j)
  let B (j : Fin S.toThickened.genus) := (G.stage2B (I j)).retagBoundary (hB' j)
  have hIntA (j : Fin S.toThickened.genus) :
      (A j).toThickened.thickening ∩ S.toThickened.thickening = range (S.toThickened.basisA j).map := by
    ext x
    constructor
    · rintro ⟨h1,h2⟩
      have hm : x ∈ range (G.stage1.toThickened.basisA (I j)).map :=
        G.stage2A_inter_stage1 (I j) ▸ ⟨h1,hsub h2⟩
      obtain ⟨p,hp⟩ := hm
      exact ⟨p,(hA' j p).symm.trans hp⟩
    · intro hx
      exact ⟨(A j).toThickened.bdry_subset hx,S.toThickened.basisA_subset j hx⟩
  have hIntB (j : Fin S.toThickened.genus) :
      (B j).toThickened.thickening ∩ S.toThickened.thickening = range (S.toThickened.basisB j).map := by
    ext x
    constructor
    · rintro ⟨h1,h2⟩
      have hm : x ∈ range (G.stage1.toThickened.basisB (I j)).map :=
        G.stage2B_inter_stage1 (I j) ▸ ⟨h1,hsub h2⟩
      obtain ⟨p,hp⟩ := hm
      exact ⟨p,(hB' j p).symm.trans hp⟩
    · intro hx
      exact ⟨(B j).toThickened.bdry_subset hx,S.toThickened.basisB_subset j hx⟩
  have hPair : Pairwise fun (i j : Fin S.toThickened.genus ⊕ Fin S.toThickened.genus) =>
      Disjoint (i.elim (fun j => (A j).toThickened.thickening) (fun j => (B j).toThickened.thickening))
        (j.elim (fun j => (A j).toThickened.thickening) (fun j => (B j).toThickened.thickening)) := by
    intro i j hij
    have hn : (I.sumCongr I) i ≠ (I.sumCongr I) j := (I.sumCongr I).injective.ne hij
    cases i <;> cases j <;> exact G.stage2_pw_disjoint hn
  let Body := S.toThickened.thickening ∪
      (⋃ j, (A j).toThickened.thickening) ∪ (⋃ j, (B j).toThickened.thickening)
  have hBody : Body ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier := by
    intro x hx
    rcases hx with (h | h) | h
    · exact Or.inl (Or.inl (hsub h))
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨I j,hj⟩))
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨I j,hj⟩)
  let G' : SmoothModelHeight2Grope4D b' :=
    { stage1 := S
      stage2A := A
      stage2B := B
      stage2A_inter_stage1 := hIntA
      stage2B_inter_stage1 := hIntB
      stage2_pw_disjoint := hPair
      capAA := fun j l => G.capAA (I j) l
      capAB := fun j l => G.capAB (I j) l
      capBA := fun j l => G.capBA (I j) l
      capBB := fun j l => G.capBB (I j) l
      cap_open_disjoint_body :=
        ⟨fun j l => (G.cap_open_disjoint_body.1 (I j) l).mono_right hBody,
          fun j l => (G.cap_open_disjoint_body.2.1 (I j) l).mono_right hBody,
          fun j l => (G.cap_open_disjoint_body.2.2.1 (I j) l).mono_right hBody,
          fun j l => (G.cap_open_disjoint_body.2.2.2 (I j) l).mono_right hBody⟩
      cap_bij_fderiv :=
        ⟨fun j => G.cap_bij_fderiv.1 (I j),
          fun j => G.cap_bij_fderiv.2.1 (I j),
          fun j => G.cap_bij_fderiv.2.2.1 (I j),
          fun j => G.cap_bij_fderiv.2.2.2 (I j)⟩
      cap_dp_open :=
        ⟨fun j => G.cap_dp_open.1 (I j),
          fun j => G.cap_dp_open.2.1 (I j),
          fun j => G.cap_dp_open.2.2.1 (I j),
          fun j => G.cap_dp_open.2.2.2 (I j)⟩
      cap_finite_dp :=
        ⟨fun j => G.cap_finite_dp.1 (I j),
          fun j => G.cap_finite_dp.2.1 (I j),
          fun j => G.cap_finite_dp.2.2.1 (I j),
          fun j => G.cap_finite_dp.2.2.2 (I j)⟩ }
  let iEquiv := I.sumCongr I
  let e : Height2CapIndex G' ≃ Height2CapIndex G :=
    Equiv.sigmaCongr iEquiv (fun i => by cases i <;> exact Equiv.refl _)
  have hUA : (⋃ j, (A j).toThickened.thickening) = ⋃ j, (G.stage2A j).toThickened.thickening := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩; exact ⟨I j,hj⟩
    · rintro ⟨j,hj⟩; refine ⟨I.symm j,?_⟩
      change x ∈ (G.stage2A (I (I.symm j))).toThickened.thickening
      rwa [I.apply_symm_apply]
  have hUB : (⋃ j, (B j).toThickened.thickening) = ⋃ j, (G.stage2B j).toThickened.thickening := by
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨j,hj⟩; exact ⟨I j,hj⟩
    · rintro ⟨j,hj⟩; refine ⟨I.symm j,?_⟩
      change x ∈ (G.stage2B (I (I.symm j))).toThickened.thickening
      rwa [I.apply_symm_apply]
  refine ⟨G',rfl,hBody,?_,e,?_,?_,?_⟩
  · change Body = _
    dsimp [Body]; rw [hUA,hUB]
  · rintro ⟨i,l⟩
    cases i <;> cases l <;> rfl
  · rintro ⟨i,l⟩
    cases i <;> cases l <;> rfl

  · rintro ⟨i,l⟩ closed
    cases i <;> cases l <;> rfl

end Rebase
#print axioms swarm_height2_rebase_root
end Poincare4DModern.Core
