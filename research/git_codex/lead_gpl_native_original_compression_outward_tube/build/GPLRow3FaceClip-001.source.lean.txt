import GPLOriginalInwardTorusStrip

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.Thm51Rows34
open Set Metric Topology
open R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex)
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageMeridian (faceRadius)
open CassonDesignRealization.ArbitraryTree (nodeBlock isClosedEmbedding_nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (Index BlockSum Edge Generated
  blockPoint evaluation evaluation_eq_iff_generated)

private theorem resident_mono {A B : Type*} [TopologicalSpace B] {f : A → B}
    {x : B} (C : Set B) (hC : IsClosed C) (hx : x ∉ C) (hcover : Cᶜ ⊆ range f) :
    x ∈ interior (range f) :=
  mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hC.isOpen_compl.mem_nhds hx) hcover)

theorem row3LocalPatch_resident {n : ℕ} (s : Fin n → Bool) (k : Fin n)
    (p : GlobalSelfPlumbing.LocalPatch (s k))
    (hoff : FiniteKinkPlumbing.localInclusion s k p ∉ range (FiniteKinkPlumbing.outsideInclusion s)) :
    FiniteKinkPlumbing.localInclusion s k p ∈ interior (range (FiniteKinkPlumbing.localInclusion s k)) := by
  let C := range (FiniteKinkPlumbing.outsideInclusion s) ∪
    ⋃ j : Fin n, ⋃ _ : j ≠ k, range (FiniteKinkPlumbing.localInclusion s j)
  have hC : IsClosed C := (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion s).isClosed_range.union
    (isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ =>
      (FiniteKinkPlumbing.isClosedEmbedding_localInclusion s j).isClosed_range)
  refine resident_mono (f := FiniteKinkPlumbing.localInclusion s k) C hC ?_ ?_
  · rintro (h | h)
    · exact hoff h
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      obtain ⟨hn,q,hq⟩ := mem_iUnion.mp hj
      exact hn (congrArg Sigma.fst ((FiniteKinkPlumbing.isClosedEmbedding_localsInclusion s).injective hq))
  · intro x hx
    induction x using Quot.ind with
    | mk x =>
      rcases x with ⟨j,p⟩ | p
      · by_cases hj : j = k
        · subst j
          exact ⟨p,rfl⟩
        · exact (hx (Or.inr (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,p,rfl⟩⟩))).elim
      · exact (hx (Or.inl ⟨p,rfl⟩)).elim

def row3FaceBand (negative : Bool) : Set (GlobalSelfPlumbing.LocalPatch negative) :=
  let f := KinkyPlumbing.closedRealization negative (by norm_num : normalRadius ≤ portRadius)
  {p | 0 < ‖(f p).1‖ ∧ normalRadius < ‖(f p).2‖ ∧ ‖(f p).2‖ < portRadius}

theorem row3FaceBand_open (negative : Bool) : IsOpen (row3FaceBand negative) := by
  let e := KinkyPlumbing.closedPlumbingHomeomorph negative (by norm_num : normalRadius ≤ portRadius)
  have h : Continuous (KinkyPlumbing.closedRealization negative
      (by norm_num : normalRadius ≤ portRadius)) := continuous_subtype_val.comp e.continuous
  exact (isOpen_lt continuous_const (continuous_fst.comp h).norm).inter
    ((isOpen_lt continuous_const (continuous_snd.comp h).norm).inter
      (isOpen_lt (continuous_snd.comp h).norm continuous_const))

theorem row3Rim_in_faceBand (negative : Bool) (u w : S1) :
    torusPatch negative (u,w) ∈ row3FaceBand negative := by
  unfold row3FaceBand
  simp only [mem_ofPred_eq, torusPatch_realization]
  change 0 < ‖normalRadius • (u : ℂ)‖ ∧
    normalRadius < ‖faceRadius • (w : ℂ)‖ ∧ ‖faceRadius • (w : ℂ)‖ < portRadius
  rw [norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp u.property,
    mem_sphere_zero_iff_norm.mp w.property, mul_one, mul_one]
  norm_num [normalRadius, portRadius, faceRadius, BoundaryPeriodicLocal.gap]

theorem row3FaceBand_in_strip (Q : LevelTree) (a : PortIndex Q 1)
    (p : GlobalSelfPlumbing.LocalPatch (Q.sign 1 a.1 a.2))
    (hp : p ∈ row3FaceBand (Q.sign 1 a.1 a.2)) :
    blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion (Q.sign 1 a.1) a.2 p) ∈
      range (Subtype.val ∘ row3InwardStripMap Q a) := by
  let e := KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 1 a.1 a.2)
    (by norm_num : normalRadius ≤ portRadius)
  let v := (e p).val
  change 0 < ‖v.1‖ ∧ normalRadius < ‖v.2‖ ∧ ‖v.2‖ < portRadius at hp
  have h₁ : ‖v.1‖ ≤ normalRadius := by
    rcases (e p).property with h | h
    · exact (not_le_of_gt hp.2.1 h.2).elim
    · exact h.1
  let z : row3InwardStrip := ⟨(normalRadius⁻¹ • v.1,faceRadius⁻¹ • v.2), by
    refine ⟨?_,?_,?_,?_⟩
    · change ‖normalRadius⁻¹ • v.1‖ ≤ 1
      rw [norm_smul]
      norm_num [normalRadius] at *
      linarith
    · change ‖faceRadius⁻¹ • v.2‖ ≤ 4/3
      rw [norm_smul]
      norm_num [faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius] at *
      linarith [hp.2.2]
    · exact smul_ne_zero (by norm_num [normalRadius]) (norm_ne_zero_iff.mp hp.1.ne')
    · exact smul_ne_zero (by norm_num [faceRadius, BoundaryPeriodicLocal.gap, normalRadius,
        portRadius]) (norm_ne_zero_iff.mp ((by norm_num [normalRadius] : 0 < normalRadius).trans hp.2.1).ne')⟩
  refine ⟨z,?_⟩
  change blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion _ _ _) = _
  apply congrArg (fun y => blockIn Q 2 1 one_le_two a.1 (FiniteKinkPlumbing.localInclusion _ a.2 y))
  apply e.injective
  change e (e.symm ⟨(normalRadius • z.val.1,faceRadius • z.val.2),_⟩) = e p
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change (normalRadius • (normalRadius⁻¹ • v.1),faceRadius • (faceRadius⁻¹ • v.2)) = v
  rw [smul_smul, smul_smul, mul_inv_cancel₀ (by norm_num [normalRadius] : normalRadius ≠ 0),
    mul_inv_cancel₀ (by norm_num [faceRadius, BoundaryPeriodicLocal.gap, normalRadius, portRadius] :
      faceRadius ≠ 0), one_smul, one_smul]

end Poincare4D.Thm51Rows34
