import R34R2Sanity

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped ContinuousMap
namespace Poincare4D.Thm51Rows34.R2.IndependentReview
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex)
open PlacementContractR3

/-- Reconstruct the record equality, independently of the author's sanity adapter. -/
theorem pinned_spines {T : LevelTree} {m : ℕ} (D : Spines T m)
    (pin : ∀ d v, D.block d v = BlockSpineInstances.blockSpine (T.sign d.val v)) :
    D = SpinesR3Assembly.finiteSpines T m := by
  have hb : D.block = (SpinesR3Assembly.finiteSpines T m).block :=
    funext fun d => funext fun v => pin d v
  have he : D.edge = (SpinesR3Assembly.finiteSpines T m).edge := by
    funext d a
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (D.edge_eq d a z).trans
      ((SpinesR3Assembly.finiteSpines T m).edge_eq d a z).symm
  cases D
  cases hf : SpinesR3Assembly.finiteSpines T m
  simp_all

theorem prefix_adapter (hr : row3OutputTarget) {T : LevelTree} {m : ℕ}
    (hm : 2 ≤ m) (G : GeometricTower T m) (pin : BlockPin G) :
    Nonempty (Row3Output (restrictSpines hm G.spines)) := by
  have hp : restrictSpines hm G.spines = SpinesR3Assembly.finiteSpines T 2 :=
    pinned_spines _ (fun d v => pin ⟨d.val,by omega⟩ v)
  rw [hp]
  exact hr T (fun d hd v => G.nonterminal ⟨d,by omega⟩ v)

/-- The exact revised 4.2 input and its existential output both admit the row-3 adapter. -/
theorem theorem42_composition (hr : row3OutputTarget) (h42 : theorem42Target)
    (Q : LevelTree) (G : GeometricTower Q 3) (pin : BlockPin G) :
    ∃ (T : LevelTree) (G' : GeometricTower T 3) (I : InternalTower Q 3 T 3),
      BlockPin G' ∧ BasedImageContainment I G.spines ∧
      Nonempty (Row3Output (restrictSpines (by omega : 2 ≤ 3) G.spines)) ∧
      Nonempty (Row3Output (restrictSpines (by omega : 2 ≤ 3) G'.spines)) := by
  obtain ⟨T,G',I,pin',_,_,_,hb⟩ := h42 Q G pin
  exact ⟨T,G',I,pin',hb,prefix_adapter hr (by omega) G pin,
    prefix_adapter hr (by omega) G' pin'⟩

/-- A genuinely kinked input to the visible row-3 targets; neither indexing set is empty. -/
theorem row3_input_inhabited : ∃ T : LevelTree,
    LowNonterminal T 2 ∧ Nonempty (Vertex T 1) ∧ Nonempty (PortIndex T 1) :=
  ⟨linearTree,linearTree_lowNonterminal 2,⟨(0 : Fin 1)⟩,
    ⟨⟨(0 : Fin 1),(0 : Fin 1)⟩⟩⟩

theorem honest_single : Nonempty (TransverseSingle firstPlaneImmersion secondPlaneImmersion) :=
  ⟨coordinatePlaneSingle⟩

theorem wrong_incidence_rejected :
    ¬ TransverseAt firstPlaneImmersion secondPlaneImmersion 1 0 := by
  intro h
  have hi := congrArg Prod.fst h.incidence
  change (1 : ℂ) = 0 at hi
  norm_num at hi

/-- Incidence alone cannot pass the determinant condition: coincident planes fail. -/
theorem coincident_planes_rejected :
    ¬ TransverseAt firstPlaneImmersion firstPlaneImmersion 0 0 := by
  intro h
  let L := (intersectionDerivative firstPlaneImmersion firstPlaneImmersion 0 0).toLinearMap
  have hz : L ((1 : ℂ),(-1 : ℂ)) = 0 := by
    dsimp [L, intersectionDerivative]
    change ((fderiv ℝ (ContinuousLinearMap.inl ℝ Plane Plane) 0).coprod
      (fderiv ℝ (ContinuousLinearMap.inl ℝ Plane Plane) 0)) (1,-1) = 0
    rw [(ContinuousLinearMap.inl ℝ Plane Plane).hasFDerivAt.fderiv]
    simp
  have hk : LinearMap.ker L ≠ ⊥ := by
    intro he
    have hm : ((1 : ℂ),(-1 : ℂ)) ∈ LinearMap.ker L := hz
    rw [he] at hm
    have hp : ((1 : ℂ),(-1 : ℂ)) = 0 := hm
    have hi := congrArg Prod.fst hp
    norm_num at hi
  exact h.determinant_ne (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hk)

theorem wrong_sign_rejected :
    intersectionSign firstPlaneImmersion secondPlaneImmersion 0 0 ≠ -1 := by
  rw [coordinatePlaneSign]
  norm_num

/-- The actual path-labelled group-ring example has a nonzero positive coefficient. -/
theorem honest_pairing_nonzero : Sanity.coordinatePlanePairingExample ≠ 0 := by
  simp [Sanity.coordinatePlanePairingExample, groupRingPairing,
    coordinatePlaneIntersections, coordinatePlaneSign]

end Poincare4D.Thm51Rows34.R2.IndependentReview
