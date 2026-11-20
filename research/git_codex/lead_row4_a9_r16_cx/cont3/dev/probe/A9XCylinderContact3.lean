import A9XActualCore3

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Metric Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 PlacementContractR3
open FiniteBranchingPlumbingTower (LevelTree PortIndex childCount)
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (adjacent_block_equal_iff)

abbrev coreCylinderDomain (Q : LevelTree) (a : PortIndex Q 1) :=
  sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount Q 1 a)) × unitInterval

private theorem connecting_read_edge (Q : LevelTree) (a : PortIndex Q 1)
    (p : coreCylinderDomain Q a) :
    connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a p =
      BlockSpineConstruction.cylinderProductCandidate (Q.sign 1 a.1)
        ((SpinesR3Assembly.finiteSpines Q 2).edge (1 : Fin 2) a p.1,p.2) := rfl

theorem extendedCoreCylinderStage_unique (Q : LevelTree) (a : PortIndex Q 1)
    {p q : coreCylinderDomain Q a} (hp : 0 < p.2.val)
    (he : extendedCoreCylinderStage Q a p = extendedCoreCylinderStage Q a q) : p = q := by
  change blockIn Q 2 1 one_le_two a.1 (connecting _ (1 : Fin 2) a p) =
    blockIn Q 2 1 one_le_two a.1 (connecting _ (1 : Fin 2) a q) at he
  have hc := SmoothStageLead.blockIn_injective Q 2 1 one_le_two a.1 he
  rw [connecting_read_edge,connecting_read_edge] at hc
  have ht := congrArg (BlockSpineConstruction.height (Q.sign 1 a.1)) hc
  rw [BlockSpineConstruction.height_product,BlockSpineConstruction.height_product] at ht
  rcases p with ⟨z,t⟩
  rcases q with ⟨w,u⟩
  have htu : t = u := Subtype.ext ht
  subst u
  let ep := (SpinesR3Assembly.finiteSpines Q 2).edge (1 : Fin 2) a z
  let eq := (SpinesR3Assembly.finiteSpines Q 2).edge (1 : Fin 2) a w
  have hg := BlockSpineConstruction.run_injective_positive (Q.sign 1 a.1) t hp
    ep.val eq.val ep.property eq.property hc
  have he₁ : ep.val = generatorCircle Q 1 a z := (SpinesR3Assembly.finiteSpines Q 2).edge_eq _ _ _
  have he₂ : eq.val = generatorCircle Q 1 a w := (SpinesR3Assembly.finiteSpines Q 2).edge_eq _ _ _
  rw [he₁,he₂] at hg
  have hj := (CoreFramedTubeBridge.isClosedEmbedding_explicitAttachMap (Q.sign 1 a.1)
    (fun k => childCount Q 1 ⟨a.1,k⟩) a.2).injective hg
  have hz : z = w := congrArg (fun x : FiniteKinkPorts.OuterTorus (childCount Q 1 a) => x.1) hj
  exact Prod.ext hz rfl

theorem connecting_off_blockBoundary (Q : LevelTree) (a : PortIndex Q 1)
    (p : coreCylinderDomain Q a) (ht : p.2.val < 1) :
    connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a p ∉
      FiniteKinkBoundary.boundarySet (Q.sign 1 a.1) := by
  let s := Q.sign 1 a.1
  let c := childCount Q 1 a
  let m : FiniteKinkPorts.OuterTorus c := (p.1,GlobalPlumbingCore.normalZero)
  let x := CoreFramedTubeBridge.explicitAttachMap s (fun _ => c) a.2 m
  have hb : x ∈ FiniteKinkBoundary.boundarySet s :=
    CoreFramedTubeBridge.explicitAttachMap_mem_boundary s (fun _ => c) a.2 m
  have hn (b : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 a.1)) : x ≠ FiniteKinkPlumbing.outerMark s b :=
    ThreeStageMeridian.explicitAttach_ne_outerMark s c a.2 m b
  have htrack : connecting (carriedSpines Q 2) (1 : Fin 2) a p =
      FiniteKinkRetraction.homotopyFun s (unitInterval.symm p.2,x) :=
    connecting_track Q 2 (1 : Fin 2) a p.1 p.2
  rw [← r2_spines_eq,htrack]
  have h₀ : (0 : ℝ) < (unitInterval.symm p.2).val := by
    change 0 < 1 - p.2.val
    linarith
  exact (ThreeStageMeridian.track_props s x hb hn (unitInterval.symm p.2)).2 h₀

theorem extendedCoreCylinderStage_off_disk (Q : LevelTree) (a : PortIndex Q 1)
    (p : coreCylinderDomain Q a) (ht : p.2.val < 1) :
    extendedCoreCylinderStage Q a p ∉ range (extendedCoreDiskStage Q a) := by
  rintro ⟨z,hz⟩
  let w := (Q.children 1).symm a
  let q := FiniteKinkCore.coreDisk (Q.sign 2 w) z
  let x := connecting (SpinesR3Assembly.finiteSpines Q 2) (1 : Fin 2) a p
  have hx : nodeBlock Q 1 a.1 x = nodeBlock Q 2 w q := congrArg Subtype.val hz.symm
  have hbad : x ∈ FiniteKinkBoundary.boundarySet (Q.sign 1 a.1) := by
    have he : Q.children 1 w = a := (Q.children 1).apply_symm_apply a
    have hseam : ∀ x' : Block (Q.sign 1 (Q.children 1 w).1),
        nodeBlock Q 1 (Q.children 1 w).1 x' = nodeBlock Q 2 w q →
        x' ∈ FiniteKinkBoundary.boundarySet (Q.sign 1 (Q.children 1 w).1) := by
      intro x' hx'
      obtain ⟨m,hm,_⟩ := (adjacent_block_equal_iff Q 1 w x' q).mp hx'
      rw [hm]
      exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary (Q.sign 1 (Q.children 1 w).1)
        (fun _ => Q.kinkCount 2 w) (Q.children 1 w).2 m
    rw [he] at hseam
    exact hseam x hx
  exact connecting_off_blockBoundary Q a p ht hbad

/-- Compactness turns a neighborhood of a strictly intermediate cylinder
parameter into a neighborhood in the exact extended-core image. -/
theorem extendedCore_window (Q : LevelTree) (a : PortIndex Q 1)
    {p : coreCylinderDomain Q a} (hp₀ : 0 < p.2.val) (hp₁ : p.2.val < 1)
    {U : Set (coreCylinderDomain Q a)} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ V : Set (Stage Q 2), IsOpen V ∧ extendedCoreCylinderStage Q a p ∈ V ∧
      ∀ y ∈ extendedCoreSet Q a, y ∈ V → ∃ q ∈ U, extendedCoreCylinderStage Q a q = y := by
  let bad := range (extendedCoreDiskStage Q a) ∪ extendedCoreCylinderStage Q a '' Uᶜ
  have hc : IsClosed bad :=
    ((isCompact_range (extendedCoreDiskStage Q a).continuous).union
      (hU.isClosed_compl.isCompact.image (extendedCoreCylinderStage Q a).continuous)).isClosed
  refine ⟨badᶜ,hc.isOpen_compl,?_,?_⟩
  · rintro (hd | ⟨q,hq,he⟩)
    · exact extendedCoreCylinderStage_off_disk Q a p hp₁ hd
    · exact hq ((extendedCoreCylinderStage_unique Q a hp₀ he.symm) ▸ hpU)
  · intro y hy hv
    rw [extendedCoreCarrier_eq] at hy
    obtain ⟨h | ⟨q,hq⟩,_⟩ := hy
    · exact (hv (Or.inl h)).elim
    · by_cases hqU : q ∈ U
      · exact ⟨q,hqU,hq⟩
      · exact (hv (Or.inr ⟨q,hqU,hq⟩)).elim

end Poincare4D.A9X
