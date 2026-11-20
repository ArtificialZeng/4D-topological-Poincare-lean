import B4AStatements
import Row3LowNonterminal
import Mathlib.Topology.Maps.Proper.Basic

/-!
# LEAD-R16-AGY-B4B, module 2: stage interior, complement path-connectedness, closedness of moved cores

Proves:
* `not_mem_levelSet_three_of_not_mem_physicalBoundary`: off `physicalBoundary Q 2`, a point of `Stage Q 2`
  avoids `InfiniteCorrected.levelSet Q 3`;
* `mem_stageSet_of_not_mem_levelSet`: every point of `Handle Q \ levelSet Q (m+1)` lies in `stageSet Q m`,
  so `(levelSet Q 3)ᶜ` is an open subset of `Handle Q` contained in `stageSet Q 2`;
* `complement_pathConnected`: for `LowNonterminal Q 2`, `R2.Complement Q` is path-connected;
* `isClosed_movedUnion`: for any `M : MovedCores E`, `⋃ a, range (M.core a)` is closed in `R2.Complement Q`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex rootVertex_unique)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected
  (levelSet isClosed_levelSet antitone_levelSet block_not_mem_two_levels)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2 Poincare4D.Row4Design
open Poincare4D.ActualLowSpinePi1Proof Poincare4D.ActualLowSpinePi1Next

/-- The union of the moved cores inside `Complement Q`. -/
def movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) : Set (Complement Q) :=
  ⋃ a : PortIndex Q 1, range (M.core a)

/-- Points of `Handle Q` outside `levelSet Q (m+1)` lie in `stageSet Q m`. -/
theorem mem_stageSet_of_not_mem_levelSet (Q : LevelTree) :
    ∀ (m : ℕ) {y : Handle Q}, y ∉ levelSet Q (m + 1) → y ∈ stageSet Q m
  | 0, y, hy => by
    have h0 : y ∈ region Q 0 (rootVertex Q) := ⟨y, rfl⟩
    rw [region_layer_cover Q 0 (rootVertex Q)] at h0
    rcases h0 with ⟨p, rfl⟩ | h1
    · exact mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, p, rfl⟩⟩
    · exfalso
      obtain ⟨k, hk⟩ := mem_iUnion.mp h1
      exact hy (mem_iUnion.mpr ⟨(Q.children 0).symm ⟨rootVertex Q, k⟩, hk⟩)
  | m + 1, y, hy => by
    by_cases hm : y ∈ levelSet Q (m + 1)
    · obtain ⟨v, hv⟩ := mem_iUnion.mp hm
      rw [region_layer_cover Q (m + 1) v] at hv
      rcases hv with ⟨p, rfl⟩ | h2
      · exact mem_iUnion.mpr ⟨⟨m + 1, Nat.lt_succ_self _⟩, mem_iUnion.mpr ⟨v, p, rfl⟩⟩
      · exfalso
        obtain ⟨k, hk⟩ := mem_iUnion.mp h2
        exact hy (mem_iUnion.mpr ⟨(Q.children (m + 1)).symm ⟨v, k⟩, hk⟩)
    · exact stageSet_mono Q (Nat.le_succ m) (mem_stageSet_of_not_mem_levelSet Q m hm)

/-- Every point of `Stage Q 2` off `physicalBoundary Q 2` avoids `levelSet Q 3`. -/
theorem not_mem_levelSet_three_of_not_mem_physicalBoundary (Q : LevelTree) (x : Stage Q 2)
    (hx : x ∉ physicalBoundary Q 2) : x.val ∉ levelSet Q 3 := by
  intro h3
  apply hx
  refine ⟨?_, ?_⟩
  · obtain ⟨w, hw⟩ := mem_iUnion.mp h3
    obtain ⟨d, hd⟩ := mem_iUnion.mp x.property
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
    rcases d with ⟨_ | _ | _ | k, hk⟩
    · exact False.elim (block_not_mem_two_levels Q 0 v p
        (antitone_levelSet Q (by omega : 2 ≤ 3) (hp ▸ h3)))
    · exact False.elim (block_not_mem_two_levels Q 1 v p (hp ▸ h3))
    · have hvp : (Q.children 2 w).1 = v := by
        by_contra hne
        have h1 : x.val ∈ region Q 2 (Q.children 2 w).1 := region_nested Q 2 w hw
        have h2 : x.val ∈ region Q 2 v := ⟨_, hp⟩
        exact disjoint_left.mp (disjoint_regions Q 2 hne) h1 h2
      subst hvp
      have hmem : nodeBlock Q 2 (Q.children 2 w).1 p ∈ region Q 3 w := hp ▸ hw
      obtain ⟨a, ha⟩ := (node_overlap Q 2 w p).mp hmem
      have hbd : p ∈ FiniteKinkBoundary.boundarySet (Q.sign 2 (Q.children 2 w).1) := by
        rw [← ha]
        exact CoreFramedTubeBridge.explicitAttachMap_mem_boundary _ _ _ a
      exact mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨(Q.children 2 w).1, p, hbd, Subtype.ext hp⟩⟩
    · omega
  · intro hos
    obtain ⟨d, hd⟩ := mem_iUnion.mp hos
    obtain ⟨a, q, hq⟩ := mem_iUnion.mp hd
    let pt := CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val a.1)
      (fun k => childCount Q d.val ⟨a.1, k⟩) a.2 (fullParameter (childCount Q d.val a) q)
    have hval : nodeBlock Q d.val a.1 pt = x.val := congrArg Subtype.val hq
    rcases d with ⟨_ | _ | k, hk⟩
    · exact block_not_mem_two_levels Q 0 a.1 pt (antitone_levelSet Q (by omega : 2 ≤ 3) (hval ▸ h3))
    · exact block_not_mem_two_levels Q 1 a.1 pt (hval ▸ h3)
    · omega

theorem isOpen_compl_levelSet_three (Q : LevelTree) : IsOpen (levelSet Q 3)ᶜ :=
  (isClosed_levelSet Q 3).isOpen_compl

theorem compl_levelSet_three_subset_stageSet (Q : LevelTree) : (levelSet Q 3)ᶜ ⊆ stageSet Q 2 :=
  fun _ hy => mem_stageSet_of_not_mem_levelSet Q 2 hy

/-! ## Path-connectedness of blocks and `Complement Q` -/

private theorem block_pathConnected {n : ℕ} (sign : Fin n → Bool) :
    PathConnectedSpace (FiniteKinkPlumbing.Space sign) := by
  haveI : PathConnectedSpace (FiniteKinkCore.SourceDisk n) :=
    isPathConnected_iff_pathConnectedSpace.mp
      ((convex_closedBall (0 : Plane) (FiniteKinkPorts.outerRadius n)).isPathConnected
        ⟨0, mem_closedBall_self (FiniteKinkPorts.outerRadius_pos n).le⟩)
  have hcore_pc : IsPathConnected (FiniteKinkRetraction.coreSet sign) := by
    rw [← FiniteKinkRetraction.range_coreDisk]
    exact isPathConnected_range (FiniteKinkCore.coreDisk sign).continuous
  obtain ⟨c₀, hc₀⟩ := hcore_pc.nonempty
  refine ⟨⟨c₀⟩, fun x y => ?_⟩
  have to_c₀ : ∀ p : FiniteKinkPlumbing.Space sign, Joined p c₀ := fun p => by
    let γ : Path p (FiniteKinkRetraction.homotopyFun sign (1, p)) :=
      { toFun := fun t => FiniteKinkRetraction.homotopyFun sign (t, p)
        continuous_toFun := (FiniteKinkRetraction.continuous_homotopyFun sign).comp
          (continuous_id.prodMk continuous_const)
        source' := FiniteKinkRetraction.homotopyFun_zero sign p
        target' := rfl }
    exact (⟨γ⟩ : Joined p _).trans
      (hcore_pc.joinedIn _ (FiniteKinkRetraction.homotopyFun_one_mem_core sign p) _ hc₀).joined
  exact (to_c₀ x).trans (to_c₀ y).symm

private theorem coreCompl_isPathConnected {n : ℕ} (sign : Fin n → Bool) :
    IsPathConnected (ActualPositiveRayOpenProof.coreCompl sign) := by
  haveI : PathConnectedSpace (FiniteKinkPlumbing.Space sign) := block_pathConnected sign
  have hne : (ActualPositiveRayOpenProof.coreCompl sign).Nonempty := by
    refine ⟨FiniteKinkPlumbing.outsideInclusion sign (ThreeStageMeridian.meridianOutside n one), ?_⟩
    change _ ∉ range (FiniteKinkCore.coreDisk sign)
    rw [FiniteKinkRetraction.range_coreDisk, outside_core_iff]
    intro h0
    have hval : (ThreeStageMeridian.meridianOutside n one).2.val = ThreeStageMeridian.meridianRadius • (one : ℂ) := rfl
    rw [h0] at hval
    have hne1 : (one : ℂ) ≠ 0 := by change (1 : ℂ) ≠ 0; norm_num
    have hner : ThreeStageMeridian.meridianRadius ≠ 0 := by
      norm_num [ThreeStageMeridian.meridianRadius, GlobalSelfPlumbing.normalRadius]
    exact smul_ne_zero hner hne1 hval.symm
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨x₀, hx₀, fun y hy => ?_⟩
  have hx₀' : x₀ ∉ FiniteKinkRetraction.coreSet sign := by
    rw [← FiniteKinkRetraction.range_coreDisk]; exact hx₀
  have hy' : y ∉ FiniteKinkRetraction.coreSet sign := by
    rw [← FiniteKinkRetraction.range_coreDisk]; exact hy
  obtain ⟨p, hp, _⟩ := block_path_pushoff sign hx₀' hy' (PathConnectedSpace.somePath x₀ y)
  refine ⟨p, fun t => ?_⟩
  change p t ∉ range (FiniteKinkCore.coreDisk sign)
  rw [FiniteKinkRetraction.range_coreDisk]
  exact hp t

private theorem rootComplement_pathConnected (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    PathConnectedSpace (RootComplement Q) := by
  let _ : PathConnectedSpace (ActualPositiveRayOpenProof.coreCompl (rsign Q)) :=
    isPathConnected_iff_pathConnectedSpace.mp (coreCompl_isPathConnected (rsign Q))
  have hne : Nonempty (RootComplement Q) := by
    obtain ⟨x, hx⟩ := (row3LowSpinePi1Source Q hQ).1
    exact ⟨lowSpineRootInclusion Q ⟨x, hx⟩⟩
  refine ⟨hne, fun x y => ?_⟩
  obtain ⟨b₀, hb₀⟩ := (coreCompl_isPathConnected (rsign Q)).nonempty
  let base : RootComplement Q :=
    ⟨rootBlock Q b₀, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, b₀, rfl⟩⟩,
      not_rootCore_of Q hb₀⟩
  have rootMap_cont : Continuous (fun p : ActualPositiveRayOpenProof.coreCompl (rsign Q) =>
      (⟨rootBlock Q p.val, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, p.val, rfl⟩⟩,
        not_rootCore_of Q p.property⟩ : RootComplement Q)) :=
    ((rootBlock Q).continuous.comp continuous_subtype_val).subtype_mk _
  have to_base_root : ∀ p : ActualPositiveRayOpenProof.coreCompl (rsign Q),
      Joined (⟨rootBlock Q p.val, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, p.val, rfl⟩⟩,
        not_rootCore_of Q p.property⟩ : RootComplement Q) base := fun p =>
    (PathConnectedSpace.joined p ⟨b₀, hb₀⟩).map rootMap_cont
  have to_base_depth1 : ∀ (v : Vertex Q 1) (p : FiniteKinkPlumbing.Space (Q.sign 1 v)),
      Joined (⟨InfiniteCorrected.blockIn Q 1 v p, childBlock_mem_prefix Q v p,
        childBlock_not_rootCore Q v p⟩ : RootComplement Q) base := by
    intro v p
    haveI : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 1 v)) := block_pathConnected _
    let f1 : FiniteKinkPlumbing.Space (Q.sign 1 v) → RootComplement Q := fun q =>
      ⟨InfiniteCorrected.blockIn Q 1 v q, childBlock_mem_prefix Q v q, childBlock_not_rootCore Q v q⟩
    have hf1 : Continuous f1 := (InfiniteCorrected.blockIn Q 1 v).continuous.subtype_mk _
    let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 v) :=
      (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 1 v) : ℂ), by
        rw [mem_sphere_zero_iff_norm, Complex.norm_real,
          Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
       GlobalPlumbingCore.normalZero)
    let q₀ : FiniteKinkPlumbing.Space (Q.sign 1 v) := FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v) a
    let rpt0 : FiniteKinkPlumbing.Space (Q.sign 0 (Q.children 0 v).1) :=
      CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 v).1)
        (fun _ => Q.kinkCount 1 v) (Q.children 0 v).2 a
    have hseam0 : InfiniteCorrected.blockIn Q 0 (Q.children 0 v).1 rpt0 =
        InfiniteCorrected.blockIn Q 1 v q₀ :=
      Quotient.sound (s := InfiniteCorrected.edgeSetoid Q)
        (Relation.EqvGen.rel _ _ (InfiniteCorrected.Edge.seam 0 v a))
    obtain ⟨rpt, hrpt⟩ := vertex0_transport Q (Q.children 0 v).1 rpt0
    have hseam : InfiniteCorrected.blockIn Q 1 v q₀ = rootBlock Q rpt := hseam0.symm.trans hrpt
    have hcore : rpt ∈ ActualPositiveRayOpenProof.coreCompl (rsign Q) := by
      apply mem_coreCompl_of Q; rw [← hseam]; exact childBlock_not_rootCore Q v q₀
    have h1 : Joined (f1 p) (f1 q₀) := (PathConnectedSpace.joined p q₀).map hf1
    have h2 : f1 q₀ = ⟨rootBlock Q rpt, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, rpt, rfl⟩⟩,
        not_rootCore_of Q hcore⟩ := Subtype.ext hseam
    exact h1.trans (h2 ▸ to_base_root ⟨rpt, hcore⟩)
  have to_base : ∀ z : RootComplement Q, Joined z base := by
    intro z
    obtain ⟨d, hd⟩ := mem_iUnion.mp z.2.1
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
    rcases d with ⟨_ | _ | _ | k, hk⟩
    · obtain rfl := rootVertex_unique Q v
      have hc : p ∈ ActualPositiveRayOpenProof.coreCompl (rsign Q) :=
        mem_coreCompl_of Q (hp.symm ▸ z.2.2)
      have hz : z = ⟨rootBlock Q p, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, p, rfl⟩⟩,
          not_rootCore_of Q hc⟩ := Subtype.ext hp.symm
      exact hz ▸ to_base_root ⟨p, hc⟩
    · have hz : z = ⟨InfiniteCorrected.blockIn Q 1 v p, childBlock_mem_prefix Q v p,
          childBlock_not_rootCore Q v p⟩ := Subtype.ext hp.symm
      exact hz ▸ to_base_depth1 v p
    · haveI : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 2 v)) := block_pathConnected _
      have hmem2 : ∀ q : FiniteKinkPlumbing.Space (Q.sign 2 v),
          InfiniteCorrected.blockIn Q 2 v q ∈ ThreeStageMeridian.threeStagePrefix Q ∧
          InfiniteCorrected.blockIn Q 2 v q ∉ RootCore Q := fun q => by
        refine ⟨mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨v, q, rfl⟩⟩, ?_⟩
        rintro ⟨c, -, he⟩
        have hnode := blockIn_eq_nodeBlock Q he
        exact block_not_mem_two_levels Q 0 (rootVertex Q) c
          (hnode ▸ mem_iUnion.mpr ⟨v, CassonDesignRealization.ArbitraryFinite.block (Q.sign 2 v) q, rfl⟩)
      let f2 : FiniteKinkPlumbing.Space (Q.sign 2 v) → RootComplement Q := fun q =>
        ⟨InfiniteCorrected.blockIn Q 2 v q, (hmem2 q).1, (hmem2 q).2⟩
      have hf2 : Continuous f2 := (InfiniteCorrected.blockIn Q 2 v).continuous.subtype_mk _
      let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 2 v) :=
        (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 2 v) : ℂ), by
          rw [mem_sphere_zero_iff_norm, Complex.norm_real,
            Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
         GlobalPlumbingCore.normalZero)
      let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 2 v) a
      let rpt1 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 v).1)
        (fun _ => Q.kinkCount 2 v) (Q.children 1 v).2 a
      have hseam : InfiniteCorrected.blockIn Q 2 v q₀ =
          InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1 :=
        (Quotient.sound (s := InfiniteCorrected.edgeSetoid Q)
          (Relation.EqvGen.rel _ _ (InfiniteCorrected.Edge.seam 1 v a))).symm
      have hz : z = f2 p := Subtype.ext hp.symm
      have h1 : Joined (f2 p) (f2 q₀) := (PathConnectedSpace.joined p q₀).map hf2
      have h2 : f2 q₀ = ⟨InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1,
          childBlock_mem_prefix Q _ _, childBlock_not_rootCore Q _ _⟩ := Subtype.ext hseam
      exact hz ▸ h1.trans (h2 ▸ to_base_depth1 (Q.children 1 v).1 rpt1)
    · omega
  exact (to_base x).trans (to_base y).symm

/-- `Complement Q` is path-connected for every low-nonterminal three-stage tower. -/
theorem complement_pathConnected (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    PathConnectedSpace (Complement Q) := by
  haveI : PathConnectedSpace (RootComplement Q) := rootComplement_pathConnected Q hQ
  have hTS : PathConnectedSpace (ThreeStageMeridian.ThreeStageLowSpineComplement Q) := by
    refine ⟨let ⟨x, hx⟩ := (row3LowSpinePi1Source Q hQ).1; ⟨⟨x, hx⟩⟩, fun x y => ?_⟩
    let γ : Path (lowSpineRootInclusion Q x) (lowSpineRootInclusion Q y) :=
      PathConnectedSpace.somePath _ _
    let δ₀ := γ.map (pushX1 Q).continuous
    have hx_eq : pushX1 Q (lowSpineRootInclusion Q x) = lowSpineRootInclusion Q (pushY1 Q x) :=
      Subtype.ext rfl
    have hy_eq : pushX1 Q (lowSpineRootInclusion Q y) = lowSpineRootInclusion Q (pushY1 Q y) :=
      Subtype.ext rfl
    let δ : Path (lowSpineRootInclusion Q (pushY1 Q x)) (lowSpineRootInclusion Q (pushY1 Q y)) :=
      δ₀.cast hx_eq hy_eq
    have hδ : ∀ t, (δ t).val ∉ collarSet Q := fun t => pushFun_one_not_collar Q (γ t)
    let x' : CollarFree Q :=
      ⟨lowSpineRootInclusion Q (pushY1 Q x), pushFun_one_not_collar Q (lowSpineRootInclusion Q x)⟩
    let y' : CollarFree Q :=
      ⟨lowSpineRootInclusion Q (pushY1 Q y), pushFun_one_not_collar Q (lowSpineRootInclusion Q y)⟩
    let δ' : Path x' y' :=
      { toFun := fun t => ⟨δ t, hδ t⟩
        continuous_toFun := δ.continuous.subtype_mk hδ
        source' := Subtype.ext δ.source
        target' := Subtype.ext δ.target }
    have hbasis := row3CollarFreeGoodBasis Q
    obtain ⟨δ'', hδ'', _⟩ := path_pushoff_of_flat (isClosed_collarFreeSpine Q)
      (fun z hz => by
        obtain ⟨F, hF, -, -⟩ := hbasis z hz univ isOpen_univ (mem_univ z)
        exact ⟨F, hF⟩)
      (pushY1 Q x).2.2 (pushY1 Q y).2.2 δ'
    let mid : Path (pushY1 Q x) (pushY1 Q y) :=
      (liftOff δ'' (pushY1 Q x).2.2 (pushY1 Q y).2.2 hδ'').map (collarFreeInclusion Q).continuous
    exact ⟨((pushTrack Q x).trans mid).trans (pushTrack Q y).symm⟩
  exact (complementHomeomorph Q (ThreeStageMeridian.lowSpine Q) 1
    (spine_pushforward Q)).pathConnectedSpace

/-- The union of the moved cores is closed in `Complement Q`. -/
theorem isClosed_movedUnion {Q : LevelTree} {E : Row3Geometry Q} (M : MovedCores E) :
    IsClosed (movedUnion M) :=
  isClosed_iUnion_of_finite fun a => (M.core_proper a).isClosedMap.isClosed_range

end Poincare4D.Row4Design.B4A
