import R3v2Transfer

/-!
# LEAD-R16-AGY-B4B, module 2b: path-connectedness of `Complement Q`

Proves `complement_pathConnected : LowNonterminal Q 2 → PathConnectedSpace (Complement Q)` by
combining block path-connectedness (via `FiniteKinkRetraction.homotopyFun`), `block_path_pushoff`,
the root-collar push `pushX1`/`pushY1`, and `row3CollarFreeGoodBasis` + `path_pushoff_of_flat`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Metric Topology
open scoped ContinuousMap
namespace Poincare4D.Row4Design.B4A
open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique)
open PlacementContractR3
open CassonDesignRealization.ArbitraryTree
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (block_not_mem_two_levels)
open Poincare4D.Thm51Rows34 Poincare4D.Thm51Rows34.R2
open Poincare4D.ActualLowSpinePi1Proof Poincare4D.ActualLowSpinePi1Next

private theorem block_pathConnected {n : ℕ} (sign : Fin n → Bool) :
    PathConnectedSpace (FiniteKinkPlumbing.Space sign) := by
  have : PathConnectedSpace (FiniteKinkCore.SourceDisk n) :=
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
    exact Joined.trans (⟨γ⟩ : Joined p _)
      (hcore_pc.joinedIn _ (FiniteKinkRetraction.homotopyFun_one_mem_core sign p) _ hc₀).joined
  exact (to_c₀ x).trans (to_c₀ y).symm

private theorem coreCompl_isPathConnected {n : ℕ} (sign : Fin n → Bool) :
    IsPathConnected (ActualPositiveRayOpenProof.coreCompl sign) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space sign) := block_pathConnected sign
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

private def rootBase (Q : LevelTree) (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q)) :
    RootComplement Q :=
  ⟨rootBlock Q b₀.val, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, b₀.val, rfl⟩⟩,
    not_rootCore_of Q b₀.property⟩

private theorem joined_root_base (Q : LevelTree)
    (b₀ p : ActualPositiveRayOpenProof.coreCompl (rsign Q)) :
    Joined (rootBase Q p) (rootBase Q b₀) := by
  have : PathConnectedSpace (ActualPositiveRayOpenProof.coreCompl (rsign Q)) :=
    isPathConnected_iff_pathConnectedSpace.mp (coreCompl_isPathConnected (rsign Q))
  have hc : Continuous (rootBase Q) :=
    ((rootBlock Q).continuous.comp continuous_subtype_val).subtype_mk _
  exact (PathConnectedSpace.joined p b₀).map hc

private theorem joined_depth1_base (Q : LevelTree)
    (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q))
    (v : Vertex Q 1) (p : FiniteKinkPlumbing.Space (Q.sign 1 v)) :
    Joined (⟨InfiniteCorrected.blockIn Q 1 v p, childBlock_mem_prefix Q v p,
      childBlock_not_rootCore Q v p⟩ : RootComplement Q) (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 1 v)) := block_pathConnected _
  let f1 : FiniteKinkPlumbing.Space (Q.sign 1 v) → RootComplement Q := fun q =>
    ⟨InfiniteCorrected.blockIn Q 1 v q, childBlock_mem_prefix Q v q, childBlock_not_rootCore Q v q⟩
  have hf1 : Continuous f1 := (InfiniteCorrected.blockIn Q 1 v).continuous.subtype_mk _
  let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 v) :=
    (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 1 v) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real,
        Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
     GlobalPlumbingCore.normalZero)
  let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v) a
  let rpt0 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 v).1)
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
  have h2 : f1 q₀ = rootBase Q ⟨rpt, hcore⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_root_base Q b₀ ⟨rpt, hcore⟩)

private theorem joined_depth2_base (Q : LevelTree)
    (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q))
    (v : Vertex Q 2) (p : FiniteKinkPlumbing.Space (Q.sign 2 v))
    (hm : InfiniteCorrected.blockIn Q 2 v p ∈ ThreeStageMeridian.threeStagePrefix Q ∧
      InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q) :
    Joined (⟨InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ : RootComplement Q) (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 2 v)) := block_pathConnected _
  have hmem2 : ∀ q : FiniteKinkPlumbing.Space (Q.sign 2 v),
      InfiniteCorrected.blockIn Q 2 v q ∈ ThreeStageMeridian.threeStagePrefix Q ∧
      InfiniteCorrected.blockIn Q 2 v q ∉ RootCore Q := fun q => by
    refine ⟨mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨v, q, rfl⟩⟩, ?_⟩
    rintro ⟨c, -, he⟩
    have hnode : nodeBlock Q 0 (rootVertex Q) c = nodeBlock Q 2 v q :=
      (compare_block Q 0 (rootVertex Q) c).symm.trans
        ((congrArg (compare Q) he).trans (compare_block Q 2 v q))
    have hreg : nodeBlock Q 2 v q ∈ region Q 2 v := by
      rw [region_layer_cover Q 2 v]; exact Or.inl ⟨q, rfl⟩
    exact block_not_mem_two_levels Q 0 (rootVertex Q) c
      (by rw [hnode]; exact mem_iUnion.mpr ⟨v, hreg⟩)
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
  have h1 : Joined (f2 p) (f2 q₀) := (PathConnectedSpace.joined p q₀).map hf2
  have h2 : f2 q₀ = ⟨InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1,
      childBlock_mem_prefix Q _ _, childBlock_not_rootCore Q _ _⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_depth1_base Q b₀ (Q.children 1 v).1 rpt1)

private theorem rootComplement_pathConnected (Q : LevelTree) :
    PathConnectedSpace (RootComplement Q) := by
  obtain ⟨b₀, hb₀⟩ := (coreCompl_isPathConnected (rsign Q)).nonempty
  refine ⟨⟨rootBase Q ⟨b₀, hb₀⟩⟩, fun x y => ?_⟩
  have to_base : ∀ z : RootComplement Q, Joined z (rootBase Q ⟨b₀, hb₀⟩) := fun z => by
    obtain ⟨d, hd⟩ := mem_iUnion.mp z.2.1
    obtain ⟨v, p, hp⟩ := mem_iUnion.mp hd
    rcases d with ⟨_ | _ | _ | k, hk⟩
    · obtain rfl := rootVertex_unique Q v
      have hc : p ∈ ActualPositiveRayOpenProof.coreCompl (rsign Q) := mem_coreCompl_of Q (hp.symm ▸ z.2.2)
      have hz : z = rootBase Q ⟨p, hc⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_root_base Q ⟨b₀, hb₀⟩ ⟨p, hc⟩
    · have hz : z = ⟨InfiniteCorrected.blockIn Q 1 v p, childBlock_mem_prefix Q v p,
          childBlock_not_rootCore Q v p⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_depth1_base Q ⟨b₀, hb₀⟩ v p
    · have hm : InfiniteCorrected.blockIn Q 2 v p ∈ ThreeStageMeridian.threeStagePrefix Q ∧
          InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q := hp.symm ▸ z.property
      have hz : z = ⟨InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_depth2_base Q ⟨b₀, hb₀⟩ v p hm
    · omega
  exact (to_base x).trans (to_base y).symm

/-- `Complement Q` is path-connected for every low-nonterminal three-stage tower. -/
theorem complement_pathConnected (Q : LevelTree) (hQ : LowNonterminal Q 2) :
    PathConnectedSpace (Complement Q) := by
  have : PathConnectedSpace (RootComplement Q) := rootComplement_pathConnected Q
  have : PathConnectedSpace (ThreeStageMeridian.ThreeStageLowSpineComplement Q) := by
    refine ⟨let ⟨x, hx⟩ := (row3LowSpinePi1Source Q hQ).1; ⟨⟨x, hx⟩⟩, fun x y => ?_⟩
    let γ : Path (lowSpineRootInclusion Q x) (lowSpineRootInclusion Q y) :=
      PathConnectedSpace.somePath _ _
    let δ₀ := γ.map (pushX1 Q).continuous
    have hx_eq : pushX1 Q (lowSpineRootInclusion Q x) = lowSpineRootInclusion Q (pushY1 Q x) :=
      Subtype.ext rfl
    have hy_eq : pushX1 Q (lowSpineRootInclusion Q y) = lowSpineRootInclusion Q (pushY1 Q y) :=
      Subtype.ext rfl
    let δ := δ₀.cast hx_eq hy_eq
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
  have hpc : PathConnectedSpace (SpineComplement (carriedSpines Q 2) 1) :=
    (complementHomeomorph Q (ThreeStageMeridian.lowSpine Q) 1 (spine_pushforward Q)).pathConnectedSpace
  change PathConnectedSpace (SpineComplement (SpinesR3Assembly.finiteSpines Q 2) 1)
  rw [← r2_spines_eq Q 2]
  exact hpc

end Poincare4D.Row4Design.B4A
