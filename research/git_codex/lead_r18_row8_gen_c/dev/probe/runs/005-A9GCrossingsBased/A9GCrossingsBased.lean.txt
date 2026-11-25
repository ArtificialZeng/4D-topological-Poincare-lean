import A9ZInhabitantsR2

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option linter.style.haveILetI false
open Set Metric Topology Filter
open scoped ContDiff Manifold ContinuousMap

namespace Poincare4D.A9G
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open Row4Design (NormalCrossings)
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex childCount rootVertex rootVertex_unique)
open GlobalSelfPlumbing (Ambient normalRadius portRadius)
open FiniteKinkPorts (Label center outerRadius)
open CassonDesignRealization.ArbitraryTree (nodeBlock region region_layer_cover)
open CassonDesignRealization.ArbitraryTree.InfiniteCorrected (block_not_mem_two_levels)
open ActualLowSpinePi1Proof ActualLowSpinePi1Next
open A9X A9Y

/-! ### Graded clause (c): general `NormalCrossings` on any child kink count -/
private theorem collarCore_eq_joinedCore_on_disk {Q : LevelTree} {S : SmoothStage Q 2}
    {a : PortIndex Q 1} (P : CollarPortParams S a) {z : Plane} (hz : ‖z‖ ≤ P.r) : P.collarCore z = joinedCore a z :=
  Subtype.ext ((P.collarCore_disk ⟨z, mem_closedBall_zero_iff.mpr hz⟩).trans (joinTrack_disk a 1 ⟨z, mem_closedBall_zero_iff.mpr hz⟩).symm)

/-- Graded clause (c): `NormalCrossings` for `collarCoreImmersion` with arbitrary `childCount Q 1 a`. -/
def collarCore_normalCrossings_general {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S)
    (C : OrientedCharts A9Y.FourSpace (Handle Q)) (hC : RootChartsCompatible S C)
    (hcover : ∀ x : Stage Q 2, x ∉ physicalBoundary Q 2 → x.val ∈ C.regular) (a : PortIndex Q 1) :
    NormalCrossings ((collarPortParams S hSeam a).collarCoreImmersion C hC hcover) :=
  let P := collarPortParams S hSeam a
  have hlt : ∀ (i : Fin (childCount Q 1 a)) (j : Bool), ‖center (i, j)‖ < P.r := fun i j => by
    have h1 := FiniteKinkPorts.norm_center_le (i, j)
    unfold CollarPortParams.r outerRadius; linarith
  { count := childCount Q 1 a
    first := fun i => center (i, false)
    second := fun i => center (i, true)
    distinct := fun i => child_centres_distinct i
    transverse := fun i => by
      have hmeet : P.collarCore (center (i, false)) = P.collarCore (center (i, true)) := by
        rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le, collarCore_eq_joinedCore_on_disk P (hlt i true).le]
        exact joinedCore_child_centres_meet a i
      refine ⟨mem_univ _, mem_univ _, hmeet, ?_⟩
      unfold intersectionDerivative
      have hsheet : ∀ j : Bool, sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
            (standardCharts Plane) P.collarCore (center (i, j)) (P.collarCore (center (i, false))) =ᶠ[𝓝 (center (i, j))]
          fun w : Plane => C.chart (joinedCore a (center (i, false))).val.val (joinedCore a w).val.val := fun j => by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (hlt i j)] with w hw
        change C.chart (P.collarCore (center (i, false))).val.val (P.collarCore w).val.val = _
        rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le, collarCore_eq_joinedCore_on_disk P hw.le]
      change LinearMap.det ((fderiv ℝ (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (center (i, false)) (P.collarCore (center (i, false)))) (center (i, false))).coprod
        (fderiv ℝ (sheetCoordinates (complementAmbient (SpinesR3Assembly.finiteSpines Q 2) 1 C)
          (standardCharts Plane) P.collarCore (center (i, true)) (P.collarCore (center (i, false)))) (center (i, true)))).toLinearMap ≠ 0
      rw [(hsheet false).fderiv_eq, (hsheet true).fderiv_eq]
      exact joinedCore_child_crossing_det S C hC hcover a i
    complete := fun x y hne => by
      constructor
      · intro hxy
        have hx : ‖x‖ ≤ P.r := le_of_not_gt fun hx => hne (P.collarCore_noExteriorDoublePoints x y (Or.inl hx) hxy)
        have hy : ‖y‖ ≤ P.r := le_of_not_gt fun hy => hne (P.collarCore_noExteriorDoublePoints x y (Or.inr hy) hxy)
        let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨x, mem_closedBall_zero_iff.mpr hx⟩
        let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨y, mem_closedBall_zero_iff.mpr hy⟩
        let v := (Q.children 1).symm a
        have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
          (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hxy).trans (P.collarCore_disk Y))
        rcases childDisk_coincidence_classification (Q.sign 2 v) X Y (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨j, hj⟩
        · exact (hne (congrArg Subtype.val he)).elim
        · exact ⟨j, hj.imp (fun ⟨hx', hy'⟩ => ⟨hx'.symm, hy'.symm⟩) (fun ⟨hx', hy'⟩ => ⟨hy'.symm, hx'.symm⟩)⟩
      · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le, collarCore_eq_joinedCore_on_disk P (hlt i true).le]
          exact joinedCore_child_centres_meet a i
        · rw [collarCore_eq_joinedCore_on_disk P (hlt i false).le, collarCore_eq_joinedCore_on_disk P (hlt i true).le]
          exact (joinedCore_child_centres_meet a i).symm
    simple := fun i j hij => by
      by_contra hne
      have hsep_ij : center (i, false) ≠ center (j, false) := fun he => by
        have h := FiniteKinkPorts.center_separation (i, false) (j, false) (fun e => hne (Prod.mk.inj e).1)
        rw [he, dist_self] at h; linarith
      let X : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨center (i, false), mem_closedBall_zero_iff.mpr (hlt i false).le⟩
      let Y : FiniteKinkCore.SourceDisk (childCount Q 1 a) := ⟨center (j, false), mem_closedBall_zero_iff.mpr (hlt j false).le⟩
      let v := (Q.children 1).symm a
      have H : extendedCoreDiskStage Q a X = extendedCoreDiskStage Q a Y :=
        (P.collarCore_disk X).symm.trans ((congrArg Subtype.val hij).trans (P.collarCore_disk Y))
      rcases childDisk_coincidence_classification (Q.sign 2 v) X Y (SmoothStageLead.blockIn_injective Q 2 2 le_rfl v H) with he | ⟨k, ⟨_, hy⟩ | ⟨hx, _⟩⟩
      · exact hsep_ij (congrArg Subtype.val he)
      · have hre := congrArg Complex.re hy
        simp only [Y, FiniteKinkPorts.center, FiniteKinkPorts.centerReal, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_re] at hre
        have hz : 4 * (j.val : ℤ) + 1 = 4 * (k.val : ℤ) - 1 := by
          exact_mod_cast (by linarith : (4 * (j.val : ℝ) + 1 : ℝ) = 4 * (k.val : ℝ) - 1)
        omega
      · have hre := congrArg Complex.re hx
        simp only [X, FiniteKinkPorts.center, FiniteKinkPorts.centerReal, Bool.false_eq_true, ite_false, ite_true, Complex.ofReal_re] at hre
        have hz : 4 * (i.val : ℤ) + 1 = 4 * (k.val : ℤ) - 1 := by
          exact_mod_cast (by linarith : (4 * (i.val : ℝ) + 1 : ℝ) = 4 * (k.val : ℝ) - 1)
        omega }

/-! ### Graded clause (d): unconditional `PathConnectedSpace (Complement Q)` and `collarCore_based` -/
private theorem block_pathConnected {n : ℕ} (sign : Fin n → Bool) :
    PathConnectedSpace (FiniteKinkPlumbing.Space sign) := by
  have : PathConnectedSpace (FiniteKinkCore.SourceDisk n) := isPathConnected_iff_pathConnectedSpace.mp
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
        continuous_toFun := (FiniteKinkRetraction.continuous_homotopyFun sign).comp (continuous_id.prodMk continuous_const)
        source' := FiniteKinkRetraction.homotopyFun_zero sign p, target' := rfl }
    exact Joined.trans (⟨γ⟩ : Joined p _) (hcore_pc.joinedIn _ (FiniteKinkRetraction.homotopyFun_one_mem_core sign p) _ hc₀).joined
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

private def rootBase (Q : LevelTree) (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q)) : RootComplement Q :=
  ⟨rootBlock Q b₀.val, mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨rootVertex Q, b₀.val, rfl⟩⟩, not_rootCore_of Q b₀.property⟩

private theorem joined_root_base (Q : LevelTree) (b₀ p : ActualPositiveRayOpenProof.coreCompl (rsign Q)) :
    Joined (rootBase Q p) (rootBase Q b₀) := by
  have : PathConnectedSpace (ActualPositiveRayOpenProof.coreCompl (rsign Q)) :=
    isPathConnected_iff_pathConnectedSpace.mp (coreCompl_isPathConnected (rsign Q))
  have hc : Continuous (rootBase Q) := ((rootBlock Q).continuous.comp continuous_subtype_val).subtype_mk _
  exact (PathConnectedSpace.joined p b₀).map hc

private theorem joined_depth1_base (Q : LevelTree) (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q))
    (v : Vertex Q 1) (p : FiniteKinkPlumbing.Space (Q.sign 1 v)) :
    Joined (⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v p,
      childBlock_mem_prefix Q v p, childBlock_not_rootCore Q v p⟩ : RootComplement Q) (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 1 v)) := block_pathConnected _
  let f1 : FiniteKinkPlumbing.Space (Q.sign 1 v) → RootComplement Q := fun q =>
    ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v q, childBlock_mem_prefix Q v q, childBlock_not_rootCore Q v q⟩
  have hf1 : Continuous f1 := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v).continuous.subtype_mk _
  let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 1 v) :=
    (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 1 v) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
     GlobalPlumbingCore.normalZero)
  let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 1 v) a
  let rpt0 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (Q.children 0 v).1) (fun _ => Q.kinkCount 1 v) (Q.children 0 v).2 a
  have hseam0 : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 0 (Q.children 0 v).1 rpt0 =
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v q₀ :=
    Quotient.sound (s := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.edgeSetoid Q)
      (Relation.EqvGen.rel _ _ (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 0 v a))
  obtain ⟨rpt, hrpt⟩ := vertex0_transport Q (Q.children 0 v).1 rpt0
  have hseam : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v q₀ = rootBlock Q rpt := hseam0.symm.trans hrpt
  have hcore : rpt ∈ ActualPositiveRayOpenProof.coreCompl (rsign Q) := by
    apply mem_coreCompl_of Q; rw [← hseam]; exact childBlock_not_rootCore Q v q₀
  have h1 : Joined (f1 p) (f1 q₀) := (PathConnectedSpace.joined p q₀).map hf1
  have h2 : f1 q₀ = rootBase Q ⟨rpt, hcore⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_root_base Q b₀ ⟨rpt, hcore⟩)

private theorem joined_depth2_base (Q : LevelTree) (b₀ : ActualPositiveRayOpenProof.coreCompl (rsign Q))
    (v : Vertex Q 2) (p : FiniteKinkPlumbing.Space (Q.sign 2 v))
    (hm : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∈ ThreeStageMeridian.threeStagePrefix Q ∧
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q) :
    Joined (⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ : RootComplement Q) (rootBase Q b₀) := by
  have : PathConnectedSpace (FiniteKinkPlumbing.Space (Q.sign 2 v)) := block_pathConnected _
  have hmem2 : ∀ q : FiniteKinkPlumbing.Space (Q.sign 2 v),
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q ∈ ThreeStageMeridian.threeStagePrefix Q ∧
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q ∉ RootCore Q := fun q => by
    refine ⟨mem_iUnion.mpr ⟨⟨2, by decide⟩, mem_iUnion.mpr ⟨v, q, rfl⟩⟩, ?_⟩
    rintro ⟨c, -, he⟩
    have hnode : nodeBlock Q 0 (rootVertex Q) c = nodeBlock Q 2 v q :=
      (compare_block Q 0 (rootVertex Q) c).symm.trans ((congrArg (compare Q) he).trans (compare_block Q 2 v q))
    have hreg : nodeBlock Q 2 v q ∈ region Q 2 v := by
      rw [region_layer_cover Q 2 v]; exact Or.inl ⟨q, rfl⟩
    exact block_not_mem_two_levels Q 0 (rootVertex Q) c (by rw [hnode]; exact mem_iUnion.mpr ⟨v, hreg⟩)
  let f2 : FiniteKinkPlumbing.Space (Q.sign 2 v) → RootComplement Q := fun q =>
    ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q, (hmem2 q).1, (hmem2 q).2⟩
  have hf2 : Continuous f2 := (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v).continuous.subtype_mk _
  let a : FiniteKinkPorts.OuterTorus (Q.kinkCount 2 v) :=
    (⟨(FiniteKinkPorts.outerRadius (Q.kinkCount 2 v) : ℂ), by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg (FiniteKinkPorts.outerRadius_pos _).le]⟩,
     GlobalPlumbingCore.normalZero)
  let q₀ := FiniteCorrectedOuterMark.correctedMark (Q.sign 2 v) a
  let rpt1 := CoreFramedTubeBridge.explicitAttachMap (Q.sign 1 (Q.children 1 v).1) (fun _ => Q.kinkCount 2 v) (Q.children 1 v).2 a
  have hseam : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v q₀ =
      CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1 :=
    (Quotient.sound (s := CassonDesignRealization.ArbitraryTree.InfiniteCorrected.edgeSetoid Q)
      (Relation.EqvGen.rel _ _ (CassonDesignRealization.ArbitraryTree.InfiniteCorrected.Edge.seam 1 v a))).symm
  have h1 : Joined (f2 p) (f2 q₀) := (PathConnectedSpace.joined p q₀).map hf2
  have h2 : f2 q₀ = ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 (Q.children 1 v).1 rpt1,
      childBlock_mem_prefix Q _ _, childBlock_not_rootCore Q _ _⟩ := Subtype.ext hseam
  exact h1.trans (h2 ▸ joined_depth1_base Q b₀ (Q.children 1 v).1 rpt1)

private theorem rootComplement_pathConnected_general (Q : LevelTree) :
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
    · have hz : z = ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 1 v p, childBlock_mem_prefix Q v p, childBlock_not_rootCore Q v p⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_depth1_base Q ⟨b₀, hb₀⟩ v p
    · have hm : CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∈ ThreeStageMeridian.threeStagePrefix Q ∧
          CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p ∉ RootCore Q := hp.symm ▸ z.property
      have hz : z = ⟨CassonDesignRealization.ArbitraryTree.InfiniteCorrected.blockIn Q 2 v p, hm.1, hm.2⟩ := Subtype.ext hp.symm
      exact hz ▸ joined_depth2_base Q ⟨b₀, hb₀⟩ v p hm
    · omega
  exact (to_base x).trans (to_base y).symm

/-- `Complement Q` is path-connected for every `Q : LevelTree` without nonterminality hypotheses. -/
theorem complement_pathConnected_general (Q : LevelTree) :
    PathConnectedSpace (Complement Q) := by
  have : PathConnectedSpace (RootComplement Q) := rootComplement_pathConnected_general Q
  have hne : Nonempty (ThreeStageMeridian.ThreeStageLowSpineComplement Q) := by
    obtain ⟨b₀, hb₀⟩ := (coreCompl_isPathConnected (rsign Q)).nonempty
    let z₀ : CollarFree Q := ⟨pushX1 Q (rootBase Q ⟨b₀, hb₀⟩), pushFun_one_not_collar Q _⟩
    by_cases hz : z₀ ∈ collarFreeSpine Q
    · obtain ⟨F, k₀, _⟩ := collarFree_flatPiece Q z₀ hz
      obtain ⟨p, -, hp, -⟩ := F.whisker k₀ univ isOpen_univ (mem_univ _)
      exact ⟨⟨p.val.val, p.val.2.1, hp⟩⟩
    · exact ⟨⟨z₀.val.val, z₀.val.2.1, hz⟩⟩
  have : PathConnectedSpace (ThreeStageMeridian.ThreeStageLowSpineComplement Q) := by
    refine ⟨hne, fun x y => ?_⟩
    let γ : Path (lowSpineRootInclusion Q x) (lowSpineRootInclusion Q y) := PathConnectedSpace.somePath _ _
    let δ₀ := γ.map (pushX1 Q).continuous
    have hx_eq : pushX1 Q (lowSpineRootInclusion Q x) = lowSpineRootInclusion Q (pushY1 Q x) := Subtype.ext rfl
    have hy_eq : pushX1 Q (lowSpineRootInclusion Q y) = lowSpineRootInclusion Q (pushY1 Q y) := Subtype.ext rfl
    let δ := δ₀.cast hx_eq hy_eq
    have hδ : ∀ t, (δ t).val ∉ collarSet Q := fun t => pushFun_one_not_collar Q (γ t)
    let x' : CollarFree Q := ⟨lowSpineRootInclusion Q (pushY1 Q x), pushFun_one_not_collar Q (lowSpineRootInclusion Q x)⟩
    let y' : CollarFree Q := ⟨lowSpineRootInclusion Q (pushY1 Q y), pushFun_one_not_collar Q (lowSpineRootInclusion Q y)⟩
    let δ' : Path x' y' :=
      { toFun := fun t => ⟨δ t, hδ t⟩, continuous_toFun := δ.continuous.subtype_mk hδ
        source' := Subtype.ext δ.source, target' := Subtype.ext δ.target }
    obtain ⟨δ'', hδ'', _⟩ := path_pushoff_of_flat (isClosed_collarFreeSpine Q)
      (fun z hz => collarFree_flatPiece Q z hz) (pushY1 Q x).2.2 (pushY1 Q y).2.2 δ'
    let mid : Path (pushY1 Q x) (pushY1 Q y) :=
      { toFun := fun t => ⟨(δ'' t).val.val, (δ'' t).val.2.1, hδ'' t⟩
        continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).comp δ''.continuous).subtype_mk _
        source' := Subtype.ext (congrArg (fun z : CollarFree Q => z.val.val) δ''.source)
        target' := Subtype.ext (congrArg (fun z : CollarFree Q => z.val.val) δ''.target) }
    exact ⟨((pushTrack Q x).trans mid).trans (pushTrack Q y).symm⟩
  have hpc : PathConnectedSpace (SpineComplement (carriedSpines Q 2) 1) :=
    (complementHomeomorph Q (ThreeStageMeridian.lowSpine Q) 1 (spine_pushforward Q)).pathConnectedSpace
  change PathConnectedSpace (SpineComplement (SpinesR3Assembly.finiteSpines Q 2) 1)
  rw [← r2_spines_eq Q 2]
  exact hpc

/-- Graded clause (d): `BasedSurface` for every port's `collarCore` relative to `a₀`'s core center. -/
def collarCore_based {Q : LevelTree} (S : SmoothStage Q 2) (hSeam : SeamRead S) (a₀ a : PortIndex Q 1) :
    BasedSurface (collarPortParams S hSeam a).collarCore ((collarPortParams S hSeam a₀).collarCore 0) :=
  haveI : PathConnectedSpace (Complement Q) := complement_pathConnected_general Q
  ⟨0, PathConnectedSpace.somePath _ _, fun z => Path.segment (0 : ℂ) z⟩
end Poincare4D.A9G
