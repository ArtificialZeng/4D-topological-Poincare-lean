import R10FNonVacuityR45

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology Filter Function
open scoped ContinuousMap

namespace Poincare4D.R10X

open FiniteBranchingPlumbingTower (LevelTree Vertex rootVertex rootVertex_unique childCount)
open CoreCassonTarget (NoTerminalVertices rootKinks)
open FiniteKinkPorts (outerRadius outerRadius_pos bandRadius)
open GlobalSelfPlumbing (normalRadius Plane)
open ThreadingContract (OpenCollar)
open PlacementContractR3 (Stage blockIn rootMark ClosedCollar RootTorus standardMark
  fullParameter blockBoundary openSeams physicalBoundary)
open FiniteCorrectedOuterMark (markingTwist markingTwist_norm)
open JointAssociation (unary)
open Poincare4D.R10F
open Poincare4D.R10F.R41
open Poincare4D.R10F.R43
open Poincare4D.R10F.R44
open Poincare4D.R10F.R45

private theorem norm_ofReal_nonneg' {x : ℝ} (hx : 0 ≤ x) :
    ‖Complex.ofReal x‖ = x := by
  rw [Complex.norm_real, Real.norm_of_nonneg hx]

/-- Every generator-tube corridor image avoids the outer open collar strip `bandRadius n < ‖z₁‖`. -/
private theorem actualMap_ne_outerOpenMap {n : ℕ} (sign : Fin n → Bool)
    (x : FiniteKinkGeneratorTubes.CommonSpace sign)
    (q : FiniteKinkPlumbing.outerOpen n) :
    FiniteKinkGeneratorTubes.actualMap sign x ≠ FiniteKinkPlumbing.outerOpenMap sign q := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p =>
      intro h
      obtain ⟨a, _, ha⟩ :=
        (DifferentialGeometry.Topology.adjunction_cell_eq_lower_iff
          (FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
          (FiniteKinkPorts.injective_outsidePort n) p q.val).mp h
      exact disjoint_left.mp (FiniteKinkPlumbing.outerOpen_misses_ports n) q.property ⟨a, ha⟩
    | inr p =>
      rcases p with ⟨k, p⟩
      intro h
      have he : FiniteKinkGeneratorTubes.translatedOutside k p = q.val :=
        (FiniteKinkPlumbing.isClosedEmbedding_outsideInclusion sign).injective h
      have hn := congrArg (fun r : FiniteKinkPorts.Outside n => ‖(r.1 : Plane)‖) he
      have hband : bandRadius n < ‖(q.val.1 : Plane)‖ := q.property
      have hnorm_bc : ‖FiniteKinkGeneratorTubes.blockCenter k‖ = 4 * (k : ℝ) := by
        rw [FiniteKinkGeneratorTubes.blockCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
        exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)
      have ht := norm_add_le (FiniteKinkGeneratorTubes.blockCenter k) (p.1.1 : Plane)
      rw [hnorm_bc] at ht
      have hre_im := Complex.norm_le_abs_re_add_abs_im (p.1.1 : Plane)
      have habs1 : |(p.1.1 : Plane).re| < 11 / 8 := p.1.2.1
      have habs2 : |(p.1.1 : Plane).im| < 1 / 2 := p.1.2.2
      have hk : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      change ‖FiniteKinkGeneratorTubes.blockCenter k + (p.1.1 : Plane)‖ = _ at hn
      dsimp [bandRadius, outerRadius] at hband
      linarith

private theorem region_succ_subset_depth_one (Q : LevelTree) :
    ∀ (m : ℕ) (v : Vertex Q (m + 1)),
      ∃ w₁ : Vertex Q 1,
        CassonDesignRealization.ArbitraryTree.region Q (m + 1) v ⊆
          CassonDesignRealization.ArbitraryTree.region Q 1 w₁
  | 0, v => ⟨v, Subset.rfl⟩
  | m + 1, v => by
    obtain ⟨w₁, hw₁⟩ := region_succ_subset_depth_one Q m (CassonGeometricControl.parent Q (m + 1) v)
    exact ⟨w₁, (CassonDesignRealization.ArbitraryTree.region_nested Q (m + 1) v).trans hw₁⟩

/-- Points in the root block's outer open collar strip never lie in any open seam of `Stage Q 5`. -/
private theorem root_outerOpenMap_not_mem_openSeams (Q : LevelTree)
    (q : FiniteKinkPlumbing.outerOpen (rootKinks Q)) :
    blockIn Q 5 0 (by decide) (rootVertex Q)
      (FiniteKinkPlumbing.outerOpenMap (Q.sign 0 (rootVertex Q)) q) ∉ openSeams Q 5 := by
  intro hm
  obtain ⟨d, hd_u⟩ := mem_iUnion.mp hm
  obtain ⟨a, u, hu⟩ := mem_iUnion.mp hd_u
  have hu_val :
      CassonDesignRealization.ArbitraryTree.nodeBlock Q d.val a.1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val a.1)
          (fun k => childCount Q d.val ⟨a.1, k⟩) a.2 (fullParameter _ u)) =
      CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (rootVertex Q)
        (FiniteKinkPlumbing.outerOpenMap (Q.sign 0 (rootVertex Q)) q) :=
    congrArg Subtype.val hu
  rcases d with ⟨_ | d', hdlt⟩
  · rcases a with ⟨v0, k0⟩
    have hv : v0 = rootVertex Q := rootVertex_unique Q v0
    subst v0
    have hinj := (CassonDesignRealization.ArbitraryTree.isClosedEmbedding_nodeBlock
      Q 0 (rootVertex Q)).injective hu_val
    exact actualMap_ne_outerOpenMap (Q.sign 0 (rootVertex Q)) _ q hinj
  · obtain ⟨w₁, hw₁⟩ := region_succ_subset_depth_one Q d' a.1
    have hmem_d : CassonDesignRealization.ArbitraryTree.nodeBlock Q (d' + 1) a.1
        (CoreFramedTubeBridge.explicitAttachMap (Q.sign (d' + 1) a.1)
          (fun k => childCount Q (d' + 1) ⟨a.1, k⟩) a.2 (fullParameter _ u)) ∈
        CassonDesignRealization.ArbitraryTree.region Q (d' + 1) a.1 :=
      ⟨CassonDesignRealization.ArbitraryTree.block (Q.sign (d' + 1) a.1) _, rfl⟩
    have hmem_1 : CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (rootVertex Q)
        (FiniteKinkPlumbing.outerOpenMap (Q.sign 0 (rootVertex Q)) q) ∈
        CassonDesignRealization.ArbitraryTree.region Q 1 w₁ :=
      hw₁ (hu_val ▸ hmem_d)
    have hv1 : (Q.children 0 w₁).1 = rootVertex Q := rootVertex_unique Q (Q.children 0 w₁).1
    have hmem_p : CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (Q.children 0 w₁).1
        (hv1.symm ▸ FiniteKinkPlumbing.outerOpenMap (Q.sign 0 (rootVertex Q)) q) ∈
        CassonDesignRealization.ArbitraryTree.region Q 1 w₁ := by
      cases hv1; exact hmem_1
    obtain ⟨b, hb⟩ := (CassonDesignRealization.ArbitraryTree.node_overlap Q 0 w₁ _).mp hmem_p
    cases hv1
    exact actualMap_ne_outerOpenMap (Q.sign 0 (rootVertex Q)) _ q hb

/-- Any point of `FiniteChildOuterCollar.collar` at `t < 1` and `‖p.2‖ = normalRadius`
lies in `physicalBoundary Q 5`. -/
private theorem collar_lateral_mem_physicalBoundary (Q : LevelTree)
    (p : RootTorus Q) (hp : ‖(p.2 : Plane)‖ = normalRadius)
    (t : unitInterval) (ht : (t : ℝ) < 1) :
    let s := Q.sign 0 (rootVertex Q)
    blockIn Q 5 0 (by decide) (rootVertex Q)
      (FiniteChildOuterCollar.collar s (markingTwist s p, t)) ∈ physicalBoundary Q 5 := by
  intro s
  let n := rootKinks Q
  let q_out := FiniteChildOuterCollar.collarOutside n (markingTwist s p, t)
  have hband : bandRadius n < ‖(q_out.1 : Plane)‖ := by
    change bandRadius n < ‖FiniteChildOuterCollar.collarBase (markingTwist s p).1 t‖
    rw [FiniteChildOuterCollar.norm_collarBase]
    dsimp [bandRadius]
    linarith
  have hnorm2 : ‖(q_out.2 : Plane)‖ = normalRadius := by
    change ‖((markingTwist s p).2 : Plane)‖ = normalRadius
    rw [markingTwist_norm]
    exact hp
  have hbdry : FiniteChildOuterCollar.collar s (markingTwist s p, t) ∈
      FiniteKinkBoundary.boundarySet s := by
    change FiniteKinkPlumbing.outsideInclusion s q_out ∈ FiniteKinkBoundary.boundarySet s
    rw [FiniteKinkBoundary.outsideInclusion_mem_iff, FiniteKinkBoundary.outsideBoundary_iff]
    exact Or.inr hnorm2
  refine ⟨mem_iUnion.mpr ⟨⟨0, by decide⟩, mem_iUnion.mpr ⟨rootVertex Q, _, hbdry, rfl⟩⟩, ?_⟩
  exact root_outerOpenMap_not_mem_openSeams Q ⟨q_out, hband⟩

/-- Every `CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q)` maps the lateral rim point
at `r = 3R/4`, `w = normalRadius` into `physicalBoundary Q 5 \ range (rootMark Q 5)`. -/
theorem canonical_closedFrame_extra_boundary_point (Q : LevelTree)
    (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q)) :
    ∃ z : ClosedCollar Q CF.closedCut,
      CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hnr : 0 < normalRadius := by norm_num [normalRadius]
  let CF₀ := Corrected.Model.closedFrameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
  let r₀ : ℝ := 3 * R / 4
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_gt : R / 2 < r₀ := by dsimp [r₀]; linarith
  have hr₀_lt : r₀ < R := by dsimp [r₀]; linarith
  let z1 : closedBall (0 : ℂ) R := ⟨Complex.ofReal r₀, by
    rw [mem_closedBall_zero_iff, norm_ofReal_nonneg' hr₀_pos.le]; exact hr₀_lt.le⟩
  let z2 : closedBall (0 : ℂ) normalRadius := ⟨Complex.ofReal normalRadius, by
    rw [mem_closedBall_zero_iff, norm_ofReal_nonneg' hnr.le]⟩
  let zCF : ClosedCollar Q CF.closedCut := ⟨(z1, z2), by
    change CF.closedCut ≤ ‖Complex.ofReal r₀‖
    rw [norm_ofReal_nonneg' hr₀_pos.le]
    exact (CF.closedCut_lt.trans hr₀_gt).le⟩
  let z₀ : ClosedCollar Q CF₀.closedCut := ⟨(z1, z2), by
    change R / 2 / 2 ≤ ‖Complex.ofReal r₀‖
    rw [norm_ofReal_nonneg' hr₀_pos.le]; dsimp [r₀]; linarith⟩
  have hmap_eq : CF.map zCF = CF₀.map z₀ := by
    let wk (k : ℕ) : ℝ := (1 - 1 / ((k : ℝ) + 2)) * normalRadius
    have hwk_nonneg (k : ℕ) : 0 ≤ wk k := by
      dsimp [wk]
      have h1 : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      exact mul_nonneg (by linarith) hnr.le
    have hwk_lt (k : ℕ) : wk k < normalRadius := by
      dsimp [wk]
      have hpos : 0 < 1 / ((k : ℝ) + 2) := div_pos zero_lt_one (by positivity)
      nlinarith
    let uk (k : ℕ) : OpenCollar Q (R / 2) :=
      ⟨(z1, ⟨Complex.ofReal (wk k), by
          rw [mem_ball_zero_iff, norm_ofReal_nonneg' (hwk_nonneg k)]
          exact hwk_lt k⟩),
       by change R / 2 < ‖Complex.ofReal r₀‖; rw [norm_ofReal_nonneg' hr₀_pos.le]; exact hr₀_gt⟩
    have hwk_lim : Tendsto wk atTop (𝓝 normalRadius) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ => (1 - 1 / ((k : ℝ) + 2)) * normalRadius) atTop
          (𝓝 ((1 - 0) * normalRadius)) :=
        (tendsto_const_nhds.sub h0).mul tendsto_const_nhds
      simpa using h1
    have hcw : Tendsto (fun k : ℕ => Complex.ofReal (wk k)) atTop (𝓝 (Complex.ofReal normalRadius)) :=
      (Complex.continuous_ofReal.tendsto normalRadius).comp hwk_lim
    have hlim1 : Tendsto (fun k => CF.restrict (uk k)) atTop (𝓝 zCF) := by
      rw [tendsto_subtype_rng, Prod.tendsto_iff, tendsto_subtype_rng, tendsto_subtype_rng]
      exact ⟨tendsto_const_nhds, hcw⟩
    have hlim2 : Tendsto (fun k => CF₀.restrict (uk k)) atTop (𝓝 z₀) := by
      rw [tendsto_subtype_rng, Prod.tendsto_iff, tendsto_subtype_rng, tendsto_subtype_rng]
      exact ⟨tendsto_const_nhds, hcw⟩
    have heq (k : ℕ) : CF.map (CF.restrict (uk k)) = CF₀.map (CF₀.restrict (uk k)) :=
      CF.frame_eq (uk k)
    have ht1 : Tendsto (fun k => CF.map (CF.restrict (uk k))) atTop (𝓝 (CF.map zCF)) :=
      (CF.map.continuous.tendsto zCF).comp hlim1
    have ht2 : Tendsto (fun k => CF.map (CF.restrict (uk k))) atTop (𝓝 (CF₀.map z₀)) :=
      ((CF₀.map.continuous.tendsto z₀).comp hlim2).congr fun k => (heq k).symm
    exact tendsto_nhds_unique ht1 ht2
  let base₀ : sphere (0 : ℂ) R := ⟨Complex.ofReal (R / ‖z1.val‖) * z1.val, by
    have hz1 : 0 < ‖z1.val‖ := by change 0 < ‖Complex.ofReal r₀‖; rw [norm_ofReal_nonneg' hr₀_pos.le]; exact hr₀_pos
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_ofReal_nonneg' (div_pos hR hz1).le, div_mul_cancel₀ _ hz1.ne']⟩
  let t₀ : unitInterval := ⟨1 - ‖z1.val‖ / R,
    sub_nonneg.mpr ((div_le_one hR).mpr (mem_closedBall_zero_iff.mp z1.property)),
    sub_le_self _ (div_nonneg (norm_nonneg _) hR.le)⟩
  have hdef : CF₀.map z₀ = blockIn Q 5 0 (by decide) (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q))
        (markingTwist (Q.sign 0 (rootVertex Q)) (base₀, z2), t₀)) := rfl
  have ht₀_lt : (t₀ : ℝ) < 1 := by
    change 1 - ‖Complex.ofReal r₀‖ / R < 1
    rw [norm_ofReal_nonneg' hr₀_pos.le]
    have hq : 0 < r₀ / R := div_pos hr₀_pos hR
    linarith
  have hz2_norm : ‖(z2 : Plane)‖ = normalRadius := norm_ofReal_nonneg' hnr.le
  refine ⟨zCF, ?_, ?_⟩
  · rw [hmap_eq, hdef]
    exact collar_lateral_mem_physicalBoundary Q (base₀, z2) hz2_norm t₀ ht₀_lt
  · rw [hmap_eq]
    rintro ⟨a, ha⟩
    let za : ClosedCollar Q CF₀.closedCut := ⟨standardMark _ a, by
      change R / 2 / 2 ≤ ‖a.1.val‖
      rw [mem_sphere_zero_iff_norm.mp a.1.property]; linarith⟩
    have hza : CF₀.map za = rootMark Q 5 a := CF₀.root_eq a za rfl
    have heq_z : za = z₀ := CF₀.embedding.injective (hza.trans ha)
    have hn : ‖za.val.1.val‖ = ‖z₀.val.1.val‖ :=
      congrArg (fun z : ClosedCollar Q CF₀.closedCut => ‖z.val.1.val‖) heq_z
    have hna : ‖za.val.1.val‖ = R := mem_sphere_zero_iff_norm.mp a.1.property
    have hnz : ‖z₀.val.1.val‖ = r₀ := norm_ofReal_nonneg' hr₀_pos.le
    dsimp [r₀] at hnz
    linarith

/-- REFUTATION OF LEAF `J` AND CANONICAL CHAIN: on R4.5's own `canonicalRepairedFramedTower Q`,
for EVERY `CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q)` (including R4.5's
`closedFrameOnCorrectedStage`), `RepairedBallIterationLeafR45` is EMPTY! -/
theorem canonical_repairedBallIteration_empty (Q : LevelTree) (hQ : NoTerminalVertices Q)
    (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U)
      (canonicalRepairedFramedTower Q) hQ CF) := by
  refine ⟨fun J => ?_⟩
  obtain ⟨z, hz_bdry, hz_not_root⟩ := canonical_closedFrame_extra_boundary_point Q CF
  let S₅₁ := sourceOfRepairedIterationR45 U J
  have hz_in : CF.map z ∈ range S₅₁.source.intoTower := J.covers_collar (mem_range_self z)
  have hz_root : CF.map z ∈ range (rootMark Q 5) :=
    S₅₁.source.boundary_meet ▸ ⟨hz_in, hz_bdry⟩
  exact hz_not_root hz_root

/-- R4.5's own `canonicalRepairedFramedTower Q` falsifies the terminal conclusion `R41.row10Target`! -/
theorem canonical_row10Target_false (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    ¬ R41.row10Target (canonicalRepairedFramedTower Q).base hQ := by
  rintro ⟨_, A, _, _⟩
  obtain ⟨z, hz_bdry, hz_not_root⟩ :=
    canonical_closedFrame_extra_boundary_point Q (R41.closedFrameOfMarked A)
  exact hz_not_root (A.collar.boundary_contact z hz_bdry)

theorem unary_canonical_repairedBallIteration_empty
    (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower unary))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U)
      (canonicalRepairedFramedTower unary) R4NonVacuity.unary_nonterminal CF) :=
  canonical_repairedBallIteration_empty unary R4NonVacuity.unary_nonterminal CF P U

theorem unaryPos_canonical_repairedBallIteration_empty
    (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower unaryPos))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U)
      (canonicalRepairedFramedTower unaryPos) unaryPos_nonterminal CF) :=
  canonical_repairedBallIteration_empty unaryPos unaryPos_nonterminal CF P U

theorem binaryMixed_canonical_repairedBallIteration_empty
    (CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower binaryMixed))
    (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P) :
    IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U)
      (canonicalRepairedFramedTower binaryMixed) binaryMixed_nonterminal CF) :=
  canonical_repairedBallIteration_empty binaryMixed binaryMixed_nonterminal CF P U

end Poincare4D.R10X
