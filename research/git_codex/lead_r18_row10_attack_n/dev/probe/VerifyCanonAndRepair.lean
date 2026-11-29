import R10FJointR45

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Poincare4D.R10X.Verify

open Set Metric Topology Function
open scoped ContinuousMap
open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex childCount)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 PlacementContractR4
open JointAssociation JointAssociationR4 ActualBetaDesign ActualBetaDesignR4
open R10F.Corrected (FramedTower ClosedFrame MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

def depthOneAncestor (T : LevelTree) : ∀ d : ℕ, Vertex T (d + 1) → Vertex T 1 :=
  Nat.rec (motive := fun d => Vertex T (d + 1) → Vertex T 1)
    id (fun d ih v => ih (T.children (d + 1) v).1)

theorem region_subset_depthOne (T : LevelTree) :
    ∀ (d : ℕ) (v : Vertex T (d + 1)),
      CassonDesignRealization.ArbitraryTree.region T (d + 1) v ⊆
        CassonDesignRealization.ArbitraryTree.region T 1 (depthOneAncestor T d v) := by
  intro d
  induction d with
  | zero => intro v; exact subset_rfl
  | succ d ih =>
    intro v
    exact (CassonDesignRealization.ArbitraryTree.region_nested T (d + 1) v).trans
      (ih (T.children (d + 1) v).1)

private theorem node_overlap_at_zero (Q : LevelTree) (v1 : Vertex Q 1)
    (r : Vertex Q 0) (k : Fin (Q.kinkCount 0 r)) (hch : Q.children 0 v1 = ⟨r, k⟩)
    (q : FiniteKinkPlumbing.Space (Q.sign 0 r))
    (hmem : CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 r q ∈
      CassonDesignRealization.ArbitraryTree.region Q 1 v1) :
    q ∈ range (ExplicitFiniteGeneratorTubes.tube (Q.sign 0 r) k) := by
  have hov := CassonDesignRealization.ArbitraryTree.node_overlap Q 0 v1
  generalize hp : Q.children 0 v1 = p at hch hov
  subst hch
  obtain ⟨a, ha⟩ := (hov q).mp hmem
  exact ⟨_, ha⟩

theorem outerCollar_not_mem_region_depthOne (Q : LevelTree)
    (p : FiniteKinkPorts.OuterTorus (rootKinks Q) × unitInterval) (v1 : Vertex Q 1) :
    CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q)) p) ∉
        CassonDesignRealization.ArbitraryTree.region Q 1 v1 := by
  intro hmem
  rcases hch : Q.children 0 v1 with ⟨r, k⟩
  have hr : r = rootVertex Q := Fin.eq_zero r
  subst hr
  have htube := node_overlap_at_zero Q v1 (rootVertex Q) k hch _ hmem
  exact disjoint_left.mp
    (ExplicitFiniteGeneratorTubes.disjoint_tube_outerCollar (Q.sign 0 (rootVertex Q)) k)
    htube (mem_range_self p)

private theorem explicitAttachMap_eq_of_count_eq {n : ℕ} (s : Fin n → Bool)
    (c₁ c₂ : Fin n → ℕ) (k : Fin n) (h : c₁ k = c₂ k)
    (a : FiniteKinkPorts.OuterTorus (c₁ k)) :
    CoreFramedTubeBridge.explicitAttachMap s c₁ k a =
      CoreFramedTubeBridge.explicitAttachMap s c₂ k (cast (by rw [h]) a) := by
  change ExplicitFiniteGeneratorTubes.tube s k _ = ExplicitFiniteGeneratorTubes.tube s k _
  congr 1
  generalize hc1 : c₁ k = m₁ at h a ⊢
  generalize hc2 : c₂ k = m₂ at h ⊢
  subst h; rfl

theorem outerCollar_not_mem_openSeams (Q : LevelTree)
    (p : FiniteKinkPorts.OuterTorus (rootKinks Q) × unitInterval) :
    blockIn Q 5 0 (by decide) (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q)) p) ∉ openSeams Q 5 := by
  intro hseam
  obtain ⟨d, hd⟩ := mem_iUnion.mp hseam
  obtain ⟨a, u, hu⟩ := mem_iUnion.mp hd
  obtain ⟨v, rfl⟩ := (Q.children d.val).surjective a
  have hcnt : childCount Q d.val (Q.children d.val v) = Q.kinkCount (d.val + 1) v := by
    unfold childCount
    rw [(Q.children d.val).symm_apply_apply]
  let a' : FiniteKinkPorts.OuterTorus (Q.kinkCount (d.val + 1) v) :=
    cast (by rw [hcnt]) (fullParameter (childCount Q d.val (Q.children d.val v)) u)
  have hatt : CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val (Q.children d.val v).1)
        (fun k => childCount Q d.val ⟨(Q.children d.val v).1, k⟩) (Q.children d.val v).2
        (fullParameter (childCount Q d.val (Q.children d.val v)) u) =
      CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val (Q.children d.val v).1)
        (fun _ => Q.kinkCount (d.val + 1) v) (Q.children d.val v).2 a' :=
    explicitAttachMap_eq_of_count_eq _ _ _ (Q.children d.val v).2 hcnt _
  have hval : (blockIn Q 5 0 (by decide) (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q)) p)).val =
      CassonDesignRealization.ArbitraryTree.nodeEmbedding Q (d.val + 1) v
        (⟨a'.1.val, sphere_subset_closedBall a'.1.property⟩, a'.2) := by
    have h1 := (congrArg Subtype.val hu).symm
    change _ = CassonDesignRealization.ArbitraryTree.nodeBlock Q d.val (Q.children d.val v).1 _ at h1
    rw [h1, hatt, ← CassonDesignRealization.ArbitraryTree.node_trace Q d.val v a']
  have hreg : CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (rootVertex Q)
      (FiniteChildOuterCollar.collar (Q.sign 0 (rootVertex Q)) p) ∈
      CassonDesignRealization.ArbitraryTree.region Q (d.val + 1) v :=
    ⟨_, hval.symm⟩
  exact outerCollar_not_mem_region_depthOne Q p (depthOneAncestor Q d.val v)
    (region_subset_depthOne Q d.val v hreg)

/-- MAIN BREAK: on the canonical `F := canonicalRepairedFramedTower Q` and
`CF := closedFrameOnCorrectedStage Q (R/2) _ _` (used in `R10FNonVacuityR45` and `R10FJointR45`),
`CF.map` hits `physicalBoundary Q 5 \ range (rootMark Q 5)`, making:
1. `RepairedBallIterationLeafR45` EMPTY for EVERY `P` and `U`,
2. `MarkedStageChoice F.base` EMPTY,
3. `R41.row10Target F.base hQ` FALSE! -/
theorem canonical_closedFrame_breaks_J_and_target (Q : LevelTree) (hQ : NoTerminalVertices Q) :
    let R := outerRadius (rootKinks Q)
    have hR : 0 < R := outerRadius_pos _
    let F := canonicalRepairedFramedTower Q
    let CF := closedFrameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
    (∃ z : ClosedCollar Q CF.closedCut,
        CF.map z ∈ physicalBoundary Q 5 ∧ CF.map z ∉ range (rootMark Q 5)) ∧
    (∀ (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P),
        IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF)) ∧
    IsEmpty (MarkedStageChoice F.base) ∧
    ¬ R10F.R41.row10Target F.base hQ := by
  intro R hR F CF
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let r : ℝ := (3 / 4) * R
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt : r < R := by dsimp [r]; linarith
  have hr_gt : (R / 2) / 2 ≤ r := by dsimp [r]; linarith
  let z : ClosedCollar Q CF.closedCut :=
    ⟨(⟨(r : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt.le)⟩,
      ⟨(normalRadius : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg hnr.le])⟩),
     by change (R / 2) / 2 ≤ ‖(r : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_gt⟩
  have hbdry_block : CF.map z ∈ blockBoundary Q 5 := by
    refine mem_iUnion.mpr ⟨⟨0, by decide⟩, mem_iUnion.mpr ⟨rootVertex Q, ?_⟩⟩
    refine ⟨_, Or.inr ⟨_, ?_, rfl⟩, rfl⟩
    intro hgood
    have hlt := (R10F.R42.solidTorus_open_disk_iff (outerRadius_pos _) (outerRadius_pos _)
      hnr (FiniteCorrectedOuterMark.markingTwist (Q.sign 0 (rootVertex Q))) _).mp hgood.2
    change ‖(normalRadius : ℂ)‖ < normalRadius at hlt
    rw [Complex.norm_real, Real.norm_of_nonneg hnr.le] at hlt
    exact lt_irrefl _ hlt
  have hnot_seam : CF.map z ∉ openSeams Q 5 :=
    outerCollar_not_mem_openSeams Q _
  have hphys : CF.map z ∈ physicalBoundary Q 5 := ⟨hbdry_block, hnot_seam⟩
  have hnot_root : CF.map z ∉ range (rootMark Q 5) := by
    rintro ⟨a, ha⟩
    let za : ClosedCollar Q CF.closedCut :=
      ⟨standardMark (rootKinks Q) a, by
        change (R / 2) / 2 ≤ ‖a.1.val‖
        rw [mem_sphere_zero_iff_norm.mp a.1.property]; linarith⟩
    have hroot : CF.map za = rootMark Q 5 a := CF.root_eq a za rfl
    have heq : za = z := CF.embedding.injective (hroot.trans ha)
    have h1 := congrArg (fun u : ClosedCollar Q CF.closedCut => ‖u.val.1.val‖) heq
    change ‖a.1.val‖ = ‖(r : ℂ)‖ at h1
    rw [mem_sphere_zero_iff_norm.mp a.1.property, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
    linarith
  have hJ_empty : ∀ (P : PlacementFamilyLeaf) (U : ProtectedUpperChartLeaf P),
      IsEmpty (RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF) := by
    intro P U
    refine ⟨fun J => ?_⟩
    let S₅₁ := sourceOfRepairedIterationR45 U J
    have hmem : CF.map z ∈ range S₅₁.source.intoTower := J.covers_collar (mem_range_self z)
    have hbm : CF.map z ∈ range (rootMark Q 5) :=
      S₅₁.source.boundary_meet ▸ ⟨hmem, hphys⟩
    exact hnot_root hbm
  have hM_empty : IsEmpty (MarkedStageChoice F.base) := by
    refine ⟨fun A => ?_⟩
    have hcut : A.collar.closedCut < R / 2 := A.collar.closedCut_lt
    let zA : ClosedCollar Q A.collar.closedCut :=
      ⟨z.val, by
        change A.collar.closedCut ≤ ‖(r : ℂ)‖
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; dsimp [r]; linarith⟩
    let nseq (n : ℕ) : ℝ := normalRadius * (1 - 1 / ((n : ℝ) + 2))
    have hn_pos (n : ℕ) : 0 < nseq n := by
      dsimp [nseq]
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      exact mul_pos hnr (sub_pos.mpr this)
    have hn_lt (n : ℕ) : nseq n < normalRadius := by
      dsimp [nseq]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      nlinarith
    let xseq (n : ℕ) : OpenCollar Q (R / 2) :=
      ⟨(⟨(r : ℂ), mem_closedBall_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_lt.le)⟩,
        ⟨(nseq n : ℂ), mem_ball_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_of_nonneg (hn_pos n).le]; exact hn_lt n)⟩),
       by change R / 2 < ‖(r : ℂ)‖
          rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; dsimp [r]; linarith⟩
    have hn_tend : Filter.Tendsto nseq Filter.atTop (𝓝 normalRadius) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      have h1 : Filter.Tendsto (fun n : ℕ => 1 - (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h0
      simpa [nseq] using tendsto_const_nhds.mul h1
    have hcn_tend : Filter.Tendsto (fun n : ℕ => (nseq n : ℂ)) Filter.atTop (𝓝 (normalRadius : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hn_tend
    have hxA_tend : Filter.Tendsto
        (fun n => collarRestriction Q A.collar.closedCut (R / 2) hcut (xseq n))
        Filter.atTop (𝓝 zA) := by
      rw [tendsto_subtype_rng, Prod.tendsto_iff]
      exact ⟨tendsto_const_nhds, tendsto_subtype_rng.mpr hcn_tend⟩
    have hxCF_tend : Filter.Tendsto (fun n => CF.restrict (xseq n)) Filter.atTop (𝓝 z) := by
      rw [tendsto_subtype_rng, Prod.tendsto_iff]
      exact ⟨tendsto_const_nhds, tendsto_subtype_rng.mpr hcn_tend⟩
    have hA_tend : Filter.Tendsto
        (fun n => A.collar.closedFrame (collarRestriction Q A.collar.closedCut (R / 2) hcut (xseq n)))
        Filter.atTop (𝓝 (A.collar.closedFrame zA)) :=
      A.collar.closedFrame.continuous.continuousAt.tendsto.comp hxA_tend
    have hCF_tend : Filter.Tendsto (fun n => CF.map (CF.restrict (xseq n))) Filter.atTop (𝓝 (CF.map z)) :=
      CF.map.continuous.continuousAt.tendsto.comp hxCF_tend
    have hseq_eq : (fun n => A.collar.closedFrame (collarRestriction Q A.collar.closedCut (R / 2) hcut (xseq n))) =
        (fun n => CF.map (CF.restrict (xseq n))) := by
      funext n
      exact (A.frame_agreement (xseq n)).trans (CF.frame_eq (xseq n)).symm
    rw [hseq_eq] at hA_tend
    have heq_map : A.collar.closedFrame zA = CF.map z := tendsto_nhds_unique hA_tend hCF_tend
    exact hnot_root (heq_map ▸ A.collar.boundary_contact zA (heq_map.symm ▸ hphys))
  have hnot_target : ¬ R10F.R41.row10Target F.base hQ := by
    rintro ⟨_, A, _, _⟩
    exact hM_empty.false A
  exact ⟨⟨z, hphys, hnot_root⟩, hJ_empty, hM_empty, hnot_target⟩

/-! ### Repair check: Tapered interior-contact ClosedFrame -/

def taperFactor (Q : LevelTree) (r : ℝ) : ℝ :=
  1 - (1 / 4) * (1 - r / outerRadius (rootKinks Q))

def taperCollar (Q : LevelTree) (b : ℝ) : C(ClosedCollar Q b, ClosedCollar Q b) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  refine ⟨fun z => ⟨(z.val.1, ⟨((taperFactor Q ‖z.val.1.val‖ : ℝ) : ℂ) * z.val.2.val, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hle : ‖z.val.1.val‖ ≤ R := mem_closedBall_zero_iff.mp z.val.1.property
    have h0 : 0 ≤ ‖z.val.1.val‖ / R := div_nonneg (norm_nonneg _) hR.le
    have h1 : ‖z.val.1.val‖ / R ≤ 1 := (div_le_one hR).mpr hle
    have htf_pos : 0 < taperFactor Q ‖z.val.1.val‖ := by dsimp [taperFactor]; linarith
    have htf_le : taperFactor Q ‖z.val.1.val‖ ≤ 1 := by dsimp [taperFactor]; linarith
    rw [abs_of_pos htf_pos]
    have h2 : ‖z.val.2.val‖ ≤ normalRadius := mem_closedBall_zero_iff.mp z.val.2.property
    nlinarith [norm_nonneg z.val.2.val]⟩), z.property⟩, ?_⟩
  have h1 : Continuous fun z : ClosedCollar Q b => z.val.1 := continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun z : ClosedCollar Q b => z.val.2.val :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have htf : Continuous fun z : ClosedCollar Q b => taperFactor Q ‖z.val.1.val‖ := by
    unfold taperFactor
    exact continuous_const.sub (continuous_const.mul (continuous_const.sub ((continuous_subtype_val.comp h1).norm.div_const _)))
  exact (h1.prodMk (((Complex.continuous_ofReal.comp htf).mul h2).subtype_mk _)).subtype_mk _

theorem taperCollar_embedding (Q : LevelTree) (b : ℝ) : IsEmbedding (taperCollar Q b) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  let inv : ClosedCollar Q b → ℂ × ℂ := fun w =>
    (w.val.1.val, ((taperFactor Q ‖w.val.1.val‖)⁻¹ : ℝ) * w.val.2.val)
  have htf_pos (w : ClosedCollar Q b) : 0 < taperFactor Q ‖w.val.1.val‖ := by
    have h0 : 0 ≤ ‖w.val.1.val‖ / R := div_nonneg (norm_nonneg _) hR.le
    dsimp [taperFactor]; linarith
  have hinv_cont : Continuous inv := by
    have h1 : Continuous fun w : ClosedCollar Q b => w.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun w : ClosedCollar Q b => w.val.2.val :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have htf : Continuous fun w : ClosedCollar Q b => taperFactor Q ‖w.val.1.val‖ := by
      unfold taperFactor
      exact continuous_const.sub (continuous_const.mul (continuous_const.sub (h1.norm.div_const _)))
    exact h1.prodMk ((Complex.continuous_ofReal.comp (htf.inv₀ fun w => (htf_pos w).ne')).mul h2)
  have hcomp : inv ∘ taperCollar Q b = fun z : ClosedCollar Q b => (z.val.1.val, z.val.2.val) := by
    funext z
    apply Prod.ext
    · rfl
    · change (((taperFactor Q ‖z.val.1.val‖)⁻¹ : ℝ) : ℂ) *
        (((taperFactor Q ‖z.val.1.val‖ : ℝ) : ℂ) * z.val.2.val) = z.val.2.val
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (htf_pos z).ne', Complex.ofReal_one, one_mul]
  have hemb : IsEmbedding (fun z : ClosedCollar Q b => (z.val.1.val, z.val.2.val)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp (taperCollar Q b).continuous hinv_cont (hcomp ▸ hemb)

def taperedAnnulus (Q : LevelTree) (b : ℝ) (hb : 0 < b) : C(ClosedCollar Q b, Stage Q 5) :=
  (correctedAnnulus Q b hb).comp (taperCollar Q b)

theorem taperedAnnulus_boundary_contact (Q : LevelTree) (b : ℝ) (hb : 0 < b)
    (z : ClosedCollar Q b) (hz : taperedAnnulus Q b hb z ∈ physicalBoundary Q 5) :
    taperedAnnulus Q b hb z ∈ range (rootMark Q 5) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp z.val.1.property) with hlt | heq
  · exfalso
    obtain ⟨d, hd⟩ := mem_iUnion.mp hz.1
    obtain ⟨v, q, hqb, hqeq⟩ := mem_iUnion.mp hd
    cases hd0 : d.val with
    | zero =>
      have hv : v = rootVertex Q := by
        have h : Vertex Q d.val = Vertex Q 0 := by rw [hd0]
        -- just use generalize on d!
        sorry
      sorry
    | succ d' =>
      have hreg : CassonDesignRealization.ArbitraryTree.nodeBlock Q 0 (rootVertex Q) _ ∈
          CassonDesignRealization.ArbitraryTree.region Q (d' + 1) (cast (by rw [hd0]) v) := by
        -- nodeBlock Q (d'+1) v q ∈ region Q (d'+1) v
        sorry
      exact outerCollar_not_mem_region_depthOne Q _ (depthOneAncestor Q d' _)
        (region_subset_depthOne Q d' _ hreg)
  · let a : RootTorus Q := (⟨z.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, z.val.2)
    have htz : taperCollar Q b z = z := by
      apply Subtype.ext; apply Prod.ext
      · rfl
      · apply Subtype.ext
        have htf : taperFactor Q ‖z.val.1.val‖ = 1 := by
          dsimp [taperFactor]; rw [heq, div_self hR.ne']; ring
        change ((taperFactor Q ‖z.val.1.val‖ : ℝ) : ℂ) * z.val.2.val = z.val.2.val
        rw [htf, Complex.ofReal_one, one_mul]
    refine ⟨a, ?_⟩
    change rootMark Q 5 a = correctedAnnulus Q b hb (taperCollar Q b z)
    rw [htz]
    exact (correctedAnnulus_root Q b hb a z rfl).symm

end Poincare4D.R10X.Verify
