import R10FJointR45

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

open Set Metric Topology Function
open scoped ContinuousMap OnePoint

-- Inspect exact defs for canonical-collar boundary contact
#print Poincare4D.FiniteKinkBoundary.outsideGood
#print Poincare4D.MarkedAdjunctionBoundary.quotientSet
#check @Poincare4D.FiniteKinkPlumbing.outsideInclusion
#check @Poincare4D.CoreFramedTubeBridge.explicitAttachMap
#print Poincare4D.CassonDesignRealization.ArbitraryTree.nodeEmbedding._f
#print Poincare4D.CassonDesignRealization.ArbitraryFinite.finitePair

namespace Poincare4D.R10X.Probe3

open FiniteBranchingPlumbingTower (LevelTree Vertex PortIndex rootVertex)
open CoreCassonTarget (NoTerminalVertices rootKinks OpenAttachingRegion standardAttachingMap)
open FiniteKinkPorts (outerRadius outerRadius_pos)
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar)
open PlacementContractR3 PlacementContractR4
open JointAssociation JointAssociationR4 ActualBetaDesign ActualBetaDesignR4
open R10F.Corrected (FramedTower ClosedFrame MarkedStageChoice)
open R10F.Corrected.Model
open R10F.R41 R10F.R42 R10F.R43 R10F.R44 R10F.R45

/-! ### Part 1: CF refutation on pinched RepairedFramedTower -/

def pinchFactor (Q : LevelTree) (r : ℝ) : ℝ :=
  (r - outerRadius (rootKinks Q) / 2) / (outerRadius (rootKinks Q) / 2)

def pinchCollar (Q : LevelTree) :
    C(OpenCollar Q (outerRadius (rootKinks Q) / 2),
      OpenCollar Q (outerRadius (rootKinks Q) / 2)) := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hR2 : 0 < R / 2 := half_pos hR
  refine ⟨fun u => ⟨(u.val.1, ⟨((pinchFactor Q ‖u.val.1.val‖ : ℝ) : ℂ) * u.val.2.val, by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hgt : R / 2 < ‖u.val.1.val‖ := u.property
    have hle : ‖u.val.1.val‖ ≤ R := mem_closedBall_zero_iff.mp u.val.1.property
    have hpf_pos : 0 < pinchFactor Q ‖u.val.1.val‖ := by
      dsimp [pinchFactor]; exact div_pos (sub_pos.mpr hgt) hR2
    have hpf_le : pinchFactor Q ‖u.val.1.val‖ ≤ 1 := by
      dsimp [pinchFactor]; rw [div_le_one hR2]; linarith
    rw [abs_of_pos hpf_pos]
    have h2 : ‖u.val.2.val‖ < normalRadius := mem_ball_zero_iff.mp u.val.2.property
    nlinarith [norm_nonneg u.val.2.val]⟩), u.property⟩, ?_⟩
  have h1 : Continuous fun u : OpenCollar Q (R / 2) => u.val.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun u : OpenCollar Q (R / 2) => u.val.2.val :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  have hpf : Continuous fun u : OpenCollar Q (R / 2) => pinchFactor Q ‖u.val.1.val‖ := by
    unfold pinchFactor
    exact (((continuous_subtype_val.comp h1).norm.sub continuous_const).div_const _)
  exact (h1.prodMk (((Complex.continuous_ofReal.comp hpf).mul h2).subtype_mk _)).subtype_mk _

theorem pinchCollar_embedding (Q : LevelTree) : IsEmbedding (pinchCollar Q) := by
  let R := outerRadius (rootKinks Q)
  have hR2 : 0 < R / 2 := half_pos (outerRadius_pos _)
  let inv : OpenCollar Q (R / 2) → ℂ × ℂ := fun w =>
    (w.val.1.val, ((pinchFactor Q ‖w.val.1.val‖)⁻¹ : ℝ) * w.val.2.val)
  have hinv_cont : Continuous inv := by
    have h1 : Continuous fun w : OpenCollar Q (R / 2) => w.val.1.val :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    have h2 : Continuous fun w : OpenCollar Q (R / 2) => w.val.2.val :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hpf : Continuous fun w : OpenCollar Q (R / 2) => pinchFactor Q ‖w.val.1.val‖ := by
      unfold pinchFactor
      exact ((h1.norm.sub continuous_const).div_const _)
    have hne : ∀ w : OpenCollar Q (R / 2), pinchFactor Q ‖w.val.1.val‖ ≠ 0 := fun w => by
      dsimp [pinchFactor]
      exact (div_pos (sub_pos.mpr w.property) hR2).ne'
    exact h1.prodMk ((Complex.continuous_ofReal.comp (hpf.inv₀ hne)).mul h2)
  have hcomp : inv ∘ pinchCollar Q = fun u : OpenCollar Q (R / 2) => (u.val.1.val, u.val.2.val) := by
    funext u
    apply Prod.ext
    · rfl
    · change (((pinchFactor Q ‖u.val.1.val‖)⁻¹ : ℝ) : ℂ) *
        (((pinchFactor Q ‖u.val.1.val‖ : ℝ) : ℂ) * u.val.2.val) = u.val.2.val
      rw [← mul_assoc, ← Complex.ofReal_mul]
      have hne : pinchFactor Q ‖u.val.1.val‖ ≠ 0 := by
        dsimp [pinchFactor]; exact (div_pos (sub_pos.mpr u.property) hR2).ne'
      rw [inv_mul_cancel₀ hne, Complex.ofReal_one, one_mul]
  have hemb : IsEmbedding (fun u : OpenCollar Q (R / 2) => (u.val.1.val, u.val.2.val)) :=
    (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
  exact IsEmbedding.of_comp (pinchCollar Q).continuous hinv_cont (hcomp ▸ hemb)

def pinchedRepairedFramedTower (Q : LevelTree) : RepairedFramedTower (Stage Q 5) Q := by
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  let F₀ := frameOnCorrectedStage Q (R / 2) (half_pos hR) (half_lt_self hR)
  exact {
    base := {
      intoLevel := ContinuousMap.id _
      tower_embedding := IsClosedEmbedding.id
      cut := R / 2
      cut_pos := half_pos hR
      cut_lt := half_lt_self hR
      frame := F₀.frame.comp (pinchCollar Q)
      frame_embedding := F₀.frame_embedding.comp (pinchCollar_embedding Q)
      frame_root := fun a x hx => by
        have hpx : pinchCollar Q x = x := by
          apply Subtype.ext; apply Prod.ext
          · rfl
          · apply Subtype.ext
            have hn : ‖x.val.1.val‖ = R := by
              have hb : x.val.1.val = a.1.val := congrArg (fun z : OpenHandle Q => z.1.val) hx
              rw [hb, mem_sphere_zero_iff_norm.mp a.1.property]
            have hpf : pinchFactor Q ‖x.val.1.val‖ = 1 := by
              dsimp [pinchFactor]; rw [hn]; field_simp [(half_pos hR).ne']; ring
            change ((pinchFactor Q ‖x.val.1.val‖ : ℝ) : ℂ) * x.val.2.val = x.val.2.val
            rw [hpf, Complex.ofReal_one, one_mul]
        change F₀.frame (pinchCollar Q x) = F₀.intoLevel (rootOpen Q 5 a)
        rw [hpx]
        exact F₀.frame_root a x hx }
    frame_in_tower := fun y _ => ⟨y, rfl⟩ }

theorem pinched_closedFrame_empty (Q : LevelTree) :
    IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower Q)) := by
  refine ⟨fun A => ?_⟩
  let R := outerRadius (rootKinks Q)
  have hR : 0 < R := outerRadius_pos _
  have hR2 : 0 < R / 2 := half_pos hR
  have hcut : A.closedCut < R / 2 := A.closedCut_lt
  have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  let cR2 : ℂ := ((R / 2 : ℝ) : ℂ)
  have hcR2 : ‖cR2‖ = R / 2 := by
    dsimp [cR2]; rw [Complex.norm_real, Real.norm_of_nonneg hR2.le]
  let p0 : ClosedCollar Q A.closedCut :=
    ⟨(⟨cR2, mem_closedBall_zero_iff.mpr (by rw [hcR2]; linarith)⟩,
      ⟨0, mem_closedBall_self hnr.le⟩),
     by change A.closedCut ≤ ‖cR2‖; rw [hcR2]; exact hcut.le⟩
  let p1 : ClosedCollar Q A.closedCut :=
    ⟨(⟨cR2, mem_closedBall_zero_iff.mpr (by rw [hcR2]; linarith)⟩,
      ⟨((normalRadius / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hnr).le]; linarith)⟩),
     by change A.closedCut ≤ ‖cR2‖; rw [hcR2]; exact hcut.le⟩
  have hpne : p0 ≠ p1 := by
    intro h
    have h2 := congrArg (fun z : ClosedCollar Q A.closedCut => z.val.2.val) h
    change (0 : ℂ) = ((normalRadius / 2 : ℝ) : ℂ) at h2
    exact (Complex.ofReal_ne_zero.mpr (half_pos hnr).ne') h2.symm
  let rseq (n : ℕ) : ℝ := R / 2 + (R / 2) / ((n : ℝ) + 2)
  have hr_gt (n : ℕ) : R / 2 < rseq n := by
    dsimp [rseq]; linarith [div_pos hR2 (show (0 : ℝ) < (n : ℝ) + 2 by positivity)]
  have hr_le (n : ℕ) : rseq n ≤ R := by
    dsimp [rseq]
    have h1 : (R / 2) / ((n : ℝ) + 2) ≤ R / 2 :=
      div_le_self hR2.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hr_pos (n : ℕ) : 0 < rseq n := hR2.trans (hr_gt n)
  let u (n : ℕ) : OpenCollar Q (R / 2) :=
    ⟨(⟨(rseq n : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_le n)⟩,
      ⟨0, mem_ball_self hnr⟩),
     by change R / 2 < ‖(rseq n : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_gt n⟩
  let v (n : ℕ) : OpenCollar Q (R / 2) :=
    ⟨(⟨(rseq n : ℂ), mem_closedBall_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_le n)⟩,
      ⟨((normalRadius / 2 : ℝ) : ℂ), mem_ball_zero_iff.mpr (by
        rw [Complex.norm_real, Real.norm_of_nonneg (half_pos hnr).le]; linarith)⟩),
     by change R / 2 < ‖(rseq n : ℂ)‖; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]; exact hr_gt n⟩
  have hr_tend : Filter.Tendsto rseq Filter.atTop (𝓝 (R / 2)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (R / 2) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [rseq] using tendsto_const_nhds.add h0
  have hcr_tend : Filter.Tendsto (fun n : ℕ => (rseq n : ℂ)) Filter.atTop (𝓝 cR2) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
  have hu_tend : Filter.Tendsto (fun n => A.restrict (u n)) Filter.atTop (𝓝 p0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    exact ⟨tendsto_subtype_rng.mpr hcr_tend, tendsto_const_nhds⟩
  have hv_tend : Filter.Tendsto (fun n => A.restrict (v n)) Filter.atTop (𝓝 p1) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    exact ⟨tendsto_subtype_rng.mpr hcr_tend, tendsto_const_nhds⟩
  have hMu : Filter.Tendsto (fun n => A.map (A.restrict (u n))) Filter.atTop (𝓝 (A.map p0)) :=
    A.map.continuous.continuousAt.tendsto.comp hu_tend
  have hMv : Filter.Tendsto (fun n => A.map (A.restrict (v n))) Filter.atTop (𝓝 (A.map p1)) :=
    A.map.continuous.continuousAt.tendsto.comp hv_tend
  let q0 : ClosedCollar Q ((R / 2) / 2) :=
    ⟨(⟨cR2, mem_closedBall_zero_iff.mpr (by rw [hcR2]; linarith)⟩,
      ⟨0, mem_closedBall_self hnr.le⟩),
     by change (R / 2) / 2 ≤ ‖cR2‖; rw [hcR2]; linarith⟩
  have hpu_tend : Filter.Tendsto
      (fun n => collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (u n)))
      Filter.atTop (𝓝 q0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    refine ⟨tendsto_subtype_rng.mpr hcr_tend, ?_⟩
    rw [tendsto_subtype_rng]
    simp [pinchCollar, collarRestriction, u, q0]
  have hpv_tend : Filter.Tendsto
      (fun n => collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (v n)))
      Filter.atTop (𝓝 q0) := by
    rw [tendsto_subtype_rng, Prod.tendsto_iff]
    refine ⟨tendsto_subtype_rng.mpr hcr_tend, ?_⟩
    rw [tendsto_subtype_rng]
    have hpf0 : Filter.Tendsto (fun n => pinchFactor Q ‖(rseq n : ℂ)‖) Filter.atTop (𝓝 0) := by
      have : (fun n => pinchFactor Q ‖(rseq n : ℂ)‖) = fun n => (rseq n - R / 2) / (R / 2) := by
        funext n; dsimp [pinchFactor]; rw [Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]
      rw [this]
      have hsub : Filter.Tendsto (fun n => rseq n - R / 2) Filter.atTop (𝓝 (R / 2 - R / 2)) :=
        hr_tend.sub tendsto_const_nhds
      rw [sub_self] at hsub
      simpa using hsub.div_const (R / 2)
    have hmul : Filter.Tendsto
        (fun n => ((pinchFactor Q ‖(rseq n : ℂ)‖ : ℝ) : ℂ) * ((normalRadius / 2 : ℝ) : ℂ))
        Filter.atTop (𝓝 (((0 : ℝ) : ℂ) * ((normalRadius / 2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp hpf0).mul tendsto_const_nhds
    simpa [pinchCollar, collarRestriction, v, q0] using hmul
  have hMu' : Filter.Tendsto (fun n => A.map (A.restrict (u n))) Filter.atTop
      (𝓝 (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0)) := by
    have heq : (fun n => A.map (A.restrict (u n))) =
        (fun n => correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)
          (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (u n)))) := by
      funext n; exact A.frame_eq (u n)
    rw [heq]
    exact (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)).continuous.continuousAt.tendsto.comp hpu_tend
  have hMv' : Filter.Tendsto (fun n => A.map (A.restrict (v n))) Filter.atTop
      (𝓝 (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0)) := by
    have heq : (fun n => A.map (A.restrict (v n))) =
        (fun n => correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)
          (collarRestriction Q ((R / 2) / 2) (R / 2) (half_lt_self hR2) (pinchCollar Q (v n)))) := by
      funext n; exact A.frame_eq (v n)
    rw [heq]
    exact (correctedAnnulus Q ((R / 2) / 2) (half_pos hR2)).continuous.continuousAt.tendsto.comp hpv_tend
  have heq0 : A.map p0 = correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0 :=
    tendsto_nhds_unique hMu hMu'
  have heq1 : A.map p1 = correctedAnnulus Q ((R / 2) / 2) (half_pos hR2) q0 :=
    tendsto_nhds_unique hMv hMv'
  exact hpne (A.embedding.injective (heq0.trans heq1.symm))

/-! ### Part 2: Universal triviality of OrderedAssociation T -/

def treeAncestor (T : LevelTree) (d : ℕ) : ∀ k : ℕ, Vertex T (d + k) → Vertex T d :=
  Nat.rec (motive := fun k => Vertex T (d + k) → Vertex T d)
    id (fun k ih w => ih (T.children (d + k) w).1)

abbrev SubVertex (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) :=
  { w : Vertex T (d + k) // treeAncestor T d k w = v }

def subWidth (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) : ℕ :=
  letI := Classical.decPred (fun w : Vertex T (d + k) => treeAncestor T d k w = v)
  Nat.casesOn (motive := fun _ => ℕ) k 1 (fun k' =>
    letI := Classical.decPred (fun w : Vertex T (d + (k' + 1)) => treeAncestor T d (k' + 1) w = v)
    Fintype.card (SubVertex T d v (k' + 1)))

def subEquiv (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) :
    Fin (subWidth T d v k) ≃ SubVertex T d v k :=
  Nat.casesOn (motive := fun k => Fin (subWidth T d v k) ≃ SubVertex T d v k) k
    { toFun := fun _ => ⟨v, rfl⟩
      invFun := fun _ => (0 : Fin 1)
      left_inv := fun i => (Fin.eq_zero i).symm
      right_inv := fun ⟨w, hw⟩ => Subtype.ext hw.symm }
    (fun k' =>
      letI := Classical.decPred (fun w : Vertex T (d + (k' + 1)) => treeAncestor T d (k' + 1) w = v)
      (Fintype.equivFin (SubVertex T d v (k' + 1))).symm)

def subChildren (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ) :
    Fin (subWidth T d v (k + 1)) ≃
      Σ u : Fin (subWidth T d v k), Fin (T.kinkCount (d + k) (subEquiv T d v k u).val) :=
  (subEquiv T d v (k + 1)).trans
    (({ toFun := fun w =>
          let p := T.children (d + k) w.val
          ⟨⟨p.1, w.property⟩, p.2⟩
        invFun := fun p =>
          ⟨(T.children (d + k)).symm ⟨p.1.val, p.2⟩, by
            change treeAncestor T d k (T.children (d + k) ((T.children (d + k)).symm ⟨p.1.val, p.2⟩)).1 = v
            rw [(T.children (d + k)).apply_symm_apply]
            exact p.1.property⟩
        left_inv := fun w => Subtype.ext ((T.children (d + k)).symm_apply_apply w.val)
        right_inv := fun ⟨⟨u, hu⟩, port⟩ => by
          have h := (T.children (d + k)).apply_symm_apply ⟨u, port⟩
          refine Sigma.ext (Subtype.ext (congrArg Sigma.fst h)) ?_
          have h2 : HEq (T.children (d + k) ((T.children (d + k)).symm ⟨u, port⟩)).2 port := by
            rw [h]
          exact h2 } : SubVertex T d v (k + 1) ≃
        Σ u : SubVertex T d v k, Fin (T.kinkCount (d + k) u.val)).trans
      { toFun := fun ⟨q, port⟩ =>
          ⟨(subEquiv T d v k).symm q,
           cast (congrArg (fun x : SubVertex T d v k => Fin (T.kinkCount (d + k) x.val))
             ((subEquiv T d v k).apply_symm_apply q).symm) port⟩
        invFun := fun ⟨u, port⟩ => ⟨subEquiv T d v k u, port⟩
        left_inv := fun ⟨q, port⟩ => by
          refine Sigma.ext ((subEquiv T d v k).apply_symm_apply q) ?_
          exact cast_heq _ _
        right_inv := fun ⟨u, port⟩ => by
          refine Sigma.ext ((subEquiv T d v k).symm_apply_apply u) ?_
          have hq : subEquiv T d v k ((subEquiv T d v k).symm (subEquiv T d v k u)) = subEquiv T d v k u :=
            (subEquiv T d v k).apply_symm_apply _
          exact cast_heq _ _ })

def subtree (T : LevelTree) (d : ℕ) (v : Vertex T d) : LevelTree where
  width k := subWidth T d v k
  width_zero := rfl
  kinkCount k u := T.kinkCount (d + k) (subEquiv T d v k u).val
  sign k u := T.sign (d + k) (subEquiv T d v k u).val
  children k := subChildren T d v k

theorem subtree_nonterminal (T : LevelTree) (hT : NoTerminalVertices T) (d : ℕ) (v : Vertex T d) :
    NoTerminalVertices (subtree T d v) :=
  fun k u => hT (d + k) (subEquiv T d v k u).val

private theorem step_mk_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) {k₁ : Fin n₁} {k₂ : Fin n₂}
    (hk : HEq k₁ k₂) {b₁ b₂ : Bool} (hb : b₁ = b₂) :
    IdealDesign.Step.mk n₁ k₁ b₁ = IdealDesign.Step.mk n₂ k₂ b₂ := by
  subst hn; subst hk; subst hb; rfl

theorem subtree_vertexPath (T : LevelTree) (d : ℕ) (v : Vertex T d) (k : ℕ)
    (u : Vertex (subtree T d v) k) :
    IdealAdapter.vertexPath T (d + k) (subEquiv T d v k u).val =
      IdealAdapter.vertexPath T d v ++ IdealAdapter.vertexPath (subtree T d v) k u := by
  induction k with
  | zero =>
    have hu : (subEquiv T d v 0 u).val = v := rfl
    rw [hu]
    simp [IdealAdapter.vertexPath]
  | succ k ih =>
    let w := (subEquiv T d v (k + 1) u).val
    let p := T.children (d + k) w
    let q : SubVertex T d v k := ⟨p.1, (subEquiv T d v (k + 1) u).property⟩
    let u0 : Vertex (subtree T d v) k := (subEquiv T d v k).symm q
    have hpar_sub : IdealAdapter.parent (subtree T d v) k u = u0 := rfl
    have hq_eq : subEquiv T d v k u0 = q := (subEquiv T d v k).apply_symm_apply q
    have hpar_val : (subEquiv T d v k u0).val = p.1 := congrArg Subtype.val hq_eq
    have hstep : IdealAdapter.vertexStep (subtree T d v) k u = IdealAdapter.vertexStep T (d + k) w := by
      unfold IdealAdapter.vertexStep
      dsimp only [subtree, subChildren, Equiv.trans_apply]
      apply step_mk_congr (congrArg (T.kinkCount (d + k)) hpar_val)
      · exact cast_heq _ _
      · generalize hx : subEquiv T d v k u0 = x
        have hxq : x = q := hx.symm.trans hq_eq
        cases hxq
        rfl
    change IdealAdapter.vertexPath T ((d + k) + 1) w = _
    rw [IdealAdapter.vertexPath_succ, IdealAdapter.vertexPath_succ, hpar_sub, hstep]
    change IdealAdapter.vertexPath T (d + k) p.1 ++ _ = _
    rw [← hpar_val, ih u0, List.append_assoc]

private theorem vertexPath_cast (T : LevelTree) {n m : ℕ} (h : n = m) (i : Vertex T n) :
    IdealAdapter.vertexPath T n i =
      IdealAdapter.vertexPath T m (Equiv.cast (congrArg (fun k => Vertex T k) h) i) := by
  subst h; rfl

def constantOrderedAssociation (T : LevelTree) (hT : NoTerminalVertices T) :
    OrderedAssociation T where
  base_infinite := hT
  trees := fun _ => T
  infinite := fun _ => hT
  prefix_coherent := fun _ _ _ _ => rfl
  top := fun _ _ _ => rfl
  count := fun e => T.width (startDepth e)
  rootOrder := fun _ => Equiv.refl _
  packageTree := fun e i => subtree T (startDepth e) i
  package_infinite := fun e i => subtree_nonterminal T hT (startDepth e) i
  generatorCount := fun e => T.width (ActualAlphaDesign.blockDepth e)
  generatorOrder := fun e =>
    have hlen : ActualAlphaDesign.blockDepth e = startDepth e + 6 := by
      simp [ActualAlphaDesign.blockDepth, startDepth]; omega
    (Equiv.cast (congrArg (fun k => Vertex T k) hlen)).trans
      (({ toFun := fun w => ⟨treeAncestor T (startDepth e) 6 w, ⟨w, rfl⟩⟩
          invFun := fun p => p.2.val
          left_inv := fun _ => rfl
          right_inv := fun ⟨i, ⟨w, hw⟩⟩ => by subst hw; rfl } :
          Vertex T (startDepth e + 6) ≃
            Σ i : Vertex T (startDepth e), SubVertex T (startDepth e) i 6).trans
        (Equiv.sigmaCongrRight fun i =>
          (subEquiv T (startDepth e) i 6).symm.trans ((subtree T (startDepth e) i).children 5)))
  terminalOrder := fun _ => Equiv.refl _
  childOrder := fun e b =>
    Equiv.cast (congrArg (fun k => Vertex T k) (by simp [startDepth, ActualAlphaDesign.blockDepth]))
  local_paths := by
    intro e d _
    ext p; simp only [mem_range, mem_iUnion, mem_image]
    constructor
    · rintro ⟨w, rfl⟩
      let i := treeAncestor T (startDepth e) d w
      let u := (subEquiv T (startDepth e) i d).symm ⟨w, rfl⟩
      refine ⟨i, IdealAdapter.vertexPath (subtree T (startDepth e) i) d u, ⟨u, rfl⟩, ?_⟩
      have h := subtree_vertexPath T (startDepth e) i d u
      have hw : (subEquiv T (startDepth e) i d u).val = w :=
        congrArg Subtype.val ((subEquiv T (startDepth e) i d).apply_symm_apply ⟨w, rfl⟩)
      exact h.symm.trans (congrArg (IdealAdapter.vertexPath T (startDepth e + d)) hw)
    · rintro ⟨i, _, ⟨u, rfl⟩, rfl⟩
      exact ⟨(subEquiv T (startDepth e) i d u).val, subtree_vertexPath T (startDepth e) i d u⟩
  terminal_path := by
    intro e j
    have hlen : ActualAlphaDesign.blockDepth e = startDepth e + 6 := by
      simp [ActualAlphaDesign.blockDepth, startDepth]; omega
    let w : Vertex T (startDepth e + 6) := Equiv.cast (congrArg (fun k => Vertex T k) hlen) j
    let i := treeAncestor T (startDepth e) 6 w
    let u := (subEquiv T (startDepth e) i 6).symm ⟨w, rfl⟩
    have hcast := vertexPath_cast T hlen j
    have hsub := subtree_vertexPath T (startDepth e) i 6 u
    have hw : (subEquiv T (startDepth e) i 6 u).val = w :=
      congrArg Subtype.val ((subEquiv T (startDepth e) i 6).apply_symm_apply ⟨w, rfl⟩)
    have hinv : ((subtree T (startDepth e) i).children 5).symm
        ((subtree T (startDepth e) i).children 5 u) = u :=
      ((subtree T (startDepth e) i).children 5).symm_apply_apply u
    change IdealAdapter.vertexPath T (ActualAlphaDesign.blockDepth e) j =
      IdealAdapter.vertexPath T (startDepth e) i ++
        IdealAdapter.vertexPath (subtree T (startDepth e) i) 6
          (((subtree T (startDepth e) i).children 5).symm ((subtree T (startDepth e) i).children 5 u))
    rw [hinv, ← hsub, hw]
    exact hcast
  child_path := by
    intro e b i
    have hlen : startDepth (e ++ [b]) = ActualAlphaDesign.blockDepth e := by
      simp [startDepth, ActualAlphaDesign.blockDepth]
    exact vertexPath_cast T hlen i

/-! ### Part 3: Bind emptiness under valid collar-shrinking restriction of M -/

def shrinkBetaPresentation {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (c : ℝ) (hc_gt : B.cut < c)
    (hc_lt : c < outerRadius (rootKinks T)) : BetaPresentationR4 D where
  design := B.design
  design_closed := B.design_closed
  frontier_in_design := B.frontier_in_design
  negative_in_design := B.negative_in_design
  disk := B.disk
  disk_embedding := B.disk_embedding
  disk_flat := B.disk_flat
  disk_disjoint := B.disk_disjoint
  disk_in_design := B.disk_in_design
  cut := c
  cut_pos := B.cut_pos.trans hc_gt
  cut_lt := hc_lt
  collar := B.collar.comp ⟨fun u => ⟨u.val, hc_gt.trans u.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  collar_embedding := B.collar_embedding.comp
    (IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val IsEmbedding.subtypeVal)
  collar_root := fun a x hx => B.collar_root a ⟨x.val, hc_gt.trans x.property⟩ hx
  collar_in_design := fun x => B.collar_in_design ⟨x.val, hc_gt.trans x.property⟩

def shrinkMeetingR4 {T : LevelTree} {O : OrderedAssociation T} {D : SBDefiningData T}
    {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y) (c : ℝ) (hc_gt : M.B.cut < c)
    (hc_lt : c < outerRadius (rootKinks T)) : MeetingR4 O D Y where
  θ := M.θ
  admissible := M.admissible
  B := shrinkBetaPresentation M.B c hc_gt hc_lt
  qA := M.qA
  alpha_exact := M.alpha_exact
  f := M.f
  f_rep := M.f_rep
  g := M.g
  g_embedding := M.g_embedding
  g_range := M.g_range
  r := M.r
  representative := M.representative
  designLift := M.designLift.comp ⟨fun u => ⟨u.val, hc_gt.trans u.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  collar_protected := fun v => M.collar_protected ⟨v.val, hc_gt.trans v.property⟩
  collar_lift := fun v => M.collar_lift ⟨v.val, hc_gt.trans v.property⟩
  diskIndex := M.diskIndex
  disk_carrier := M.disk_carrier
  diskParam := M.diskParam
  diskParam_range := M.diskParam_range
  disk_transport := M.disk_transport
  gapIndex := M.gapIndex
  hole_frontier_carrier := M.hole_frontier_carrier
  gap_frontier := M.gap_frontier

theorem exists_meeting_empty_fullCollarBinding {N : Type} [TopologicalSpace N]
    {Q : LevelTree} {hQ : NoTerminalVertices Q} (F : FramedTower N Q)
    (S : R41.SourceChoice Q hQ) (A : MarkedStageChoice F) (L : R41.CollarLift A.collar S.source)
    (O : OrderedAssociation S.source.tree) (M : R10F.MeetingChoice O S.source.defining) :
    ∃ M' : R10F.MeetingChoice O S.source.defining,
      IsEmpty (letI := M'.metric; R41.FullCollarBinding M'.meeting (R41.placementOf A S.source L)) := by
  letI := M.metric
  let p := R41.placementOf A S.source L
  by_cases h : Nonempty (R41.FullCollarBinding M.meeting p)
  · obtain ⟨Bind⟩ := h
    let RQ := outerRadius (rootKinks Q)
    let RT := outerRadius (rootKinks S.source.tree)
    have hRQ : 0 < RQ := outerRadius_pos _
    have hmid_gt : F.cut < (F.cut + RQ) / 2 := by linarith [F.cut_lt]
    have hmid_lt : (F.cut + RQ) / 2 < RQ := by linarith [F.cut_lt]
    have hmid_pos : 0 < (F.cut + RQ) / 2 := F.cut_pos.trans hmid_gt
    have hnr : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
    let x0 : OpenCollar Q F.cut :=
      ⟨(⟨(((F.cut + RQ) / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.mpr (by
          rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le]; exact hmid_lt.le)⟩,
        ⟨0, mem_ball_self hnr⟩),
       by change F.cut < ‖(((F.cut + RQ) / 2 : ℝ) : ℂ)‖
          rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le]; exact hmid_gt⟩
    let v0 := Bind.delta x0
    have hv0_lt : ‖v0.val.1.val‖ < RT := by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp v0.val.1.property) ?_
      intro heq
      let a' : OpenAttachingRegion S.source.tree :=
        (⟨v0.val.1.val, mem_sphere_zero_iff_norm.mpr heq⟩, v0.val.2)
      have hcol : (M.meeting.B.collar v0).val = S.source.defining.openAttaching a' :=
        M.meeting.B.collar_root a' v0 (Prod.ext rfl rfl)
      have hmem : p.collar x0 ∈ M.meeting.B.negativeFace := by
        rw [Bind.collar_model x0]
        exact ⟨a', hcol⟩
      rw [← attaching_range_eq_negative A S.source L S.defining_actual M.meeting.B] at hmem
      obtain ⟨a, ha⟩ := hmem
      have hx_eq : x0 = F.rootInCollar a := p.collar_embedding.injective ha.symm
      have hnorm : ‖x0.val.1.val‖ = RQ := by
        rw [hx_eq]
        exact mem_sphere_zero_iff_norm.mp a.1.property
      change ‖(((F.cut + RQ) / 2 : ℝ) : ℂ)‖ = RQ at hnorm
      rw [Complex.norm_real, Real.norm_of_nonneg hmid_pos.le] at hnorm
      linarith
    let c : ℝ := (‖v0.val.1.val‖ + RT) / 2
    have hc_gt : M.meeting.B.cut < c := by dsimp [c]; linarith [v0.property]
    have hc_v0 : ‖v0.val.1.val‖ < c := by dsimp [c]; linarith
    have hc_lt : c < RT := by dsimp [c]; linarith
    let M' : R10F.MeetingChoice O S.source.defining :=
      ⟨M.space, M.metric, shrinkMeetingR4 M.meeting c hc_gt hc_lt⟩
    refine ⟨M', ⟨fun Bind' => ?_⟩⟩
    have heq_col : M.meeting.B.collar v0 =
        M.meeting.B.collar ⟨(Bind'.delta x0).val, hc_gt.trans (Bind'.delta x0).property⟩ :=
      (Bind.collar_model x0).symm.trans (Bind'.collar_model x0)
    have heq_v : v0.val = (Bind'.delta x0).val :=
      congrArg Subtype.val (M.meeting.B.collar_embedding.injective heq_col)
    have hgt : c < ‖v0.val.1.val‖ := by
      rw [heq_v]; exact (Bind'.delta x0).property
    linarith
  · exact ⟨M, not_nonempty_iff.mp h⟩

/-! ### Part 4: SphereResidualOn invariance under s and t -/

theorem sphereResidualOn_invariant_t {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (s : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t₁ t₂ : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s t₁ ↔ SphereResidualOn B s t₂ := by
  have hcomp (t₁ t₂ : B.SphereQuotient ≃ₜ DiagramSphere) :
      SphereResidualOn B s t₁ → SphereResidualOn B s t₂ := by
    intro ⟨hL, hN⟩
    let φ : DiagramSphere ≃ₜ DiagramSphere := t₁.symm.trans t₂
    have hmap : ∀ x, betaSphereMapR4 B s t₂ x = φ (betaSphereMapR4 B s t₁ x) := fun x => by
      change t₂ (B.sphereQ (s.symm x)) = t₂ (t₁.symm (t₁ (B.sphereQ (s.symm x))))
      rw [t₁.symm_apply_apply]
    constructor
    · intro δ hδ
      have hsub : LargeFiberValues (betaSphereMapR4 B s t₂) δ ⊆
          φ '' LargeFiberValues (betaSphereMapR4 B s t₁) δ := by
        rintro y ⟨x, x', hx, hx', hd⟩
        refine ⟨betaSphereMapR4 B s t₁ x, ⟨x, x', rfl, ?_, hd⟩, (hmap x).symm.trans hx⟩
        exact φ.injective ((hmap x').symm.trans (hx'.trans (hx.symm.trans (hmap x))))
      exact ((hL δ hδ).image φ).subset hsub
    · have hsing : SingularValues (betaSphereMapR4 B s t₂) =
          φ '' SingularValues (betaSphereMapR4 B s t₁) := by
        ext y
        constructor
        · rintro ⟨x, x', hne, hx, hx'⟩
          refine ⟨betaSphereMapR4 B s t₁ x, ⟨x, x', hne, rfl, ?_⟩, (hmap x).symm.trans hx⟩
          exact φ.injective ((hmap x').symm.trans (hx'.trans (hx.symm.trans (hmap x))))
        · rintro ⟨z, ⟨x, x', hne, rfl, hz'⟩, rfl⟩
          exact ⟨x, x', hne, hmap x, (hmap x').trans (congrArg φ hz')⟩
      rw [hsing]
      change interior (closure (φ '' SingularValues (betaSphereMapR4 B s t₁))) = ∅
      rw [← φ.image_closure, ← φ.image_interior]
      have : interior (closure (SingularValues (betaSphereMapR4 B s t₁))) = ∅ := hN
      rw [this, image_empty]
  exact ⟨hcomp t₁ t₂, hcomp t₂ t₁⟩

theorem sphereResidualOn_invariant_s {T : LevelTree} {D : SBDefiningData T}
    (B : BetaPresentationR4 D) (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere)
    (t : B.SphereQuotient ≃ₜ DiagramSphere) :
    SphereResidualOn B s₁ t ↔ SphereResidualOn B s₂ t := by
  have hcomp (s₁ s₂ : OnePoint B.Interior ≃ₜ DiagramSphere) :
      SphereResidualOn B s₁ t → SphereResidualOn B s₂ t := by
    intro ⟨hL, hN⟩
    let ψ : DiagramSphere ≃ₜ DiagramSphere := s₂.symm.trans s₁
    have hmap : ∀ x, betaSphereMapR4 B s₂ t x = betaSphereMapR4 B s₁ t (ψ x) := fun x => by
      change t (B.sphereQ (s₂.symm x)) = t (B.sphereQ (s₁.symm (s₁ (s₂.symm x))))
      rw [s₁.symm_apply_apply]
    constructor
    · intro δ hδ
      haveI : CompactSpace DiagramSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
      have huc : UniformContinuous ψ.symm := CompactSpace.uniformContinuous_of_continuous ψ.symm.continuous
      obtain ⟨η, hη, hη_dist⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
      refine (hL η hη).subset ?_
      rintro y ⟨x, x', hx, hx', hd⟩
      refine ⟨ψ x, ψ x', (hmap x).symm.trans hx, (hmap x').symm.trans hx', ?_⟩
      by_contra hlt
      push Not at hlt
      have := hη_dist hlt
      rw [ψ.symm_apply_apply, ψ.symm_apply_apply] at this
      linarith
    · have hsing : SingularValues (betaSphereMapR4 B s₂ t) =
          SingularValues (betaSphereMapR4 B s₁ t) := by
        ext y
        constructor
        · rintro ⟨x, x', hne, hx, hx'⟩
          exact ⟨ψ x, ψ x', fun h => hne (ψ.injective h), (hmap x).symm.trans hx, (hmap x').symm.trans hx'⟩
        · rintro ⟨u, v, hne, hu, hv⟩
          exact ⟨ψ.symm u, ψ.symm v, fun h => hne (ψ.symm.injective h),
            (hmap _).trans (by rw [ψ.apply_symm_apply]; exact hu),
            (hmap _).trans (by rw [ψ.apply_symm_apply]; exact hv)⟩
      rwa [hsing]
  exact ⟨hcomp s₁ s₂, hcomp s₂ s₁⟩

end Poincare4D.R10X.Probe3
