import R10FJointR45
import Lean

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for pref in #["Poincare4D.ExplicitFiniteGeneratorTubes.", "Poincare4D.FiniteKinkGeneratorTubes."] do
    let mut names : Array Name := #[]
    for (n, _) in env.constants.map₁ do
      if n.toString.startsWith pref && !n.isInternal then
        names := names.push n
    logInfo m!"=== {pref} ({names.size}) ==="
    for n in names.qsort (fun a b => a.toString < b.toString) do
      if let some ci := env.find? n then
        logInfo m!"  {n} : {ci.type}"

#print Poincare4D.ExplicitFiniteGeneratorTubes.tube

namespace Poincare4D.R10X.Probe6

open Set Metric Topology Function
open scoped ContinuousMap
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

-- Helper: ancestor at depth 1 of any vertex at depth d+1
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

-- Test: given that outerOpenMap misses explicitAttachMap, derive ALL 3 canonical refutations!
theorem canonical_refutations_of_miss (Q : LevelTree) (hQ : NoTerminalVertices Q)
    (hmiss : ∀ (k : Fin (rootKinks Q)) (u : RootTorus (Q)) (cnt : Fin (rootKinks Q) → ℕ)
      (a : FiniteKinkPorts.OuterTorus (cnt k)) (q : FiniteKinkPlumbing.outerOpen (rootKinks Q)),
      FiniteKinkPlumbing.outerOpenMap (Q.sign 0 (rootVertex Q)) q ≠
        CoreFramedTubeBridge.explicitAttachMap (Q.sign 0 (rootVertex Q)) cnt k a) :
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
  have hR2 : 0 < R / 2 := half_pos hR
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
  have hnot_seam : CF.map z ∉ openSeams Q 5 := by
    intro hseam
    obtain ⟨d, hd⟩ := mem_iUnion.mp hseam
    obtain ⟨a, u, hu⟩ := mem_iUnion.mp hd
    let v : Vertex Q (d.val + 1) := (Q.children d.val).symm a
    have hch : Q.children d.val v = a := (Q.children d.val).apply_symm_apply a
    have hcnt : Q.kinkCount (d.val + 1) v = childCount Q d.val a := rfl
    have hy_reg : (CF.map z).val ∈ CassonDesignRealization.ArbitraryTree.region Q (d.val + 1) v := by
      have htrace := CassonDesignRealization.ArbitraryTree.node_trace Q d.val v
        (fullParameter (Q.kinkCount (d.val + 1) v) u)
      have hval : (CF.map z).val =
          CassonDesignRealization.ArbitraryTree.nodeBlock Q d.val a.1
            (CoreFramedTubeBridge.explicitAttachMap (Q.sign d.val a.1)
              (fun k => childCount Q d.val ⟨a.1, k⟩) a.2 (fullParameter (childCount Q d.val a) u)) :=
        (congrArg Subtype.val hu).symm
      -- Note node_trace uses (fun _ => T.kinkCount (d+1) v) whereas openSeams uses (fun k => childCount T d ⟨a.1, k⟩)
      -- Wait: check if explicitAttachMap depends on count k for other k!
      sorry
    have hy_reg1 : (CF.map z).val ∈
        CassonDesignRealization.ArbitraryTree.region Q 1 (depthOneAncestor Q d.val v) :=
      region_subset_depthOne Q d.val v hy_reg
    let v1 := depthOneAncestor Q d.val v
    have hv1_fst : (Q.children 0 v1).1 = rootVertex Q := Fin.eq_zero _
    have hov := (CassonDesignRealization.ArbitraryTree.node_overlap Q 0 v1 _).mp
      (by
        have h0 : (CF.map z).val = CassonDesignRealization.ArbitraryTree.nodeBlock Q 0
            (Q.children 0 v1).1 _ := by rw [hv1_fst]; rfl
        exact h0 ▸ hy_reg1)
    obtain ⟨a', ha'⟩ := hov
    -- Now compare with outerOpenMap using norm_collarBase!
    sorry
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
        rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; linarith⟩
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

-- Fixed mixedOneChildTree (root has 2 children with both signs; depth ≥ 1 vertices have 1 child)
def mixedWidth : ℕ → ℕ := Nat.casesOn · 1 (fun _ => 2)
def mixedKink : (d : ℕ) → Fin (mixedWidth d) → ℕ :=
  Nat.casesOn (motive := fun d => Fin (mixedWidth d) → ℕ) · (fun _ => 2) (fun _ _ => 1)

def mixedOneChildTree : LevelTree where
  width := mixedWidth
  width_zero := rfl
  kinkCount := mixedKink
  sign d := Nat.casesOn (motive := fun d => (v : Fin (mixedWidth d)) → Fin (mixedKink d v) → Bool) d
    (fun _ k => decide (k.val = 1)) (fun d' v _ => decide (d' % 2 = v.val % 2))
  children d := Nat.casesOn
    (motive := fun d => Fin (mixedWidth (d + 1)) ≃ Σ v : Fin (mixedWidth d), Fin (mixedKink d v)) d
    { toFun := fun x => ⟨(0 : Fin 1), x⟩
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun ⟨v, k⟩ => by
        have hv : v = (0 : Fin 1) := Fin.eq_zero v
        subst hv; rfl }
    (fun _ =>
      { toFun := fun x => ⟨x, (0 : Fin 1)⟩
        invFun := fun p => p.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨v, k⟩ => by
          have hk : k = (0 : Fin 1) := Fin.eq_zero k
          subst hk; rfl })

theorem mixedOneChild_nonterminal : NoTerminalVertices mixedOneChildTree := by
  intro d v
  cases d with
  | zero => exact Nat.zero_lt_succ 1
  | succ _ => exact Nat.zero_lt_succ 0

theorem probe_P_U_inputs_mixed :
    Nonempty (GeometricTower mixedOneChildTree 5) ∧
    Thm51Rows34.R2.BlockPin (sourceHost mixedOneChildTree mixedOneChild_nonterminal) ∧
    R10F.DefinesActual (ActualStableStage.definingData mixedOneChildTree mixedOneChild_nonterminal) :=
  ⟨⟨sourceHost mixedOneChildTree mixedOneChild_nonterminal⟩,
   sourceHostPin mixedOneChildTree mixedOneChild_nonterminal, rfl⟩

end Poincare4D.R10X.Probe6
