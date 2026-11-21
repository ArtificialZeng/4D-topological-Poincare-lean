import R3CB8SelectedPush
import B7WholeExteriorPieces
import B7ExteriorComparison
import B7ExteriorVanKampen
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
open Set Metric Topology
open scoped ContinuousMap

namespace Poincare4D.Row34R31
open FiniteBranchingPlumbingTower (LevelTree PortIndex)
open PlacementContractR3 Thm51Rows34
open Thm51Rows34.R2 (BlockPin)
open Row4Design
open Row34R3 (actualCollarTorusPush radialTorusTrack nodeBlock_distant_ne)
open B7Theorem42Actual
open CassonDesignRealization.ArbitraryTree (nodeBlock)
open GlobalSelfPlumbing (normalRadius portRadius)

private def terminalCapBox : Set (ℂ × ℂ) :=
  closedBall 0 normalRadius ×ˢ closedBall 0 ThreeStageMeridian.faceRadius

private theorem terminalCapBox_convex : Convex ℝ terminalCapBox :=
  (convex_closedBall _ _).prod (convex_closedBall _ _)

private theorem terminalCapBox_nonempty : terminalCapBox.Nonempty :=
  ⟨(0,0),by
    change (0:ℂ) ∈ closedBall 0 normalRadius ∧ (0:ℂ) ∈ closedBall 0 ThreeStageMeridian.faceRadius
    simp [normalRadius,ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,portRadius]⟩

private def realization (Q : LevelTree) (a : PortIndex Q 3) :
    C(↥terminalCapBox, Block (Q.sign 3 a.1)) := by
  let H := KinkyPlumbing.closedPlumbingHomeomorph (Q.sign 3 a.1 a.2)
    (by norm_num [normalRadius,portRadius] : normalRadius ≤ portRadius)
  have hsubset : terminalCapBox ⊆ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    refine Or.inr ⟨mem_closedBall_zero_iff.mp hx, (mem_closedBall_zero_iff.mp hy).trans ?_⟩
    norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]
  exact ⟨fun p => FiniteKinkPlumbing.localInclusion (Q.sign 3 a.1) a.2 (H.symm (inclusion hsubset p)),
    (FiniteKinkPlumbing.isClosedEmbedding_localInclusion _ _).continuous.comp
      (H.symm.continuous.comp (continuous_inclusion hsubset))⟩

private def capPatch (Q : LevelTree) (a : PortIndex Q 3) : C(↥terminalCapBox, Stage Q 3) :=
  (blockIn Q 3 3 le_rfl a.1).comp (realization Q a)

private def capPhase (t : unitInterval) : C(S1 × S1,↥terminalCapBox) := by
  let r := normalRadius * (1 - (1/2 : ℝ)*(t : ℝ))
  have hhalf : (1/2 : ℝ)*(t : ℝ) ≤ 1/2 :=
    mul_le_of_le_one_right (by norm_num) t.property.2
  have hnon : 0 ≤ (1/2 : ℝ)*(t : ℝ) := mul_nonneg (by norm_num) t.property.1
  have hbound (p : S1 × S1) :
      (r • (p.1 : ℂ),ThreeStageMeridian.faceRadius • (p.2 : ℂ)) ∈ terminalCapBox := by
    constructor
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg
        (mul_nonneg (by norm_num [normalRadius]) (by linarith)),
        mem_sphere_zero_iff_norm.mp p.1.property,mul_one]
      exact mul_le_of_le_one_right (by norm_num [normalRadius]) (by linarith)
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg
        (by norm_num [ThreeStageMeridian.faceRadius,BoundaryPeriodicLocal.gap,normalRadius,portRadius]),
        mem_sphere_zero_iff_norm.mp p.2.property,mul_one]
  exact ⟨fun p => ⟨_,hbound p⟩,((continuous_const.smul (continuous_subtype_val.comp continuous_fst)).prodMk
    (continuous_const.smul (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

private theorem capPhase_read (Q : LevelTree) (a : PortIndex Q 3) (t : unitInterval) (p : S1 × S1) :
    capPatch Q a (capPhase t p) = radialTorusTrack Q 3 3 le_rfl a
      (by norm_num : 0 < (1/2 : ℝ)) (by norm_num) (t,p) := rfl

private abbrev whichBranch (Q : LevelTree) (a : PortIndex Q 3) := rootPortOf Q 2 a.1

private theorem capPatch_in_branch (Q : LevelTree) (a : PortIndex Q 3) (p : ↥terminalCapBox) :
    capPatch Q a p ∈ branchSet Q 2 (whichBranch Q a) := by
  change blockIn Q 3 3 le_rfl a.1 (realization Q a p) ∈ _
  exact mem_iUnion.mpr ⟨(2 : Fin 3),mem_iUnion.mpr ⟨a.1,mem_iUnion.mpr ⟨rfl,mem_range_self _⟩⟩⟩

private theorem capPatch_off_branchCore {Q : LevelTree} (G : GeometricTower Q 3)
    (pin : BlockPin G) (a : PortIndex Q 3) (p : ↥terminalCapBox) :
    capPatch Q a p ∉ B7A.into Q (whichBranch Q a) 2 '' lowerSpine
      (theorem42Branches G pin (whichBranch Q a)).tower.spines 0 := by
  let b := whichBranch Q a
  rintro ⟨y,hy,he⟩
  rcases hy with hy | hy
  · obtain ⟨d,hd⟩ := mem_iUnion.mp hy
    have hzero : d = 0 := Subsingleton.elim _ _
    subst d
    obtain ⟨v,c,hc⟩ := mem_iUnion.mp hd
    have hu : B7A.into Q b 2 (blockIn (B7A.tree Q b) 2 0 (by decide) v
        (FiniteKinkCore.coreDisk ((B7A.tree Q b).sign 0 v) c)) = capPatch Q a p :=
      (congrArg (B7A.into Q b 2) hc).trans he
    rw [B7A.into_block] at hu
    exact nodeBlock_distant_ne (d := 1) (e := 3) (by decide) _ _ a.1
      (realization Q a p) (congrArg (fun q : Stage Q 3 => q.val) hu)
  · obtain ⟨d,_⟩ := mem_iUnion.mp hy
    exact Fin.elim0 d

private theorem transfer_null
    {X Y Z K : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace K] [SimplyConnectedSpace K]
    (f : C(X,Y)) (i : C(Y,Z)) (u : C(X,K)) (v : C(K,Z))
    (he : i.comp f = v.comp u) (p : X) (γ : FundamentalGroup X p)
    (hinj : Function.Injective (FundamentalGroup.map i (f p))) :
    FundamentalGroup.map f p γ = 1 := by
  apply hinj
  rw [map_one]
  change (FundamentalGroup.map i (f p)) (FundamentalGroup.map f p γ) = 1
  rw [← B7Exterior.pi1_map_comp,he,B7Exterior.pi1_map_comp]
  rw [Subsingleton.elim (FundamentalGroup.map u p γ) 1,map_one]

/-- The actual selected inward torus has trivial based fundamental-group
image in the whole collar exterior, by its own child's Theorem 4.1 comparison. -/
theorem selectedTorus_pi1_null {Q : LevelTree} (h41 : theorem41Strong) (G : GeometricTower Q 3)
    (pin : BlockPin G) (a : PortIndex Q 3) :
    let I := (actualGraft h41 G pin).I
    ∃ f : C(S1 × S1,I.Outside),
      (∀ p, (f p).val = (actualCollarTorusPush G.smoothStage I a).inward p) ∧
      ∀ p γ, FundamentalGroup.map f p γ = 1 := by
  dsimp only
  let I := (actualGraft h41 G pin).I
  let b := whichBranch Q a
  obtain ⟨t,_,hpush⟩ := selectedPush_read G.smoothStage I a
  let A := B7WholeExterior.childExterior h41 G pin b
  let Z := branchSet Q 2 b \ B7A.into Q b 2 ''
    lowerSpine (theorem42Branches G pin b).tower.spines 0
  have hA (p : S1 × S1) : capPatch Q a (capPhase t p) ∈ A := by
    rw [B7WholeExterior.childExterior_eq]
    refine ⟨capPatch_in_branch Q a _,?_⟩
    rw [capPhase_read,← (hpush p).1]
    exact (hpush p).2
  let f : C(S1 × S1, ↥A) :=
    ((capPatch Q a).comp (capPhase t)).codRestrict A hA
  let v : C(↥terminalCapBox,↥Z) :=
    (capPatch Q a).codRestrict Z (fun p => ⟨capPatch_in_branch Q a p,capPatch_off_branchCore G pin a p⟩)
  obtain ⟨hAZ,_,hπ⟩ := B7Exterior.theorem42_child_localNegligible h41 G pin b
  let i := ContinuousMap.inclusion hAZ
  letI : ContractibleSpace ↥terminalCapBox := terminalCapBox_convex.contractibleSpace terminalCapBox_nonempty
  have he : i.comp f = v.comp (capPhase t) :=
    ContinuousMap.ext (fun _ => Subtype.ext rfl)
  have hsub : A ⊆ (range I.into)ᶜ := by
    rw [B7WholeExterior.childExterior_eq]
    exact inter_subset_right
  let e : C(↥A,I.Outside) := ContinuousMap.inclusion hsub
  refine ⟨e.comp f,fun p => (capPhase_read Q a t p).trans (hpush p).1.symm,?_⟩
  intro p γ
  rw [B7Exterior.pi1_map_comp,transfer_null f i (capPhase t) v he p γ (hπ (f p)).1,map_one]

end Poincare4D.Row34R31
